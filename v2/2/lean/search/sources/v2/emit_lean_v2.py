"""Emit Lean 4 theorems (closure + automatic Farkas sharpness + ray-closed theorems)
from v2 exact rational certificates."""
from replay_v2 import read_problem, replay_v2, pull, vec


def _expr(r):
    terms = [f"({c} : ℝ) * x.z{i}" for i, c in enumerate(r) if c]
    return " + ".join(terms) or "(0 : ℝ)"


def emit_v2(problem, cert, namespace="GeneratedV2"):
    verdict = replay_v2(problem, cert)
    if verdict not in ("CRITERION", "CRITERION_RAYS", "PROVED"):
        raise ValueError("need a closed or ray-closed certificate")
    steps, outputs, _ = read_problem(problem)
    if len(outputs) != 1:
        raise ValueError("Lean emitter currently supports single-output systems")
    g = outputs[0]
    n = len(g)

    rows = [pull(steps, g, ws["word"]) for ws in cert["word_rows"]]
    rays = cert.get("rays", [])
    for rspec in rays:
        rows.append(vec(rspec["row"], n))

    names = [f"h{i}" for i in range(len(rows))]
    lines = [
        "import FiniteCriteriaV2",
        "set_option autoImplicit false",
        "set_option maxHeartbeats 2000000",
        f"namespace {namespace}",
        "structure State where",
    ]
    lines += [f"  z{i} : ℝ" for i in range(n)]
    lines += ["inductive Op where"] + [f"  | a{i}" for i in range(len(steps))]
    lines += ["noncomputable def step : Op → State → State"]
    for i, mat in enumerate(steps):
        lines += [f"  | .a{i}, x => ⟨" + ", ".join(_expr(row) for row in mat) + "⟩"]
    lines += [
        "def safe (x : State) := 0 ≤ " + _expr(g),
        "def test (x : State) :=\n  " + " ∧\n  ".join("0 ≤ " + _expr(r) for r in rows),
    ]

    if cert["kind"] == "closed" and not any(g):
        # A constant output needs no state projections, simplification of step, or linarith.
        lines = [line.replace(", x =>", ", _ =>") if "=> " in line and "x.z" not in line else line
                 for line in lines[:-2]]
        lines += [
            "def safe (_x : State) := 0 ≤ (0 : ℝ)",
            "def test (_x : State) := 0 ≤ (0 : ℝ)",
            "theorem result (x : State) :",
            "    (Paths.Always step safe x ↔ test x) ∧",
            f"    (Paths.Always step safe x ↔ Paths.Through step safe {cert['depth']} x) := by",
            "  have allw : Paths.Always step safe x := fun _ => le_refl _",
            "  exact ⟨⟨fun _ => le_refl _, fun _ => allw⟩,",
            "         ⟨fun _ w _ => allw w, fun _ => allw⟩⟩",
            f"end {namespace}",
            f"#print axioms {namespace}.result",
        ]
        return "\n".join(lines) + "\n"

    if cert["kind"] == "closed":
        lines += [
            "theorem result (x : State) :",
            "    (Paths.Always step safe x ↔ test x) ∧",
            f"    (Paths.Always step safe x ↔ Paths.Through step safe {cert['depth']} x) := by",
            "  apply Paths.exact_test",
            "  · intro y h",
            "    unfold test at h",
            "    unfold safe",
        ]
        if len(rows) > 1:
            lines += ["    rcases h with ⟨" + ",".join(names) + "⟩"]
        else:
            lines += ["    have h0 := h"]
        out_supp = [s for s, w in zip(names, cert["output_covers"][0]) if w != "0"]
        lines += ["    linarith only [" + ",".join(out_supp) + "]" if out_supp else "    norm_num"]
        lines += ["  · intro a y h", "    unfold test at h ⊢"]
        if len(rows) > 1:
            lines += ["    rcases h with ⟨" + ",".join(names) + "⟩"]
        else:
            lines += ["    have h0 := h"]
        lines += ["    cases a"]
        for j in range(len(steps)):
            lines += ["    · simp only [step]"]
            if len(rows) > 1:
                lines += ["      refine ⟨" + ",".join("?_ " for _ in names) + "⟩"]
            for i, edges in enumerate(cert["coefficients"]):
                supp = [s for s, w in zip(names, edges[j]) if w != "0"]
                lines += ["      linarith only [" + ",".join(supp) + "]" if supp else "      norm_num"]
        lines += ["  · intro y h", "    unfold test"]
        if len(rows) > 1:
            lines += ["    refine ⟨" + ",".join("?_ " for _ in names) + "⟩"]
        for ws in cert["word_rows"]:
            w = ws["word"]
            path = "[" + ",".join(".a" + str(x) for x in w) + "]"
            lines += [
                f"    · have hs := h {path} (by decide)",
                "      simp only [safe,Paths.walk,List.foldl" + (",step" if w else "") + "] at hs",
                "      linarith only [hs]",
            ]
        # Automatic Farkas Sharpness Theorem!
        sh = cert.get("sharpness")
        if sh is not None and sh["depth_insufficient"] <= 2:
            d_prev = sh["depth_insufficient"]
            wit = ", ".join(f"({x} : ℝ)" for x in sh["witness_state"])
            fw_path = "[" + ",".join(".a" + str(x) for x in sh["failing_word"]) + "]"
            affine = "affine_biases" in problem or "output_offsets" in problem
            guard = f"x.z{n - 1} = 1 ∧ " if affine else ""
            unit_proof = "rfl, " if affine else ""
            lines += [
                f"theorem sharp : ∃ x : State, {guard}Paths.Through step safe {d_prev} x ∧ ¬ Paths.Always step safe x := by",
                f"  refine ⟨⟨{wit}⟩, {unit_proof}?_, ?_⟩",
                "  · intro w hw",
            ]
            if d_prev == 0:
                lines += [
                    "    cases w with",
                    "    | nil => norm_num [Paths.walk, safe]",
                    "    | cons _ _ => simp at hw",
                ]
            elif d_prev == 1:
                lines += [
                    "    cases w with",
                    "    | nil => norm_num [Paths.walk, safe]",
                    "    | cons a tail =>",
                    "      cases tail with",
                    "      | nil => cases a <;> norm_num [Paths.walk, step, safe]",
                    "      | cons _ _ => simp at hw",
                ]
            elif d_prev == 2:
                lines += [
                    "    cases w with",
                    "    | nil => norm_num [Paths.walk, safe]",
                    "    | cons a t1 =>",
                    "      cases t1 with",
                    "      | nil => cases a <;> norm_num [Paths.walk, step, safe]",
                    "      | cons b t2 =>",
                    "        cases t2 with",
                    "        | nil => cases a <;> cases b <;> norm_num [Paths.walk, step, safe]",
                    "        | cons _ _ => simp at hw",
                ]
            lines += [
                "  · intro h",
                f"    have z := h {fw_path}",
                "    norm_num [Paths.walk, step, safe] at z",
            ]

    lines += [f"end {namespace}", f"#print axioms {namespace}.result"]
    if cert["kind"] == "closed" and cert.get("sharpness") is not None and cert["sharpness"]["depth_insufficient"] <= 2:
        lines += [f"#print axioms {namespace}.sharp"]
    return "\n".join(lines) + "\n"
