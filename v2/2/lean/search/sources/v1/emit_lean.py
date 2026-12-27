"""Emit optional kernel-checkable Lean theorems from finite matrix certificates."""
from replay import read,replay,pull
import json,sys
from pathlib import Path

def emit(p,cert):
    if replay(p,cert) not in ("CRITERION","PROVED"):
        raise ValueError("need a closed certificate")
    a,g=read(p)
    rows=[pull(a,g,w) for w in cert["words"]]
    def expr(r):
        terms=[f"({c} : ℝ) * x.z{i}" for i,c in enumerate(r) if c]
        return " + ".join(terms) or "(0 : ℝ)"
    names=["h"+str(i) for i in range(len(rows))]
    lines=["import Paths","import Mathlib.Basic.Real.Basic","set_option autoImplicit false","set_option maxHeartbeats 2000000",
           "namespace Generated","structure State where"]
    lines += ["  z"+str(i)+" : ℝ" for i in range(len(g))]
    lines += ["inductive Op where"]+["  | a"+str(i) for i in range(len(a))]
    lines+=["noncomputable def step : Op → State → State"]
    for i,mat in enumerate(a):
        lines += [f"  | .a{i}, x => ⟨"+", ".join(map(expr,mat))+"⟩"]
    lines += ["def safe (x : State) := 0 ≤ "+expr(g),
              "def test (x : State) :=\n  "+" ∧\n  ".join("0 ≤ "+expr(r) for r in rows),
              "theorem result (x : State) :",
              "    (Paths.Always step safe x ↔ test x) ∧",
              f"    (Paths.Always step safe x ↔ Paths.Through step safe {cert['depth']} x) := by",
              "  apply Paths.exact_test","  · intro y h"]
    lines += ["    exact h.1" if len(rows)>1 else "    exact h",
              "  · intro a y h","    unfold test at h ⊢"]
    if len(rows)>1:lines+=["    rcases h with ⟨"+",".join(names)+"⟩"]
    else:lines+=["    have h0 := h"]
    lines+=["    cases a"]
    for j in range(len(a)):
        lines+=["    · simp only [step]"]
        if len(rows)>1:lines+=["      refine ⟨"+",".join("?_ " for _ in names)+"⟩"]
        for i,edges in enumerate(cert["coefficients"]):
            supp=[s for s,w in zip(names,edges[j]) if w!="0"]
            lines+=["      linarith only ["+",".join(supp)+"]" if supp else "      norm_num"]
    lines+=["  · intro y h","    unfold test"]
    if len(rows)>1:lines+=["    refine ⟨"+",".join("?_ " for _ in names)+"⟩"]
    for w in cert["words"]:
        path="["+",".join(".a"+str(x) for x in w)+"]"
        lines+=["    · have hs := h "+path+" (by decide)",
                "      simp only [safe,Paths.walk,List.foldl"+(",step" if w else "")+"] at hs",
                "      linarith only [hs]"]
    lines+=["end Generated","#print axioms Generated.result"]
    return "\n".join(lines)+"\n"

if __name__=="__main__":
    p,c,out=map(Path,sys.argv[1:])
    with out.open("x",encoding="utf8") as f:
        f.write(emit(json.loads(p.read_bytes()),json.loads(c.read_bytes())))

