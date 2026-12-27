"""Standalone Zero-Import Exact-Rational Certificate Replayer (Unified Tool v1.2.3).

TRUSTED COMPUTING BASE (TCB):
  - Pure Python standard library ONLY (`json`, `sys`, `fractions`, `math`, `pathlib`).
  - ZERO `sys.path` modifications and ZERO imports of any solver or workspace module.
  - Zero search, zero heuristics, zero floating-point arithmetic.
  - Rejects duplicate JSON keys at every nesting depth via `object_pairs_hook`.
  - Enforces a universal primitive bit-operation meter (`MAX_GLOBAL_BIT_OPS`),
    parsed-number cap (`MAX_PARSED_NUMS`), JSON byte cap (`MAX_JSON_BYTES`),
    lcm-aware intermediate/result bit cap (`MAX_RESULT_BITS`), and structural caps
    (`MAX_DIM`, `MAX_WORD_LEN`, `MAX_ROWS`, `MAX_HYBRID_ENTRY`, `MAX_LIMIT_COUNT`,
     `MAX_SOS_TERMS`, `MAX_POLY_TERMS`, `MAX_POLY_DEG`).

Supports strict, independent verification of all 13 certificate kinds:
  1.  `witness`                   (linear / multi-output / affine finite counterexample word)
  2.  `ray_refutation`            (1st-order Jordan or dominant real eigenray refutation)
  3.  `poly_jordan_refutation`    (order m >= 1 polynomial Jordan finite-difference chain refutation)
  4.  `closed`                    (finite-depth polyhedral cone closure + optional Farkas sharpness)
  5.  `closed_with_rays`          (polyhedral cone closure augmented with Jordan/eigen rays)
  6.  `limit_closed`              (single-output homogeneous spectral limit-row chain cone closure)
  7.  `limit_witness`             (single-output homogeneous exact finite counterexample word `base`, `power`, `count`, `after`)
  8.  `hybrid_complex_cone`       (3D dominant-real + complex-conjugate spectral decomposition cone)
  9.  `hybrid_complex_proved`     (3D curved-cone entry proof after `entry_step >= 0` iterates)
  10. `hybrid_complex_refutation` (3D dominant-mode negative refutation)
  11. `sos_ellipsoid`             (exact-rational SOS ellipsoidal Lyapunov / switched CQLF safety)
  12. `sos_quadratic_cone`        (exact-rational nonzero homogeneous quadratic cone S-procedure)
  13. `ode_sos_lyapunov_3d`       (exact-rational 3D polynomial ODE Lie-derivative inequality dV/dt <= 0;
                                   returns `PROVED_ODE_LYAPUNOV_PD` only when `V(0)=0` and `V - eps*||x||^2` SOS are also certified,
                                   otherwise accurately returns `PROVED_ODE_LIE_NONPOS`)

CLI: python unified_replay.py check <problem.json> <cert.json>
"""
from __future__ import annotations

import json
import sys
from fractions import Fraction as F
from math import comb, lcm
from pathlib import Path

_M2_3D: tuple[tuple[int, int, int], ...] = (
    (2, 0, 0),
    (0, 2, 0),
    (0, 0, 2),
    (1, 1, 0),
    (1, 0, 1),
    (0, 1, 1),
)
_M1_3D: tuple[tuple[int, int, int], ...] = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
MAX_DIM: int = 32
MAX_WORD_LEN: int = 1024
MAX_ROWS: int = 512
MAX_HYBRID_ENTRY: int = 10000
MAX_LIMIT_COUNT: int = 100000
MAX_INPUT_NUM_BITS: int = 1024
MAX_TOTAL_WORK: int = 250000
MAX_LIMIT_WORK: int = 1000000
MAX_RESULT_BITS: int = 1 << 17
MAX_BIT_WORK: int = 8000000
MAX_JSON_BYTES: int = 2_000_000
MAX_PARSED_NUMS: int = 100_000
MAX_GLOBAL_BIT_OPS: int = 12_000_000
MAX_SOS_TERMS: int = 256
MAX_POLY_TERMS: int = 128
MAX_POLY_DEG: int = 32
_CERT_META_KEYS: set[str] = {"kind", "stage", "elapsed_ms", "external_hint"}

_METER_ACTIVE: list[bool] = [False]
_METER: list[int] = [0, 0]  # [parsed_nums, bit_ops]


def _scalar_bits(x: F) -> int:
    b = max(abs(x.numerator).bit_length(), x.denominator.bit_length())
    if b > MAX_RESULT_BITS:
        raise ValueError(f"intermediate rational exceeds MAX_RESULT_BITS ({MAX_RESULT_BITS})")
    return b if b > 0 else 1


def _charge_bit_ops(cost: int) -> None:
    if _METER_ACTIVE[0]:
        _METER[1] += cost
        if _METER[1] > MAX_GLOBAL_BIT_OPS:
            raise ValueError(f"global bit-operation budget exceeded ({MAX_GLOBAL_BIT_OPS})")


def _no_duplicate_keys_hook(pairs: list[tuple[str, object]]) -> dict:
    obj: dict = {}
    for k, v in pairs:
        if k in obj:
            raise ValueError(f"Duplicate JSON key: {k!r}")
        obj[k] = v
    return obj


def load_json_strict(text: str) -> object:
    check(isinstance(text, str) and len(text.encode("utf-8")) <= MAX_JSON_BYTES, f"JSON input exceeds MAX_JSON_BYTES ({MAX_JSON_BYTES})")
    return json.loads(text, object_pairs_hook=_no_duplicate_keys_hook)


def _fmt_exact_or_summary(val: F) -> str:
    """Format exact rational without hitting Python's 4300-digit int->str DoS cap."""
    nb = abs(val.numerator).bit_length()
    db = val.denominator.bit_length()
    if nb <= 12000 and db <= 12000:
        return str(val)
    sgn = "-" if val < 0 else ("+" if val > 0 else "0")
    return f"<exact_rational sign={sgn} num_bits={nb} den_bits={db}>"


def check(ok: bool, msg: str) -> None:
    if not ok:
        raise ValueError(msg)


def _strict_int(x: object, label: str, lo: int = 0, hi: int | None = None) -> int:
    check(type(x) is int, f"{label} must be an int (got {type(x).__name__})")
    check(x >= lo, f"{label} must be >= {lo} (got {x})")
    if hi is not None:
        check(x < hi, f"{label} must be < {hi} (got {x})")
    return x


def _strict_num(x: object, label: str) -> F:
    """Require pure ASCII int or rational string '[-+]p' / '[-+]p/q' (q > 0)."""
    if _METER_ACTIVE[0]:
        _METER[0] += 1
        check(_METER[0] <= MAX_PARSED_NUMS, f"parsed numbers exceed MAX_PARSED_NUMS ({MAX_PARSED_NUMS})")
    check(type(x) in (int, str), f"{label} must be int or rational string (got {type(x).__name__})")
    if isinstance(x, str):
        check(len(x) > 0 and x == x.strip(), f"{label} cannot be empty or have outer whitespace")
        body = x[1:] if x[0] in "+-" else x
        parts = body.split("/")
        check(len(parts) in (1, 2), f"{label} must be an integer or p/q rational string")
        for part in parts:
            check(len(part) > 0 and part.isascii() and part.isdigit(), f"{label} must contain ASCII digits only")
            check(len(part) <= 320, f"{label} exceeds max decimal digits (320)")
        if len(parts) == 2:
            denom = int(parts[1])
            check(denom > 0, f"{label} has zero denominator")
            numer = -int(parts[0]) if x[0] == "-" else int(parts[0])
            check(abs(numer).bit_length() <= MAX_INPUT_NUM_BITS and denom.bit_length() <= MAX_INPUT_NUM_BITS, f"{label} exceeds MAX_INPUT_NUM_BITS")
            return F(numer, denom)
        numer = -int(parts[0]) if x[0] == "-" else int(parts[0])
        check(abs(numer).bit_length() <= MAX_INPUT_NUM_BITS, f"{label} exceeds MAX_INPUT_NUM_BITS")
        return F(numer)
    check(abs(x).bit_length() <= MAX_INPUT_NUM_BITS, f"{label} exceeds MAX_INPUT_NUM_BITS")
    return F(x)


def _strict_vec(raw: object, dim: int | None, label: str) -> tuple[F, ...]:
    check(type(raw) is list and len(raw) > 0, f"{label} must be a non-empty list")
    if dim is not None:
        check(len(raw) == dim, f"{label} length mismatch (expected {dim}, got {len(raw)})")
    else:
        check(len(raw) <= MAX_DIM, f"{label} length exceeds MAX_DIM ({MAX_DIM})")
    return tuple(_strict_num(v, f"{label}[{i}]") for i, v in enumerate(raw))


def _strict_square_mat(raw: object, dim: int, label: str) -> tuple[tuple[F, ...], ...]:
    check(1 <= dim <= MAX_DIM, f"{label} dimension must be in [1, {MAX_DIM}]")
    check(type(raw) is list and len(raw) == dim, f"{label} must be a {dim}x{dim} list")
    return tuple(_strict_vec(row, dim, f"{label}[{r}]") for r, row in enumerate(raw))


def _strict_steps(raw: object, dim: int) -> list[tuple[tuple[F, ...], ...]]:
    check(type(raw) is list and len(raw) > 0, "steps must be a non-empty list")
    check(len(raw) <= MAX_ROWS, f"steps count exceeds MAX_ROWS ({MAX_ROWS})")
    return [_strict_square_mat(mat, dim, f"steps[{j}]") for j, mat in enumerate(raw)]


def _strict_word(raw: object, r_cnt: int, label: str) -> list[int]:
    check(type(raw) is list, f"{label} must be a list of operator indices")
    check(len(raw) <= MAX_WORD_LEN, f"{label} length exceeds MAX_WORD_LEN ({MAX_WORD_LEN})")
    return [_strict_int(tok, f"{label}[{i}]", 0, r_cnt) for i, tok in enumerate(raw)]


def _reject_unknown_keys(obj: dict, allowed: set[str], ctx: str) -> None:
    extra = sorted(k for k in obj if k not in allowed)
    if extra:
        raise ValueError(f"Unsupported key(s) for {ctx}: {extra}")


# ---------- Exact linear algebra ----------

def _zero(n: int) -> tuple[F, ...]:
    return (F(0),) * n


def _dot(u: tuple[F, ...], v: tuple[F, ...]) -> F:
    acc = F(0)
    for a, b in zip(u, v, strict=True):
        if a != 0 and b != 0:
            _charge_bit_ops(_scalar_bits(a) + _scalar_bits(b))
            acc += a * b
            _charge_bit_ops(_scalar_bits(acc))
    return acc


def _vec_add(u: tuple[F, ...], v: tuple[F, ...]) -> tuple[F, ...]:
    out = []
    for a, b in zip(u, v, strict=True):
        c = a + b
        _charge_bit_ops(_scalar_bits(c))
        out.append(c)
    return tuple(out)


def _vec_sub(u: tuple[F, ...], v: tuple[F, ...]) -> tuple[F, ...]:
    out = []
    for a, b in zip(u, v, strict=True):
        c = a - b
        _charge_bit_ops(_scalar_bits(c))
        out.append(c)
    return tuple(out)


def _vec_scale(s: F, u: tuple[F, ...]) -> tuple[F, ...]:
    sb = _scalar_bits(s)
    out = []
    for a in u:
        if s != 0 and a != 0:
            c = s * a
            _charge_bit_ops(sb + _scalar_bits(c))
        else:
            c = F(0)
        out.append(c)
    return tuple(out)


def _mat_vec(A: tuple[tuple[F, ...], ...], x: tuple[F, ...]) -> tuple[F, ...]:
    return tuple(_dot(row, x) for row in A)


def _extend(row: tuple[F, ...], A: tuple[tuple[F, ...], ...]) -> tuple[F, ...]:
    """Compute row * A (row-vector action on the left; supports rectangular m x n matrices)."""
    m = len(row)
    check(len(A) == m and m > 0, "matrix row count mismatch in _extend")
    n = len(A[0])
    out = []
    for j in range(n):
        acc = F(0)
        for i in range(m):
            ri = row[i]
            aij = A[i][j]
            if ri != 0 and aij != 0:
                _charge_bit_ops(_scalar_bits(ri) + _scalar_bits(aij))
                acc += ri * aij
                _charge_bit_ops(_scalar_bits(acc))
        out.append(acc)
    return tuple(out)


def _max_step_bits(steps: list[tuple[tuple[F, ...], ...]]) -> int:
    """Upper bound on bit-growth per step accounting for matrix common denominator lcm."""
    mb = 1
    for A in steps:
        den_lcm = 1
        max_num_bits = 1
        for row in A:
            for v in row:
                den_lcm = lcm(den_lcm, v.denominator)
                check(den_lcm.bit_length() <= MAX_RESULT_BITS, f"matrix denominator lcm exceeds MAX_RESULT_BITS ({MAX_RESULT_BITS})")
                nb = abs(v.numerator).bit_length()
                if nb > max_num_bits:
                    max_num_bits = nb
        # Scaling A by den_lcm yields integer entries of bit-length <= den_lcm_bits + max_num_bits
        step_b = den_lcm.bit_length() + max_num_bits
        if step_b > mb:
            mb = step_b
    return mb


def _vec_max_bits(v: tuple[F, ...]) -> int:
    mb = 1
    for x in v:
        b = max(abs(x.numerator).bit_length(), x.denominator.bit_length())
        if b > MAX_RESULT_BITS:
            raise ValueError(f"intermediate rational exceeds MAX_RESULT_BITS ({MAX_RESULT_BITS})")
        if b > mb:
            mb = b
    return mb


def _mat_max_bits(M: tuple[tuple[F, ...], ...]) -> int:
    mb = 1
    for row in M:
        b = _vec_max_bits(row)
        if b > mb:
            mb = b
    return mb


def _charge_work(budget: list[int], cost: int) -> None:
    budget[0] += cost
    check(budget[0] <= MAX_TOTAL_WORK, f"total replay work exceeds MAX_TOTAL_WORK ({MAX_TOTAL_WORK})")


def _pull(steps: list[tuple[tuple[F, ...], ...]], g: tuple[F, ...], w: list[int]) -> tuple[F, ...]:
    """Evaluate g * A_{w[-1]} * ... * A_{w[0]} (matches replay_v2 and limits.py convention)."""
    r = g
    n2 = len(g) * len(g)
    bit_work = 0
    for j in reversed(w):
        r = _extend(r, steps[j])
        bit_work += n2 * _vec_max_bits(r)
        check(bit_work <= MAX_BIT_WORK, f"cumulative bit-work exceeds MAX_BIT_WORK ({MAX_BIT_WORK})")
    return r


def _matmul(A: tuple[tuple[F, ...], ...], B: tuple[tuple[F, ...], ...]) -> tuple[tuple[F, ...], ...]:
    return tuple(_extend(row, B) for row in A)


def _matpow(M: tuple[tuple[F, ...], ...], k: int, n: int) -> tuple[tuple[F, ...], ...]:
    check(type(k) is int and k >= 0, f"exponent must be non-negative int (got {k!r})")
    R = tuple(tuple(F(1 if i == j else 0) for j in range(n)) for i in range(n))
    base = M
    e = k
    n3 = n * n * n
    bit_work = 0
    while e:
        if e & 1:
            R = _matmul(R, base)
            bit_work += n3 * _mat_max_bits(R)
            check(bit_work <= MAX_BIT_WORK, f"cumulative bit-work exceeds MAX_BIT_WORK ({MAX_BIT_WORK})")
        e >>= 1
        if e:
            base = _matmul(base, base)
            bit_work += n3 * _mat_max_bits(base)
            check(bit_work <= MAX_BIT_WORK, f"cumulative bit-work exceeds MAX_BIT_WORK ({MAX_BIT_WORK})")
    return R


def _word_matrix(steps: list[tuple[tuple[F, ...], ...]], v: list[int], n: int) -> tuple[tuple[F, ...], ...]:
    eye = [tuple(F(1 if i == j else 0) for j in range(n)) for i in range(n)]
    return tuple(_pull(steps, e, v) for e in eye)


def _mat_T(A: tuple[tuple[F, ...], ...]) -> tuple[tuple[F, ...], ...]:
    n = len(A)
    return tuple(tuple(A[j][i] for j in range(n)) for i in range(n))


def _quad_eval(M: tuple[tuple[F, ...], ...], x: tuple[F, ...]) -> F:
    return _dot(x, _mat_vec(M, x))


# ---------- Exact SOS checks ----------

def _check_sos_matrix(M: tuple[tuple[F, ...], ...], sos_terms: object, n: int, label: str) -> None:
    check(type(sos_terms) is list, f"{label} must be a list")
    check(len(sos_terms) <= MAX_SOS_TERMS, f"{label} exceeds MAX_SOS_TERMS ({MAX_SOS_TERMS})")
    rebuilt = [[F(0)] * n for _ in range(n)]
    for ti, term in enumerate(sos_terms):
        check(type(term) in (list, tuple) and len(term) == 2, f"{label}[{ti}] must be (weight, linear_form)")
        w = _strict_num(term[0], f"{label}[{ti}].weight")
        check(w >= 0, f"negative SOS weight in {label}[{ti}]")
        lv = _strict_vec(term[1], n, f"{label}[{ti}].form")
        for i in range(n):
            if lv[i] != 0:
                for j in range(n):
                    if lv[j] != 0:
                        rebuilt[i][j] += w * lv[i] * lv[j]
                        _charge_bit_ops(_scalar_bits(rebuilt[i][j]))
    expected = [list(row) for row in M]
    check(rebuilt == expected, f"SOS polynomial identity mismatch in {label}")


def _check_affine_sos(
    P: tuple[tuple[F, ...], ...],
    g: tuple[F, ...],
    offset: F,
    R2: F,
    lam: F,
    slack: F,
    out_sos: object,
    n: int,
) -> None:
    check(lam > 0, "non-positive Schur multiplier")
    check(slack >= 0, "negative Schur slack")
    check(type(out_sos) is list, "output_sos must be a list")
    check(len(out_sos) <= MAX_SOS_TERMS, f"output_sos exceeds MAX_SOS_TERMS ({MAX_SOS_TERMS})")
    q_mat = [[F(0)] * n for _ in range(n)]
    lin = [F(0)] * n
    cst = slack
    for ti, term in enumerate(out_sos):
        check(type(term) in (list, tuple) and len(term) == 3, f"output_sos[{ti}] must be (weight, form, shift)")
        w = _strict_num(term[0], f"output_sos[{ti}].weight")
        c = _strict_num(term[2], f"output_sos[{ti}].shift")
        check(w >= 0, "negative output SOS weight")
        lv = _strict_vec(term[1], n, f"output_sos[{ti}].form")
        cst += w * c * c
        _charge_bit_ops(_scalar_bits(cst))
        for i in range(n):
            lin[i] += F(2) * w * c * lv[i]
            _charge_bit_ops(_scalar_bits(lin[i]))
            for j in range(n):
                q_mat[i][j] += w * lv[i] * lv[j]
                _charge_bit_ops(_scalar_bits(q_mat[i][j]))
    lhs_q = [[lam * P[i][j] for j in range(n)] for i in range(n)]
    check(q_mat == lhs_q, "output SOS quadratic mismatch")
    check(lin == list(g), "output SOS linear mismatch")
    check(cst == offset - lam * R2, "output SOS constant mismatch")


# ---------- Exact sparse 3-variable polynomial arithmetic ----------

def _parse_poly(raw: object, label: str = "poly") -> dict[tuple[int, int, int], F]:
    check(type(raw) is dict, f"{label} must be a dict mapping exponent tuples to rationals")
    check(len(raw) <= MAX_POLY_TERMS, f"{label} exceeds MAX_POLY_TERMS ({MAX_POLY_TERMS})")
    out: dict[tuple[int, int, int], F] = {}
    seen: set[tuple[int, int, int]] = set()
    for k, v in raw.items():
        if type(k) is str:
            s = k.strip()
            check(len(s) > 0, f"{label}: empty monomial key")
            if s[0] == "(" and s[-1] == ")":
                inner = s[1:-1]
            elif s[0] == "[" and s[-1] == "]":
                inner = s[1:-1]
            elif s[0] not in "()[]" and s[-1] not in "()[]":
                inner = s
            else:
                raise ValueError(f"{label}: mismatched brackets in monomial key {k!r}")
            raw_parts = [x.strip() for x in inner.split(",")]
            check(len(raw_parts) == 3, f"{label}: expected 3-variable exponent tuple, got {k!r}")
            exps = []
            for rp in raw_parts:
                check(len(rp) > 0 and rp.isascii() and rp.isdigit(), f"{label}: invalid/negative/non-ASCII exponent in key {k!r}")
                e_val = int(rp)
                check(e_val <= MAX_POLY_DEG, f"{label}: exponent exceeds MAX_POLY_DEG ({MAX_POLY_DEG})")
                exps.append(e_val)
            parts = (exps[0], exps[1], exps[2])
        elif type(k) is tuple:
            check(len(k) == 3, f"{label}: expected 3-variable exponent tuple, got {k!r}")
            parts = (
                _strict_int(k[0], f"{label}.exp[0]", 0, MAX_POLY_DEG + 1),
                _strict_int(k[1], f"{label}.exp[1]", 0, MAX_POLY_DEG + 1),
                _strict_int(k[2], f"{label}.exp[2]", 0, MAX_POLY_DEG + 1),
            )
        else:
            raise ValueError(f"{label}: unsupported polynomial key type: {type(k).__name__}")
        check(parts not in seen, f"{label}: duplicate normalized monomial key: {parts}")
        seen.add(parts)
        coef = _strict_num(v, f"{label}[{parts}]")
        if coef != 0:
            out[parts] = coef
    return out


def _poly_add(
    p: dict[tuple[int, int, int], F],
    q: dict[tuple[int, int, int], F],
    scale_q: F = F(1),
) -> dict[tuple[int, int, int], F]:
    res = dict(p)
    for m, c in q.items():
        nv = res.get(m, F(0)) + scale_q * c
        _charge_bit_ops(_scalar_bits(nv))
        if nv == 0:
            res.pop(m, None)
        else:
            res[m] = nv
    return res


def _poly_mul(
    p: dict[tuple[int, int, int], F],
    q: dict[tuple[int, int, int], F],
) -> dict[tuple[int, int, int], F]:
    res: dict[tuple[int, int, int], F] = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = (m1[0] + m2[0], m1[1] + m2[1], m1[2] + m2[2])
            nv = res.get(m, F(0)) + c1 * c2
            _charge_bit_ops(_scalar_bits(nv))
            if nv == 0:
                res.pop(m, None)
            else:
                res[m] = nv
    return res


def _poly_deriv(p: dict[tuple[int, int, int], F], var_idx: int) -> dict[tuple[int, int, int], F]:
    res: dict[tuple[int, int, int], F] = {}
    for m, c in p.items():
        e = m[var_idx]
        if e > 0:
            nm = list(m)
            nm[var_idx] = e - 1
            nv = c * F(e)
            _charge_bit_ops(_scalar_bits(nv))
            res[(nm[0], nm[1], nm[2])] = nv
    return res


def _expand_ode_sos(
    sos_terms: object,
    basis: tuple[tuple[int, int, int], ...],
    label: str,
) -> dict[tuple[int, int, int], F]:
    check(type(sos_terms) is list, f"{label} must be a list")
    check(len(sos_terms) <= MAX_SOS_TERMS, f"{label} exceeds MAX_SOS_TERMS ({MAX_SOS_TERMS})")
    acc: dict[tuple[int, int, int], F] = {}
    for ti, term in enumerate(sos_terms):
        check(type(term) in (list, tuple) and len(term) == 2, f"{label}[{ti}] must be (weight, vec)")
        w = _strict_num(term[0], f"{label}[{ti}].weight")
        check(w >= 0, f"negative ODE SOS weight in {label}[{ti}]")
        lv = _strict_vec(term[1], len(basis), f"{label}[{ti}].vec")
        lin_p = {mon: c for c, mon in zip(lv, basis, strict=True) if c != 0}
        acc = _poly_add(acc, _poly_mul(lin_p, lin_p), w)
    return acc


# ---------- Problem parsers ----------

def _read_single_output(
    problem: dict,
    ctx: str,
    allow_offset: bool = False,
) -> tuple[list[tuple[tuple[F, ...], ...]], tuple[F, ...], F, tuple[F, ...] | None]:
    allowed = {"steps", "output", "outputs", "initial", "name", "description"}
    if allow_offset:
        allowed.add("output_offset")
    _reject_unknown_keys(problem, allowed, ctx)

    has_out = "output" in problem
    has_outs = "outputs" in problem
    check(has_out or has_outs, f"{ctx} requires 'output' (or single-element 'outputs')")
    if has_outs:
        check(type(problem["outputs"]) is list and len(problem["outputs"]) == 1, f"{ctx} supports only a single output")
        out_vec = _strict_vec(problem["outputs"][0], None, "outputs[0]")
        if has_out:
            check(_strict_vec(problem["output"], len(out_vec), "output") == out_vec, "output and outputs[0] disagree")
    else:
        out_vec = _strict_vec(problem["output"], None, "output")
    dim = len(out_vec)
    steps = _strict_steps(problem.get("steps"), dim)
    offset = _strict_num(problem["output_offset"], "output_offset") if (allow_offset and "output_offset" in problem) else F(0)
    init = _strict_vec(problem["initial"], dim, "initial") if "initial" in problem else None
    return steps, out_vec, offset, init


def _read_multi_output(
    problem: dict,
    ctx: str,
) -> tuple[list[tuple[tuple[F, ...], ...]], list[tuple[F, ...]], tuple[F, ...] | None]:
    allowed = {"steps", "output", "outputs", "initial", "affine_biases", "output_offsets", "name", "description"}
    _reject_unknown_keys(problem, allowed, ctx)

    has_out = "output" in problem
    has_outs = "outputs" in problem
    check(has_out or has_outs, f"{ctx} requires 'output' or 'outputs'")
    if has_outs:
        check(type(problem["outputs"]) is list and 0 < len(problem["outputs"]) <= MAX_ROWS, f"outputs count must be in [1, {MAX_ROWS}]")
        dim = len(_strict_vec(problem["outputs"][0], None, "outputs[0]"))
        outputs = [_strict_vec(row, dim, f"outputs[{oi}]") for oi, row in enumerate(problem["outputs"])]
        if has_out:
            check(_strict_vec(problem["output"], dim, "output") == outputs[0], "output and outputs[0] disagree")
    else:
        outputs = [_strict_vec(problem["output"], None, "output")]
        dim = len(outputs[0])
    steps = _strict_steps(problem.get("steps"), dim)
    init = _strict_vec(problem["initial"], dim, "initial") if "initial" in problem else None

    if "affine_biases" in problem or "output_offsets" in problem:
        biases = problem.get("affine_biases", [[0] * dim for _ in steps])
        offsets = problem.get("output_offsets", [0] * len(outputs))
        check(type(biases) is list and len(biases) == len(steps), "affine_biases length mismatch")
        check(type(offsets) is list and len(offsets) == len(outputs), "output_offsets length mismatch")
        h_steps: list[tuple[tuple[F, ...], ...]] = []
        for j, (mat, b_raw) in enumerate(zip(steps, biases, strict=True)):
            b = _strict_vec(b_raw, dim, f"affine_biases[{j}]")
            rows = [mat[i] + (b[i],) for i in range(dim)]
            rows.append((F(0),) * dim + (F(1),))
            h_steps.append(tuple(rows))
        h_outputs = [g + (_strict_num(off, f"output_offsets[{oi}]"),) for oi, (g, off) in enumerate(zip(outputs, offsets, strict=True))]
        h_init = init + (F(1),) if init is not None else None
        return h_steps, h_outputs, h_init
    return steps, outputs, init


# ---------- Ray & limit-chain helpers ----------

def _verify_ray(
    steps: list[tuple[tuple[F, ...], ...]],
    n: int,
    ray_spec: object,
    certified_rows: list[tuple[F, ...]],
    work_budget: list[int],
    step_bits: int,
) -> tuple[F, ...]:
    check(type(ray_spec) is dict, "ray spec must be a dict")
    rtype = ray_spec.get("type")
    if rtype == "jordan":
        _reject_unknown_keys(ray_spec, {"type", "word", "source_row", "row"}, "ray(jordan)")
    elif rtype == "eigen":
        _reject_unknown_keys(ray_spec, {"type", "word", "source_row", "row", "lambda", "mu", "residual"}, "ray(eigen)")
    else:
        raise ValueError(f"unknown ray type: {rtype!r}")
    w = _strict_word(ray_spec.get("word"), len(steps), "ray.word")
    _charge_work(work_budget, 2 * (len(w) + 1) * n * n)
    check((len(w) + 1) * (step_bits + n.bit_length()) <= MAX_RESULT_BITS, f"ray bit budget exceeds MAX_RESULT_BITS ({MAX_RESULT_BITS})")
    src_idx = _strict_int(ray_spec.get("source_row"), "ray.source_row", 0, len(certified_rows))
    u = certified_rows[src_idx]
    r = _strict_vec(ray_spec.get("row"), n, "ray.row")
    check(any(x != 0 for x in r), "zero ray row")
    if rtype == "jordan":
        check(_pull(steps, u, w) == _vec_add(u, r), "invalid Jordan ray step uM != u + r")
        check(_pull(steps, r, w) == r, "invalid Jordan ray invariance rM != r")
        return r
    lam = _strict_num(ray_spec.get("lambda"), "ray.lambda")
    mu = _strict_num(ray_spec.get("mu"), "ray.mu")
    e = _strict_vec(ray_spec.get("residual"), n, "ray.residual")
    check(lam > 0 and abs(mu) < lam, "eigenray requires lambda > |mu|")
    check(u == _vec_add(r, e), "eigenray decomposition u != r + e")
    check(_pull(steps, r, w) == _vec_scale(lam, r), "eigenray rM != lambda*r")
    check(_pull(steps, e, w) == _vec_scale(mu, e), "eigenray eM != mu*e")
    return r


def _chain_identities(M: tuple[tuple[F, ...], ...], mu: F, s: list[tuple[F, ...]]) -> bool:
    if not s:
        return False
    n = len(s[0])
    k = len(s) - 1
    for l in range(k + 1):
        rhs = _zero(n)
        for i in range(k + 1):
            ci = comb(i, l)
            if ci:
                rhs = _vec_add(rhs, _vec_scale(mu * F(ci), s[i]))
        if _extend(s[l], M) != rhs:
            return False
    return True


def _verify_limit_family(
    steps: list[tuple[tuple[F, ...], ...]],
    g: tuple[F, ...],
    n: int,
    spec: object,
    work_budget: list[int],
    step_bits: int,
) -> tuple[F, ...]:
    check(type(spec) is dict, "limit spec must be a dict")
    _reject_unknown_keys(spec, {"base", "power", "rho", "top", "rest"}, "limit")
    w0 = _strict_word(spec.get("base"), len(steps), "limit.base")
    v = _strict_word(spec.get("power"), len(steps), "limit.power")
    check(len(v) > 0, "empty power word")
    raw_top = spec.get("top")
    check(type(raw_top) is list and 0 < len(raw_top) <= MAX_ROWS, "limit.top must be non-empty within MAX_ROWS")
    raw_rest = spec.get("rest")
    check(type(raw_rest) is list and len(raw_rest) <= MAX_ROWS, "limit.rest must be a list within MAX_ROWS")
    chain_cost = (len(raw_top) ** 2) * n * n
    for ri, part in enumerate(raw_rest):
        check(type(part) is dict, f"limit.rest[{ri}] must be a dict")
        raw_ch = part.get("chain")
        check(type(raw_ch) is list and 0 < len(raw_ch) <= MAX_ROWS, f"limit.rest[{ri}].chain must be non-empty")
        chain_cost += (len(raw_ch) ** 2) * n * n
    _charge_work(work_budget, (len(w0) + 1) * n * n + len(v) * n * n * n + chain_cost)
    check((len(w0) + len(v)) * (step_bits + n.bit_length()) <= MAX_RESULT_BITS, f"limit bit budget exceeds MAX_RESULT_BITS ({MAX_RESULT_BITS})")
    u = _pull(steps, g, w0)
    M = _word_matrix(steps, v, n)
    rho = _strict_num(spec.get("rho"), "limit.rho")
    check(rho > 0, "rate must be positive")
    top = [_strict_vec(x, n, f"limit.top[{i}]") for i, x in enumerate(raw_top)]
    check(_chain_identities(M, rho, top), "top chain identity fails")
    total = top[0]
    for ri, part in enumerate(raw_rest):
        _reject_unknown_keys(part, {"mu", "chain"}, f"limit.rest[{ri}]")
        mu = _strict_num(part.get("mu"), f"limit.rest[{ri}].mu")
        check(abs(mu) < rho, "remainder rate not dominated")
        raw_ch = part.get("chain")
        ch = [_strict_vec(x, n, f"limit.rest[{ri}].chain[{i}]") for i, x in enumerate(raw_ch)]
        check(_chain_identities(M, mu, ch), "remainder chain identity fails")
        total = _vec_add(total, ch[0])
    check(total == u, "chains do not sum to the base row")
    return top[-1]


# ---------- Main entry point ----------

def replay_unified(problem: dict, cert: dict) -> tuple[str, object]:
    """Independently verify any supported certificate using pure Python stdlib exact arithmetic."""
    _METER[0] = 0
    _METER[1] = 0
    _METER_ACTIVE[0] = True
    try:
        return _replay_unified_inner(problem, cert)
    finally:
        _METER_ACTIVE[0] = False


def _replay_unified_inner(problem: dict, cert: dict) -> tuple[str, object]:
    if type(problem) is not dict:
        raise ValueError("Problem must be a dict")
    if type(cert) is not dict or "kind" not in cert or type(cert["kind"]) is not str:
        raise ValueError("Certificate must be a dict with a string 'kind' field")
    check(len(problem) <= 16, "Problem has too many top-level keys (max 16)")
    check(len(cert) <= 32, "Certificate has too many top-level keys (max 32)")
    kind = cert["kind"]

    # 1. witness
    if kind == "witness":
        _reject_unknown_keys(cert, _CERT_META_KEYS | {"word", "output_index", "value"}, kind)
        steps, outputs, init = _read_multi_output(problem, kind)
        check(init is not None, "witness requires initial state")
        n = len(outputs[0])
        step_bits = _max_step_bits(steps)
        oi = _strict_int(cert.get("output_index", 0), "output_index", 0, len(outputs))
        w = _strict_word(cert.get("word"), len(steps), "word")
        check((len(w) + 1) * n * n <= MAX_TOTAL_WORK, f"total replay work exceeds MAX_TOTAL_WORK ({MAX_TOTAL_WORK})")
        check((len(w) + 1) * (step_bits + n.bit_length()) <= MAX_RESULT_BITS, f"witness bit budget exceeds MAX_RESULT_BITS ({MAX_RESULT_BITS})")
        val = _dot(_pull(steps, outputs[oi], w), init)
        check(val == _strict_num(cert.get("value"), "value") and val < 0, "not a counterexample")
        return "REFUTED", None

    # 2. ray_refutation
    if kind == "ray_refutation":
        _reject_unknown_keys(cert, _CERT_META_KEYS | {"word_rows", "ray", "value"}, kind)
        steps, outputs, init = _read_multi_output(problem, kind)
        check(init is not None, "ray_refutation requires initial state")
        n = len(outputs[0])
        step_bits = _max_step_bits(steps)
        word_specs = cert.get("word_rows")
        check(type(word_specs) is list and len(word_specs) > 0, "word_rows must be non-empty")
        check(len(word_specs) <= MAX_ROWS, f"word_rows exceeds MAX_ROWS ({MAX_ROWS})")
        rows = []
        budget = [0]
        for wi, ws in enumerate(word_specs):
            check(type(ws) is dict, f"word_rows[{wi}] must be a dict")
            _reject_unknown_keys(ws, {"output_index", "word"}, f"word_rows[{wi}]")
            oi = _strict_int(ws.get("output_index", 0), f"word_rows[{wi}].output_index", 0, len(outputs))
            w = _strict_word(ws.get("word"), len(steps), f"word_rows[{wi}].word")
            _charge_work(budget, (len(w) + 1) * n * n)
            check((len(w) + 1) * (step_bits + n.bit_length()) <= MAX_RESULT_BITS, f"row bit budget exceeds MAX_RESULT_BITS ({MAX_RESULT_BITS})")
            rows.append(_pull(steps, outputs[oi], w))
        ray_row = _verify_ray(steps, n, cert.get("ray"), rows, budget, step_bits)
        val = _dot(ray_row, init)
        check(val == _strict_num(cert.get("value"), "value") and val < 0, "ray does not refute initial state")
        return "REFUTED", None

    # 3. poly_jordan_refutation
    if kind == "poly_jordan_refutation":
        _reject_unknown_keys(cert, _CERT_META_KEYS | {"output_index", "base_word", "word", "order", "diff_chain", "value"}, kind)
        steps, outputs, init = _read_multi_output(problem, kind)
        check(init is not None, "poly_jordan_refutation requires initial state")
        n = len(outputs[0])
        step_bits = _max_step_bits(steps)
        oi = _strict_int(cert.get("output_index", 0), "output_index", 0, len(outputs))
        w = _strict_word(cert.get("word"), len(steps), "word")
        base_w = _strict_word(cert.get("base_word", []), len(steps), "base_word")
        order = _strict_int(cert.get("order"), "order", 1, min(n, 16) + 1)
        check((len(base_w) + (order + 1) * max(1, len(w))) * n * n <= MAX_TOTAL_WORK, f"total replay work exceeds MAX_TOTAL_WORK ({MAX_TOTAL_WORK})")
        check((len(base_w) + max(1, len(w))) * (step_bits + n.bit_length()) <= MAX_RESULT_BITS, f"poly_jordan bit budget exceeds MAX_RESULT_BITS ({MAX_RESULT_BITS})")
        raw_chain = cert.get("diff_chain")
        check(type(raw_chain) is list and len(raw_chain) == order + 1, "diff_chain length mismatch")
        chain = [_strict_vec(row, n, f"diff_chain[{k}]") for k, row in enumerate(raw_chain)]
        check(chain[0] == _pull(steps, outputs[oi], base_w), "chain base mismatch")
        for k in range(order):
            stepped = _pull(steps, chain[k], w)
            check(_vec_sub(stepped, chain[k]) == chain[k + 1], f"finite difference mismatch at order {k}")
        check(_pull(steps, chain[order], w) == chain[order], "leading Jordan ray not invariant")
        val = _dot(chain[order], init)
        check(val == _strict_num(cert.get("value"), "value") and val < 0, "leading Jordan ray does not refute initial state")
        return "REFUTED", None

    # 4. closed & 5. closed_with_rays
    if kind in ("closed", "closed_with_rays"):
        allowed_c = _CERT_META_KEYS | {"word_rows", "rays", "output_covers", "coefficients"}
        if kind == "closed":
            allowed_c |= {"depth", "sharpness"}
        _reject_unknown_keys(cert, allowed_c, kind)
        steps, outputs, init = _read_multi_output(problem, kind)
        n = len(outputs[0])
        word_entries = cert.get("word_rows")
        check(type(word_entries) is list and len(word_entries) > 0, "empty word_rows")
        check(len(word_entries) <= MAX_ROWS, f"word_rows exceeds MAX_ROWS ({MAX_ROWS})")
        rows: list[tuple[F, ...]] = []
        step_bits = _max_step_bits(steps)
        budget = [0]
        for wi, ws in enumerate(word_entries):
            check(type(ws) is dict, f"word_rows[{wi}] must be a dict")
            _reject_unknown_keys(ws, {"output_index", "word"}, f"word_rows[{wi}]")
            oi = _strict_int(ws.get("output_index", 0), f"word_rows[{wi}].output_index", 0, len(outputs))
            w = _strict_word(ws.get("word"), len(steps), f"word_rows[{wi}].word")
            _charge_work(budget, (len(w) + 1) * n * n)
            check((len(w) + 1) * (step_bits + n.bit_length()) <= MAX_RESULT_BITS, f"row bit budget exceeds MAX_RESULT_BITS ({MAX_RESULT_BITS})")
            rows.append(_pull(steps, outputs[oi], w))
        ray_specs = cert.get("rays", [])
        check(type(ray_specs) is list, "rays must be a list")
        if kind == "closed":
            check(len(ray_specs) == 0, "closed cert must not have rays")
            d_val = _strict_int(cert.get("depth"), "depth", 0)
            check(d_val == max(len(ws["word"]) for ws in word_entries), "depth mismatch")
        else:
            check(len(ray_specs) > 0, "closed_with_rays requires at least one ray")
            check(len(rows) + len(ray_specs) <= MAX_ROWS, f"total rows + rays exceeds MAX_ROWS ({MAX_ROWS})")
            for rspec in ray_specs:
                rows.append(_verify_ray(steps, n, rspec, rows, budget, step_bits))

        out_covers = cert.get("output_covers")
        check(type(out_covers) is list and len(out_covers) == len(outputs), "missing output_covers")
        for oi, (g, weights) in enumerate(zip(outputs, out_covers, strict=True)):
            c = _strict_vec(weights, len(rows), f"output_covers[{oi}]")
            check(min(c) >= 0, "negative output cover weight")
            check(g == _extend(c, tuple(rows)), "output not covered by cone")

        coeffs = cert.get("coefficients")
        check(type(coeffs) is list and len(coeffs) == len(rows), "coefficient row count mismatch")
        check(len(rows) * len(steps) * max(len(rows), n) <= MAX_TOTAL_WORK, f"closure check work exceeds MAX_TOTAL_WORK ({MAX_TOTAL_WORK})")
        for ri, (row, arcs) in enumerate(zip(rows, coeffs, strict=True)):
            check(type(arcs) is list and len(arcs) == len(steps), "missing transition")
            for ji, (a, weights) in enumerate(zip(steps, arcs, strict=True)):
                c = _strict_vec(weights, len(rows), f"coefficients[{ri}][{ji}]")
                check(min(c) >= 0, "negative multiplier")
                check(_extend(row, a) == _extend(c, tuple(rows)), "false closure")

        if "sharpness" in cert and cert["sharpness"] is not None:
            check(kind == "closed", "sharpness only valid for 'closed'")
            sh = cert["sharpness"]
            check(type(sh) is dict, "sharpness must be a dict")
            _reject_unknown_keys(sh, {"depth_insufficient", "witness_state", "failing_word", "output_index", "value"}, "sharpness")
            d_prev = _strict_int(sh.get("depth_insufficient"), "depth_insufficient", 0)
            check(d_prev == cert["depth"] - 1, "invalid sharpness depth")
            x_sh = _strict_vec(sh.get("witness_state"), n, "sharpness.witness_state")
            if "affine_biases" in problem or "output_offsets" in problem:
                check(x_sh[-1] == 1, "sharpness witness must lie on affine slice u=1")
            frontier = list(outputs)
            for depth in range(d_prev + 1):
                for r in frontier:
                    check(_dot(r, x_sh) >= 0, "sharpness witness fails at depth <= D-1")
                if depth < d_prev:
                    _charge_work(budget, len(frontier) * len(steps) * n * n)
                    frontier = [_extend(r, a) for r in frontier for a in steps]
            fw = _strict_word(sh.get("failing_word"), len(steps), "sharpness.failing_word")
            fo = _strict_int(sh.get("output_index", 0), "sharpness.output_index", 0, len(outputs))
            check(len(fw) == cert["depth"], "sharpness failing word wrong length")
            val = _dot(_pull(steps, outputs[fo], fw), x_sh)
            check(val == _strict_num(sh.get("value"), "sharpness.value") and val < 0, "sharpness witness does not fail at depth D")

        if init is None:
            return ("CRITERION" if kind == "closed" else "CRITERION_RAYS"), None
        check(all(_dot(r, init) >= 0 for r in rows), "unsafe initial point")
        return "PROVED", None

    # 6. limit_closed
    if kind == "limit_closed":
        _reject_unknown_keys(cert, _CERT_META_KEYS | {"rows", "coefficients"}, kind)
        steps, g, _, init = _read_single_output(problem, kind, allow_offset=False)
        n = len(g)
        derivs = cert.get("rows")
        check(type(derivs) is list and len(derivs) > 0, "rows must be non-empty")
        check(len(derivs) <= MAX_ROWS, f"rows exceeds MAX_ROWS ({MAX_ROWS})")
        check(derivs[0] == {"word": []}, "row 0 must be the output row")
        rows = []
        step_bits = _max_step_bits(steps)
        budget = [0]
        for idx, d in enumerate(derivs):
            check(type(d) is dict, f"rows[{idx}] must be a dict")
            keys = set(d.keys()) & {"word", "image", "limit"}
            check(len(keys) == 1 and set(d.keys()) == keys, f"rows[{idx}] must contain exactly one of word/image/limit")
            if "word" in d:
                w = _strict_word(d["word"], len(steps), f"rows[{idx}].word")
                _charge_work(budget, (len(w) + 1) * n * n)
                check((len(w) + 1) * (step_bits + n.bit_length()) <= MAX_RESULT_BITS, f"row bit budget exceeds MAX_RESULT_BITS ({MAX_RESULT_BITS})")
                rows.append(_pull(steps, g, w))
            elif "limit" in d:
                rows.append(_verify_limit_family(steps, g, n, d["limit"], budget, step_bits))
            else:
                im = d["image"]
                check(type(im) is list and len(im) == 2, f"rows[{idx}].image must be [row_idx, step_idx]")
                ri = _strict_int(im[0], f"rows[{idx}].image[0]", 0, idx)
                si = _strict_int(im[1], f"rows[{idx}].image[1]", 0, len(steps))
                _charge_work(budget, n * n)
                rows.append(_extend(rows[ri], steps[si]))

        coeffs = cert.get("coefficients")
        check(type(coeffs) is list and len(coeffs) == len(rows), "coefficients length mismatch")
        check(len(rows) * len(steps) * max(len(rows), n) <= MAX_TOTAL_WORK, f"closure check work exceeds MAX_TOTAL_WORK ({MAX_TOTAL_WORK})")
        for ri, (row, arcs) in enumerate(zip(rows, coeffs, strict=True)):
            check(type(arcs) is list and len(arcs) == len(steps), "missing transition")
            for ji, (a, weights) in enumerate(zip(steps, arcs, strict=True)):
                c = _strict_vec(weights, len(rows), f"coefficients[{ri}][{ji}]")
                check(min(c) >= 0, "negative multiplier")
                rhs = _zero(n)
                for ci, r in zip(c, rows, strict=True):
                    if ci:
                        rhs = _vec_add(rhs, _vec_scale(ci, r))
                check(_extend(row, a) == rhs, "false closure")

        if init is None:
            return "CRITERION", [[_fmt_exact_or_summary(v) for v in r] for r in rows]
        if all(_dot(r, init) >= 0 for r in rows):
            return "PROVED", None
        return "NEGATIVE ROW", None

    # 7. limit_witness (exact schema emitted by limits.witness: base, power, count, after)
    if kind == "limit_witness":
        _reject_unknown_keys(cert, _CERT_META_KEYS | {"base", "power", "count", "after"}, kind)
        steps, g, _, init = _read_single_output(problem, kind, allow_offset=False)
        check(init is not None, "limit_witness requires initial state")
        n = len(g)
        step_bits = _max_step_bits(steps)
        base_w = _strict_word(cert.get("base"), len(steps), "base")
        pwr_w = _strict_word(cert.get("power"), len(steps), "power")
        cnt = _strict_int(cert.get("count"), "count", 0, MAX_LIMIT_COUNT + 1)
        after_w = _strict_word(cert.get("after"), len(steps), "after")
        check((len(base_w) + len(after_w) + 1) * n * n <= MAX_TOTAL_WORK, f"total replay work exceeds MAX_TOTAL_WORK ({MAX_TOTAL_WORK})")
        check(max(1, len(pwr_w)) * cnt * (n ** 3) <= MAX_LIMIT_WORK, f"limit_witness work exceeds MAX_LIMIT_WORK ({MAX_LIMIT_WORK})")
        est_bits = (len(base_w) + len(after_w) + len(pwr_w) * cnt) * (step_bits + n.bit_length() + 1)
        check(est_bits <= MAX_RESULT_BITS, f"limit_witness bit budget exceeds MAX_RESULT_BITS ({MAX_RESULT_BITS})")
        u = _pull(steps, g, base_w)
        if pwr_w:
            M = _word_matrix(steps, pwr_w, n)
            u = _extend(u, _matpow(M, cnt, n))
        else:
            check(cnt == 0, "non-zero count requires non-empty power word")
        for j in after_w:
            u = _extend(u, steps[j])
        val = _dot(u, init)
        check(val < 0, "not a counterexample")
        return "REFUTED", _fmt_exact_or_summary(val)

    # 8-10. hybrid_complex_*
    if kind in ("hybrid_complex_cone", "hybrid_complex_proved", "hybrid_complex_refutation"):
        allowed_h = _CERT_META_KEYS | {"lambda_", "quad_s", "quad_p", "r_vec", "e0", "e1", "scale_c"}
        allowed_h.add("r_value" if kind == "hybrid_complex_refutation" else "entry_step")
        _reject_unknown_keys(cert, allowed_h, kind)
        steps, g, _, init = _read_single_output(problem, kind, allow_offset=False)
        check(len(steps) == 1 and len(g) == 3, "hybrid_complex_* requires a single 3x3 matrix")
        A = steps[0]
        At = _mat_T(A)
        lam = _strict_num(cert.get("lambda_"), "lambda_")
        s = _strict_num(cert.get("quad_s"), "quad_s")
        p = _strict_num(cert.get("quad_p"), "quad_p")
        r_vec = _strict_vec(cert.get("r_vec"), 3, "r_vec")
        e0 = _strict_vec(cert.get("e0"), 3, "e0")
        e1 = _strict_vec(cert.get("e1"), 3, "e1")
        scale_c = _strict_num(cert.get("scale_c"), "scale_c")
        check(any(x != 0 for x in r_vec), "r_vec must be nonzero")
        check(lam > 0 and F(4) * p > s * s and p < lam * lam, "invalid spectral gap")
        check(scale_c == F(4) / (F(4) * p - s * s), "scale_c mismatch")
        check(_vec_add(r_vec, e0) == g, "g != r + e0")
        check(_mat_vec(At, r_vec) == _vec_scale(lam, r_vec), "r*A != lam*r")
        check(_mat_vec(At, e0) == e1, "e0*A != e1")
        e2 = _mat_vec(At, e1)
        check(e2 == tuple(s * e1[i] - p * e0[i] for i in range(3)), "e0 does not satisfy quadratic recurrence")
        if kind == "hybrid_complex_cone":
            return "CRITERION_HYBRID_COMPLEX", None
        check(init is not None, f"{kind} requires initial state")
        if kind == "hybrid_complex_refutation":
            rv = _dot(r_vec, init)
            check(rv == _strict_num(cert.get("r_value"), "r_value") and rv < 0, "dominant mode not negative")
            return "REFUTED", None
        k_entry = _strict_int(cert.get("entry_step", 0), "entry_step", 0, MAX_HYBRID_ENTRY + 1)
        cur = init
        for _ in range(k_entry):
            check(_dot(g, cur) >= 0, "negative term before curved-cone entry")
            cur = _mat_vec(A, cur)
        rv = _dot(r_vec, cur)
        v0, v1 = _dot(e0, cur), _dot(e1, cur)
        Ev = v1 * v1 - s * v1 * v0 + p * v0 * v0
        check(rv >= 0 and scale_c * Ev <= rv * rv, "state did not enter curved invariant cone")
        return "PROVED_HYBRID_COMPLEX", None

    # 11. sos_ellipsoid
    if kind == "sos_ellipsoid":
        _reject_unknown_keys(cert, _CERT_META_KEYS | {"P", "R2", "max_R2", "lambda_", "slack", "P_sos", "step_sos", "output_sos"}, kind)
        steps, g, offset, init = _read_single_output(problem, kind, allow_offset=True)
        n = len(g)
        P = _strict_square_mat(cert.get("P"), n, "P")
        R2 = _strict_num(cert.get("R2"), "R2")
        lam = _strict_num(cert.get("lambda_"), "lambda_")
        slack = _strict_num(cert.get("slack"), "slack")
        check(R2 > 0, "R2 must be positive")
        _check_sos_matrix(P, cert.get("P_sos"), n, "P_sos")
        step_sos = cert.get("step_sos")
        check(type(step_sos) is list and len(step_sos) == len(steps), "step_sos length mismatch")
        for j, (A, s_terms) in enumerate(zip(steps, step_sos, strict=True)):
            AtPA = _matmul(_matmul(_mat_T(A), P), A)
            diff = tuple(tuple(P[r][c] - AtPA[r][c] for c in range(n)) for r in range(n))
            _check_sos_matrix(diff, s_terms, n, f"step_sos[{j}]")
        _check_affine_sos(P, g, offset, R2, lam, slack, cert.get("output_sos"), n)
        if init is not None:
            check(_quad_eval(P, init) <= R2, "initial point outside certified ellipsoid")
            return "PROVED_SOS_ELLIPSOID", None
        return "CRITERION_SOS_ELLIPSOID", None

    # 12. sos_quadratic_cone
    if kind == "sos_quadratic_cone":
        _reject_unknown_keys(cert, _CERT_META_KEYS | {"Q", "alphas", "step_sos"}, kind)
        _reject_unknown_keys(problem, {"steps", "quadratic_output", "initial", "name", "description"}, kind)
        check("quadratic_output" in problem, "sos_quadratic_cone requires 'quadratic_output'")
        check(type(problem["quadratic_output"]) is list and len(problem["quadratic_output"]) > 0, "quadratic_output must be non-empty")
        n = len(problem["quadratic_output"])
        Q = _strict_square_mat(problem["quadratic_output"], n, "quadratic_output")
        check(any(Q[r][c] != -Q[c][r] for r in range(n) for c in range(n)), "quadratic_output form cannot be identically zero")
        steps = _strict_steps(problem.get("steps"), n)
        init = _strict_vec(problem["initial"], n, "initial") if "initial" in problem else None
        check(Q == _strict_square_mat(cert.get("Q"), n, "Q"), "Q mismatch")
        raw_alphas = cert.get("alphas")
        step_sos = cert.get("step_sos")
        check(type(raw_alphas) is list and type(step_sos) is list and len(raw_alphas) == len(steps) and len(step_sos) == len(steps), "step count mismatch")
        for j, (A, a_raw, s_terms) in enumerate(zip(steps, raw_alphas, step_sos, strict=True)):
            alpha = _strict_num(a_raw, f"alphas[{j}]")
            check(alpha >= 0, "negative S-procedure multiplier")
            AtQA = _matmul(_matmul(_mat_T(A), Q), A)
            diff = tuple(tuple(AtQA[r][c] - alpha * Q[r][c] for c in range(n)) for r in range(n))
            _check_sos_matrix(diff, s_terms, n, f"step_sos[{j}]")
        if init is not None:
            check(_quad_eval(Q, init) >= 0, "initial point outside quadratic cone")
            return "PROVED_SOS_CONE", None
        return "CRITERION_SOS_CONE", None

    # 13. ode_sos_lyapunov_3d
    # Default verdict is accurately `PROVED_ODE_LIE_NONPOS` (dV/dt <= 0 only, non-constant V).
    # Only returns `PROVED_ODE_LYAPUNOV_PD` when V(0) = 0 and V(x) - eps*(x^2+y^2+z^2) = SOS are also certified.
    # Informational metadata keys `deg4_gram` and `external_hint` are unverified and ignored during replay.
    if kind == "ode_sos_lyapunov_3d":
        _reject_unknown_keys(
            cert,
            _CERT_META_KEYS | {"const_slack", "deg2_sos", "deg4_gram", "deg4_sos", "v_pos_def_eps", "v_minus_eps_deg2_sos", "v_minus_eps_deg4_sos"},
            kind,
        )
        _reject_unknown_keys(problem, {"vector_field", "lyapunov", "name", "description"}, kind)
        check("vector_field" in problem and "lyapunov" in problem, "ODE problem requires 'vector_field' and 'lyapunov'")
        check(type(problem["vector_field"]) is list and len(problem["vector_field"]) == 3, "vector_field must have 3 components")
        f_vec = [_parse_poly(comp, f"vector_field[{i}]") for i, comp in enumerate(problem["vector_field"])]
        v_poly = _parse_poly(problem["lyapunov"], "lyapunov")
        check(any(sum(m) >= 1 for m in v_poly), "lyapunov polynomial V must be non-constant")
        dV: dict[tuple[int, int, int], F] = {}
        for i in range(3):
            dvi = _poly_deriv(v_poly, i)
            if dvi:
                dV = _poly_add(dV, _poly_mul(dvi, f_vec[i]))
        neg_dV = {m: -c for m, c in dV.items()}
        c0 = _strict_num(cert.get("const_slack"), "const_slack")
        check(c0 >= 0, "negative const slack")
        rebuilt: dict[tuple[int, int, int], F] = {(0, 0, 0): c0} if c0 != 0 else {}
        rebuilt = _poly_add(rebuilt, _expand_ode_sos(cert.get("deg2_sos"), _M1_3D, "deg2_sos"))
        rebuilt = _poly_add(rebuilt, _expand_ode_sos(cert.get("deg4_sos"), _M2_3D, "deg4_sos"))
        check(rebuilt == neg_dV, "ODE -dV/dt SOS polynomial mismatch")
        if "v_pos_def_eps" in cert:
            eps = _strict_num(cert.get("v_pos_def_eps"), "v_pos_def_eps")
            check(eps > 0, "v_pos_def_eps must be positive")
            check(v_poly.get((0, 0, 0), F(0)) == 0, "V(0,0,0) must be 0 for positive-definite Lyapunov certificate")
            v_target = _poly_add(
                v_poly,
                {(2, 0, 0): -eps, (0, 2, 0): -eps, (0, 0, 2): -eps},
            )
            v_rebuilt = _expand_ode_sos(cert.get("v_minus_eps_deg2_sos"), _M1_3D, "v_minus_eps_deg2_sos")
            if "v_minus_eps_deg4_sos" in cert:
                v_rebuilt = _poly_add(v_rebuilt, _expand_ode_sos(cert.get("v_minus_eps_deg4_sos"), _M2_3D, "v_minus_eps_deg4_sos"))
            check(v_rebuilt == v_target, "V - eps*||x||^2 SOS polynomial mismatch")
            return "PROVED_ODE_LYAPUNOV_PD", None
        return "PROVED_ODE_LIE_NONPOS", None

    raise ValueError(f"unknown certificate kind: {kind}")


def main() -> None:
    if len(sys.argv) != 4 or sys.argv[1] != "check":
        print("Usage: python unified_replay.py check <problem.json> <cert.json>", file=sys.stderr)
        sys.exit(2)
    p_prob = Path(sys.argv[2])
    p_cert = Path(sys.argv[3])
    check(p_prob.stat().st_size <= MAX_JSON_BYTES, f"problem JSON exceeds MAX_JSON_BYTES ({MAX_JSON_BYTES})")
    check(p_cert.stat().st_size <= MAX_JSON_BYTES, f"cert JSON exceeds MAX_JSON_BYTES ({MAX_JSON_BYTES})")
    prob = load_json_strict(p_prob.read_text(encoding="utf-8"))
    cert = load_json_strict(p_cert.read_text(encoding="utf-8"))
    verdict, extra = replay_unified(prob, cert)
    print(json.dumps({"verdict": verdict, "detail": extra}, ensure_ascii=False))


if __name__ == "__main__":
    main()
