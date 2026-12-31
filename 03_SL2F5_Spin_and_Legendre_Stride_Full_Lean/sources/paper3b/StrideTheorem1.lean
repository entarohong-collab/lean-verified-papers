module

public import StrideUpper
public import StrideSwar
public import StrideCerts01
public import StrideCerts02
public import StrideCerts03
public import StrideCerts04
public import StrideCerts05
public import StrideCerts06
public import StrideCerts07
public import StrideCerts08
public import StrideCerts09
public import StrideCerts10

@[expose] public section


/-!
# Paper 3B — Theorem 1 (assembled)

* `theorem1` : for a prime `p ≡ 1 (mod 4)`, `p ≥ 13`, and `h ≠ 0`:
  `K(p,h) ≤ K(p,1)`, with equality iff `h = ±1`.
* `theorem1_five` : `K(5,h) = 1` for all `h ≠ 0`.

Range `p ≥ 2601`: `theorem1_large` (analytic, `StrideUpper`).
Range `13 ≤ p ≤ 2600`: kernel-checked certificates (`StrideCerts01` … `StrideCerts10`)
with the checker proved sound in `StrideSwar`.  The list of certified primes is shown to
contain every prime `p ≡ 1 (mod 4)` in `[5, 2600]` by `cover_ok` (every other `p` has a
divisor `2 ≤ d ≤ 50`, `d < p`).
-/

namespace LegendreStride.Swar

open LegendreStride

def certsAll : List Cert :=
  certs01 ++ certs02 ++ certs03 ++ certs04 ++ certs05 ++ certs06 ++ certs07 ++ certs08 ++
    certs09 ++ certs10

theorem certsAll_spec : ∀ c ∈ certsAll, certOK c = true := by
  intro c hc
  simp only [certsAll, List.mem_append, or_assoc] at hc
  rcases hc with h | h | h | h | h | h | h | h | h | h
  · exact allOK_spec certs01_ok c h
  · exact allOK_spec certs02_ok c h
  · exact allOK_spec certs03_ok c h
  · exact allOK_spec certs04_ok c h
  · exact allOK_spec certs05_ok c h
  · exact allOK_spec certs06_ok c h
  · exact allOK_spec certs07_ok c h
  · exact allOK_spec certs08_ok c h
  · exact allOK_spec certs09_ok c h
  · exact allOK_spec certs10_ok c h

/-- Every `p ∈ [5, 2600]` with `p ≡ 1 (mod 4)` is `5`, a certified prime, or has a small divisor. -/
theorem cover_ok : coverCheck (5 :: certsAll.map Cert.p) = true := by decide +kernel

/-- `p = 5`: every lane has `K ≤ 1`. -/
theorem tie5_ok : coreCheck 5 2 0x4001400140004000 (fun _ => 1) = true := by decide +kernel

variable {p : ℕ} [hp : Fact p.Prime]

theorem finite_list (h5 : 5 ≤ p) (h2600 : p ≤ 2600) (h4 : p % 4 = 1) :
    p = 5 ∨ ∃ c ∈ certsAll, c.p = p := by
  have hc := allB_spec cover_ok p h5 (by omega)
  rw [Bool.or_eq_true, Bool.or_eq_true] at hc
  rcases hc with (hc | hc) | hc
  · have e : Nat.beq (Nat.mod p 4) 1 = true := by rw [Nat.beq_eq]; exact h4
    rw [e] at hc; simp at hc
  · have hm := memB_spec hc
    rcases List.mem_cons.mp hm with e | e
    · left; exact e
    · right; exact List.mem_map.mp e
  · exfalso
    obtain ⟨d, hd1, hd2, hd⟩ := anyB_spec hc
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hd
    obtain ⟨hmod, hdp⟩ := hd
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.out.eq_one_or_self_of_dvd d hdvd with e | e <;> omega

/-- **Theorem 1, finite range** `13 ≤ p ≤ 2600`. -/
theorem theorem1_finite (h4 : p % 4 = 1) (h13 : 13 ≤ p) (h2600 : p ≤ 2600) {h : ZMod p}
    (hh : h ≠ 0) (h1 : h ≠ 1) (hm1 : h ≠ -1) : K p h < K p 1 := by
  rcases finite_list (by omega) h2600 h4 with e | ⟨c, hc, hcp⟩
  · omega
  · exact cert_sound (certsAll_spec c hc) hcp (p_ne_two_of_mod4 h4) hh h1 hm1

/-- **Theorem 1 (strict form).** `K(p,h) < K(p,1)` for `p ≡ 1 (mod 4)`, `p ≥ 13`, `h ≠ 0, ±1`. -/
theorem theorem1_strict (h4 : p % 4 = 1) (h13 : 13 ≤ p) {h : ZMod p} (hh : h ≠ 0) (h1 : h ≠ 1)
    (hm1 : h ≠ -1) : K p h < K p 1 := by
  by_cases hp' : p ≤ 2600
  · exact theorem1_finite h4 h13 hp' hh h1 hm1
  · exact theorem1_large h4 (by omega) hh h1 hm1

/-- **Theorem 1.** For a prime `p ≡ 1 (mod 4)` with `p ≥ 13` and `h ≠ 0`:
`K(p,h) ≤ K(p,1)`, with equality iff `h ≡ ±1 (mod p)`. -/
theorem theorem1 (h4 : p % 4 = 1) (h13 : 13 ≤ p) {h : ZMod p} (hh : h ≠ 0) :
    K p h ≤ K p 1 ∧ (K p h = K p 1 ↔ h = 1 ∨ h = -1) := by
  by_cases h1 : h = 1
  · subst h1; simp
  by_cases hm1 : h = -1
  · subst hm1
    rw [K_neg h4 one_ne_zero]; simp
  have := theorem1_strict h4 h13 hh h1 hm1
  refine ⟨this.le, ⟨fun e => absurd e this.ne, fun e => ?_⟩⟩
  rcases e with e | e <;> contradiction

/-- **Theorem 1, `p = 5`.** All four nonzero strides tie: `K(5,h) = 1`. -/
theorem theorem1_five (hp5 : p = 5) {h : ZMod p} (hh : h ≠ 0) : K p h = 1 := by
  subst hp5
  obtain ⟨hgen, hbd⟩ := core_sound (by norm_num) tie5_ok
  obtain ⟨m, hm, rfl⟩ := hgen h hh
  have e1 : K 5 (((2 : ℕ) : ZMod 5) ^ m) ≤ 1 := by have := hbd m hm; simpa using this
  have e2 : 0 < K 5 (((2 : ℕ) : ZMod 5) ^ m) := K_pos (p := 5) (by norm_num) hh
  omega

end LegendreStride.Swar
