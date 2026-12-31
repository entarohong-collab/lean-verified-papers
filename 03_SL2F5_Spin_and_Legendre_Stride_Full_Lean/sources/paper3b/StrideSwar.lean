module

public import StrideDefs

@[expose] public section


/-!
# Paper 3B, Section 5 — kernel checker for the finite range (sound by proof)

For one prime `p ≡ 1 (mod 4)` the checker runs over all strides `h = g^m` at once:
lane `m` of a big natural number (16-bit lanes, "SWAR") holds `y_m + T_{g^m}(j)`.
Step `u ↦ u+1` adds, lane-wise, `S(g^m u) + 64` read from the shifted table
`SH = ∑_k (S(g^k) + 64) 65536^k`, using `u = g^{d(u)}`.
Two masked comparisons check that every lane stays in the window
`[16384, 32768 - c_m)`; this gives `K(p, g^m) ≤ 16383 - c_m`.

Everything the checker computes is either *checked* (tables, discrete logs, lane
constants) or produced by untrusted helper functions whose output is then checked.
The soundness theorems below (`core_sound`, `std_sound`, `cert_sound`) are proved
for all `p`; only the instances are evaluated by the kernel (`decide +kernel`).
-/

namespace LegendreStride.Swar

open Finset LegendreStride

/-! ### The kernel-evaluated checker -/

/-- Lane `i` (16 bits) of `X`. -/
noncomputable def dig (X i : Nat) : Nat := Nat.land (Nat.shiftRight X (Nat.mul i 16)) 65535

/-- `x ^ e % p`, computed as `(x ^ 64 % p) ^ (e / 64) * x ^ (e % 64) % p` so that all intermediate
numbers stay short (see `powMod_eq`). -/
noncomputable def powMod (p x e : Nat) : Nat :=
  Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow x 64) p) (Nat.div e 64)) (Nat.pow x (Nat.mod e 64))) p

/-- Euler's criterion as a number: `χ(x) + 1`. -/
noncomputable def chiE (p x : Nat) : Nat :=
  let r := powMod p x (Nat.div p 2)
  cond (Nat.beq r 1) 2 (cond (Nat.beq r 0) 1 0)

/-- `allB f k i = f i && f (i+1) && … && f (i+k-1)`. -/
noncomputable def allB (f : Nat → Bool) : Nat → Nat → Bool :=
  Nat.rec (fun _ => true) (fun _ ih i => cond (f i) (ih (Nat.add i 1)) false)

/-- `anyB f k i = f i || … || f (i+k-1)`. -/
noncomputable def anyB (f : Nat → Bool) : Nat → Nat → Bool :=
  Nat.rec (fun _ => false) (fun _ ih i => cond (f i) true (ih (Nat.add i 1)))

/-! Untrusted producers (their output is checked). -/

noncomputable def mkSAux (p : Nat) : Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (fun _ _ acc => acc)
    (fun _ ih x s acc =>
      let s' := Nat.sub (Nat.add s (chiE p x)) 1
      let acc' := Nat.add acc (Nat.shiftLeft s' (Nat.mul x 16))
      cond (Nat.beq acc' 0) 0 (ih (Nat.add x 1) s' acc'))
noncomputable def mkS (p : Nat) : Nat := mkSAux p p 0 64 0

noncomputable def mkSHAux (p g tbl : Nat) : Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (fun _ _ acc => acc)
    (fun _ ih m x acc =>
      let acc' := Nat.add acc (Nat.shiftLeft (dig tbl x) (Nat.mul m 16))
      cond (Nat.beq acc' 0) 0 (ih (Nat.add m 1) (Nat.mod (Nat.mul x g) p) acc'))
noncomputable def mkSH (p g tbl : Nat) : Nat := mkSHAux p g tbl (Nat.mul 2 (Nat.sub p 1)) 0 1 0

noncomputable def mkDAux (p g : Nat) : Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (fun _ _ acc => acc)
    (fun _ ih k x acc =>
      let acc' := Nat.add acc (Nat.shiftLeft k (Nat.mul x 16))
      cond (Nat.beq acc' 1) 0 (ih (Nat.add k 1) (Nat.mod (Nat.mul x g) p) acc'))
noncomputable def mkD (p g : Nat) : Nat := mkDAux p g (Nat.sub p 1) 0 1 0

noncomputable def mkConstAux (f : Nat → Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (fun _ acc => acc)
    (fun _ ih i acc =>
      let acc' := Nat.add acc (Nat.shiftLeft (f i) (Nat.mul i 16))
      cond (Nat.beq acc' 0) 0 (ih (Nat.add i 1) acc'))
noncomputable def mkConst (n : Nat) (f : Nat → Nat) : Nat := mkConstAux f n 0 0

/-! Checks. -/

/-- `X` has exactly the lanes `f 0, …, f (n-1)`. -/
noncomputable def checkDigits (X n : Nat) (f : Nat → Nat) : Bool :=
  Nat.blt X (Nat.shiftLeft 1 (Nat.mul n 16)) && allB (fun m => Nat.beq (dig X m) (f m)) n 0

/-- `tbl` has lanes `S(x) + 64`, `0 ≤ x < p`. -/
noncomputable def checkS (p tbl : Nat) : Bool :=
  Nat.beq (dig tbl 0) 64 &&
  allB (fun x => Nat.beq (Nat.add (dig tbl x) 1) (Nat.add (dig tbl (Nat.sub x 1)) (chiE p x)) &&
    Nat.ble (dig tbl x) 128) (Nat.sub p 1) 1

/-- `D` holds discrete logarithms: `g ^ D[u] ≡ u`, `D[u] < p - 1`, `1 ≤ u ≤ p - 1`. -/
noncomputable def checkD (p g D : Nat) : Bool :=
  allB (fun u => Nat.blt (dig D u) (Nat.sub p 1) && Nat.beq (powMod p g (dig D u)) u)
    (Nat.sub p 1) 1

/-- The lane loop over `u = 1, …, p-1`. `M` is the mask `65536 ^ n - 1` that keeps the first `n` lanes. -/
noncomputable def swarLoop (SH D Z C G1 G2 M : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (fun _ _ => true)
    (fun _ ih u Y =>
      let Y' := Nat.sub (Nat.add Y (Nat.land (Nat.shiftRight SH (Nat.mul (dig D u) 16)) M)) Z
      cond (Nat.beq (Nat.land Y' G2) G2)
        (cond (Nat.beq (Nat.land (Nat.add Y' C) G1) 0) (ih (Nat.add u 1) Y') false) false)

/-- The core check: `K(p, g^m) ≤ bd m` for every lane `m < p - 1`. -/
noncomputable def coreCheck (p g Y0 : Nat) (bd : Nat → Nat) : Bool :=
  let n := Nat.sub p 1
  let tbl := mkS p
  let SH := mkSH p g tbl
  let D := mkD p g
  let M := Nat.shiftLeft 1 (Nat.mul n 16)
  let O := mkConst n (fun _ => 1)
  let C := mkConst n (fun m => Nat.sub 16383 (bd m))
  let Z := Nat.mul 64 O
  let G1 := Nat.mul 32768 O
  let G2 := Nat.mul 16384 O
  checkS p tbl &&
  checkDigits SH (Nat.mul 2 n) (fun m => dig tbl (powMod p g m)) &&
  checkD p g D &&
  checkDigits O n (fun _ => 1) &&
  checkDigits C n (fun m => Nat.sub 16383 (bd m)) &&
  Nat.blt Y0 M &&
  Nat.beq (Nat.land Y0 G1) 0 &&
  Nat.beq (Nat.land Y0 G2) G2 &&
  Nat.beq (Nat.land (Nat.add Y0 C) G1) 0 &&
  swarLoop SH D Z C G1 G2 (Nat.sub M 1) n 1 Y0

/-- Partial sums `∑_{v=u}^{u+k-1} tbl[v]` (accumulator form; the `beq` only forces evaluation). -/
noncomputable def pAux (tbl : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (fun _ acc => acc)
    (fun _ ih u acc =>
      let acc' := Nat.add acc (dig tbl u)
      cond (Nat.beq acc' (Nat.succ acc')) 0 (ih (Nat.add u 1) acc'))
noncomputable def pS (tbl j : Nat) : Nat := pAux tbl j 1 0

/-- Lane bounds for the standard case: `K1 - 1` except on the lanes `h = ±1`. -/
noncomputable def bdStd (n K1 m : Nat) : Nat :=
  cond (Nat.beq m 0 || Nat.beq m (Nat.div n 2)) 16319 (Nat.sub K1 1)

/-- Standard check: all `h ≠ 0, ±1` have `K(p,h) ≤ K1 - 1`, and `T_1(j1) - T_1(j2) = K1`. -/
noncomputable def stdCheck (p g Y0 j1 j2 K1 : Nat) : Bool :=
  coreCheck p g Y0 (bdStd (Nat.sub p 1) K1) &&
  Nat.beq (Nat.mod (Nat.pow g (Nat.div (Nat.sub p 1) 2)) p) (Nat.sub p 1) &&
  Nat.blt j1 p && Nat.blt j2 p && Nat.ble 1 K1 &&
  Nat.beq (Nat.add (pS (mkS p) j1) (Nat.mul 64 j2)) (Nat.add (Nat.add (pS (mkS p) j2) (Nat.mul 64 j1)) K1)

/-- A certificate for one prime. -/
structure Cert where
  p : Nat
  g : Nat
  Y0 : Nat
  j1 : Nat
  j2 : Nat
  K1 : Nat

noncomputable def certOK (c : Cert) : Bool := stdCheck c.p c.g c.Y0 c.j1 c.j2 c.K1

noncomputable def allOK (l : List Cert) : Bool :=
  @List.rec Cert (fun _ => Bool) true (fun c _ ih => certOK c && ih) l

noncomputable def memB (x : Nat) (l : List Nat) : Bool :=
  @List.rec Nat (fun _ => Bool) false (fun a _ ih => Nat.beq a x || ih) l

/-- Every `5 ≤ p ≤ 2600`, `p ≡ 1 (mod 4)` is in `l` or has a divisor `2 ≤ d ≤ 50`, `d < p`. -/
noncomputable def coverCheck (l : List Nat) : Bool :=
  allB (fun p => !(Nat.beq (Nat.mod p 4) 1) || memB p l ||
    anyB (fun d => Nat.beq (Nat.mod p d) 0 && Nat.blt d p) 49 2) 2596 5

/-! ### Lane arithmetic -/

/-- The number with lanes `f 0, …, f (n-1)`. -/
def enc (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, f i * 65536 ^ i

theorem pow16 (k : ℕ) : (2 : ℕ) ^ (k * 16) = 65536 ^ k := by
  rw [mul_comm, pow_mul]; norm_num

theorem dig_eq (X i : ℕ) : dig X i = X / 65536 ^ i % 65536 := by
  show (X >>> (i * 16)) &&& 65535 = _
  rw [Nat.shiftRight_eq_div_pow, show (65535 : ℕ) = 2 ^ 16 - 1 by norm_num,
    Nat.and_two_pow_sub_one_eq_mod, pow16]

theorem dig_lt (X i : ℕ) : dig X i < 65536 := by
  rw [dig_eq]; exact Nat.mod_lt _ (by norm_num)

theorem enc_succ (f : ℕ → ℕ) (n : ℕ) : enc f (n + 1) = enc f n + f n * 65536 ^ n := by
  unfold enc; rw [sum_range_succ]

theorem enc_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) : enc f n = enc g n :=
  sum_congr rfl (fun i hi => by rw [h i (mem_range.mp hi)])

theorem enc_lt {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 65536) : enc f n < 65536 ^ n := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    rw [enc_succ, pow_succ]
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 : f n * 65536 ^ n ≤ 65535 * 65536 ^ n :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (hf n (by omega)))
    linarith

theorem enc_add (f g : ℕ → ℕ) (n : ℕ) : enc f n + enc g n = enc (fun i => f i + g i) n := by
  unfold enc; rw [← sum_add_distrib]; exact sum_congr rfl (fun i _ => by ring)

theorem enc_mul (c : ℕ) (f : ℕ → ℕ) (n : ℕ) : c * enc f n = enc (fun i => c * f i) n := by
  unfold enc; rw [mul_sum]; exact sum_congr rfl (fun i _ => by ring)

theorem enc_sub {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, g i ≤ f i) :
    enc f n - enc g n = enc (fun i => f i - g i) n := by
  have : enc f n = enc (fun i => f i - g i) n + enc g n := by
    rw [enc_add]; exact enc_congr (fun i hi => by have := h i hi; omega)
  omega

theorem enc_split (f : ℕ → ℕ) (a b : ℕ) :
    enc f (a + b) = enc f a + 65536 ^ a * enc (fun i => f (a + i)) b := by
  unfold enc; rw [sum_range_add, mul_sum]
  congr 1; exact sum_congr rfl (fun i _ => by ring)

theorem dig_enc {f : ℕ → ℕ} {n m : ℕ} (hf : ∀ i < n, f i < 65536) (hm : m < n) :
    dig (enc f n) m = f m := by
  rw [dig_eq]
  obtain ⟨r, rfl⟩ : ∃ r, n = m + (1 + r) := ⟨n - m - 1, by omega⟩
  rw [enc_split, enc_split (fun i => f (m + i)) 1 r]
  have hlt := enc_lt (f := f) (n := m) (fun i hi => hf i (by omega))
  have hpos : 0 < 65536 ^ m := by positivity
  rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]
  have e1 : enc (fun i => f (m + i)) 1 = f m := by simp [enc]
  rw [e1, pow_one, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (hf m (by omega))

theorem enc_dig {X n : ℕ} (hX : X < 65536 ^ n) : enc (dig X) n = X := by
  induction n generalizing X with
  | zero => simp at hX; simp [enc, hX]
  | succ n ih =>
    rw [show n + 1 = 1 + n by ring, enc_split]
    have h1 : enc (dig X) 1 = X % 65536 := by simp [enc, dig_eq]
    have hXd : X / 65536 < 65536 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at hX; exact hX
    have h2 : enc (fun i => dig X (1 + i)) n = X / 65536 := by
      rw [← ih hXd]; apply enc_congr; intro i _
      rw [dig_eq, dig_eq, Nat.div_div_eq_div_mul, pow_add, pow_one]
    rw [h1, h2, pow_one]; exact Nat.mod_add_div X 65536

theorem enc_inj {f g : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 65536) (hg : ∀ i < n, g i < 65536)
    (h : enc f n = enc g n) : ∀ i < n, f i = g i := by
  intro i hi
  rw [← dig_enc hf hi, ← dig_enc hg hi, h]

theorem land_split {a b c d k : ℕ} (hb : b < 2 ^ k) (hd : d < 2 ^ k) :
    (2 ^ k * a + b) &&& (2 ^ k * c + d) = 2 ^ k * (a &&& c) + (b &&& d) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul_add _ hd,
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ hd)]
  split_ifs <;> rw [Nat.testBit_and]

theorem enc_land {f g : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 65536) (hg : ∀ i < n, g i < 65536) :
    enc f n &&& enc g n = enc (fun i => f i &&& g i) n := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    have hB : (65536 : ℕ) ^ n = 2 ^ (n * 16) := (pow16 n).symm
    have h1 : enc f n < 2 ^ (n * 16) := hB ▸ enc_lt (fun i hi => hf i (by omega))
    have h2 : enc g n < 2 ^ (n * 16) := hB ▸ enc_lt (fun i hi => hg i (by omega))
    rw [enc_succ, enc_succ, enc_succ]
    calc (enc f n + f n * 65536 ^ n) &&& (enc g n + g n * 65536 ^ n)
        = (2 ^ (n * 16) * f n + enc f n) &&& (2 ^ (n * 16) * g n + enc g n) := by
          rw [hB]; congr 1 <;> ring
      _ = 2 ^ (n * 16) * (f n &&& g n) + (enc f n &&& enc g n) := land_split h1 h2
      _ = _ := by
          rw [ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega)), hB]; ring

theorem shift_mod {s : ℕ → ℕ} {N d n : ℕ} (hs : ∀ i < N, s i < 65536) (hdn : d + n ≤ N) :
    (enc s N >>> (d * 16)) % 65536 ^ n = enc (fun m => s (d + m)) n := by
  rw [Nat.shiftRight_eq_div_pow, pow16]
  obtain ⟨r, rfl⟩ : ∃ r, N = d + (n + r) := ⟨N - d - n, by omega⟩
  rw [enc_split, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (enc_lt (fun i hi => hs i (by omega))), zero_add, enc_split,
    Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (enc_lt (fun i hi => hs (d + i) (by omega)))]

theorem shift_land {s : ℕ → ℕ} {N d n : ℕ} (hs : ∀ i < N, s i < 65536) (hdn : d + n ≤ N) :
    (enc s N >>> (d * 16)) &&& (65536 ^ n - 1) = enc (fun m => s (d + m)) n := by
  rw [← shift_mod hs hdn, ← pow16 n, Nat.and_two_pow_sub_one_eq_mod]

theorem enc_zero_fun (n : ℕ) : enc (fun _ => 0) n = 0 := by simp [enc]

theorem bit14 {x : ℕ} (hx : x < 49152) (h : x &&& 16384 = 16384) : 16384 ≤ x ∧ x < 32768 := by
  have h2 := congrArg (fun y => Nat.testBit y 14) h
  simp only [Nat.testBit_and] at h2
  have h14 : (16384 : ℕ).testBit 14 = true := by decide
  rw [h14, Bool.and_true, Nat.testBit_eq_decide_div_mod_eq] at h2
  simp only [decide_eq_true_eq] at h2
  norm_num at h2
  omega

theorem bit15 {x : ℕ} (hx : x < 65536) (h : x &&& 32768 = 0) : x < 32768 := by
  have h2 := congrArg (fun y => Nat.testBit y 15) h
  simp only [Nat.testBit_and] at h2
  have h15 : (32768 : ℕ).testBit 15 = true := by decide
  have h0 : (0 : ℕ).testBit 15 = false := by decide
  rw [h15, h0, Bool.and_true, Nat.testBit_eq_decide_div_mod_eq] at h2
  simp only [decide_eq_false_iff_not] at h2
  norm_num at h2
  omega

/-! ### Powers modulo `p` -/

theorem powMod_eq (p x e : ℕ) : powMod p x e = x ^ e % p := by
  show (x ^ 64 % p) ^ (e / 64) * x ^ (e % 64) % p = x ^ e % p
  conv_rhs => rw [← Nat.div_add_mod e 64, pow_add, pow_mul]
  rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

/-! ### Boolean loops -/

theorem allB_spec {f : ℕ → Bool} {k i : ℕ} (h : allB f k i = true) :
    ∀ j, i ≤ j → j < i + k → f j = true := by
  induction k generalizing i with
  | zero => intro j h1 h2; omega
  | succ k ih =>
    intro j h1 h2
    have e : allB f (k + 1) i = cond (f i) (allB f k (i + 1)) false := rfl
    rw [e] at h
    cases hfi : f i
    · rw [hfi] at h; simp at h
    · rw [hfi] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact hfi
      · exact ih h j (by omega) (by omega)

theorem anyB_spec {f : ℕ → Bool} {k i : ℕ} (h : anyB f k i = true) :
    ∃ j, i ≤ j ∧ j < i + k ∧ f j = true := by
  induction k generalizing i with
  | zero => exact absurd h (by simp [anyB])
  | succ k ih =>
    have e : anyB f (k + 1) i = cond (f i) true (anyB f k (i + 1)) := rfl
    rw [e] at h
    cases hfi : f i
    · rw [hfi] at h
      obtain ⟨j, h1, h2, h3⟩ := ih h
      exact ⟨j, by omega, by omega, h3⟩
    · exact ⟨i, le_rfl, by omega, hfi⟩

theorem beq_succ_false (a : ℕ) : Nat.beq a (Nat.succ a) = false := by
  cases h : Nat.beq a (Nat.succ a)
  · rfl
  · rw [Nat.beq_eq] at h; omega

theorem pAux_eq (tbl : ℕ) : ∀ k u acc, pAux tbl k u acc = acc + ∑ v ∈ Ico u (u + k), dig tbl v := by
  intro k
  induction k with
  | zero => intro u acc; simp [pAux]
  | succ k ih =>
    intro u acc
    have e : pAux tbl (k + 1) u acc =
        cond (Nat.beq (acc + dig tbl u) (Nat.succ (acc + dig tbl u))) 0
          (pAux tbl k (u + 1) (acc + dig tbl u)) := rfl
    rw [e, beq_succ_false, Bool.cond_false, ih, sum_eq_sum_Ico_succ_bot (by omega : u < u + (k + 1)),
      show u + (k + 1) = u + 1 + k by ring]
    ring

theorem pS_eq (tbl j : ℕ) : pS tbl j = ∑ v ∈ Icc 1 j, dig tbl v := by
  unfold pS; rw [pAux_eq, zero_add]
  congr 1; ext v; simp only [mem_Ico, mem_Icc]; omega

theorem allOK_spec {l : List Cert} (h : allOK l = true) : ∀ c ∈ l, certOK c = true := by
  induction l with
  | nil => intro c hc; simp at hc
  | cons a l ih =>
    have e : allOK (a :: l) = (certOK a && allOK l) := rfl
    rw [e, Bool.and_eq_true] at h
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact ih h.2 c hc

theorem memB_spec {x : ℕ} {l : List ℕ} (h : memB x l = true) : x ∈ l := by
  induction l with
  | nil => simp [memB] at h
  | cons a l ih =>
    have e : memB x (a :: l) = (Nat.beq a x || memB x l) := rfl
    rw [e, Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-! ### Soundness for one prime -/

variable {p : ℕ} [hp : Fact p.Prime]

theorem chiE_spec (hp2 : p ≠ 2) (x : ℕ) : (chiE p x : ℤ) = chi p (x : ZMod p) + 1 := by
  have hp1 := one_lt_p (p := p)
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  have hrlt : x ^ (p / 2) % p < p := Nat.mod_lt _ (by omega)
  have hcast : ((x ^ (p / 2) % p : ℕ) : ZMod p) = ((chi p (x : ZMod p) : ℤ) : ZMod p) := by
    rw [ZMod.natCast_mod, Nat.cast_pow]
    have e : legendreSym p (x : ℤ) = chi p (x : ZMod p) := by
      unfold legendreSym chi; rw [Int.cast_natCast]
    have := legendreSym.eq_pow p (x : ℤ)
    rw [e, Int.cast_natCast] at this
    exact this.symm
  have hE : chiE p x = cond (Nat.beq (x ^ (p / 2) % p) 1) 2 (cond (Nat.beq (x ^ (p / 2) % p) 0) 1 0) := by
    rw [← powMod_eq]; rfl
  rw [hE]
  generalize x ^ (p / 2) % p = r at hrlt hcast ⊢
  have hcz : ∀ a : ℕ, a < p → ((a : ZMod p) = ((r : ℕ) : ZMod p) ↔ a = r) := by
    intro a ha
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hrlt]
  rcases chi_trichotomy_aux (x : ZMod p) with h0 | h1 | hm1
  · rw [h0] at hcast ⊢
    have : r = 0 := ((hcz 0 (by omega)).mp (by rw [hcast]; simp)).symm
    subst this; rfl
  · rw [h1] at hcast ⊢
    have : r = 1 := ((hcz 1 (by omega)).mp (by rw [hcast]; simp)).symm
    subst this; rfl
  · rw [hm1] at hcast ⊢
    have : r = p - 1 := by
      have e : (((p - 1 : ℕ)) : ZMod p) = -1 := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp
      exact ((hcz (p - 1) (by omega)).mp (by rw [e, hcast]; simp)).symm
    subst this
    have e1 : Nat.beq (p - 1) 1 = false := by
      cases h : Nat.beq (p - 1) 1
      · rfl
      · rw [Nat.beq_eq] at h; omega
    have e0 : Nat.beq (p - 1) 0 = false := by
      cases h : Nat.beq (p - 1) 0
      · rfl
      · rw [Nat.beq_eq] at h; omega
    rw [e1, e0]; rfl
where
  chi_trichotomy_aux (y : ZMod p) : chi p y = 0 ∨ chi p y = 1 ∨ chi p y = -1 := by
    by_cases hy : y = 0
    · left; rw [hy, chi_zero]
    · right; unfold chi; exact quadraticChar_dichotomy hy

theorem S_natCast {x : ℕ} (hx : x < p) : S p (x : ZMod p) = ∑ n ∈ range (x + 1), chi p (n : ZMod p) := by
  unfold S; rw [ZMod.val_cast_of_lt hx]

theorem checkS_sound (hp2 : p ≠ 2) {tbl : ℕ} (h : checkS p tbl = true) :
    ∀ x < p, (dig tbl x : ℤ) = S p (x : ZMod p) + 64 ∧ dig tbl x ≤ 128 := by
  unfold checkS at h
  rw [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨h0, hall⟩ := h
  rw [show Nat.sub p 1 = p - 1 from rfl] at hall
  have hstep := allB_spec hall
  intro x
  induction x with
  | zero =>
    intro _
    rw [h0, S_natCast hp.out.pos]
    simp [chi_zero]
  | succ x ih =>
    intro hx
    have hs := hstep (x + 1) (by omega) (by omega)
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hs
    obtain ⟨hs1, hs2⟩ := hs
    have hs1' : dig tbl (x + 1) + 1 = dig tbl x + chiE p (x + 1) := by
      have : Nat.sub (x + 1) 1 = x := Nat.add_sub_cancel x 1
      rw [this] at hs1; exact hs1
    obtain ⟨ihx, _⟩ := ih (by omega)
    refine ⟨?_, hs2⟩
    have hc := chiE_spec hp2 (x + 1)
    have hcast : ((dig tbl (x + 1) : ℕ) : ℤ) + 1 = (dig tbl x : ℤ) + (chiE p (x + 1) : ℤ) := by
      exact_mod_cast hs1'
    rw [S_natCast hx, sum_range_succ, ← S_natCast (by omega : x < p)]
    push_cast at hc ⊢
    linarith

theorem checkDigits_sound {X n : ℕ} {f : ℕ → ℕ} (h : checkDigits X n f = true) :
    X = enc f n ∧ ∀ i < n, f i < 65536 := by
  unfold checkDigits at h
  rw [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨hlt, hall⟩ := h
  have hd : ∀ i < n, dig X i = f i := by
    intro i hi
    have := allB_spec hall i (by omega) (by omega)
    rwa [Nat.beq_eq] at this
  have hlt' : X < 65536 ^ n := by
    have : Nat.shiftLeft 1 (Nat.mul n 16) = 65536 ^ n := by
      show 1 <<< (n * 16) = _
      rw [Nat.one_shiftLeft, pow16]
    rwa [this] at hlt
  refine ⟨?_, fun i hi => hd i hi ▸ dig_lt X i⟩
  rw [← enc_dig hlt']
  exact enc_congr hd

theorem checkD_sound {g D : ℕ} (h : checkD p g D = true) :
    ∀ u, 1 ≤ u → u < p → dig D u < p - 1 ∧ ((g : ZMod p)) ^ (dig D u) = (u : ZMod p) := by
  intro u hu1 hup
  unfold checkD at h
  rw [show Nat.sub p 1 = p - 1 from rfl] at h
  have := allB_spec h u hu1 (by omega)
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, powMod_eq] at this
  obtain ⟨h1, h2⟩ := this
  refine ⟨h1, ?_⟩
  have := congrArg (fun a : ℕ => (a : ZMod p)) h2
  change ((g ^ dig D u % p : ℕ) : ZMod p) = (u : ZMod p) at this
  rw [ZMod.natCast_mod, Nat.cast_pow] at this
  exact this

/-- One step of the lane loop. -/
theorem loop_sound {SH D Z C G1 G2 M n N : ℕ} {s c : ℕ → ℕ}
    (hSH : SH = enc s N) (hs : ∀ i < N, s i ≤ 128)
    (hZ : Z = enc (fun _ => 64) n) (hC : C = enc c n) (hc : ∀ i < n, c i ≤ 16383)
    (hG1 : G1 = enc (fun _ => 32768) n) (hG2 : G2 = enc (fun _ => 16384) n) (hM : M = 65536 ^ n - 1) :
    ∀ k u Y (y : ℕ → ℕ), (∀ v, u ≤ v → v < u + k → dig D v + n ≤ N) →
      Y = enc y n → (∀ m < n, 16384 ≤ y m ∧ y m < 32768 ∧ y m + c m < 32768) →
      swarLoop SH D Z C G1 G2 M k u Y = true →
      ∀ t ≤ k, ∀ m < n,
        16384 ≤ (y m : ℤ) + ∑ v ∈ Ico u (u + t), ((s (dig D v + m) : ℤ) - 64) ∧
        (y m : ℤ) + ∑ v ∈ Ico u (u + t), ((s (dig D v + m) : ℤ) - 64) + c m < 32768 := by
  intro k
  induction k with
  | zero =>
    intro u Y y _ _ hy _ t ht m hm
    have : t = 0 := by omega
    subst this
    simp only [add_zero, Ico_self, sum_empty]
    have := hy m hm
    constructor <;> omega
  | succ k ih =>
    intro u Y y hdN hY hy hloop t ht m hm
    have hs' : ∀ i < N, s i < 65536 := fun i hi => by have := hs i hi; omega
    set du := dig D u with hdu
    have hdun : du + n ≤ N := hdN u le_rfl (by omega)
    -- the new lanes
    set y' : ℕ → ℕ := fun m => y m + s (du + m) - 64 with hy'
    have hY' : Y + ((SH >>> (du * 16)) &&& M) - Z = enc y' n := by
      rw [hSH, hM, shift_land hs' hdun, hY, enc_add, hZ, enc_sub]
      intro i hi; have := hy i hi; omega
    have e : swarLoop SH D Z C G1 G2 M (k + 1) u Y =
        cond (Nat.beq ((Y + ((SH >>> (du * 16)) &&& M) - Z) &&& G2) G2)
          (cond (Nat.beq (((Y + ((SH >>> (du * 16)) &&& M) - Z) + C) &&& G1) 0)
            (swarLoop SH D Z C G1 G2 M k (u + 1) (Y + ((SH >>> (du * 16)) &&& M) - Z)) false) false := rfl
    rw [e, hY'] at hloop
    have hy'lt : ∀ i < n, y' i < 49152 := by
      intro i hi
      have := hy i hi
      have := hs (du + i) (by omega)
      simp only [hy']; omega
    cases hb1 : Nat.beq (enc y' n &&& G2) G2
    · rw [hb1] at hloop; simp at hloop
    rw [hb1] at hloop
    cases hb2 : Nat.beq ((enc y' n + C) &&& G1) 0
    · rw [hb2] at hloop; simp at hloop
    rw [hb2] at hloop
    simp only [Bool.cond_true] at hloop
    rw [Nat.beq_eq] at hb1 hb2
    -- lane facts from the masks
    have hlane1 : ∀ i < n, 16384 ≤ y' i ∧ y' i < 32768 := by
      rw [hG2, enc_land (fun i hi => by have := hy'lt i hi; omega) (fun _ _ => by norm_num)] at hb1
      intro i hi
      have := enc_inj (fun j hj => Nat.and_lt_two_pow (n := 16) _ (by norm_num))
        (fun _ _ => by norm_num) hb1 i hi
      exact bit14 (hy'lt i hi) this
    have hlane2 : ∀ i < n, y' i + c i < 32768 := by
      rw [hC, enc_add, hG1, enc_land (fun i hi => by have := hy'lt i hi; have := hc i hi; omega)
        (fun _ _ => by norm_num), ← enc_zero_fun n] at hb2
      intro i hi
      have := enc_inj (fun j hj => Nat.and_lt_two_pow (n := 16) _ (by norm_num))
        (fun _ _ => by norm_num) hb2 i hi
      exact bit15 (by have := hy'lt i hi; have := hc i hi; omega) this
    have ih' := ih (u + 1) (enc y' n) y'
      (fun v hv1 hv2 => hdN v (by omega) (by omega)) rfl
      (fun i hi => ⟨(hlane1 i hi).1, (hlane1 i hi).2, hlane2 i hi⟩) hloop
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp only [add_zero, Ico_self, sum_empty]
      have := hy m hm
      constructor <;> omega
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have hsplit : ∑ v ∈ Ico u (u + (t' + 1)), ((s (dig D v + m) : ℤ) - 64) =
          ((s (du + m) : ℤ) - 64) + ∑ v ∈ Ico (u + 1) (u + 1 + t'), ((s (dig D v + m) : ℤ) - 64) := by
        rw [sum_eq_sum_Ico_succ_bot (by omega : u < u + (t' + 1)), show u + (t' + 1) = u + 1 + t' by ring]
      have hy'cast : (y' m : ℤ) = (y m : ℤ) + s (du + m) - 64 := by
        have := hy m hm
        simp only [hy']; push_cast [show 64 ≤ y m + s (du + m) by omega]; ring
      obtain ⟨i1, i2⟩ := ih' t' (by omega) m hm
      rw [hsplit]
      constructor <;> linarith

/-- **Core soundness.** -/
theorem core_sound (hp2 : p ≠ 2) {g Y0 : ℕ} {bd : ℕ → ℕ} (hchk : coreCheck p g Y0 bd = true) :
    (∀ h : ZMod p, h ≠ 0 → ∃ m < p - 1, (g : ZMod p) ^ m = h) ∧
      (∀ m < p - 1, K p ((g : ZMod p) ^ m) ≤ bd m) := by
  unfold coreCheck at hchk
  simp only [Bool.and_eq_true] at hchk
  generalize mkS p = tbl at hchk
  generalize mkSH p g tbl = SH at hchk
  generalize mkD p g = D at hchk
  generalize mkConst (Nat.sub p 1) (fun _ => 1) = O at hchk
  generalize mkConst (Nat.sub p 1) (fun m => Nat.sub 16383 (bd m)) = C at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hS, hSH⟩, hD⟩, hO⟩, hC⟩, hYlt⟩, hY1⟩, hY2⟩, hYC⟩, hloop⟩ := hchk
  have hn : Nat.sub p 1 = p - 1 := rfl
  have hn2 : Nat.mul 2 (p - 1) = 2 * (p - 1) := rfl
  simp only [hn] at hSH hO hC hYlt hloop
  simp only [hn2, powMod_eq] at hSH
  set n := p - 1 with hndef
  have hp1 := one_lt_p (p := p)
  have hSt := checkS_sound hp2 hS
  have hDt := checkD_sound hD
  -- generator
  have hgen : ∀ h : ZMod p, h ≠ 0 → ∃ m < p - 1, (g : ZMod p) ^ m = h := by
    intro h hh
    have hv : h.val ≠ 0 := fun h0 => hh ((ZMod.val_eq_zero h).mp h0)
    have hvl := ZMod.val_lt h
    obtain ⟨hlt, hpow⟩ := hDt h.val (by omega) hvl
    exact ⟨dig D h.val, hlt, by rw [hpow, ZMod.natCast_zmod_val]⟩
  refine ⟨hgen, ?_⟩
  -- the lanes
  obtain ⟨hSHe, -⟩ := checkDigits_sound hSH
  obtain ⟨hOe, -⟩ := checkDigits_sound hO
  obtain ⟨hCe, -⟩ := checkDigits_sound hC
  set s : ℕ → ℕ := fun m => dig tbl (g ^ m % p) with hsdef
  have hsv : ∀ k, (s k : ℤ) = S p ((g : ZMod p) ^ k) + 64 ∧ s k ≤ 128 := by
    intro k
    have hk : g ^ k % p < p := Nat.mod_lt _ (by omega)
    obtain ⟨e1, e2⟩ := hSt _ hk
    refine ⟨?_, e2⟩
    simp only [hsdef]
    rw [e1]
    congr 2
    show (((g ^ k % p : ℕ)) : ZMod p) = _
    rw [ZMod.natCast_mod, Nat.cast_pow]
  have hM : Nat.shiftLeft 1 (Nat.mul n 16) = 65536 ^ n := by
    show 1 <<< (n * 16) = _
    rw [Nat.one_shiftLeft, pow16]
  have hconst : ∀ a : ℕ, a * O = enc (fun _ => a) n := by
    intro a; rw [hOe, enc_mul]; exact enc_congr (fun i _ => by ring)
  -- initial lanes
  rw [Nat.blt_eq, hM] at hYlt
  have hY0 := (enc_dig hYlt).symm
  set y := dig Y0 with hydef
  have hylt : ∀ i < n, y i < 65536 := fun i _ => dig_lt Y0 i
  set c : ℕ → ℕ := fun m => Nat.sub 16383 (bd m) with hcdef
  have hcle : ∀ i < n, c i ≤ 16383 := fun i _ => by simp only [hcdef]; exact Nat.sub_le _ _
  rw [Nat.beq_eq] at hY1 hY2 hYC
  have hG1 : Nat.mul 32768 O = enc (fun _ => 32768) n := hconst 32768
  have hG2 : Nat.mul 16384 O = enc (fun _ => 16384) n := hconst 16384
  have hZ : Nat.mul 64 O = enc (fun _ => 64) n := hconst 64
  have hy15 : ∀ i < n, y i < 32768 := by
    have h := hY1
    rw [hG1] at h
    change Y0 &&& enc (fun _ => 32768) n = 0 at h
    rw [hY0, enc_land hylt (fun _ _ => by norm_num), ← enc_zero_fun n] at h
    intro i hi
    exact bit15 (hylt i hi) (enc_inj (fun j hj => Nat.and_lt_two_pow (n := 16) _ (by norm_num))
      (fun _ _ => by norm_num) h i hi)
  have hy14 : ∀ i < n, 16384 ≤ y i := by
    have h := hY2
    rw [hG2] at h
    change Y0 &&& enc (fun _ => 16384) n = enc (fun _ => 16384) n at h
    rw [hY0, enc_land hylt (fun _ _ => by norm_num)] at h
    intro i hi
    exact (bit14 (by have := hy15 i hi; omega) (enc_inj (fun j hj => Nat.and_lt_two_pow (n := 16) _ (by norm_num))
      (fun _ _ => by norm_num) h i hi)).1
  have hyc : ∀ i < n, y i + c i < 32768 := by
    have h := hYC
    rw [hG1] at h
    change (Y0 + C) &&& enc (fun _ => 32768) n = 0 at h
    rw [hY0, hCe, enc_add, enc_land (fun i hi => by have := hy15 i hi; have := hcle i hi; omega)
      (fun _ _ => by norm_num), ← enc_zero_fun n] at h
    intro i hi
    exact bit15 (by have := hy15 i hi; have := hcle i hi; omega)
      (enc_inj (fun j hj => Nat.and_lt_two_pow (n := 16) _ (by norm_num)) (fun _ _ => by norm_num) h i hi)
  -- run the loop lemma
  have hL := loop_sound (n := n) (N := 2 * n) (s := s) (c := c) (D := D) hSHe (fun i _ => (hsv i).2)
    hZ hCe hcle hG1 hG2 (by rw [← hM]; rfl) n 1 Y0 y
    (fun v hv1 hv2 => by have := (hDt v hv1 (by omega)).1; omega) hY0
    (fun i hi => ⟨hy14 i hi, hy15 i hi, hyc i hi⟩) hloop
  -- translate to `T`
  intro m hm
  have hT : ∀ t ≤ n, ∑ v ∈ Ico 1 (1 + t), ((s (dig D v + m) : ℤ) - 64) = T p ((g : ZMod p) ^ m) t := by
    intro t ht
    unfold T
    have e : Ico 1 (1 + t) = Icc 1 t := by ext v; simp only [mem_Ico, mem_Icc]; omega
    rw [e]
    refine sum_congr rfl (fun v hv => ?_)
    have hv' := mem_Icc.mp hv
    rw [(hsv _).1, pow_add, (hDt v hv'.1 (by omega)).2]
    ring_nf
  have hwin : ∀ t ∈ range p, 16384 - (y m : ℤ) ≤ T p ((g : ZMod p) ^ m) t ∧
      T p ((g : ZMod p) ^ m) t ≤ 32767 - c m - y m := by
    intro t ht
    have ht' : t ≤ n := by have := mem_range.mp ht; omega
    obtain ⟨a1, a2⟩ := hL t ht' m hm
    rw [hT t ht'] at a1 a2
    constructor <;> linarith
  have hsup : (range p).sup' (range_p_nonempty (p := p)) (T p ((g : ZMod p) ^ m)) ≤ 32767 - c m - y m :=
    Finset.sup'_le _ _ (fun t ht => (hwin t ht).2)
  have hinf : 16384 - (y m : ℤ) ≤ (range p).inf' (range_p_nonempty (p := p)) (T p ((g : ZMod p) ^ m)) :=
    Finset.le_inf' _ _ (fun t ht => (hwin t ht).1)
  have hKle : K p ((g : ZMod p) ^ m) ≤ 16383 - (c m : ℤ) := by unfold K; linarith
  refine hKle.trans ?_
  simp only [hcdef]
  have : Nat.sub 16383 (bd m) = 16383 - bd m := rfl
  rw [this]
  omega

/-- `T_1(j) = pS(j) - 64 j` for `j < p`. -/
theorem pS_T1 (hp2 : p ≠ 2) {tbl : ℕ} (hS : checkS p tbl = true) {j : ℕ} (hj : j < p) :
    (pS tbl j : ℤ) = T p 1 j + 64 * j := by
  rw [pS_eq]
  unfold T
  push_cast
  have e : ∀ v ∈ Icc 1 j, ((dig tbl v : ℕ) : ℤ) = S p (1 * (v : ZMod p)) + 64 := by
    intro v hv
    rw [one_mul]
    exact (checkS_sound hp2 hS v (by have := (mem_Icc.mp hv).2; omega)).1
  rw [sum_congr rfl e, sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  ring

/-- **Standard soundness**: `K(p,h) < K(p,1)` for `h ≠ 0, ±1`. -/
theorem std_sound (hp2 : p ≠ 2) {g Y0 j1 j2 K1 : ℕ} (hchk : stdCheck p g Y0 j1 j2 K1 = true)
    {h : ZMod p} (hh : h ≠ 0) (h1 : h ≠ 1) (hm1 : h ≠ -1) : K p h < K p 1 := by
  unfold stdCheck at hchk
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hcore, hneg⟩, hj1⟩, hj2⟩, hK1⟩, hpeq⟩ := hchk
  have hp1 := one_lt_p (p := p)
  obtain ⟨hgen, hbd⟩ := core_sound hp2 hcore
  obtain ⟨m, hm, rfl⟩ := hgen h hh
  have hKm := hbd m hm
  -- `m ≠ 0` and `m ≠ (p-1)/2`
  have hm0 : m ≠ 0 := by rintro rfl; exact h1 (pow_zero _)
  have hneg' : (g : ZMod p) ^ ((p - 1) / 2) = -1 := by
    have := congrArg (fun a : ℕ => (a : ZMod p)) hneg
    change ((g ^ ((p - 1) / 2) % p : ℕ) : ZMod p) = (((p - 1 : ℕ)) : ZMod p) at this
    rw [ZMod.natCast_mod, Nat.cast_pow] at this
    rw [this, Nat.cast_sub (by omega), ZMod.natCast_self]; simp
  have hmh : m ≠ (p - 1) / 2 := by rintro rfl; exact hm1 hneg'
  have hbdm : bdStd (Nat.sub p 1) K1 m = K1 - 1 := by
    unfold bdStd
    have a1 : Nat.beq m 0 = false := by
      cases e : Nat.beq m 0
      · rfl
      · rw [Nat.beq_eq] at e; exact absurd e hm0
    have a2 : Nat.beq m (Nat.div (Nat.sub p 1) 2) = false := by
      cases e : Nat.beq m (Nat.div (Nat.sub p 1) 2)
      · rfl
      · rw [Nat.beq_eq] at e; exact absurd e hmh
    rw [a1, a2]; rfl
  rw [hbdm] at hKm
  -- `K(p,1) ≥ K1`
  have hS : checkS p (mkS p) = true := by
    have hc := hcore
    unfold coreCheck at hc
    simp only [Bool.and_eq_true] at hc
    exact hc.1.1.1.1.1.1.1.1.1
  have e1 := pS_T1 hp2 hS hj1
  have e2 := pS_T1 hp2 hS hj2
  have hpeq' : ((pS (mkS p) j1 : ℕ) : ℤ) + 64 * j2 = (pS (mkS p) j2 : ℤ) + 64 * j1 + K1 := by
    exact_mod_cast hpeq
  have hdiff : T p 1 j1 - T p 1 j2 = K1 := by linarith
  have hK1le : (K1 : ℤ) ≤ K p 1 := by
    unfold K
    have a := Finset.le_sup' (T p 1) (mem_range.mpr hj1)
    have b := Finset.inf'_le (T p 1) (mem_range.mpr hj2)
    linarith
  have : ((K1 - 1 : ℕ) : ℤ) < K1 := by omega
  linarith

theorem cert_sound {c : Cert} (hc : certOK c = true) (hcp : c.p = p) (hp2 : p ≠ 2)
    {h : ZMod p} (hh : h ≠ 0) (h1 : h ≠ 1) (hm1 : h ≠ -1) : K p h < K p 1 := by
  unfold certOK at hc
  rw [hcp] at hc
  exact std_sound hp2 hc hh h1 hm1

end LegendreStride.Swar
