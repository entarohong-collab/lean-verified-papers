module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section


set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Stair

def gap (h a q : ℝ) := (a + (1 - a) * q) ^ 2 - h * (a + (1 - a) * q ^ 2)

lemma gap_weight {h a L q : ℝ} (hh : h ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ha : 1 - L ≤ a) (ha' : a ≤ L) : gap h a q ≤ gap h L q := by
  apply sub_nonneg.mp
  have e : gap h L q - gap h a q =
      (L - a) * (1 - q) * ((L + a - 1) * (1 - q) + (1 - h) * (1 + q)) := by
    unfold gap; ring
  rw [e]
  have : 0 ≤ L + a - 1 := by linarith
  have : 0 ≤ L - a := by linarith
  have : 0 ≤ 1 - h := by linarith
  have : 0 ≤ 1 - q := by linarith
  positivity

lemma gap_mono {h L p q : ℝ} (hh : h ≤ 1) (hl : 0 ≤ L) (hu : L ≤ 1)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) : gap h L p ≤ gap h L q := by
  apply sub_nonneg.mp
  have e : gap h L q - gap h L p =
      (1 - L) * (q - p) * (L * (2 - p - q) + (1 - h) * (p + q)) := by
    unfold gap; ring
  rw [e]
  exact mul_nonneg (mul_nonneg (by linarith) (by linarith))
    (add_nonneg (mul_nonneg hl (by linarith)) (mul_nonneg (by linarith) (by linarith)))

def Inside (t : ℕ → ℝ) (h x y : ℝ) :=
  (0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1) ∧ (x ^ 2 ≤ y ∨ ∃ i, x ≤ t i ∧ h * (t i) ^ 2 ≤ y)

def Band (t : ℕ → ℝ) (h L : ℝ) (i j : ℕ) :=
  ∀ a : ℝ, 1 - L ≤ a → a ≤ L →
    Inside t h (a * t i + (1 - a) * t j) (a * (h * (t i) ^ 2) + (1 - a) * (h * (t j) ^ 2))

structure Scale (t : ℕ → ℝ) : Prop where
  start : t 0 = 1
  pos : ∀ i, 0 < t i
  half : ∀ i, 2 * t (i + 1) ≤ t i

variable {t : ℕ → ℝ} {h L : ℝ}

lemma Scale.anti (s : Scale t) : StrictAnti t :=
  strictAnti_nat_of_succ_lt (fun i => by linarith [s.half i, s.pos (i + 1)])

lemma Scale.le_one (s : Scale t) (k : ℕ) : t k ≤ 1 :=
  s.start ▸ s.anti.antitone (Nat.zero_le k)

lemma Scale.tip_inside (s : Scale t) (hp : 0 < h) (hh : h ≤ 1) (i : ℕ) :
    Inside t h (t i) (h * (t i) ^ 2) := by
  have hi := s.pos i
  have h1 := s.le_one i
  refine ⟨⟨hi.le, h1, by positivity, ?_⟩, Or.inr ⟨i, le_rfl, le_rfl⟩⟩
  have : (t i) ^ 2 ≤ 1 := by nlinarith
  nlinarith

lemma gap_id {a x y : ℝ} (hx : 0 < x) :
    gap h a (y / x) * x ^ 2 = (a * x + (1 - a) * y) ^ 2 - (a * (h * x ^ 2) + (1 - a) * (h * y ^ 2)) := by
  unfold gap
  field_simp

theorem band_iff (s : Scale t) (hp : 0 < h) (hh : h ≤ 1) (hl : 1 / 2 ≤ L)
    (hu : L < 1) {i j : ℕ} (lt : i < j) :
    Band t h L i j ↔ gap h L (t j / t i) ≤ 0 := by
  have hi := s.pos i
  have hj := s.pos j
  have hji := s.anti lt
  have hq := (div_le_one hi).mpr hji.le
  have hL' : 0 < 1 - L := by linarith
  constructor
  · intro good
    have hcap := (good L (by linarith) le_rfl).2
    have hy : L * (h * t i ^ 2) + (1 - L) * (h * t j ^ 2) < h * t i ^ 2 := by
      have b : 0 < t i ^ 2 - t j ^ 2 := by nlinarith
      linarith only [mul_pos (mul_pos hL' hp) b]
    have hx : t (i + 1) < L * t i + (1 - L) * t j := by
      nlinarith [s.half i, mul_pos hL' hj]
    rcases hcap with cap | ⟨k, hxk, hyk⟩
    · apply nonpos_of_mul_nonpos_left _ (sq_pos_of_pos hi)
      rw [gap_id hi]
      exact sub_nonpos.mpr cap
    rcases le_or_gt k i with hk | hk
    · have hki := s.anti.antitone hk
      have he : h * t i ^ 2 ≤ h * t k ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hp.le
      exact (not_le.mpr hy (he.trans hyk)).elim
    · exact (not_le.mpr hx (hxk.trans (s.anti.antitone hk))).elim
  · intro g a lo up
    have ha : 0 ≤ a := by linarith
    have hb : 0 ≤ 1 - a := by linarith
    have g' := (gap_weight hh (div_nonneg hj.le hi.le) hq lo up).trans g
    have cap := mul_nonpos_of_nonpos_of_nonneg g' (sq_nonneg (t i))
    rw [gap_id hi] at cap
    have bnd (x y : ℝ) (ax : x ≤ 1) (ay : y ≤ 1) : a * x + (1 - a) * y ≤ 1 := by
      nlinarith [mul_nonneg ha (sub_nonneg.mpr ax), mul_nonneg hb (sub_nonneg.mpr ay)]
    have top' (k : ℕ) : h * t k ^ 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_right hh (sq_nonneg (t k))).trans (by nlinarith [s.le_one k, s.pos k])
    exact ⟨⟨by positivity, bnd _ _ (s.le_one i) (s.le_one j),
      by positivity, bnd _ _ (top' i) (top' j)⟩, Or.inl (sub_nonpos.mp cap)⟩

lemma single_weight_implies_band (s : Scale t) (hp : 0 < h) (hh : h ≤ 1) (hl : 1 / 2 ≤ L)
    (hu : L < 1) {i j : ℕ} (lt : i < j)
    (hpt : Inside t h (L * t i + (1 - L) * t j) (L * (h * (t i) ^ 2) + (1 - L) * (h * (t j) ^ 2))) :
    Band t h L i j := by
  apply (band_iff s hp hh hl hu lt).mpr
  have hi := s.pos i
  have hj := s.pos j
  have hji := s.anti lt
  have hL' : 0 < 1 - L := by linarith
  have hy : L * (h * t i ^ 2) + (1 - L) * (h * t j ^ 2) < h * t i ^ 2 := by
    have b : 0 < t i ^ 2 - t j ^ 2 := by nlinarith
    linarith only [mul_pos (mul_pos hL' hp) b]
  have hx : t (i + 1) < L * t i + (1 - L) * t j := by
    nlinarith [s.half i, mul_pos hL' hj]
  rcases hpt.2 with cap | ⟨k, hxk, hyk⟩
  · apply nonpos_of_mul_nonpos_left _ (sq_pos_of_pos hi)
    rw [gap_id hi]
    exact sub_nonpos.mpr cap
  rcases le_or_gt k i with hk | hk
  · have hki := s.anti.antitone hk
    have he : h * t i ^ 2 ≤ h * t k ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hp.le
    exact (not_le.mpr hy (he.trans hyk)).elim
  · exact (not_le.mpr hx (hxk.trans (s.anti.antitone hk))).elim

def Paint (t : ℕ → ℝ) (h L : ℝ) (k : ℕ) :=
  ∃ f : ℕ → Fin k, ∀ i j, i < j → f i = f j → Band t h L i j

lemma collision {k : ℕ} (f : ℕ → Fin k) (n : ℕ) :
    ∃ i j, n ≤ i ∧ i < j ∧ j ≤ n + k ∧ f i = f j := by
  by_contra! bad
  have inj : Function.Injective (fun a : Fin (k + 1) => f (n + a.val)) := by
    intro a b he
    change f (n + a.val) = f (n + b.val) at he
    apply Fin.ext
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact (bad _ _ (by omega) (by omega) (by omega) he).elim
    · exact h
    · exact (bad _ _ (by omega) (by omega) (by omega) he.symm).elim
  have z := Fintype.card_le_of_injective _ inj
  simp at z

lemma spacing {k i j : ℕ} (_hk : 0 < k) (lt : i < j) (e : i % k = j % k) : i + k ≤ j := by
  have ai := Nat.mod_add_div i k
  have aj := Nat.mod_add_div j k
  have h : i / k < j / k := by
    by_contra! q
    have b := Nat.mul_le_mul_left k q
    omega
  have b := Nat.mul_le_mul_left k (show i / k + 1 ≤ j / k from h)
  rw [Nat.mul_add, Nat.mul_one] at b
  omega

theorem windows (s : Scale t) (hp : 0 < h) (hh : h ≤ 1) (hl : 1 / 2 ≤ L)
    (hu : L < 1) {k : ℕ} (hk : 0 < k) :
    Paint t h L k ↔ ∀ n, gap h L (t (n + k) / t n) ≤ 0 := by
  have gl : 0 ≤ L := by linarith
  constructor
  · rintro ⟨f, good⟩ n
    obtain ⟨i, j, ni, ij, jk, e⟩ := collision f n
    have z := (band_iff s hp hh hl hu ij).mp (good _ _ ij e)
    refine le_trans (gap_mono hh gl hu.le (div_nonneg (s.pos _).le (s.pos _).le) ?_
      ((div_le_one (s.pos i)).mpr (s.anti ij).le)) z
    exact (div_le_div_iff₀ (s.pos n) (s.pos i)).mpr
      (mul_le_mul (s.anti.antitone jk) (s.anti.antitone ni) (s.pos _).le (s.pos _).le)
  · intro tests
    refine ⟨fun i => ⟨i % k, Nat.mod_lt _ hk⟩, ?_⟩
    intro i j ij e
    have sep := spacing hk ij (congrArg Fin.val e)
    apply (band_iff s hp hh hl hu ij).mpr
    exact le_trans (gap_mono hh gl hu.le (div_nonneg (s.pos j).le (s.pos i).le)
      (div_le_div_of_nonneg_right (s.anti.antitone sep) (s.pos i).le)
      ((div_le_one (s.pos i)).mpr (s.anti.antitone (Nat.le_add_right i k)))) (tests i)

theorem cutoff (s : Scale t) (sub : ∀ i j, t (i + j) ≤ t i * t j)
    (hp : 0 < h) (hh : h ≤ 1) (hl : 1 / 2 ≤ L) (hu : L < 1) {k : ℕ} (hk : 0 < k) :
    Paint t h L k ↔ gap h L (t k) ≤ 0 := by
  rw [windows s hp hh hl hu hk]
  constructor
  · intro tests
    simpa [s.start] using tests 0
  · intro ok i
    have le : t (i + k) / t i ≤ t k :=
      (div_le_iff₀ (s.pos i)).mpr (by rw [mul_comm]; exact sub i k)
    exact le_trans (gap_mono hh (by linarith) hu.le
      (div_nonneg (s.pos _).le (s.pos _).le) le (s.le_one k)) ok

lemma small (s : Scale t) (i k : ℕ) : ((k : ℝ) + 1) * t (i + k) ≤ t i := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [← Nat.add_assoc]
    linarith only [ih, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (s.pos (i + k + 1)).le,
      s.half (i + k), mul_le_mul_of_nonneg_left (s.half (i + k)) (Nat.cast_nonneg (α := ℝ) k)]

theorem finite_iff (s : Scale t) (hp : 0 < h) (hh : h ≤ 1) (hl : 1 / 2 ≤ L)
    (hu : L < 1) : (∃ k, 0 < k ∧ Paint t h L k) ↔ L < h := by
  have lp : 0 < L := by linarith
  have lm : 0 < 1 - L := by linarith
  constructor
  · rintro ⟨k, hk, ok⟩
    have z := (windows s hp hh hl hu hk).mp ok 0
    rw [zero_add, s.start, div_one] at z
    have top : t k ≤ 1 := s.le_one k
    have ht := s.pos k
    by_contra! hle
    have p : 0 < gap h L (t k) := by
      have id : gap h L (t k) =
          (L - h) * (L + (1 - L) * t k ^ 2) + L * (1 - L) * t k * (2 - t k) + ((1 - L) * t k) ^ 2 := by
        unfold gap; ring
      rw [id]
      have : 0 ≤ L - h := by linarith
      have : 0 < 2 - t k := by linarith
      positivity
    exact (not_lt.mpr z) p
  · intro lt
    have dh : 0 < L * (h - L) := mul_pos lp (sub_pos.mpr lt)
    obtain ⟨k, hk⟩ := exists_nat_gt (3 / (L * (h - L)))
    have hk' := (div_lt_iff₀ dh).mp hk
    have kn : 0 < k := by
      by_contra! e
      have : k = 0 := by omega
      rw [this, Nat.cast_zero, zero_mul] at hk'
      norm_num at hk'
    refine ⟨k, kn, (windows s hp hh hl hu kn).mpr ?_⟩
    intro i
    let q := t (i + k) / t i
    have pq : 0 < q := div_pos (s.pos _) (s.pos _)
    have tq : q ≤ 1 := (div_le_one (s.pos _)).mpr (s.anti.antitone (by omega))
    have sq : (k : ℝ) * q ≤ 1 := by
      dsimp [q]
      rw [← mul_div_assoc, div_le_one (s.pos i)]
      linarith [small s i k, s.pos (i + k)]
    have low : 3 * q < L * (h - L) := by
      linarith only [mul_lt_mul_of_pos_right hk' pq, mul_le_mul_of_nonneg_right sq dh.le]
    change gap h L q ≤ 0
    have p : (L + (1 - L) * q) ^ 2 ≤ (L + q) ^ 2 := by
      have aux : L + (1 - L) * q ≤ L + q := by nlinarith
      exact pow_le_pow_left₀ (by positivity) aux 2
    unfold gap
    linarith only [p, low, mul_nonneg (mul_pos hp lm).le (sq_nonneg q),
      mul_le_mul_of_nonneg_right hu.le pq.le, mul_le_mul_of_nonneg_right tq pq.le]

/-! ### Part A (NEW): Whole-Shape Exact Chromatic Shift Theorem -/

def WholePaint (t : ℕ → ℝ) (h L : ℝ) (c : ℕ) : Prop :=
  ∃ f : ℝ × ℝ → Fin c, ∀ p q : ℝ × ℝ,
    Inside t h p.1 p.2 → Inside t h q.1 q.2 → f p = f q →
    ∀ a : ℝ, 1 - L ≤ a → a ≤ L →
      Inside t h (a * p.1 + (1 - a) * q.1) (a * p.2 + (1 - a) * q.2)

lemma whole_to_tips (s : Scale t) (hp : 0 < h) (hh : h ≤ 1) {c : ℕ}
    (hw : WholePaint t h L c) : Paint t h L c := by
  rcases hw with ⟨f, hf⟩
  refine ⟨fun i => f (t i, h * (t i) ^ 2), ?_⟩
  intro i j _ hij a hlo hhi
  exact hf (t i, h * (t i) ^ 2) (t j, h * (t j) ^ 2)
    (s.tip_inside hp hh i) (s.tip_inside hp hh j) hij a hlo hhi

lemma tips_to_whole_succ (s : Scale t) (hp : 0 < h) (hh : h ≤ 1) (hl : 1 / 2 ≤ L)
    (hu : L < 1) {k : ℕ} (ht : Paint t h L k) : WholePaint t h L (k + 1) := by
  classical
  rcases ht with ⟨ft, hft⟩
  let col : ℝ × ℝ → Fin (k + 1) := fun p =>
    if p.1 ^ 2 ≤ p.2 then 0
    else if hstair : ∃ i, p.1 ≤ t i ∧ h * (t i) ^ 2 ≤ p.2 then
      Fin.succ (ft (Classical.choose hstair))
    else 0
  refine ⟨col, ?_⟩
  intro p q hpX hqX heq a hlo hhi
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ 1 - a := by linarith
  have box : 0 ≤ a * p.1 + (1 - a) * q.1 ∧ a * p.1 + (1 - a) * q.1 ≤ 1 ∧
      0 ≤ a * p.2 + (1 - a) * q.2 ∧ a * p.2 + (1 - a) * q.2 ≤ 1 := by
    rcases hpX.1 with ⟨hp1, hp2, hp3, hp4⟩
    rcases hqX.1 with ⟨hq1, hq2, hq3, hq4⟩
    refine ⟨by positivity, ?_, by positivity, ?_⟩
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr hp2), mul_nonneg hb (sub_nonneg.mpr hq2)]
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr hp4), mul_nonneg hb (sub_nonneg.mpr hq4)]
  refine ⟨box, ?_⟩
  by_cases hpP : p.1 ^ 2 ≤ p.2
  · by_cases hqP : q.1 ^ 2 ≤ q.2
    · left
      have conv : (a * p.1 + (1 - a) * q.1) ^ 2 ≤ a * p.1 ^ 2 + (1 - a) * q.1 ^ 2 := by
        have id : a * p.1 ^ 2 + (1 - a) * q.1 ^ 2 - (a * p.1 + (1 - a) * q.1) ^ 2 =
            a * (1 - a) * (p.1 - q.1) ^ 2 := by ring
        linarith [show 0 ≤ a * (1 - a) * (p.1 - q.1) ^ 2 by positivity]
      nlinarith
    · have hqs : ∃ i, q.1 ≤ t i ∧ h * (t i) ^ 2 ≤ q.2 := hqX.2.resolve_left hqP
      have : (0 : Fin (k + 1)) = Fin.succ (ft (Classical.choose hqs)) := by
        simpa [col, hpP, hqP, hqs] using heq
      exact absurd this.symm (Fin.succ_ne_zero _)
  · by_cases hqP : q.1 ^ 2 ≤ q.2
    · have hps : ∃ i, p.1 ≤ t i ∧ h * (t i) ^ 2 ≤ p.2 := hpX.2.resolve_left hpP
      have : Fin.succ (ft (Classical.choose hps)) = (0 : Fin (k + 1)) := by
        simp [col, hpP, hqP, hps] at heq
      exact absurd this (Fin.succ_ne_zero _)
    · have hps : ∃ i, p.1 ≤ t i ∧ h * (t i) ^ 2 ≤ p.2 := hpX.2.resolve_left hpP
      have hqs : ∃ i, q.1 ≤ t i ∧ h * (t i) ^ 2 ≤ q.2 := hqX.2.resolve_left hqP
      set i := Classical.choose hps
      set j := Classical.choose hqs
      have hi_spec : p.1 ≤ t i ∧ h * (t i) ^ 2 ≤ p.2 := Classical.choose_spec hps
      have hj_spec : q.1 ≤ t j ∧ h * (t j) ^ 2 ≤ q.2 := Classical.choose_spec hqs
      have hcol : ft i = ft j := by
        have : Fin.succ (ft i) = Fin.succ (ft j) := by
          simpa [col, hpP, hqP, hps, hqs, i, j] using heq
        exact Fin.succ_injective _ this
      rcases lt_trichotomy i j with hij | heq_ij | hji
      · left
        have hg : gap h L (t j / t i) ≤ 0 := (band_iff s hp hh hl hu hij).mp (hft i j hij hcol)
        have hg' : gap h a (t j / t i) ≤ 0 :=
          (gap_weight hh (div_nonneg (s.pos j).le (s.pos i).le)
            ((div_le_one (s.pos i)).mpr (s.anti hij).le) hlo hhi).trans hg
        have hcap := mul_nonpos_of_nonpos_of_nonneg hg' (sq_nonneg (t i))
        rw [gap_id (s.pos i)] at hcap
        have htip : (a * t i + (1 - a) * t j) ^ 2 ≤
            a * (h * (t i) ^ 2) + (1 - a) * (h * (t j) ^ 2) := sub_nonpos.mp hcap
        have hx : a * p.1 + (1 - a) * q.1 ≤ a * t i + (1 - a) * t j := by nlinarith [hi_spec.1, hj_spec.1]
        have hy : a * (h * (t i) ^ 2) + (1 - a) * (h * (t j) ^ 2) ≤ a * p.2 + (1 - a) * q.2 := by
          nlinarith [hi_spec.2, hj_spec.2]
        have hsq : (a * p.1 + (1 - a) * q.1) ^ 2 ≤ (a * t i + (1 - a) * t j) ^ 2 :=
          pow_le_pow_left₀ box.1 hx 2
        linarith
      · right
        rw [heq_ij] at hi_spec
        exact ⟨j, by nlinarith [hi_spec.1, hj_spec.1], by nlinarith [hi_spec.2, hj_spec.2]⟩
      · left
        have hg : gap h L (t i / t j) ≤ 0 := (band_iff s hp hh hl hu hji).mp (hft j i hji hcol.symm)
        have hlo' : 1 - L ≤ 1 - a := by linarith
        have hhi' : 1 - a ≤ L := by linarith
        have hg' : gap h (1 - a) (t i / t j) ≤ 0 :=
          (gap_weight hh (div_nonneg (s.pos i).le (s.pos j).le)
            ((div_le_one (s.pos j)).mpr (s.anti hji).le) hlo' hhi').trans hg
        have hcap := mul_nonpos_of_nonpos_of_nonneg hg' (sq_nonneg (t j))
        rw [gap_id (s.pos j)] at hcap
        have htip : ((1 - a) * t j + (1 - (1 - a)) * t i) ^ 2 ≤
            (1 - a) * (h * (t j) ^ 2) + (1 - (1 - a)) * (h * (t i) ^ 2) := sub_nonpos.mp hcap
        have hx : a * p.1 + (1 - a) * q.1 ≤ (1 - a) * t j + (1 - (1 - a)) * t i := by
          nlinarith [hi_spec.1, hj_spec.1]
        have hy : (1 - a) * (h * (t j) ^ 2) + (1 - (1 - a)) * (h * (t i) ^ 2) ≤
            a * p.2 + (1 - a) * q.2 := by nlinarith [hi_spec.2, hj_spec.2]
        have hsq : (a * p.1 + (1 - a) * q.1) ^ 2 ≤ ((1 - a) * t j + (1 - (1 - a)) * t i) ^ 2 :=
          pow_le_pow_left₀ box.1 hx 2
        linarith

lemma parabola_tip_id (L h s x : ℝ) :
    ((1 - L) * s + L * x) ^ 2 - ((1 - L) * s ^ 2 + L * (h * x ^ 2)) =
      L * ((1 - h) * x ^ 2 - (1 - L) * (x - s) ^ 2) := by
  ring

theorem whole_one_iff (s : Scale t) (hp : 0 < h) (hh : h ≤ 1) (hl : 1 / 2 ≤ L)
    (hu : L < 1) : WholePaint t h L 1 ↔ h = 1 := by
  constructor
  · intro hw
    by_contra hne
    have hlt : h < 1 := lt_of_le_of_ne hh hne
    by_cases hL : h ≤ L
    · have h1 := whole_to_tips s hp hh hw
      have hgt := (finite_iff s hp hh hl hu).mp ⟨1, by decide, h1⟩
      linarith
    · push Not at hL
      rcases hw with ⟨f, hf⟩
      set s0 : ℝ := (1 + (1 - h) / 2) * t 1
      have ht1 : 0 < t 1 := s.pos 1
      have ht1_half : 2 * t 1 ≤ 1 := by simpa [s.start] using s.half 0
      have hs0_pos : 0 < s0 := by
        have : 0 < 1 + (1 - h) / 2 := by linarith
        positivity
      have hs0_le1 : s0 ≤ 1 := by
        dsimp [s0]
        nlinarith
      have huX : Inside t h s0 (s0 ^ 2) :=
        ⟨⟨hs0_pos.le, hs0_le1, sq_nonneg _, by nlinarith⟩, Or.inl le_rfl⟩
      have hvX : Inside t h (t 1) (h * (t 1) ^ 2) := s.tip_inside hp hh 1
      have hsame : f (s0, s0 ^ 2) = f (t 1, h * (t 1) ^ 2) := Subsingleton.elim _ _
      have hmix := hf (s0, s0 ^ 2) (t 1, h * (t 1) ^ 2) huX hvX hsame (1 - L) le_rfl (by linarith)
      have hmix' : Inside t h ((1 - L) * s0 + L * t 1) ((1 - L) * s0 ^ 2 + L * (h * (t 1) ^ 2)) := by
        simpa [sub_sub_cancel] using hmix
      rcases hmix'.2 with hpar | ⟨i, hxi, hyi⟩
      · have hdiff : ((1 - L) * s0 + L * t 1) ^ 2 - ((1 - L) * s0 ^ 2 + L * (h * (t 1) ^ 2)) =
            L * (1 - h) * (t 1) ^ 2 * (1 - (1 - L) * (1 - h) / 4) := by
          dsimp [s0]; ring
        have hpos : 0 < L * (1 - h) * (t 1) ^ 2 * (1 - (1 - L) * (1 - h) / 4) := by
          have : 0 < 1 - (1 - L) * (1 - h) / 4 := by nlinarith
          have : 0 < L := by linarith
          have : 0 < 1 - h := by linarith
          positivity
        linarith
      · rcases i with _ | i
        · rw [s.start] at hyi
          have hs0_hi : s0 ≤ (5 / 4 : ℝ) * t 1 := by
            dsimp [s0]
            nlinarith
          have hs0_sq : s0 ^ 2 ≤ (25 / 16 : ℝ) * (t 1) ^ 2 := by nlinarith
          have ht1_sq : (t 1) ^ 2 ≤ 1 / 4 := by nlinarith
          have h1L : (1 - L) * s0 ^ 2 ≤ (1 / 2) * ((25 / 16 : ℝ) * (t 1) ^ 2) := by nlinarith
          have hLh : L * (h * (t 1) ^ 2) ≤ h * (t 1) ^ 2 := by nlinarith
          have : (1 - L) * s0 ^ 2 + L * (h * (t 1) ^ 2) < h * 1 ^ 2 := by nlinarith
          linarith
        · have hti : t (i + 1) ≤ t 1 := s.anti.antitone (Nat.succ_le_succ (Nat.zero_le i))
          have hx : t 1 < (1 - L) * s0 + L * t 1 := by
            have : t 1 < s0 := by dsimp [s0]; nlinarith
            have : 0 < 1 - L := by linarith
            nlinarith
          linarith
  · rintro rfl
    refine ⟨fun _ => 0, ?_⟩
    intro p q hpX hqX _ a hlo hhi
    have ha : 0 ≤ a := by linarith
    have hb : 0 ≤ 1 - a := by linarith
    have hpP : p.1 ^ 2 ≤ p.2 := by
      rcases hpX.2 with h1 | ⟨i, hxi, hyi⟩
      · exact h1
      · have : p.1 ^ 2 ≤ (t i) ^ 2 := pow_le_pow_left₀ hpX.1.1 hxi 2
        linarith
    have hqP : q.1 ^ 2 ≤ q.2 := by
      rcases hqX.2 with h1 | ⟨i, hxi, hyi⟩
      · exact h1
      · have : q.1 ^ 2 ≤ (t i) ^ 2 := pow_le_pow_left₀ hqX.1.1 hxi 2
        linarith
    refine ⟨⟨by nlinarith [hpX.1.1, hqX.1.1], ?_, by nlinarith [hpX.1.2.2.1, hqX.1.2.2.1], ?_⟩, Or.inl ?_⟩
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr hpX.1.2.1), mul_nonneg hb (sub_nonneg.mpr hqX.1.2.1)]
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr hpX.1.2.2.2), mul_nonneg hb (sub_nonneg.mpr hqX.1.2.2.2)]
    · have id : a * p.1 ^ 2 + (1 - a) * q.1 ^ 2 - (a * p.1 + (1 - a) * q.1) ^ 2 =
          a * (1 - a) * (p.1 - q.1) ^ 2 := by ring
      nlinarith [show 0 ≤ a * (1 - a) * (p.1 - q.1) ^ 2 by positivity]

lemma poly_ratio_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    (1 - (6 / 5 : ℝ) * r) ^ 2 * (1 + r ^ 2) ≤ (1 - r) ^ 2 := by
  have h1 : (1 - r) ^ 2 - (1 - (6 / 5 : ℝ) * r) ^ 2 * (1 + r ^ 2) =
      (r / 50) * (5 + 3 * (1 - 2 * r) + 3 * (1 - 2 * r) ^ 2 + 9 * (1 - 2 * r) ^ 3) := by ring
  have h2 : 0 ≤ 1 - 2 * r := by linarith
  have hpos : 0 ≤ (r / 50) * (5 + 3 * (1 - 2 * r) + 3 * (1 - 2 * r) ^ 2 + 9 * (1 - 2 * r) ^ 3) := by
    positivity
  linarith

theorem whole_succ_iff (s : Scale t) (hp : 0 < h) (hlt : h < 1) (hl : 1 / 2 ≤ L)
    (hu : L < 1) {k : ℕ} (hk : 0 < k) :
    WholePaint t h L (k + 1) ↔ Paint t h L k := by
  have hh : h ≤ 1 := hlt.le
  constructor
  · intro hw
    by_cases hL : h ≤ L
    · have hk1 := whole_to_tips s hp hh hw
      have hgt := (finite_iff s hp hh hl hu).mp ⟨k + 1, by omega, hk1⟩
      linarith
    · push Not at hL
      rw [windows s hp hh hl hu hk]
      intro n
      by_contra hbad
      push Not at hbad
      set m := n + k
      have hm_pos : 0 < m := by omega
      have htm : 0 < t m := s.pos m
      have htn : 0 < t n := s.pos n
      have hq_le : t m / t n ≤ 1 / 2 := by
        have h1 : m ≥ n + 1 := by omega
        have h2 : t m ≤ t (n + 1) := s.anti.antitone h1
        have h3 : 2 * t m ≤ t n := by linarith [s.half n]
        rw [div_le_iff₀ htn]
        linarith
      have htm_le_half : t m ≤ 1 / 2 := by
        have h1 : t m ≤ t 1 := s.anti.antitone hm_pos
        have h2 : 2 * t 1 ≤ 1 := by simpa [s.start] using s.half 0
        linarith
      set s0 : ℝ := (6 / 5 : ℝ) * t m
      have hs0_pos : 0 < s0 := by positivity
      have hs0_le1 : s0 ≤ 1 := by dsimp [s0]; linarith
      have huX : Inside t h s0 (s0 ^ 2) :=
        ⟨⟨hs0_pos.le, hs0_le1, sq_nonneg _, by nlinarith⟩, Or.inl le_rfl⟩
      rcases hw with ⟨f, hf⟩
      let pts : Fin (k + 2) → ℝ × ℝ := fun idx =>
        if hidx : idx.val ≤ k then (t (n + idx.val), h * (t (n + idx.val)) ^ 2)
        else (s0, s0 ^ 2)
      have hinj : Function.Injective (fun idx : Fin (k + 2) => f (pts idx)) := by
        intro a b hab
        by_contra hne
        have aux_pair : ∀ x y : Fin (k + 2), x.val < y.val → f (pts x) = f (pts y) → False := by
          intro x y hxy hcol
          by_cases hyk : y.val ≤ k
          · have hxk : x.val ≤ k := by omega
            have hi : n + x.val < n + y.val := by omega
            have hpts_x : pts x = (t (n + x.val), h * (t (n + x.val)) ^ 2) := by simp [pts, hxk]
            have hpts_y : pts y = (t (n + y.val), h * (t (n + y.val)) ^ 2) := by simp [pts, hyk]
            rw [hpts_x, hpts_y] at hcol
            have hband : Band t h L (n + x.val) (n + y.val) := fun w hw1 hw2 =>
              hf _ _ (s.tip_inside hp hh _) (s.tip_inside hp hh _) hcol w hw1 hw2
            have hle0 := (band_iff s hp hh hl hu hi).mp hband
            have hrat : t m / t n ≤ t (n + y.val) / t (n + x.val) := by
              rw [div_le_div_iff₀ htn (s.pos _)]
              exact mul_le_mul (s.anti.antitone (by omega : n + y.val ≤ m))
                (s.anti.antitone (by omega : n ≤ n + x.val)) (s.pos _).le (s.pos _).le
            have hmono := gap_mono hh (by linarith) hu.le
              (div_nonneg htm.le htn.le) hrat ((div_le_one (s.pos _)).mpr (s.anti hi).le)
            linarith
          · have hy_eq : y.val = k + 1 := by omega
            have hxk : x.val ≤ k := by omega
            set j := n + x.val
            have hpts_x : pts x = (t j, h * (t j) ^ 2) := by simp [pts, hxk, j]
            have hpts_y : pts y = (s0, s0 ^ 2) := by simp [pts, hyk]
            rw [hpts_x, hpts_y] at hcol
            have hmix := hf (s0, s0 ^ 2) (t j, h * (t j) ^ 2) huX (s.tip_inside hp hh j)
              hcol.symm (1 - L) le_rfl (by linarith)
            have hmix' : Inside t h ((1 - L) * s0 + L * t j)
                ((1 - L) * s0 ^ 2 + L * (h * (t j) ^ 2)) := by
              simpa [sub_sub_cancel] using hmix
            by_cases hjm : j = m
            · rw [hjm] at hmix'
              rcases hmix'.2 with hpar | ⟨i, hxi, hyi⟩
              · have hpar_eq : ((1 - L) * s0 + L * t m) ^ 2 - ((1 - L) * s0 ^ 2 + L * (h * (t m) ^ 2)) =
                    L * ((1 - h) - (1 - L) / 25) * (t m) ^ 2 := by
                  dsimp [s0]; ring
                set q := t m / t n
                have hq0 : 0 < q := div_pos htm htn
                have hq_id : (1 - h) * (L + (1 - L) * q ^ 2) - L * (1 - L) * (1 - q) ^ 2 = gap h L q := by
                  unfold gap; ring
                have hgap_pos : 0 < (1 - h) * (L + (1 - L) * q ^ 2) - L * (1 - L) * (1 - q) ^ 2 := by
                  rw [hq_id]; exact hbad
                have hden : L + (1 - L) * q ^ 2 ≤ (5 / 4) * L := by nlinarith
                have hnum : (1 / 4) * (L * (1 - L)) ≤ L * (1 - L) * (1 - q) ^ 2 := by
                  have : (1 / 4 : ℝ) ≤ (1 - q) ^ 2 := by nlinarith
                  have : 0 ≤ L * (1 - L) := by nlinarith
                  nlinarith
                have h1h : (1 - L) / 5 < 1 - h := by
                  have hmul : (1 / 4) * (L * (1 - L)) < (1 - h) * ((5 / 4) * L) := by nlinarith
                  nlinarith
                have hpos : 0 < L * ((1 - h) - (1 - L) / 25) * (t m) ^ 2 := by
                  have : 0 < (1 - h) - (1 - L) / 25 := by linarith
                  have : 0 < L := by linarith
                  positivity
                linarith
              · rcases le_or_gt m i with hmi | him
                · have hti : t i ≤ t m := s.anti.antitone hmi
                  have hx : t m < (1 - L) * s0 + L * t m := by
                    have : t m < s0 := by dsimp [s0]; linarith
                    have : 0 < 1 - L := by linarith
                    nlinarith
                  linarith
                · have hi_le : i ≤ m - 1 := by omega
                  have hti_ge : 2 * t m ≤ t i := by
                    have h1 : t (m - 1) ≤ t i := s.anti.antitone hi_le
                    have h2 : m - 1 + 1 = m := by omega
                    have h3 := s.half (m - 1)
                    rw [h2] at h3
                    linarith
                  have hy_hi : 4 * h * (t m) ^ 2 ≤ h * (t i) ^ 2 := by
                    have hsq : 4 * (t m) ^ 2 ≤ (t i) ^ 2 := by nlinarith
                    nlinarith
                  have hy_lo : (1 - L) * s0 ^ 2 + L * (h * (t m) ^ 2) < 4 * h * (t m) ^ 2 := by
                    have hs0_sq : s0 ^ 2 = (36 / 25 : ℝ) * (t m) ^ 2 := by dsimp [s0]; ring
                    rw [hs0_sq]
                    have h1L : (1 - L) * ((36 / 25 : ℝ) * (t m) ^ 2) ≤ (1 / 2) * ((36 / 25 : ℝ) * (t m) ^ 2) := by
                      nlinarith
                    have hLh : L * (h * (t m) ^ 2) ≤ h * (t m) ^ 2 := by nlinarith
                    have htm_sq : 0 < (t m) ^ 2 := sq_pos_of_pos htm
                    nlinarith
                  linarith
            · have hlt_jm : j < m := by omega
              have htj : 0 < t j := s.pos j
              have h2tm : 2 * t m ≤ t j := by
                have h1 : t m ≤ t (j + 1) := s.anti.antitone (by omega : j + 1 ≤ m)
                linarith [s.half j]
              rcases hmix'.2 with hpar | ⟨i, hxi, hyi⟩
              · set r := t m / t j
                have hr0 : 0 < r := div_pos htm htj
                have hr_half : r ≤ 1 / 2 := (div_le_iff₀ htj).mpr (by linarith)
                have hqr : t m / t n ≤ r := by
                  rw [div_le_div_iff₀ htn htj]
                  exact mul_le_mul_of_nonneg_left (s.anti.antitone (by omega : n ≤ j)) htm.le
                have hgap_r : 0 < gap h L r :=
                  lt_of_lt_of_le hbad (gap_mono hh (by linarith) hu.le
                    (div_nonneg htm.le htn.le) hqr (by linarith))
                have hr_id : (1 - h) * (L + (1 - L) * r ^ 2) - L * (1 - L) * (1 - r) ^ 2 = gap h L r := by
                  unfold gap; ring
                have hgap_r' : L * (1 - L) * (1 - r) ^ 2 < (1 - h) * (L + (1 - L) * r ^ 2) := by
                  linarith
                have hpoly := poly_ratio_pos hr0.le hr_half
                have hden : L + (1 - L) * r ^ 2 ≤ L * (1 + r ^ 2) := by nlinarith
                have hden_pos : 0 < L + (1 - L) * r ^ 2 := by positivity
                have h1L_pos : 0 < 1 - L := by linarith
                have hL_pos : 0 < L := by linarith
                have hstep1 : (1 - L) * (1 - (6 / 5 : ℝ) * r) ^ 2 * (L + (1 - L) * r ^ 2) ≤
                    (1 - L) * (1 - (6 / 5 : ℝ) * r) ^ 2 * (L * (1 + r ^ 2)) :=
                  mul_le_mul_of_nonneg_left hden (by positivity)
                have hstep2 : (1 - L) * (1 - (6 / 5 : ℝ) * r) ^ 2 * (L * (1 + r ^ 2)) ≤
                    L * (1 - L) * (1 - r) ^ 2 := by
                  have : (1 - L) * L * ((1 - (6 / 5 : ℝ) * r) ^ 2 * (1 + r ^ 2)) ≤
                      (1 - L) * L * (1 - r) ^ 2 :=
                    mul_le_mul_of_nonneg_left hpoly (by positivity)
                  linarith
                have hstrict : (1 - L) * (1 - (6 / 5 : ℝ) * r) ^ 2 < 1 - h := by
                  nlinarith
                have hpar_eq : ((1 - L) * s0 + L * t j) ^ 2 - ((1 - L) * s0 ^ 2 + L * (h * (t j) ^ 2)) =
                    L * ((1 - h) - (1 - L) * (1 - (6 / 5 : ℝ) * r) ^ 2) * (t j) ^ 2 := by
                  have hs0_eq : s0 = (6 / 5 : ℝ) * r * t j := by
                    dsimp [s0, r]; field_simp
                  rw [hs0_eq]; ring
                have hpos : 0 < L * ((1 - h) - (1 - L) * (1 - (6 / 5 : ℝ) * r) ^ 2) * (t j) ^ 2 := by
                  have : 0 < (1 - h) - (1 - L) * (1 - (6 / 5 : ℝ) * r) ^ 2 := by linarith
                  positivity
                linarith
              · rcases le_or_gt i j with hij | hji
                · have hti : t j ≤ t i := s.anti.antitone hij
                  have hs0_le : s0 ≤ (3 / 5 : ℝ) * t j := by dsimp [s0]; linarith
                  have hs0_sq : s0 ^ 2 < h * (t j) ^ 2 := by
                    have hsq1 : s0 ^ 2 ≤ (9 / 25 : ℝ) * (t j) ^ 2 := by nlinarith
                    have htj_sq : 0 < (t j) ^ 2 := sq_pos_of_pos htj
                    nlinarith
                  have hy_lt : (1 - L) * s0 ^ 2 + L * (h * (t j) ^ 2) < h * (t j) ^ 2 := by
                    have : 0 < 1 - L := by linarith
                    nlinarith
                  have hti_sq : h * (t j) ^ 2 ≤ h * (t i) ^ 2 :=
                    mul_le_mul_of_nonneg_left (by nlinarith) hp.le
                  linarith
                · have hti : t i ≤ t (j + 1) := s.anti.antitone hji
                  have hx_gt : t (j + 1) < (1 - L) * s0 + L * t j := by
                    have : 2 * t (j + 1) ≤ t j := s.half j
                    have : 0 < (1 - L) * s0 := by
                      have : 0 < 1 - L := by linarith
                      positivity
                    nlinarith
                  linarith
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
        · exact (aux_pair a b hlt' hab).elim
        · exact (aux_pair b a hgt' hab.symm).elim
      have hcard := Fintype.card_le_of_injective _ hinj
      simp at hcard
  · exact tips_to_whole_succ s hp hh hl hu

theorem whole_finite_iff (s : Scale t) (hp : 0 < h) (hlt : h < 1) (hl : 1 / 2 ≤ L)
    (hu : L < 1) : (∃ c, 0 < c ∧ WholePaint t h L c) ↔ L < h := by
  constructor
  · rintro ⟨c, hc, hw⟩
    exact (finite_iff s hp hlt.le hl hu).mp ⟨c, hc, whole_to_tips s hp hlt.le hw⟩
  · intro hLh
    obtain ⟨k, hk, ht⟩ := (finite_iff s hp hlt.le hl hu).mpr hLh
    exact ⟨k + 1, by omega, (whole_succ_iff s hp hlt hl hu hk).mpr ht⟩

/-! ### Part B (NEW): Mixed-Integer Convex Non-Representability Theorem -/

def MICPRepresentable (t : ℕ → ℝ) (h : ℝ) (d : ℕ) : Prop :=
  ∃ C : Set ((ℝ × ℝ) × (Fin d → ℝ)),
    (∀ u v, u ∈ C → v ∈ C → ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      ((a * u.1.1 + (1 - a) * v.1.1, a * u.1.2 + (1 - a) * v.1.2),
        fun r => a * u.2 r + (1 - a) * v.2 r) ∈ C) ∧
    (∀ x y : ℝ, Inside t h x y ↔ ∃ z : Fin d → ℤ, ((x, y), fun r => (z r : ℝ)) ∈ C)

theorem no_micp_representation (s : Scale t) (hp : 0 < h) (hlt : h < 1) (d : ℕ) :
    ¬ MICPRepresentable t h d := by
  classical
  rintro ⟨C, hconv, hrep⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - h))
  have hm_ge2 : 2 ≤ m := by
    have h1 : 1 < 1 / (1 - h) := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    have h2 : (1 : ℝ) < (m : ℝ) := h1.trans hm
    have h3 : 1 < m := by exact_mod_cast h2
    omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set L : ℝ := 1 - 1 / (m : ℝ)
  have hL_ge : 1 / 2 ≤ L := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
    have : 1 / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  have hL_lt : L < 1 := by
    have : 0 < 1 / (m : ℝ) := by positivity
    linarith
  have hh_le_L : h ≤ L := by
    have h1 : 1 < (m : ℝ) * (1 - h) := (div_lt_iff₀ (by linarith)).mp hm
    have h2 : 1 / (m : ℝ) < 1 - h := (div_lt_iff₀' hm_pos).mpr (by linarith)
    linarith
  have wit : ∀ i : ℕ, ∃ z : Fin d → ℤ, ((t i, h * (t i) ^ 2), fun r => (z r : ℝ)) ∈ C :=
    fun i => (hrep (t i) (h * (t i) ^ 2)).mp (s.tip_inside hp hlt.le i)
  let Z : ℕ → Fin d → ℤ := fun i => Classical.choose (wit i)
  have hZ : ∀ i : ℕ, ((t i, h * (t i) ^ 2), fun r => (Z i r : ℝ)) ∈ C :=
    fun i => Classical.choose_spec (wit i)
  have : NeZero m := ⟨by omega⟩
  let colZ : ℕ → (Fin d → ZMod m) := fun i r => (Z i r : ZMod m)
  let e := Fintype.equivFin (Fin d → ZMod m)
  let K := Fintype.card (Fin d → ZMod m)
  have hK_pos : 0 < K := Fintype.card_pos
  have hpaint : Paint t h L K := by
    refine ⟨fun i => e (colZ i), ?_⟩
    intro i j hij heq
    have hcol : colZ i = colZ j := e.injective heq
    have hdiv : ∀ r : Fin d, ((m : ℤ) ∣ (Z j r - Z i r)) := by
      intro r
      have hr : (Z i r : ZMod m) = (Z j r : ZMod m) := congrFun hcol r
      have hsub : ((Z j r - Z i r : ℤ) : ZMod m) = 0 := by
        push_cast; exact sub_eq_zero.mpr hr.symm
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hsub
    let zmid : Fin d → ℤ := fun r => Z i r + (Z j r - Z i r) / (m : ℤ)
    have hmid_real : ∀ r : Fin d, (zmid r : ℝ) = L * (Z i r : ℝ) + (1 - L) * (Z j r : ℝ) := by
      intro r
      obtain ⟨q, hq⟩ := hdiv r
      have hdiv_eq : (Z j r - Z i r) / (m : ℤ) = q := by
        rw [hq, mul_comm, Int.mul_ediv_cancel _ (by omega : (m : ℤ) ≠ 0)]
      have hq_real : (Z j r : ℝ) - (Z i r : ℝ) = (m : ℝ) * (q : ℝ) := by exact_mod_cast hq
      have hz_eq : (zmid r : ℝ) = (Z i r : ℝ) + (q : ℝ) := by
        dsimp [zmid]; rw [hdiv_eq]; push_cast; ring
      rw [hz_eq]
      dsimp [L]
      field_simp [hm_pos.ne']
      linarith
    have hC := hconv _ _ (hZ i) (hZ j) L (by linarith) hL_lt.le
    have hC' : ((L * t i + (1 - L) * t j, L * (h * (t i) ^ 2) + (1 - L) * (h * (t j) ^ 2)),
        fun r => (zmid r : ℝ)) ∈ C := by
      convert hC using 2
      funext r
      exact hmid_real r
    have hpt : Inside t h (L * t i + (1 - L) * t j)
        (L * (h * (t i) ^ 2) + (1 - L) * (h * (t j) ^ 2)) :=
      (hrep _ _).mpr ⟨zmid, hC'⟩
    exact single_weight_implies_band s hp hlt.le hL_ge hL_lt hij hpt
  have hgt := (finite_iff s hp hlt.le hL_ge hL_lt).mp ⟨K, hK_pos, hpaint⟩
  linarith

end Stair

namespace Stair
namespace Pell
def seq : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | n + 1 => (3 * (seq n).1 + 2 * (seq n).2, 4 * (seq n).1 + 3 * (seq n).2)

def b (n : ℕ) := 5 * (seq (2 * n)).2 + 4
noncomputable def t (n : ℕ) := 9 / b n

lemma recB (i : ℕ) : b (i + 2) = 34 * b (i + 1) - b i - 128 := by
  unfold b
  rw [show 2 * (i + 2) = 2 * i + 4 by omega, show 2 * (i + 1) = 2 * i + 2 by omega]
  simp only [seq]
  ring

lemma grow (i : ℕ) : 9 ≤ b i ∧ 2 * b i ≤ b (i + 1) ∧ 209 ≤ b (i + 1) := by
  induction i with
  | zero => norm_num [b, seq]
  | succ i ih =>
    rw [recB]
    exact ⟨by linarith, by linarith, by linarith⟩

lemma bp (i : ℕ) : 0 < b i := by linarith [(grow i).1]

lemma det (i : ℕ) : b (i + 1) ^ 2 ≤ b i * b (i + 2) := by
  induction i with
  | zero => norm_num [b, seq]
  | succ i ih =>
    have e : b (i + 1) * b (i + 1 + 2) - b (i + 1 + 1) ^ 2 =
        b i * b (i + 2) - b (i + 1) ^ 2 + 128 * (b (i + 2) - b (i + 1)) := by
      rw [recB (i + 1), show i + 1 + 1 = i + 2 from rfl, recB i]
      ring
    linarith only [ih, e, (grow (i + 1)).2.1, bp (i + 1)]

lemma scale : Scale t where
  start := by norm_num [t, b, seq]
  pos i := div_pos (by norm_num) (bp _)
  half i := by
    unfold t
    rw [← mul_div_assoc, div_le_div_iff₀ (bp _) (bp _)]
    linarith [(grow i).2.1]

lemma ratio : Antitone (fun i => t (i + 1) / t i) := by
  have r (i : ℕ) : t (i + 1) / t i = b i / b (i + 1) := by
    have hi := bp i
    have hj := bp (i + 1)
    unfold t
    field_simp
  apply antitone_nat_of_succ_le
  intro i
  rw [r, r, div_le_div_iff₀ (bp _) (bp _)]
  simpa only [pow_two] using det i

lemma sub (i j : ℕ) : t (i + j) ≤ t i * t j := by
  induction j with
  | zero => simp [scale.start]
  | succ j ih =>
    have a : t (i + j + 1) / t (i + j) ≤ t (j + 1) / t j := ratio (by omega : j ≤ i + j)
    have e := (div_le_div_iff₀ (scale.pos _) (scale.pos _)).mp a
    have z := mul_le_mul_of_nonneg_left ih (scale.pos (j + 1)).le
    apply le_of_mul_le_mul_right _ (scale.pos j)
    rw [← Nat.add_assoc]
    exact (e.trans z).trans (by apply le_of_eq; ring)

theorem exact_test {h L : ℝ} {k : ℕ} (hp : 0 < h) (hh : h ≤ 1)
    (hl : 1 / 2 ≤ L) (hu : L < 1) (hk : 0 < k) :
    Paint t h L k ↔ (L * b k + (1 - L) * 9) ^ 2 ≤ h * (L * (b k) ^ 2 + (1 - L) * 81) := by
  rw [cutoff scale sub hp hh hl hu hk]
  have eq := gap_id (h := h) (a := L) (y := 9) (bp k)
  unfold t
  constructor
  · intro z
    have a := mul_nonpos_of_nonpos_of_nonneg z (sq_nonneg (b k))
    linarith only [eq, a]
  · intro z
    apply nonpos_of_mul_nonpos_left _ (sq_pos_of_pos (bp k))
    linarith only [eq, z]

theorem whole_exact_test {h L : ℝ} {k : ℕ} (hp : 0 < h) (hlt : h < 1)
    (hl : 1 / 2 ≤ L) (hu : L < 1) (hk : 0 < k) :
    WholePaint t h L (k + 1) ↔
      (L * b k + (1 - L) * 9) ^ 2 ≤ h * (L * (b k) ^ 2 + (1 - L) * 81) := by
  rw [whole_succ_iff scale hp hlt hl hu hk, exact_test hp hlt.le hl hu hk]

theorem whole_chromatic_examples :
    (WholePaint t (5 / 8) (1 / 2) 2 ∧ ¬ WholePaint t (5 / 8) (1 / 2) 1) ∧
    (WholePaint t (53 / 100) (1 / 2) 3 ∧ ¬ WholePaint t (53 / 100) (1 / 2) 2) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [whole_exact_test (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)]
    norm_num [b, seq]
  · rw [whole_one_iff scale (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [whole_exact_test (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)]
    norm_num [b, seq]
  · rw [whole_exact_test (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)]
    norm_num [b, seq]

end Pell
end Stair

/-! ### Part C (NEW): Asymptotic Ray Closure & Farkas Sharpness in Paths -/

namespace Paths
variable {X A : Type*}

def walk (step : A → X → X) (x : X) (w : List A) : X :=
  w.foldl (fun y a => step a y) x

def Always (step : A → X → X) (safe : X → Prop) (x : X) :=
  ∀ w, safe (walk step x w)

def Through (step : A → X → X) (safe : X → Prop) (D : ℕ) (x : X) :=
  ∀ w : List A, w.length ≤ D → safe (walk step x w)

lemma walk_append (step : A → X → X) (x : X) (w₁ w₂ : List A) :
    walk step x (w₁ ++ w₂) = walk step (walk step x w₁) w₂ := by
  unfold walk
  exact List.foldl_append

lemma always_step {step : A → X → X} {safe : X → Prop} {x : X}
    (hx : Always step safe x) (a : A) : Always step safe (step a x) := by
  intro w
  exact hx (a :: w)

lemma always_walk {step : A → X → X} {safe : X → Prop} {x : X}
    (hx : Always step safe x) (w : List A) : Always step safe (walk step x w) := by
  intro w'
  rw [← walk_append]
  exact hx (w ++ w')

theorem induction_bound {step : A → X → X} {safe inv : X → Prop}
    (out : ∀ x, inv x → safe x)
    (next : ∀ a x, inv x → inv (step a x)) {x : X} (hx : inv x) :
    Always step safe x := by
  intro w
  induction w generalizing x with
  | nil => exact out _ hx
  | cons a u ih => exact ih (next a x hx)

theorem exact_test {step : A → X → X} {safe inv : X → Prop} {D : ℕ}
    (out : ∀ x, inv x → safe x)
    (next : ∀ a x, inv x → inv (step a x))
    (cover : ∀ x, Through step safe D x → inv x) (x : X) :
    (Always step safe x ↔ inv x) ∧ (Always step safe x ↔ Through step safe D x) := by
  have small : Always step safe x → Through step safe D x := fun h w _ => h w
  have full := fun h => induction_bound out next (x := x) h
  exact ⟨⟨fun h => cover x (small h), full⟩, ⟨small, fun h => full (cover x h)⟩⟩

theorem exact_test_with_rays {step : A → X → X} {safe inv : X → Prop}
    (out : ∀ x, inv x → safe x)
    (next : ∀ a x, inv x → inv (step a x))
    (nec : ∀ x, Always step safe x → inv x) (x : X) :
    Always step safe x ↔ inv x :=
  ⟨nec x, induction_bound out next⟩

def repeatWalk (step : A → X → X) (w : List A) : ℕ → X → X
  | 0, x => x
  | n + 1, x => repeatWalk step w n (walk step x w)

lemma always_repeatWalk {step : A → X → X} {safe : X → Prop} (w : List A) :
    ∀ n x, Always step safe x → Always step safe (repeatWalk step w n x)
  | 0, _, hx => hx
  | n + 1, x, hx => always_repeatWalk w n (walk step x w) (always_walk hx w)

theorem jordan_ray_necessary {step : A → X → X} {safe : X → Prop}
    {u r : X → ℝ} (w : List A)
    (hu : ∀ x, Always step safe x → 0 ≤ u x)
    (hstep_u : ∀ x, u (walk step x w) = u x + r x)
    (hstep_r : ∀ x, r (walk step x w) = r x)
    {x : X} (hx : Always step safe x) : 0 ≤ r x := by
  have hiter : ∀ n : ℕ, u (repeatWalk step w n x) = u x + (n : ℝ) * r x ∧
      r (repeatWalk step w n x) = r x := by
    intro n
    induction n generalizing x with
    | zero => simp [repeatWalk]
    | succ n ih =>
      have ih' := ih (x := walk step x w) (always_walk hx w)
      rw [repeatWalk, ih'.1, ih'.2, hstep_u, hstep_r]
      push_cast
      exact ⟨by ring, rfl⟩
  by_contra hneg
  push Not at hneg
  obtain ⟨n, hn⟩ := exists_nat_gt (u x / (-r x))
  have hmul : u x < (n : ℝ) * (-r x) := (div_lt_iff₀ (by linarith)).mp hn
  have hnonneg := hu (repeatWalk step w n x) (always_repeatWalk w n x hx)
  rw [(hiter n).1] at hnonneg
  linarith

theorem dominant_eigenray_necessary {step : A → X → X} {safe : X → Prop}
    {u r e : X → ℝ} {lam mu : ℝ} (w : List A)
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu : mu < lam)
    (hu : ∀ x, Always step safe x → 0 ≤ u x)
    (hdec : ∀ x, u x = r x + e x)
    (hstep_r : ∀ x, r (walk step x w) = lam * r x)
    (hstep_e : ∀ x, |e (walk step x w)| ≤ mu * |e x|)
    {x : X} (hx : Always step safe x) : 0 ≤ r x := by
  have hiter : ∀ n : ℕ, r (repeatWalk step w n x) = lam ^ n * r x ∧
      |e (repeatWalk step w n x)| ≤ mu ^ n * |e x| := by
    intro n
    induction n generalizing x with
    | zero => simp [repeatWalk]
    | succ n ih =>
      have ih' := ih (x := walk step x w) (always_walk hx w)
      rw [repeatWalk, ih'.1, hstep_r]
      refine ⟨by ring, ?_⟩
      calc |e (repeatWalk step w n (walk step x w))|
          ≤ mu ^ n * |e (walk step x w)| := ih'.2
        _ ≤ mu ^ n * (mu * |e x|) := mul_le_mul_of_nonneg_left (hstep_e x) (by positivity)
        _ = mu ^ (n + 1) * |e x| := by ring
  by_contra hneg
  push Not at hneg
  have hratio_pos : 0 < (lam - mu) / lam := div_pos (by linarith) hlam
  obtain ⟨n, hn⟩ := exists_nat_gt (|e x| / ((-r x) * ((lam - mu) / lam)))
  have hbern : ∀ k : ℕ, (1 + (k : ℝ) * ((lam - mu) / lam)) * (mu / lam) ^ k ≤ 1 := by
    intro k
    have hq : 0 ≤ mu / lam := div_nonneg hmu0 hlam.le
    have h1q : 0 ≤ 1 - mu / lam := by
      have : mu / lam ≤ 1 := (div_le_one hlam).mpr hmu.le
      linarith
    have h_eq : (lam - mu) / lam = 1 - mu / lam := by field_simp
    rw [h_eq]
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      have hsub : (1 + ((k : ℝ) + 1) * (1 - mu / lam)) * (mu / lam) ≤
          1 + (k : ℝ) * (1 - mu / lam) := by
        nlinarith [sq_nonneg (1 - mu / lam)]
      calc (1 + ((k : ℝ) + 1) * (1 - mu / lam)) * (mu / lam) ^ (k + 1)
          = ((1 + ((k : ℝ) + 1) * (1 - mu / lam)) * (mu / lam)) * (mu / lam) ^ k := by ring
        _ ≤ (1 + (k : ℝ) * (1 - mu / lam)) * (mu / lam) ^ k :=
            mul_le_mul_of_nonneg_right hsub (by positivity)
        _ ≤ 1 := ih
  have hden_pos : 0 < 1 + (n : ℝ) * ((lam - mu) / lam) := by positivity
  have hpow_le : (mu / lam) ^ n ≤ 1 / (1 + (n : ℝ) * ((lam - mu) / lam)) := by
    rw [le_div_iff₀ hden_pos, mul_comm]
    exact hbern n
  have he_lt : |e x| * (mu / lam) ^ n < -r x := by
    have h1 : |e x| < (n : ℝ) * ((-r x) * ((lam - mu) / lam)) :=
      (div_lt_iff₀ (mul_pos (by linarith) hratio_pos)).mp hn
    have h2 : |e x| < (-r x) * (1 + (n : ℝ) * ((lam - mu) / lam)) := by nlinarith
    have h3 : |e x| / (1 + (n : ℝ) * ((lam - mu) / lam)) < -r x :=
      (div_lt_iff₀ hden_pos).mpr h2
    calc |e x| * (mu / lam) ^ n
        ≤ |e x| * (1 / (1 + (n : ℝ) * ((lam - mu) / lam))) :=
          mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
      _ = |e x| / (1 + (n : ℝ) * ((lam - mu) / lam)) := by ring
      _ < -r x := h3
  have hnonneg := hu (repeatWalk step w n x) (always_repeatWalk w n x hx)
  rw [hdec, (hiter n).1] at hnonneg
  have he_bound : e (repeatWalk step w n x) ≤ mu ^ n * |e x| :=
    (le_abs_self _).trans (hiter n).2
  have hlam_pow : 0 < lam ^ n := pow_pos hlam n
  have hmu_eq : mu ^ n * |e x| = lam ^ n * (|e x| * (mu / lam) ^ n) := by
    rw [div_pow]; field_simp [hlam_pow.ne']
  have hstrict : lam ^ n * (|e x| * (mu / lam) ^ n) < lam ^ n * (-r x) :=
    mul_lt_mul_of_pos_left he_lt hlam_pow
  linarith

end Paths

/-! ### Part D (NEW): Closed Ray Examples (Drift & ExpDrift) -/

namespace Drift
structure State where
  z0 : ℝ
  z1 : ℝ

inductive Op where
  | a0

def step : Op → State → State
  | .a0, x => ⟨x.z0 + x.z1, x.z1⟩

def safe (x : State) := 0 ≤ x.z0
def test (x : State) := 0 ≤ x.z0 ∧ 0 ≤ x.z1

theorem result (x : State) : Paths.Always step safe x ↔ test x := by
  apply Paths.exact_test_with_rays
  · intro y h; exact h.1
  · intro a y h
    cases a
    exact ⟨by dsimp [step]; linarith [h.1, h.2], h.2⟩
  · intro y hy
    refine ⟨?_, ?_⟩
    · simpa [safe, Paths.walk] using hy []
    · exact Paths.jordan_ray_necessary (u := fun z => z.z0) (r := fun z => z.z1) [.a0]
        (fun z hz => by simpa [safe, Paths.walk] using hz [])
        (fun z => by simp [Paths.walk, step])
        (fun z => by simp [Paths.walk, step])
        hy

theorem refute_million : ¬ Paths.Always step safe ⟨1000000, -1⟩ := by
  rw [result]
  norm_num [test]
end Drift

namespace ExpDrift
structure State where
  z0 : ℝ
  z1 : ℝ

inductive Op where
  | a0

def step : Op → State → State
  | .a0, x => ⟨2 * x.z0, x.z1⟩

def safe (x : State) := 0 ≤ x.z0 + x.z1
def test (x : State) := 0 ≤ x.z0 + x.z1 ∧ 0 ≤ x.z0

theorem result (x : State) : Paths.Always step safe x ↔ test x := by
  apply Paths.exact_test_with_rays
  · intro y h; exact h.1
  · intro a y h
    cases a
    exact ⟨by dsimp [step]; linarith [h.1, h.2], by dsimp [step]; linarith [h.2]⟩
  · intro y hy
    refine ⟨?_, ?_⟩
    · simpa [safe, Paths.walk] using hy []
    · exact Paths.dominant_eigenray_necessary
        (u := fun z => z.z0 + z.z1) (r := fun z => z.z0) (e := fun z => z.z1)
        (lam := 2) (mu := 1) [.a0]
        (by norm_num) (by norm_num) (by norm_num)
        (fun z hz => by simpa [safe, Paths.walk] using hz [])
        (fun z => rfl)
        (fun z => by simp [Paths.walk, step])
        (fun z => by simp [Paths.walk, step])
        hy

theorem no_uniform_depth (D : ℕ) :
    ∃ x : State, Paths.Through step safe D x ∧ ¬ Paths.Always step safe x := by
  refine ⟨⟨-1, (2 : ℝ) ^ D⟩, ?_, ?_⟩
  · intro w hw
    have hstep_gen : ∀ m : ℕ, ∀ v : List Op,
        Paths.walk step ⟨-((2 : ℝ) ^ m), (2 : ℝ) ^ D⟩ v =
          ⟨-((2 : ℝ) ^ (m + v.length)), (2 : ℝ) ^ D⟩ := by
      intro m v
      induction v generalizing m with
      | nil => simp [Paths.walk]
      | cons b rest ihr =>
        cases b
        change Paths.walk step (step .a0 ⟨-((2 : ℝ) ^ m), (2 : ℝ) ^ D⟩) rest = _
        have hs : step .a0 ⟨-((2 : ℝ) ^ m), (2 : ℝ) ^ D⟩ = ⟨-((2 : ℝ) ^ (m + 1)), (2 : ℝ) ^ D⟩ := by
          dsimp [step]; congr 1; ring
        rw [hs, ihr (m + 1)]
        congr 1; simp [Nat.add_comm, Nat.add_left_comm]
    have h0 := hstep_gen 0 w
    have heq : (⟨-((2 : ℝ) ^ 0), (2 : ℝ) ^ D⟩ : State) = ⟨-1, (2 : ℝ) ^ D⟩ := by
      simp
    rw [heq, zero_add] at h0
    rw [h0]
    dsimp [safe]
    have hpow : (2 : ℝ) ^ w.length ≤ (2 : ℝ) ^ D :=
      pow_le_pow_right₀ (by norm_num) hw
    linarith
  · rw [result]
    norm_num [test]
end ExpDrift

#print axioms Stair.band_iff
#print axioms Stair.windows
#print axioms Stair.cutoff
#print axioms Stair.finite_iff
#print axioms Stair.whole_one_iff
#print axioms Stair.whole_succ_iff
#print axioms Stair.whole_finite_iff
#print axioms Stair.no_micp_representation
#print axioms Stair.Pell.exact_test
#print axioms Stair.Pell.whole_exact_test
#print axioms Stair.Pell.whole_chromatic_examples
#print axioms Paths.exact_test
#print axioms Paths.exact_test_with_rays
#print axioms Paths.jordan_ray_necessary
#print axioms Paths.dominant_eigenray_necessary
#print axioms Drift.result
#print axioms Drift.refute_million
#print axioms ExpDrift.result
#print axioms ExpDrift.no_uniform_depth
