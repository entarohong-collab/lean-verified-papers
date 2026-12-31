/-
Q21Core.lean -- the two-dimensional part of the d = 3 negative answer to Question 21
(Averkov--Hojny--Schymura, arXiv 2105.12509).

* `phi_shift`        : periodic shear  phi(w + 4v) - phi(w) is affine in w.
* `Plane.global`     : the 7 tabulated affine functions are minorants of phi on all of Z^2
                       (finite box check + a quadratic bound outside the box).
* `shear_minorant`   : minorants move with the shear.
* `cert_contra`      : a certificate of `Q21Data` contradicts "all support points lie in a
                       height-1 band above an affine minorant".
* `localize`         : (manuscript lemmas 1 and 4, without the case analysis)
                       points of the band are pairwise at squared distance <= 12.
* `band_card_le`     : (manuscript lemma 1 + lemma 4) at most 3 points of I lie in a band.
-/
module

public import Mathlib
public import Q21Data

@[expose] public section


namespace Q21

/-! ### the lifting -/

lemma psi_nonneg (i j : ℤ) : 0 ≤ psi i j := by
  unfold psi; split_ifs <;> norm_num

lemma psi_le (i j : ℤ) : psi i j ≤ 20 := by
  unfold psi; split_ifs <;> norm_num

lemma phi_shift (x y a b : ℤ) :
    phi (x + 4 * a) (y + 4 * b) = phi x y + 8 * (20 * x * a - 9 * (x * b + y * a) + 20 * y * b)
      + 16 * (20 * a * a - 18 * a * b + 20 * b * b) := by
  unfold phi
  rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left]
  ring

lemma phi_ge_quad (x y : ℤ) : 20 * x * x - 18 * x * y + 20 * y * y ≤ phi x y := by
  unfold phi; linarith [psi_nonneg (x % 4) (y % 4)]

lemma phi_nonneg (x y : ℤ) : 0 ≤ phi x y := by
  have := phi_ge_quad x y
  nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]

lemma phi_real (x y : ℤ) :
    (phi x y : ℝ) = 20 * (x : ℝ) ^ 2 - 18 * (x : ℝ) * y + 20 * (y : ℝ) ^ 2 + (psi (x % 4) (y % 4) : ℝ) := by
  unfold phi; push_cast; ring

lemma psi_real_nonneg (i j : ℤ) : (0 : ℝ) ≤ (psi i j : ℝ) := by exact_mod_cast psi_nonneg i j

lemma psi_real_le (i j : ℤ) : (psi i j : ℝ) ≤ 20 := by exact_mod_cast psi_le i j

/-! ### affine minorants -/

lemma key_far (a b g K x y : ℤ)
    (hK : 20 * (20 * a + 9 * b) * (20 * a + 9 * b) - 18 * (20 * a + 9 * b) * (9 * a + 20 * b)
      + 20 * (9 * a + 20 * b) * (9 * a + 20 * b) + 638 * 638 * g ≤ 11 * K)
    (hfar : K ≤ (638 * x - (20 * a + 9 * b)) * (638 * x - (20 * a + 9 * b))
      + (638 * y - (9 * a + 20 * b)) * (638 * y - (9 * a + 20 * b))) :
    a * x + b * y + g ≤ 20 * x * x - 18 * x * y + 20 * y * y := by
  nlinarith [sq_nonneg ((638 * x - (20 * a + 9 * b)) - (638 * y - (9 * a + 20 * b)))]

lemma planesOK_mem {P : Plane} (hP : P ∈ planes) : P.boxOK = true ∧ P.farOK = true := by
  have h := planesOK_eq_true
  unfold planesOK at h
  rw [List.all_eq_true] at h
  simpa [Bool.and_eq_true] using h P hP

lemma Plane.global {P : Plane} (hP : P ∈ planes) (x y : ℤ) : P.a * x + P.b * y + P.g ≤ phi x y := by
  obtain ⟨hbox, hfar⟩ := planesOK_mem hP
  by_cases hin : P.x0 ≤ x ∧ x ≤ P.x1 ∧ P.y0 ≤ y ∧ y ≤ P.y1
  · obtain ⟨h1, h2, h3, h4⟩ := hin
    unfold Plane.boxOK at hbox
    rw [List.all_eq_true] at hbox
    have hi : (x - P.x0).toNat ∈ List.range (P.x1 - P.x0 + 1).toNat := by
      rw [List.mem_range]; omega
    have hb := hbox _ hi
    rw [List.all_eq_true] at hb
    have hj : (y - P.y0).toNat ∈ List.range (P.y1 - P.y0 + 1).toNat := by
      rw [List.mem_range]; omega
    have hc := hb _ hj
    have e1 : (((x - P.x0).toNat : ℕ) : ℤ) = x - P.x0 := Int.toNat_of_nonneg (by omega)
    have e2 : (((y - P.y0).toNat : ℕ) : ℤ) = y - P.y0 := Int.toNat_of_nonneg (by omega)
    rw [e1, e2] at hc
    simp only [decide_eq_true_eq] at hc
    simpa using hc
  · unfold Plane.farOK Plane.cx Plane.cy at hfar
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfar
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hK, ha1⟩, ha2⟩, hb1⟩, hb2⟩, hc1⟩, hc2⟩, hd1⟩, hd2⟩, hK0⟩ := hfar
    have hq := phi_ge_quad x y
    have hf : P.K ≤ (638 * x - (20 * P.a + 9 * P.b)) * (638 * x - (20 * P.a + 9 * P.b))
        + (638 * y - (9 * P.a + 20 * P.b)) * (638 * y - (9 * P.a + 20 * P.b)) := by
      have s1 := mul_self_nonneg (638 * x - (20 * P.a + 9 * P.b))
      have s2 := mul_self_nonneg (638 * y - (9 * P.a + 20 * P.b))
      rcases not_and_or.1 hin with h | h
      · have hx : x ≤ P.x0 - 1 := by omega
        nlinarith
      rcases not_and_or.1 h with h | h
      · have hx : P.x1 + 1 ≤ x := by omega
        nlinarith
      rcases not_and_or.1 h with h | h
      · have hy : y ≤ P.y0 - 1 := by omega
        nlinarith
      · have hy : P.y1 + 1 ≤ y := by omega
        nlinarith
    have := key_far P.a P.b P.g P.K x y hK hf
    linarith

/-- the shear of a minorant by `4 v` is again a minorant -/
lemma shear_minorant (a b g : ℤ) (hP : ∀ x y, a * x + b * y + g ≤ phi x y) (v1 v2 x y : ℤ) :
    (a + 8 * (20 * v1 - 9 * v2)) * x + (b + 8 * (-9 * v1 + 20 * v2)) * y
      + (g - 4 * (a * v1 + b * v2) - 16 * (20 * v1 * v1 - 18 * v1 * v2 + 20 * v2 * v2)) ≤ phi x y := by
  have h := phi_shift (x - 4 * v1) (y - 4 * v2) v1 v2
  rw [sub_add_cancel, sub_add_cancel] at h
  have h2 := hP (x - 4 * v1) (y - 4 * v2)
  nlinarith

lemma shear_at (a b g : ℤ) (p1 p2 v1 v2 : ℤ) (hp : a * p1 + b * p2 + g = phi p1 p2) :
    (a + 8 * (20 * v1 - 9 * v2)) * (p1 + 4 * v1) + (b + 8 * (-9 * v1 + 20 * v2)) * (p2 + 4 * v2)
      + (g - 4 * (a * v1 + b * v2) - 16 * (20 * v1 * v1 - 18 * v1 * v2 + 20 * v2 * v2))
      = phi (p1 + 4 * v1) (p2 + 4 * v2) := by
  rw [phi_shift, ← hp]; ring

/-! ### real weighted sums -/

/-- `Σ e.1 * F e` in the reals -/
noncomputable def rs (F : ℤ × ℤ × ℤ → ℝ) : List (ℤ × ℤ × ℤ) → ℝ
  | [] => 0
  | e :: l => (e.1 : ℝ) * F e + rs F l

lemma cast_wsumF (f : ℤ × ℤ × ℤ → ℤ) (l : List (ℤ × ℤ × ℤ)) :
    ((wsumF f l : ℤ) : ℝ) = rs (fun e => (f e : ℝ)) l := by
  induction l with
  | nil => simp [wsumF, rs]
  | cons e l ih => simp only [wsumF, rs]; push_cast; rw [ih]

lemma rs_lin (F X Y : ℤ × ℤ × ℤ → ℝ) (s1 s2 : ℝ) (l : List (ℤ × ℤ × ℤ)) :
    rs (fun e => F e - s1 * X e - s2 * Y e) l = rs F l - s1 * rs X l - s2 * rs Y l := by
  induction l with
  | nil => simp [rs]
  | cons e l ih => simp only [rs]; rw [ih]; ring

lemma rs_lt (F : ℤ × ℤ × ℤ → ℝ) (B : ℝ) (l : List (ℤ × ℤ × ℤ)) (hw : ∀ e ∈ l, 0 ≤ e.1)
    (hF : ∀ e ∈ l, F e < B) (hpos : 0 < rs (fun _ => 1) l) : rs F l < B * rs (fun _ => 1) l := by
  induction l with
  | nil => simp [rs] at hpos
  | cons e l ih =>
    simp only [rs] at hpos ⊢
    have he : (0 : ℝ) ≤ e.1 := by exact_mod_cast hw e (List.mem_cons_self ..)
    have hFe := hF e (List.mem_cons_self ..)
    have hw' : ∀ e ∈ l, 0 ≤ e.1 := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have hF' : ∀ e ∈ l, F e < B := fun x hx => hF x (List.mem_cons_of_mem _ hx)
    -- non-strict bound for the tail
    have hle : ∀ l' : List (ℤ × ℤ × ℤ), (∀ e ∈ l', 0 ≤ e.1) → (∀ e ∈ l', F e < B) →
        rs F l' ≤ B * rs (fun _ => 1) l' := by
      intro l' hw2 hF2
      induction l' with
      | nil => simp [rs]
      | cons x l' ih2 =>
        simp only [rs]
        have hx : (0 : ℝ) ≤ x.1 := by exact_mod_cast hw2 x (List.mem_cons_self ..)
        have hFx := hF2 x (List.mem_cons_self ..)
        have := ih2 (fun y hy => hw2 y (List.mem_cons_of_mem _ hy)) (fun y hy => hF2 y (List.mem_cons_of_mem _ hy))
        nlinarith
    rcases he.lt_or_eq with hlt | heq
    · have := hle l hw' hF'
      nlinarith
    · rw [← heq] at hpos ⊢
      have := ih hw' hF' (by linarith)
      linarith

lemma rs_ge (F : ℤ × ℤ × ℤ → ℝ) (B : ℝ) (l : List (ℤ × ℤ × ℤ)) (hw : ∀ e ∈ l, 0 ≤ e.1)
    (hF : ∀ e ∈ l, B ≤ F e) : B * rs (fun _ => 1) l ≤ rs F l := by
  induction l with
  | nil => simp [rs]
  | cons e l ih =>
    simp only [rs]
    have he : (0 : ℝ) ≤ e.1 := by exact_mod_cast hw e (List.mem_cons_self ..)
    have hFe := hF e (List.mem_cons_self ..)
    have := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) (fun x hx => hF x (List.mem_cons_of_mem _ hx))
    nlinarith

lemma wsumF_add_const (c : ℤ) (f : ℤ × ℤ × ℤ → ℤ) (l : List (ℤ × ℤ × ℤ)) :
    wsumF (fun e => c + f e) l = c * wsumF (fun _ => 1) l + wsumF f l := by
  induction l with
  | nil => simp [wsumF]
  | cons e l ih => simp only [wsumF]; rw [ih]; ring

lemma wsumF_phi_shift (r1 r2 v1 v2 : ℤ) (l : List (ℤ × ℤ × ℤ)) :
    wsumF (fun e => phi (r1 + 4 * v1 + e.2.1) (r2 + 4 * v2 + e.2.2)) l
      = wsumF (fun e => phi (r1 + e.2.1) (r2 + e.2.2)) l
        + 8 * ((20 * v1 - 9 * v2) * (r1 * wsumF (fun _ => 1) l + wsumF (fun e => e.2.1) l)
          + (-9 * v1 + 20 * v2) * (r2 * wsumF (fun _ => 1) l + wsumF (fun e => e.2.2) l))
        + 16 * (20 * v1 * v1 - 18 * v1 * v2 + 20 * v2 * v2) * wsumF (fun _ => 1) l := by
  induction l with
  | nil => simp [wsumF]
  | cons e l ih =>
    simp only [wsumF]
    rw [ih]
    have h := phi_shift (r1 + e.2.1) (r2 + e.2.2) v1 v2
    have e1 : r1 + 4 * v1 + e.2.1 = r1 + e.2.1 + 4 * v1 := by ring
    have e2 : r2 + 4 * v2 + e.2.2 = r2 + e.2.2 + 4 * v2 := by ring
    rw [e1, e2, h]
    ring

/-! ### certificates -/

/-- `g_s(w) = phi(w) - s . w` -/
noncomputable def gfun (s1 s2 : ℝ) (x y : ℤ) : ℝ := (phi x y : ℝ) - s1 * x - s2 * y

/-- `g_s` at the point `a + (e.2.1, e.2.2)` -/
noncomputable def gF (s1 s2 : ℝ) (a1 a2 : ℤ) (e : ℤ × ℤ × ℤ) : ℝ := gfun s1 s2 (a1 + e.2.1) (a2 + e.2.2)

lemma rs_gF (s1 s2 : ℝ) (a1 a2 : ℤ) (l : List (ℤ × ℤ × ℤ)) : rs (gF s1 s2 a1 a2) l =
    ((wsumF (fun e => phi (a1 + e.2.1) (a2 + e.2.2)) l : ℤ) : ℝ)
    - s1 * ((a1 : ℝ) * ((wsumF (fun _ => 1) l : ℤ) : ℝ) + ((wsumF (fun e => e.2.1) l : ℤ) : ℝ))
    - s2 * ((a2 : ℝ) * ((wsumF (fun _ => 1) l : ℤ) : ℝ) + ((wsumF (fun e => e.2.2) l : ℤ) : ℝ)) := by
  induction l with
  | nil => simp [rs, wsumF]
  | cons e l ih => simp only [rs, wsumF]; rw [ih]; simp only [gF, gfun]; push_cast; ring

lemma rs_one (l : List (ℤ × ℤ × ℤ)) : rs (fun _ => 1) l = ((wsumF (fun _ => 1) l : ℤ) : ℝ) := by
  induction l with
  | nil => simp [rs, wsumF]
  | cons e l ih => simp only [rs, wsumF]; rw [ih]; push_cast; ring

theorem cert_contra (s1 s2 G : ℝ) (a1 a2 : ℤ) (c : Cert)
    (hval : c.valid (a1 % 4) (a2 % 4) = true)
    (hm : ∀ e ∈ c.m, gfun s1 s2 (a1 + e.2.1) (a2 + e.2.2) - 1 < G)
    (ht : ∀ e ∈ c.t, G ≤ gfun s1 s2 (a1 + e.2.1) (a2 + e.2.2)) : False := by
  unfold Cert.valid at hval
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval
  obtain ⟨⟨⟨⟨⟨⟨⟨hwm, hwt⟩, hdm⟩, hdl⟩, hbx⟩, hby⟩, hgap⟩, -⟩ := hval
  have ha1 : a1 = a1 % 4 + 4 * (a1 / 4) := (Int.emod_add_mul_ediv a1 4).symm
  have ha2 : a2 = a2 % 4 + 4 * (a2 / 4) := (Int.emod_add_mul_ediv a2 4).symm
  -- the gap does not change under the shear `w -> w + 4 v`
  have hsh : wsumF (fun _ => 1) c.t * wsumF (fun e => phi (a1 + e.2.1) (a2 + e.2.2)) c.m
      - wsumF (fun _ => 1) c.m * wsumF (fun e => phi (a1 + e.2.1) (a2 + e.2.2)) c.t
      = wsumF (fun _ => 1) c.t * wsumF (fun e => phi (a1 % 4 + e.2.1) (a2 % 4 + e.2.2)) c.m
      - wsumF (fun _ => 1) c.m * wsumF (fun e => phi (a1 % 4 + e.2.1) (a2 % 4 + e.2.2)) c.t := by
    have hs1 := wsumF_phi_shift (a1 % 4) (a2 % 4) (a1 / 4) (a2 / 4) c.m
    have hs2 := wsumF_phi_shift (a1 % 4) (a2 % 4) (a1 / 4) (a2 / 4) c.t
    rw [← ha1, ← ha2] at hs1 hs2
    rw [hs1, hs2]
    linear_combination (8 * (20 * (a1 / 4) - 9 * (a2 / 4))) * hbx + (8 * (-9 * (a1 / 4) + 20 * (a2 / 4))) * hby
  have hgapZ : wsumF (fun _ => 1) c.m * wsumF (fun _ => 1) c.t ≤
      wsumF (fun _ => 1) c.t * wsumF (fun e => phi (a1 + e.2.1) (a2 + e.2.2)) c.m
      - wsumF (fun _ => 1) c.m * wsumF (fun e => phi (a1 + e.2.1) (a2 + e.2.2)) c.t := by
    rw [hsh]; exact hgap
  have hgapR : ((wsumF (fun _ => 1) c.m : ℤ) : ℝ) * ((wsumF (fun _ => 1) c.t : ℤ) : ℝ) ≤
      ((wsumF (fun _ => 1) c.t : ℤ) : ℝ) * ((wsumF (fun e => phi (a1 + e.2.1) (a2 + e.2.2)) c.m : ℤ) : ℝ)
      - ((wsumF (fun _ => 1) c.m : ℤ) : ℝ) * ((wsumF (fun e => phi (a1 + e.2.1) (a2 + e.2.2)) c.t : ℤ) : ℝ) := by
    exact_mod_cast hgapZ
  have hbxR : ((wsumF (fun _ => 1) c.t : ℤ) : ℝ) * ((wsumF (fun e => e.2.1) c.m : ℤ) : ℝ)
      = ((wsumF (fun _ => 1) c.m : ℤ) : ℝ) * ((wsumF (fun e => e.2.1) c.t : ℤ) : ℝ) := by
    exact_mod_cast hbx
  have hbyR : ((wsumF (fun _ => 1) c.t : ℤ) : ℝ) * ((wsumF (fun e => e.2.2) c.m : ℤ) : ℝ)
      = ((wsumF (fun _ => 1) c.m : ℤ) : ℝ) * ((wsumF (fun e => e.2.2) c.t : ℤ) : ℝ) := by
    exact_mod_cast hby
  have hdmR : (0 : ℝ) < ((wsumF (fun _ => 1) c.m : ℤ) : ℝ) := by exact_mod_cast hdm
  have hdlR : (0 : ℝ) < ((wsumF (fun _ => 1) c.t : ℤ) : ℝ) := by exact_mod_cast hdl
  have hA := rs_lt (gF s1 s2 a1 a2) (G + 1) c.m hwm
    (fun e he => by have := hm e he; unfold gF; linarith) (by rw [rs_one]; exact hdmR)
  have hB := rs_ge (gF s1 s2 a1 a2) G c.t hwt (fun e he => by unfold gF; exact ht e he)
  rw [rs_gF, rs_one] at hA hB
  generalize ((wsumF (fun _ => 1) c.m : ℤ) : ℝ) = DM at *
  generalize ((wsumF (fun _ => 1) c.t : ℤ) : ℝ) = DL at *
  generalize ((wsumF (fun e => e.2.1) c.m : ℤ) : ℝ) = Xm at *
  generalize ((wsumF (fun e => e.2.1) c.t : ℤ) : ℝ) = Xt at *
  generalize ((wsumF (fun e => e.2.2) c.m : ℤ) : ℝ) = Ym at *
  generalize ((wsumF (fun e => e.2.2) c.t : ℤ) : ℝ) = Yt at *
  generalize ((wsumF (fun e => phi (a1 + e.2.1) (a2 + e.2.2)) c.m : ℤ) : ℝ) = Fm at *
  generalize ((wsumF (fun e => phi (a1 + e.2.1) (a2 + e.2.2)) c.t : ℤ) : ℝ) = Ft at *
  have h1 := mul_lt_mul_of_pos_left hA hdlR
  have h2 := mul_le_mul_of_nonneg_left hB hdmR.le
  have h3 : s1 * (DL * Xm) = s1 * (DM * Xt) := by rw [hbxR]
  have h4 : s2 * (DL * Ym) = s2 * (DM * Yt) := by rw [hbyR]
  nlinarith [h1, h2, h3, h4, hgapR]

/-! ### the boxes -/

/-- `D = {0, ..., 4k-1}^2` -/
def Dset (k : ℕ) : Finset (ℤ × ℤ) := Finset.Icc 0 (4 * (k : ℤ) - 1) ×ˢ Finset.Icc 0 (4 * (k : ℤ) - 1)

/-- `I = {4, ..., 4k-5}^2` (points at distance >= 4 from the boundary) -/
def Iset (k : ℕ) : Finset (ℤ × ℤ) := Finset.Icc 4 (4 * (k : ℤ) - 5) ×ˢ Finset.Icc 4 (4 * (k : ℤ) - 5)

lemma mem_Dset {k : ℕ} {w : ℤ × ℤ} :
    w ∈ Dset k ↔ 0 ≤ w.1 ∧ w.1 ≤ 4 * (k : ℤ) - 1 ∧ 0 ≤ w.2 ∧ w.2 ≤ 4 * (k : ℤ) - 1 := by
  simp [Dset, Finset.mem_product, Finset.mem_Icc, and_assoc]

lemma mem_Iset {k : ℕ} {w : ℤ × ℤ} :
    w ∈ Iset k ↔ 4 ≤ w.1 ∧ w.1 ≤ 4 * (k : ℤ) - 5 ∧ 4 ≤ w.2 ∧ w.2 ≤ 4 * (k : ℤ) - 5 := by
  simp [Iset, Finset.mem_product, Finset.mem_Icc, and_assoc]

lemma mem_Dset' {k : ℕ} {a b : ℤ} :
    (a, b) ∈ Dset k ↔ 0 ≤ a ∧ a ≤ 4 * (k : ℤ) - 1 ∧ 0 ≤ b ∧ b ≤ 4 * (k : ℤ) - 1 := mem_Dset

lemma mem_Iset' {k : ℕ} {a b : ℤ} :
    (a, b) ∈ Iset k ↔ 4 ≤ a ∧ a ≤ 4 * (k : ℤ) - 5 ∧ 4 ≤ b ∧ b ≤ 4 * (k : ℤ) - 5 := mem_Iset

/-! ### localisation (manuscript lemma 1 first half and lemma 4) -/

lemma q_le_of_small (U1 U2 : ℝ) (h1 : U1 ^ 2 ≤ 1 / 4) (h2 : U2 ^ 2 ≤ 1 / 4) :
    20 * U1 ^ 2 - 18 * U1 * U2 + 20 * U2 ^ 2 ≤ 14.5 := by
  nlinarith [sq_nonneg (U1 + U2)]

lemma q_ge_eleven (U1 U2 : ℝ) : 11 * (U1 ^ 2 + U2 ^ 2) ≤ 20 * U1 ^ 2 - 18 * U1 * U2 + 20 * U2 ^ 2 := by
  nlinarith [sq_nonneg (U1 - U2)]

lemma sq_small (U c : ℝ) (h1 : -(1 / 2) ≤ c - U) (h2 : c - U ≤ 1 / 2) : (U - c) ^ 2 ≤ 1 / 4 := by
  nlinarith

lemma dist_bound (a b c : ℝ) : (a - b) ^ 2 ≤ 2 * (a - c) ^ 2 + 2 * (b - c) ^ 2 := by
  nlinarith [sq_nonneg (a + b - 2 * c)]

lemma gfun_center (s1 s2 : ℝ) (x y : ℤ) :
    gfun s1 s2 x y = 20 * ((x : ℝ) - (20 * s1 + 9 * s2) / 638) ^ 2
      - 18 * ((x : ℝ) - (20 * s1 + 9 * s2) / 638) * ((y : ℝ) - (9 * s1 + 20 * s2) / 638)
      + 20 * ((y : ℝ) - (9 * s1 + 20 * s2) / 638) ^ 2 + (psi (x % 4) (y % 4) : ℝ)
      - (20 * ((20 * s1 + 9 * s2) / 638) ^ 2
        - 18 * ((20 * s1 + 9 * s2) / 638) * ((9 * s1 + 20 * s2) / 638)
        + 20 * ((9 * s1 + 20 * s2) / 638) ^ 2) := by
  unfold gfun; rw [phi_real]; ring

theorem localize (k : ℕ) (s1 s2 : ℝ) (S : Finset (ℤ × ℤ)) (hSI : S ⊆ Iset k)
    (hband : ∀ w ∈ S, ∀ w' ∈ Dset k, gfun s1 s2 w.1 w.2 - 1 < gfun s1 s2 w'.1 w'.2) :
    ∀ u ∈ S, ∀ v ∈ S, (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 ≤ 12 := by
  intro u hu v hv
  obtain ⟨c1, hc1⟩ : ∃ c : ℝ, c = (20 * s1 + 9 * s2) / 638 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : ℝ, c = (9 * s1 + 20 * s2) / 638 := ⟨_, rfl⟩
  obtain ⟨qc, hqc⟩ : ∃ q : ℝ, q = 20 * c1 ^ 2 - 18 * c1 * c2 + 20 * c2 ^ 2 := ⟨_, rfl⟩
  -- gfun = q(w - c) + psi(w) - q(c)
  have hg : ∀ x y : ℤ, gfun s1 s2 x y = 20 * ((x : ℝ) - c1) ^ 2 - 18 * ((x : ℝ) - c1) * ((y : ℝ) - c2)
      + 20 * ((y : ℝ) - c2) ^ 2 + (psi (x % 4) (y % 4) : ℝ) - qc := by
    intro x y; rw [gfun_center, hqc, hc1, hc2]
  obtain ⟨x, y⟩ := u
  obtain ⟨hx1, hx2, hy1, hy2⟩ := mem_Iset'.1 (hSI hu)
  -- neighbours of u lie in D
  have hn1 : (x + 1, y) ∈ Dset k := mem_Dset'.2 ⟨by omega, by omega, by omega, by omega⟩
  have hn2 : (x - 1, y) ∈ Dset k := mem_Dset'.2 ⟨by omega, by omega, by omega, by omega⟩
  have hn3 : (x, y + 1) ∈ Dset k := mem_Dset'.2 ⟨by omega, by omega, by omega, by omega⟩
  have hn4 : (x, y - 1) ∈ Dset k := mem_Dset'.2 ⟨by omega, by omega, by omega, by omega⟩
  have b1 := hband _ hu _ hn1
  have b2 := hband _ hu _ hn2
  have b3 := hband _ hu _ hn3
  have b4 := hband _ hu _ hn4
  simp only at b1 b2 b3 b4
  rw [hg, hg] at b1 b2 b3 b4
  push_cast at b1 b2 b3 b4
  have p0 := psi_real_nonneg (x % 4) (y % 4)
  have p0' := psi_real_le (x % 4) (y % 4)
  have p1 := psi_real_nonneg ((x + 1) % 4) (y % 4)
  have p1' := psi_real_le ((x + 1) % 4) (y % 4)
  have p2 := psi_real_nonneg ((x - 1) % 4) (y % 4)
  have p2' := psi_real_le ((x - 1) % 4) (y % 4)
  have p3 := psi_real_nonneg (x % 4) ((y + 1) % 4)
  have p3' := psi_real_le (x % 4) ((y + 1) % 4)
  have p4 := psi_real_nonneg (x % 4) ((y - 1) % 4)
  have p4' := psi_real_le (x % 4) ((y - 1) % 4)
  -- |c - u| < 1.87 coordinatewise (from |40X - 18Y| < 41 and |18X - 40Y| < 41)
  have hcx1 : c1 - x < 1.87 := by linarith
  have hcx2 : x - c1 < 1.87 := by linarith
  have hcy1 : c2 - y < 1.87 := by linarith
  have hcy2 : y - c2 < 1.87 := by linarith
  -- the lattice point nearest to c lies in D
  obtain ⟨m1, hm1⟩ : ∃ m : ℤ, m = round c1 := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m : ℤ, m = round c2 := ⟨_, rfl⟩
  have hr1 := abs_sub_round c1
  have hr2 := abs_sub_round c2
  rw [← hm1] at hr1
  rw [← hm2] at hr2
  rw [abs_le] at hr1 hr2
  obtain ⟨hr1a, hr1b⟩ := hr1
  obtain ⟨hr2a, hr2b⟩ := hr2
  have hm1a : ((m1 - x : ℤ) : ℝ) < 3 := by push_cast; linarith
  have hm1b : ((x - m1 : ℤ) : ℝ) < 3 := by push_cast; linarith
  have hm2a : ((m2 - y : ℤ) : ℝ) < 3 := by push_cast; linarith
  have hm2b : ((y - m2 : ℤ) : ℝ) < 3 := by push_cast; linarith
  have i1 : m1 - x < 3 := by exact_mod_cast hm1a
  have i2 : x - m1 < 3 := by exact_mod_cast hm1b
  have i3 : m2 - y < 3 := by exact_mod_cast hm2a
  have i4 : y - m2 < 3 := by exact_mod_cast hm2b
  have hwc : (m1, m2) ∈ Dset k := mem_Dset'.2 ⟨by omega, by omega, by omega, by omega⟩
  -- value at the nearest point: q(w_c - c) <= 29 * (1/4 + 1/4)
  have hQc : gfun s1 s2 m1 m2 ≤ 34.5 - qc := by
    rw [hg]
    have := psi_real_le (m1 % 4) (m2 % 4)
    have := q_le_of_small ((m1 : ℝ) - c1) ((m2 : ℝ) - c2) (sq_small _ _ hr1a hr1b) (sq_small _ _ hr2a hr2b)
    linarith
  -- every band point is close to c
  have hclose : ∀ w ∈ S, 11 * (((w.1 : ℝ) - c1) ^ 2 + ((w.2 : ℝ) - c2) ^ 2) < 35.5 := by
    intro w hw
    have hb := hband w hw _ hwc
    simp only at hb
    have hb' : gfun s1 s2 w.1 w.2 < 35.5 - qc := by linarith
    rw [hg] at hb'
    have := psi_real_nonneg (w.1 % 4) (w.2 % 4)
    have := q_ge_eleven ((w.1 : ℝ) - c1) ((w.2 : ℝ) - c2)
    linarith
  have hu' := hclose _ hu
  have hv' := hclose v hv
  simp only at hu'
  have hR : (((x - v.1) ^ 2 + (y - v.2) ^ 2 : ℤ) : ℝ) < 13 := by
    push_cast
    have := dist_bound (x : ℝ) (v.1 : ℝ) c1
    have := dist_bound (y : ℝ) (v.2 : ℝ) c2
    linarith
  have : (x - v.1) ^ 2 + (y - v.2) ^ 2 < 13 := by exact_mod_cast hR
  simp only
  omega

/-! ### the band lemma (manuscript lemma 1 + lemma 4) -/

lemma checkAll_at {rx ry : ℕ} (hrx : rx < 4) (hry : ry < 4) :
    (certsAt rx ry).all (Cert.valid (rx : ℤ) (ry : ℤ)) = true ∧ pairOK rx ry = true ∧ quadOK rx ry = true := by
  have h := checkAll_eq_true
  unfold checkAll at h
  rw [List.all_eq_true] at h
  have h1 := h rx (List.mem_range.2 hrx)
  rw [List.all_eq_true] at h1
  have h2 := h1 ry (List.mem_range.2 hry)
  simp only [Bool.and_eq_true] at h2
  exact ⟨h2.1.1, h2.1.2, h2.2⟩

lemma res_cast (a : ℤ) : (((a % 4).toNat : ℕ) : ℤ) = a % 4 := Int.toNat_of_nonneg (Int.emod_nonneg a (by norm_num))

lemma res_lt (a : ℤ) : (a % 4).toNat < 4 := by omega

theorem band_card_le (k : ℕ) (s1 s2 : ℝ) (S : Finset (ℤ × ℤ)) (hSI : S ⊆ Iset k)
    (hband : ∀ w ∈ S, ∀ w' ∈ Dset k, gfun s1 s2 w.1 w.2 - 1 < gfun s1 s2 w'.1 w'.2) :
    S.card ≤ 3 := by
  by_contra hcard
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨w0, hw0⟩ := hne
  have hD : (Dset k).Nonempty := by
    obtain ⟨h1, h2, h3, h4⟩ := mem_Iset.1 (hSI hw0)
    exact ⟨w0, mem_Dset.2 ⟨by omega, by omega, by omega, by omega⟩⟩
  set G := (Dset k).inf' hD (fun w => gfun s1 s2 w.1 w.2) with hG
  have hSG : ∀ w ∈ S, gfun s1 s2 w.1 w.2 - 1 < G :=
    fun w hw => (Finset.lt_inf'_iff hD).2 (fun w' hw' => hband w hw w' hw')
  have hGD : ∀ w' ∈ Dset k, G ≤ gfun s1 s2 w'.1 w'.2 := fun w' hw' => Finset.inf'_le _ hw'
  have hloc := localize k s1 s2 S hSI hband
  -- any certificate whose support lies in S gives a contradiction
  have key : ∀ (a : ℤ × ℤ) (c : Cert), c ∈ certsAt (a.1 % 4).toNat (a.2 % 4).toNat →
      (∀ e ∈ c.m, (a.1 + e.2.1, a.2 + e.2.2) ∈ S) → False := by
    intro a c hc hsupp
    obtain ⟨hall, -, -⟩ := checkAll_at (res_lt a.1) (res_lt a.2)
    rw [List.all_eq_true] at hall
    have hv := hall c hc
    rw [res_cast, res_cast] at hv
    have hv2 := hv
    unfold Cert.valid at hv2
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at hv2
    have hbox := hv2.2
    apply cert_contra s1 s2 G a.1 a.2 c hv
    · intro e he
      exact hSG (a.1 + e.2.1, a.2 + e.2.2) (hsupp e he)
    · intro e' he'
      obtain ⟨⟨⟨⟨e1, he1, h1⟩, ⟨e2, he2, h2⟩⟩, ⟨e3, he3, h3⟩⟩, ⟨e4, he4, h4⟩⟩ := hbox e' he'
      have m1 := mem_Iset'.1 (hSI (hsupp e1 he1))
      have m2 := mem_Iset'.1 (hSI (hsupp e2 he2))
      have m3 := mem_Iset'.1 (hSI (hsupp e3 he3))
      have m4 := mem_Iset'.1 (hSI (hsupp e4 he4))
      exact hGD (a.1 + e'.2.1, a.2 + e'.2.2) (mem_Dset'.2 ⟨by omega, by omega, by omega, by omega⟩)
  -- distinct band points are joined by an edge of T
  have hcomp : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      (v.1 - u.1, v.2 - u.2) ∈ compatAt (u.1 % 4).toNat (u.2 % 4).toNat := by
    intro u hu v hv huv
    have hd := hloc v hv u hu
    have hpos : 0 < (v.1 - u.1) * (v.1 - u.1) + (v.2 - u.2) * (v.2 - u.2) := by
      by_contra hn
      apply huv
      have h1 : v.1 - u.1 = 0 := by nlinarith [mul_self_nonneg (v.1 - u.1), mul_self_nonneg (v.2 - u.2)]
      have h2 : v.2 - u.2 = 0 := by nlinarith [mul_self_nonneg (v.1 - u.1), mul_self_nonneg (v.2 - u.2)]
      exact Prod.ext (by omega) (by omega)
    have hx3 : -3 ≤ v.1 - u.1 ∧ v.1 - u.1 ≤ 3 := by
      constructor <;> nlinarith [sq_nonneg (v.2 - u.2)]
    have hy3 : -3 ≤ v.2 - u.2 ∧ v.2 - u.2 ≤ 3 := by
      constructor <;> nlinarith [sq_nonneg (v.1 - u.1)]
    obtain ⟨-, hpair, -⟩ := checkAll_at (res_lt u.1) (res_lt u.2)
    unfold pairOK at hpair
    rw [List.all_eq_true] at hpair
    have h1 := hpair (v.1 - u.1 + 3).toNat (List.mem_range.2 (by omega))
    rw [List.all_eq_true] at h1
    have h2 := h1 (v.2 - u.2 + 3).toNat (List.mem_range.2 (by omega))
    have e1 : (((v.1 - u.1 + 3).toNat : ℕ) : ℤ) - 3 = v.1 - u.1 := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    have e2 : (((v.2 - u.2 + 3).toNat : ℕ) : ℤ) - 3 = v.2 - u.2 := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    rw [e1, e2] at h2
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      decide_eq_true_eq, List.any_eq_true, List.all_eq_true] at h2
    rcases h2 with (h2 | h2) | h2
    · exfalso
      rcases h2 with h | h
      · exact h (by nlinarith)
      · exact h (by nlinarith)
    · exact h2
    · exfalso
      obtain ⟨c, hc, hsupp⟩ := h2
      apply key u c hc
      intro e he
      have := hsupp e he
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; simpa using hu
      · rw [h1, h2]
        have : (u.1 + (v.1 - u.1), u.2 + (v.2 - u.2)) = v := Prod.ext (by ring) (by ring)
        rw [this]; exact hv
  -- four band points: a K4 of T, refuted by a certificate
  have hcard' : 2 < (S.erase w0).card := by
    rw [Finset.card_erase_of_mem hw0]; omega
  obtain ⟨b1, hb1, b2, hb2, b3, hb3, h12, h13, h23⟩ := Finset.two_lt_card.1 hcard'
  have hb1S := Finset.mem_of_mem_erase hb1
  have hb2S := Finset.mem_of_mem_erase hb2
  have hb3S := Finset.mem_of_mem_erase hb3
  have hn1 := Finset.ne_of_mem_erase hb1
  have hn2 := Finset.ne_of_mem_erase hb2
  have hn3 := Finset.ne_of_mem_erase hb3
  obtain ⟨-, -, hquad⟩ := checkAll_at (res_lt w0.1) (res_lt w0.2)
  unfold quadOK at hquad
  rw [List.all_eq_true] at hquad
  have q1 := hquad _ (hcomp w0 hw0 b1 hb1S hn1.symm)
  rw [List.all_eq_true] at q1
  have q2 := q1 _ (hcomp w0 hw0 b2 hb2S hn2.symm)
  rw [List.all_eq_true] at q2
  have q3 := q2 _ (hcomp w0 hw0 b3 hb3S hn3.symm)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at q3
  have hres : ∀ b : ℤ × ℤ, ((((w0.1 % 4).toNat : ℕ) : ℤ) + (b.1 - w0.1)) % 4 = b.1 % 4 ∧
      ((((w0.2 % 4).toNat : ℕ) : ℤ) + (b.2 - w0.2)) % 4 = b.2 % 4 := by
    intro b; rw [res_cast, res_cast]; constructor <;> omega
  have cmp : ∀ b b' : ℤ × ℤ, b ∈ S → b' ∈ S → b ≠ b' →
      compat ((((w0.1 % 4).toNat : ℕ) : ℤ) + (b.1 - w0.1)) ((((w0.2 % 4).toNat : ℕ) : ℤ) + (b.2 - w0.2))
        ((b'.1 - w0.1) - (b.1 - w0.1), (b'.2 - w0.2) - (b.2 - w0.2)) = true := by
    intro b b' hb hb' hbb
    unfold compat
    rw [(hres b).1, (hres b).2, decide_eq_true_eq]
    have e : ((b'.1 - w0.1) - (b.1 - w0.1), (b'.2 - w0.2) - (b.2 - w0.2)) = (b'.1 - b.1, b'.2 - b.2) :=
      Prod.ext (by ring) (by ring)
    rw [e]; exact hcomp b hb b' hb' hbb
  have hne12 : (b1.1 - w0.1, b1.2 - w0.2) ≠ (b2.1 - w0.1, b2.2 - w0.2) := by
    intro h; apply h12; simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  have hne13 : (b1.1 - w0.1, b1.2 - w0.2) ≠ (b3.1 - w0.1, b3.2 - w0.2) := by
    intro h; apply h13; simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  have hne23 : (b2.1 - w0.1, b2.2 - w0.2) ≠ (b3.1 - w0.1, b3.2 - w0.2) := by
    intro h; apply h23; simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  rcases q3 with h | h
  · rcases h with ((((h | h) | h) | h) | h) | h
    · exact h hne12
    · exact h hne13
    · exact h hne23
    · rw [cmp b1 b2 hb1S hb2S h12] at h; exact Bool.noConfusion h
    · rw [cmp b1 b3 hb1S hb3S h13] at h; exact Bool.noConfusion h
    · rw [cmp b2 b3 hb2S hb3S h23] at h; exact Bool.noConfusion h
  · obtain ⟨c, hc, hsupp⟩ := h
    apply key w0 c hc
    intro e he
    have := hsupp e he
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; simpa using hw0
    · rw [h1, h2]
      have : (w0.1 + (b1.1 - w0.1), w0.2 + (b1.2 - w0.2)) = b1 := Prod.ext (by ring) (by ring)
      rw [this]; exact hb1S
    · rw [h1, h2]
      have : (w0.1 + (b2.1 - w0.1), w0.2 + (b2.2 - w0.2)) = b2 := Prod.ext (by ring) (by ring)
      rw [this]; exact hb2S
    · rw [h1, h2]
      have : (w0.1 + (b3.1 - w0.1), w0.2 + (b3.2 - w0.2)) = b3 := Prod.ext (by ring) (by ring)
      rw [this]; exact hb3S

end Q21
