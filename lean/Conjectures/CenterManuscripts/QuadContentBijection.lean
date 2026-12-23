import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

namespace QuadBij

open Polynomial

private abbrev TParam := ℕ × ℕ × ℕ × ℕ × ℕ

private def rowCond (m : ℕ) (b : ℤ) (w : TParam) : Prop :=
  let g := w.1
  let f := w.2.1
  let k := w.2.2.1
  let s := w.2.2.2.1
  let t := w.2.2.2.2
  let h := b / g
  0 < g ∧ (g : ℤ) ∣ b ∧ (f = 1 ∨ f = 3) ∧ (k = 1 ∨ k = 2) ∧ Nat.Coprime f g ∧
  (2 : ℤ) ∣ h - g ∧ 0 < s ∧ 0 < t ∧ g * k ^ 2 * s * t ∣ m ∧ Nat.Coprime s (f * t) ∧
  ((k : ℤ) ^ 3 * s) ∣ (f : ℤ) ^ 2 * h - g ∧ ((k : ℤ) ^ 3 * t) ∣ h - (4 - (f : ℤ)) ^ 2 * g ∧
  s * t % 2 = k % 2 ∧ s ≠ f * t ∧ f * t ≠ 3 * s

private noncomputable def linPoly (x : ℤ × ℤ) : Polynomial ℤ :=
  Polynomial.C x.1 * Polynomial.X + Polynomial.C x.2

private def classSet (m : ℕ) (b : ℤ) (c : ℕ) : Set (Finset (ℤ × ℤ)) :=
  {v : Finset (ℤ × ℤ) |
    v.card = 4 ∧ (∀ x ∈ v, 0 < x.1) ∧
    (∀ x ∈ v, ∀ y ∈ v, x ≠ y → ∃ R : Polynomial ℤ, linPoly x * linPoly y + linPoly (2 * m, b) = R ^ 2) ∧
    Nat.gcd (2 * m) (v.gcd fun x => x.1.natAbs) = c}

private def paramSet (m : ℕ) (b : ℤ) (c : ℕ) : Set TParam :=
  {w : TParam | rowCond m b w ∧ m = c * w.1 * w.2.2.1 ^ 2 * w.2.2.2.1 * w.2.2.2.2}

private def fin4 {α : Type*} (a b c d : α) : Fin 4 → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d


private lemma mem_of_eq_four {α : Type*} [DecidableEq α] {v : Finset α} {a b c d : α}
    (h : v = {a, b, c, d}) : a ∈ v ∧ b ∈ v ∧ c ∈ v ∧ d ∈ v := by
  subst h; simp

private lemma pair_symm_four {α : Type*} [DecidableEq α] {x1 x2 x3 x4 : α} {P : α → α → Prop}
    (hsym : ∀ a b, P a b → P b a)
    (h12 : P x1 x2) (h13 : P x1 x3) (h14 : P x1 x4)
    (h23 : P x2 x3) (h24 : P x2 x4) (h34 : P x3 x4) :
    ∀ x ∈ ({x1, x2, x3, x4} : Finset α), ∀ y ∈ ({x1, x2, x3, x4} : Finset α), x ≠ y → P x y := by
  intro x hx y hy hxy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  all_goals try exact absurd rfl hxy
  · exact h12
  · exact h13
  · exact h14
  · exact hsym _ _ h12
  · exact h23
  · exact h24
  · exact hsym _ _ h13
  · exact hsym _ _ h23
  · exact h34
  · exact hsym _ _ h14
  · exact hsym _ _ h24
  · exact hsym _ _ h34

private lemma odd_of_mul_odd {a b : ℕ} (h : a * b % 2 = 1) : a % 2 = 1 ∧ b % 2 = 1 := by
  rw [Nat.mul_mod] at h
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp_all

private lemma even_of_mul_even {a b : ℕ} (h : a * b % 2 = 0) : a % 2 = 0 ∨ b % 2 = 0 := by
  rw [Nat.mul_mod] at h
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp_all

private lemma coprime_two_of_odd {a : ℕ} (h : a % 2 = 1) : Nat.Coprime 2 a := by
  have hd : Nat.gcd 2 a ∣ 2 := Nat.gcd_dvd_left 2 a
  have hle : Nat.gcd 2 a ≤ 2 := Nat.le_of_dvd (by norm_num) hd
  have hpos : 0 < Nat.gcd 2 a := Nat.gcd_pos_of_pos_left a (by norm_num)
  have hne2 : Nat.gcd 2 a ≠ 2 := by
    intro h2
    have h2a : 2 ∣ a := h2 ▸ Nat.gcd_dvd_right 2 a
    omega
  exact (by omega : Nat.gcd 2 a = 1)

private lemma abs_eq_of_sq_eq_sq {a b : ℤ} (h : a ^ 2 = b ^ 2) (hb : 0 ≤ b) : |a| = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with rfl | rfl
  · exact abs_of_nonneg hb
  · rw [abs_neg]; exact abs_of_nonneg hb

private lemma nat_sq_dvd_sq {a b : ℕ} (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  by_cases ha : a = 0
  · subst ha
    have hb : b = 0 := by rcases h with ⟨q, hq⟩; nlinarith
    simp [hb]
  · set g := Nat.gcd a b
    have hg : 0 < g := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)
    have ha' : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
    have hb' : g * (b / g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
    have hcop2 : Nat.Coprime ((a / g) ^ 2) ((b / g) ^ 2) :=
      ((Nat.coprime_div_gcd_div_gcd hg).pow_left 2).pow_right 2
    have hdvd : (a / g) ^ 2 ∣ (b / g) ^ 2 := by
      rcases h with ⟨q, hq⟩
      refine ⟨q, Nat.eq_of_mul_eq_mul_left (by positivity : 0 < g ^ 2) ?_⟩
      calc g ^ 2 * (b / g) ^ 2 = (g * (b / g)) ^ 2 := by ring
        _ = b ^ 2 := by rw [hb']
        _ = a ^ 2 * q := hq
        _ = (g * (a / g)) ^ 2 * q := by rw [ha']
        _ = g ^ 2 * ((a / g) ^ 2 * q) := by ring
    have h1 : (a / g) ^ 2 = 1 :=
      Nat.eq_one_of_dvd_one (hcop2.dvd_of_dvd_mul_left (by simpa using hdvd))
    have h1' : a / g = 1 := by nlinarith
    rw [← ha', h1', mul_one]
    exact Nat.gcd_dvd_right a b

private lemma int_sq_dvd_sq {a b : ℤ} (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  rw [← Int.natAbs_dvd_natAbs]
  apply nat_sq_dvd_sq
  rw [← Int.natAbs_pow, ← Int.natAbs_pow, Int.natAbs_dvd_natAbs]
  exact h

private lemma nat_coprime_of_sq {a b : ℕ} (h : Nat.Coprime (a ^ 2) (b ^ 2)) : Nat.Coprime a b := by
  have hd : Nat.gcd a b ^ 2 ∣ 1 := by
    rw [← h.gcd_eq_one]
    exact Nat.dvd_gcd (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left a b) 2)
      (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right a b) 2)
  have h1 : Nat.gcd a b ^ 2 = 1 := Nat.eq_one_of_dvd_one hd
  have h2 : Nat.gcd a b = 1 := by nlinarith
  exact h2

private lemma int_dvd_of_coprime_mul {d a b : ℤ}
    (hcop : Nat.Coprime d.natAbs a.natAbs) (hd : d ∣ a * b) : d ∣ b := by
  rw [← Int.natAbs_dvd_natAbs] at hd ⊢
  rw [Int.natAbs_mul] at hd
  exact hcop.dvd_of_dvd_mul_left hd

private lemma int_dvd_of_dvd_mul_coprime {d u v x : ℤ}
    (hcop : Nat.Coprime u.natAbs v.natAbs) (h1 : d ∣ x * u) (h2 : d ∣ x * v) : d ∣ x := by
  rw [← Int.natAbs_dvd_natAbs] at h1 h2 ⊢
  rw [Int.natAbs_mul] at h1 h2
  have hg : Nat.gcd (x.natAbs * u.natAbs) (x.natAbs * v.natAbs) = x.natAbs := by
    rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  rw [← hg]
  exact Nat.dvd_gcd h1 h2

private lemma int_mul_dvd_of_coprime {a b x : ℤ}
    (hcop : Nat.Coprime a.natAbs b.natAbs) (ha : a ∣ x) (hb : b ∣ x) : a * b ∣ x := by
  rw [← Int.natAbs_dvd_natAbs] at ha hb ⊢
  rw [Int.natAbs_mul]
  exact hcop.mul_dvd_of_dvd_of_dvd ha hb

private lemma coprime_mul_eq_sq {a b r : ℕ} (hcop : Nat.Coprime a b) (hab : a * b = r ^ 2) :
    a = (Nat.gcd a r) ^ 2 := by
  by_cases ha : a = 0
  · subst ha
    have hr : r = 0 := by nlinarith
    subst hr; simp
  · set u := Nat.gcd a r
    have hu : 0 < u := Nat.gcd_pos_of_pos_left r (Nat.pos_of_ne_zero ha)
    obtain ⟨a', ha'⟩ : ∃ a', u * a' = a := ⟨a / u, Nat.mul_div_cancel' (Nat.gcd_dvd_left a r)⟩
    obtain ⟨r', hr'⟩ : ∃ r', u * r' = r := ⟨r / u, Nat.mul_div_cancel' (Nat.gcd_dvd_right a r)⟩
    have hcop_ar : Nat.Coprime a' r' := by
      have ha_div : a / u = a' := by rw [← ha', Nat.mul_div_cancel_left _ hu]
      have hr_div : r / u = r' := by rw [← hr', Nat.mul_div_cancel_left _ hu]
      rw [← ha_div, ← hr_div]
      exact Nat.coprime_div_gcd_div_gcd hu
    have heq : u * r' ^ 2 = a' * b := by
      refine Nat.eq_of_mul_eq_mul_left hu ?_
      calc u * (u * r' ^ 2) = (u * r') ^ 2 := by ring
        _ = r ^ 2 := by rw [hr']
        _ = a * b := hab.symm
        _ = (u * a') * b := by rw [ha']
        _ = u * (a' * b) := by ring
    have ha'_dvd_u : a' ∣ u := (hcop_ar.pow_right 2).dvd_of_dvd_mul_right ⟨b, heq⟩
    rcases ha'_dvd_u with ⟨q, hq⟩
    have ha'pos : 0 < a' := by
      by_contra h0
      have h0' : a' = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', mul_zero] at ha'
      exact ha ha'.symm
    have hqb : q ∣ b := by
      refine ⟨r' ^ 2, Nat.eq_of_mul_eq_mul_left ha'pos ?_⟩
      calc a' * b = u * r' ^ 2 := heq.symm
        _ = (a' * q) * r' ^ 2 := by rw [hq]
        _ = a' * (q * r' ^ 2) := by ring
    have hqa : q ∣ a := ⟨a' * a', by rw [← ha', hq]; ring⟩
    have hq1 : q = 1 :=
      Nat.eq_one_of_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hqa hqb)
    have hua' : u = a' := by rw [hq, hq1, mul_one]
    rw [← ha', ← hua', sq]

private lemma quad_poly_coeff (p q r : ℤ) :
    (C p * X ^ 2 + C q * X + C r).coeff 2 = p ∧
    (C p * X ^ 2 + C q * X + C r).coeff 1 = q ∧
    (C p * X ^ 2 + C q * X + C r).coeff 0 = r := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num

private lemma pair_sq_iff {A B C_ D n b : ℤ} :
    (∃ R : Polynomial ℤ, linPoly (A, B) * linPoly (C_, D) + linPoly (n, b) = R ^ 2) ↔
    (∃ j l : ℤ, A * C_ = j ^ 2 ∧ A * D + C_ * B + n = 2 * j * l ∧ B * D + b = l ^ 2) := by
  have hLHS : linPoly (A, B) * linPoly (C_, D) + linPoly (n, b) =
      C (A * C_) * X ^ 2 + C (A * D + C_ * B + n) * X + C (B * D + b) := by
    unfold linPoly; simp only [C_mul, C_add]; ring
  constructor
  · rintro ⟨R, hR⟩
    have hdeg_lhs : (C (A * C_) * X ^ 2 + C (A * D + C_ * B + n) * X + C (B * D + b)).natDegree ≤ 2 := by
      refine le_trans (natDegree_add_le _ _) (max_le ?_ (by rw [natDegree_C]; omega))
      refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · exact natDegree_C_mul_X_pow_le (A * C_) 2
      · rw [← pow_one X]
        exact le_trans (natDegree_C_mul_X_pow_le (A * D + C_ * B + n) 1) (by omega)
    have hRdeg : R.natDegree ≤ 1 := by
      by_cases hR0 : R = 0
      · simp [hR0]
      · have hlc : R.leadingCoeff * R.leadingCoeff ≠ 0 :=
          mul_ne_zero (leadingCoeff_ne_zero.mpr hR0) (leadingCoeff_ne_zero.mpr hR0)
        have hsq : (R ^ 2).natDegree = R.natDegree + R.natDegree := by
          rw [sq, natDegree_mul' hlc]
        rw [← hR, hLHS] at hsq
        omega
    have hReq : R = C (R.coeff 1) * X + C (R.coeff 0) := by
      ext k
      rcases k with _ | _ | k
      · simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]; norm_num
      · simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]; norm_num
      · have h0 : R.coeff (k + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp only [h0, coeff_add, coeff_C_mul, coeff_X, coeff_C,
          show 1 ≠ k + 1 + 1 by omega, show k + 1 + 1 ≠ 0 by omega, ↓reduceIte, mul_zero, add_zero]
    have hR2 : R ^ 2 = C (R.coeff 1 ^ 2) * X ^ 2 + C (2 * R.coeff 1 * R.coeff 0) * X +
        C (R.coeff 0 ^ 2) := by
      conv_lhs => rw [hReq]
      simp only [C_pow, C_mul, C_ofNat]; ring
    have heq : C (A * C_) * X ^ 2 + C (A * D + C_ * B + n) * X + C (B * D + b) =
        C (R.coeff 1 ^ 2) * X ^ 2 + C (2 * R.coeff 1 * R.coeff 0) * X + C (R.coeff 0 ^ 2) := by
      rw [← hLHS, hR, hR2]
    have hcL := quad_poly_coeff (A * C_) (A * D + C_ * B + n) (B * D + b)
    have hcR := quad_poly_coeff (R.coeff 1 ^ 2) (2 * R.coeff 1 * R.coeff 0) (R.coeff 0 ^ 2)
    refine ⟨R.coeff 1, R.coeff 0, ?_, ?_, ?_⟩
    · rw [← hcL.1, ← hcR.1, heq]
    · rw [← hcL.2.1, ← hcR.2.1, heq]
    · rw [← hcL.2.2, ← hcR.2.2, heq]
  · rintro ⟨j, l, h1, h2, h3⟩
    refine ⟨C j * X + C l, ?_⟩
    rw [hLHS, h1, h2, h3]
    simp only [C_pow, C_mul, C_ofNat]
    ring


private lemma edge_D_or_S_pos {A0 n b A1 B1 A2 B2 P1 P2 a1 a2 : ℤ}
    (hA0 : 0 < A0) (hn : 0 < n)
    (hP1 : P1 ^ 2 = A0 * A1) (hP2 : P2 ^ 2 = A0 * A2)
    (ha1 : a1 ^ 2 = A0 * (b * A1 - n * B1)) (ha2 : a2 ^ 2 = A0 * (b * A2 - n * B2))
    (hsq : ∃ j l : ℤ, A1 * A2 = j ^ 2 ∧ A1 * B2 + A2 * B1 + n = 2 * j * l ∧ B1 * B2 + b = l ^ 2) :
    |P1 * a2 - P2 * a1| = A0 * n ∨ |P1 * a2 + P2 * a1| = A0 * n := by
  rcases hsq with ⟨j, l, hj, hjl, hl⟩
  have hprod : ((P1 * a2 - P2 * a1) ^ 2 - (A0 * n) ^ 2) *
      ((P1 * a2 + P2 * a1) ^ 2 - (A0 * n) ^ 2) = 0 := by
    have hcalc : ((P1 * a2 - P2 * a1) ^ 2 - (A0 * n) ^ 2) *
        ((P1 * a2 + P2 * a1) ^ 2 - (A0 * n) ^ 2) =
        (P1 ^ 2 * a2 ^ 2 + P2 ^ 2 * a1 ^ 2 - (A0 * n) ^ 2) ^ 2 -
          4 * P1 ^ 2 * P2 ^ 2 * a1 ^ 2 * a2 ^ 2 := by ring
    rw [hcalc, hP1, hP2, ha1, ha2]
    have hdisc : (A1 * B2 + A2 * B1 + n) ^ 2 - 4 * (A1 * A2) * (B1 * B2 + b) = 0 := by
      rw [hj, hjl, hl]; ring
    have hfact : (A0 * A1 * (A0 * (b * A2 - n * B2)) + A0 * A2 * (A0 * (b * A1 - n * B1)) -
        (A0 * n) ^ 2) ^ 2 - 4 * (A0 * A1) * (A0 * A2) * (A0 * (b * A1 - n * B1)) *
        (A0 * (b * A2 - n * B2)) =
        A0 ^ 4 * n ^ 2 * ((A1 * B2 + A2 * B1 + n) ^ 2 - 4 * (A1 * A2) * (B1 * B2 + b)) := by ring
    rw [hfact, hdisc, mul_zero]
  have hAn : 0 ≤ A0 * n := by nlinarith
  rcases mul_eq_zero.mp hprod with hD | hS
  · exact Or.inl (abs_eq_of_sq_eq_sq (sub_eq_zero.mp hD) hAn)
  · exact Or.inr (abs_eq_of_sq_eq_sq (sub_eq_zero.mp hS) hAn)

private lemma cramer_basis {P1 a1 P2 a2 P3 a3 N : ℤ} (hN : 0 < N)
    (h12 : |P1 * a2 - P2 * a1| = N) (h13 : |P1 * a3 - P3 * a1| = N)
    (h23 : |P2 * a3 - P3 * a2| = N) :
    ∃ e1 e2 : ℤ, (e1 = 1 ∨ e1 = -1) ∧ (e2 = 1 ∨ e2 = -1) ∧
      P3 = e1 * P1 + e2 * P2 ∧ a3 = e1 * a1 + e2 * a2 := by
  set d := P1 * a2 - P2 * a1
  have hd_ne : d ≠ 0 := by intro h0; rw [h0, abs_zero] at h12; omega
  have he1 : ∃ e1 : ℤ, (e1 = 1 ∨ e1 = -1) ∧ P3 * a2 - P2 * a3 = e1 * d := by
    have habs : |P3 * a2 - P2 * a3| = |d| := by
      rw [show P3 * a2 - P2 * a3 = -(P2 * a3 - P3 * a2) by ring, abs_neg, h23, h12]
    rcases abs_eq_abs.mp habs with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul]; exact h⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul]; exact h⟩
  have he2 : ∃ e2 : ℤ, (e2 = 1 ∨ e2 = -1) ∧ P1 * a3 - P3 * a1 = e2 * d := by
    rcases abs_eq_abs.mp (h13.trans h12.symm) with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul]; exact h⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul]; exact h⟩
  rcases he1 with ⟨e1, he1s, h1⟩
  rcases he2 with ⟨e2, he2s, h2⟩
  refine ⟨e1, e2, he1s, he2s, ?_, ?_⟩
  · apply mul_left_cancel₀ hd_ne
    calc d * P3 = (P3 * a2 - P2 * a3) * P1 + (P1 * a3 - P3 * a1) * P2 := by dsimp [d]; ring
      _ = (e1 * d) * P1 + (e2 * d) * P2 := by rw [h1, h2]
      _ = d * (e1 * P1 + e2 * P2) := by ring
  · apply mul_left_cancel₀ hd_ne
    calc d * a3 = (P3 * a2 - P2 * a3) * a1 + (P1 * a3 - P3 * a1) * a2 := by dsimp [d]; ring
      _ = (e1 * d) * a1 + (e2 * d) * a2 := by rw [h1, h2]
      _ = d * (e1 * a1 + e2 * a2) := by ring

private lemma all_D_impossible {P1 a1 P2 a2 P3 a3 P4 a4 N : ℤ} (hN : 0 < N)
    (h12 : |P1 * a2 - P2 * a1| = N)
    (h13 : |P1 * a3 - P3 * a1| = N) (h23 : |P2 * a3 - P3 * a2| = N)
    (h14 : |P1 * a4 - P4 * a1| = N) (h24 : |P2 * a4 - P4 * a2| = N)
    (h34 : |P3 * a4 - P4 * a3| = N) : False := by
  rcases cramer_basis hN h12 h13 h23 with ⟨e31, e32, h31s, h32s, hP3, ha3⟩
  rcases cramer_basis hN h12 h14 h24 with ⟨e41, e42, h41s, h42s, hP4, ha4⟩
  have hdet : P3 * a4 - P4 * a3 = (e31 * e42 - e32 * e41) * (P1 * a2 - P2 * a1) := by
    rw [hP3, ha3, hP4, ha4]; ring
  rw [hdet, abs_mul, h12] at h34
  rcases h31s with rfl | rfl <;> rcases h32s with rfl | rfl <;>
    rcases h41s with rfl | rfl <;> rcases h42s with rfl | rfl <;> norm_num at h34 <;> omega

private lemma all_S_impossible {P1 a1 P2 a2 P3 a3 P4 a4 N : ℤ} (hN : 0 < N)
    (hP1 : 0 < P1) (hP2 : 0 < P2) (hP3 : 0 < P3) (hP4 : 0 < P4)
    (h12 : |P1 * a2 + P2 * a1| = N) (h13 : |P1 * a3 + P3 * a1| = N)
    (h14 : |P1 * a4 + P4 * a1| = N) (h23 : |P2 * a3 + P3 * a2| = N)
    (h24 : |P2 * a4 + P4 * a2| = N) (h34 : |P3 * a4 + P4 * a3| = N)
    (hneq : ∀ i j : Fin 4, i ≠ j →
      (fin4 P1 P2 P3 P4 i ^ 2, fin4 a1 a2 a3 a4 i ^ 2) ≠
      (fin4 P1 P2 P3 P4 j ^ 2, fin4 a1 a2 a3 a4 j ^ 2)) : False := by
  set S12 := P1 * a2 + P2 * a1
  set S13 := P1 * a3 + P3 * a1
  set S14 := P1 * a4 + P4 * a1
  set S23 := P2 * a3 + P3 * a2
  set S24 := P2 * a4 + P4 * a2
  set S34 := P3 * a4 + P4 * a3
  have eq_of_det : ∀ {Pa aa Pb ab Pc ac : ℤ}, 0 < Pa → 0 < Pb →
      |Pa * ac + Pc * aa| = N → |Pb * ac + Pc * ab| = N →
      Pa * ab = Pb * aa → Pa ^ 2 = Pb ^ 2 ∧ aa ^ 2 = ab ^ 2 := by
    intro Pa aa Pb ab Pc ac hPa hPb h1 h2 hdet
    have hmul : Pb * (Pa * ac + Pc * aa) = Pa * (Pb * ac + Pc * ab) := by
      calc Pb * (Pa * ac + Pc * aa) = Pa * Pb * ac + Pc * (Pb * aa) := by ring
        _ = Pa * Pb * ac + Pc * (Pa * ab) := by rw [← hdet]
        _ = Pa * (Pb * ac + Pc * ab) := by ring
    have habs := congr_arg abs hmul
    rw [abs_mul, abs_mul, h1, h2, abs_of_pos hPb, abs_of_pos hPa] at habs
    have hPeq : Pb = Pa := mul_right_cancel₀ (ne_of_gt hN) habs
    subst hPeq
    have haeq : ab = aa := mul_left_cancel₀ (ne_of_gt hPa) hdet
    subst haeq
    exact ⟨rfl, rfl⟩
  have hprod_pm : ∀ {X Y : ℤ}, |X| = N → |Y| = N → X * Y = N ^ 2 ∨ X * Y = -(N ^ 2) := by
    intro X Y hX hY
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    have h1 : X ^ 2 = N ^ 2 := by rw [← sq_abs, hX]
    have h2 : Y ^ 2 = N ^ 2 := by rw [← sq_abs, hY]
    calc (X * Y) ^ 2 = X ^ 2 * Y ^ 2 := by ring
      _ = N ^ 2 * N ^ 2 := by rw [h1, h2]
      _ = (N ^ 2) ^ 2 := by ring
  have hA := hprod_pm h12 h34
  have hB := hprod_pm h13 h24
  have hC := hprod_pm h14 h23
  have hmatch : S12 * S34 = S13 * S24 ∨ S12 * S34 = S14 * S23 ∨ S13 * S24 = S14 * S23 := by
    rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hC with hC | hC <;> omega
  rcases hmatch with h | h | h
  · have hfac : (P1 * a4 - P4 * a1) * (P3 * a2 - P2 * a3) = 0 := by
      calc (P1 * a4 - P4 * a1) * (P3 * a2 - P2 * a3) = S12 * S34 - S13 * S24 := by
            dsimp [S12, S34, S13, S24]; ring
        _ = 0 := sub_eq_zero.mpr h
    rcases mul_eq_zero.mp hfac with h0 | h0
    · obtain ⟨hp, ha⟩ := eq_of_det hP1 hP4 h12
        (by rw [show P4 * a2 + P2 * a4 = P2 * a4 + P4 * a2 by ring]; exact h24) (sub_eq_zero.mp h0)
      exact hneq 0 3 (by decide) (Prod.ext hp ha)
    · obtain ⟨hp, ha⟩ := eq_of_det hP3 hP2
        (by rw [show P3 * a1 + P1 * a3 = P1 * a3 + P3 * a1 by ring]; exact h13)
        (by rw [show P2 * a1 + P1 * a2 = P1 * a2 + P2 * a1 by ring]; exact h12) (sub_eq_zero.mp h0)
      exact hneq 2 1 (by decide) (Prod.ext hp ha)
  · have hfac : (P1 * a3 - P3 * a1) * (P4 * a2 - P2 * a4) = 0 := by
      calc (P1 * a3 - P3 * a1) * (P4 * a2 - P2 * a4) = S12 * S34 - S14 * S23 := by
            dsimp [S12, S34, S14, S23]; ring
        _ = 0 := sub_eq_zero.mpr h
    rcases mul_eq_zero.mp hfac with h0 | h0
    · obtain ⟨hp, ha⟩ := eq_of_det hP1 hP3 h12
        (by rw [show P3 * a2 + P2 * a3 = P2 * a3 + P3 * a2 by ring]; exact h23) (sub_eq_zero.mp h0)
      exact hneq 0 2 (by decide) (Prod.ext hp ha)
    · obtain ⟨hp, ha⟩ := eq_of_det hP4 hP2
        (by rw [show P4 * a1 + P1 * a4 = P1 * a4 + P4 * a1 by ring]; exact h14)
        (by rw [show P2 * a1 + P1 * a2 = P1 * a2 + P2 * a1 by ring]; exact h12) (sub_eq_zero.mp h0)
      exact hneq 3 1 (by decide) (Prod.ext hp ha)
  · have hfac : (P1 * a2 - P2 * a1) * (P4 * a3 - P3 * a4) = 0 := by
      calc (P1 * a2 - P2 * a1) * (P4 * a3 - P3 * a4) = S13 * S24 - S14 * S23 := by
            dsimp [S13, S24, S14, S23]; ring
        _ = 0 := sub_eq_zero.mpr h
    rcases mul_eq_zero.mp hfac with h0 | h0
    · obtain ⟨hp, ha⟩ := eq_of_det hP1 hP2 h13 h23 (sub_eq_zero.mp h0)
      exact hneq 0 1 (by decide) (Prod.ext hp ha)
    · obtain ⟨hp, ha⟩ := eq_of_det hP4 hP3
        (by rw [show P4 * a1 + P1 * a4 = P1 * a4 + P4 * a1 by ring]; exact h14)
        (by rw [show P3 * a1 + P1 * a3 = P1 * a3 + P3 * a1 by ring]; exact h13) (sub_eq_zero.mp h0)
      exact hneq 3 2 (by decide) (Prod.ext hp ha)

private structure BaseData (m : ℕ) (b : ℤ) (v : Finset (ℤ × ℤ)) where
  A1 : ℤ
  B1 : ℤ
  A2 : ℤ
  B2 : ℤ
  rho : ℤ
  cR : ℤ
  hA1_pos : 0 < A1
  hA2_pos : 0 < A2
  hA1_gt : A2 < A1
  hrho_sq : A1 * A2 = rho ^ 2
  hmid : A1 * B2 + A2 * B1 + 2 * (m : ℤ) = 2 * rho * cR
  hconst : B1 * B2 + b = cR ^ 2
  hT1 : (A1 - A2) ^ 2 * (b * A1 - 2 * (m : ℤ) * B1) = (m : ℤ) ^ 2 * (A1 + 4 * A2 - 4 * rho)
  hT2 : (A1 - A2) ^ 2 * (b * A2 - 2 * (m : ℤ) * B2) = (m : ℤ) ^ 2 * (4 * A1 + A2 - 4 * rho)
  hv_eq : v = {(A1, B1), (A2, B2),
    (A1 + A2 - 2 * rho, B1 + B2 - 2 * cR), (A1 + A2 + 2 * rho, B1 + B2 + 2 * cR)}

private lemma BaseData.mk_ordered {m : ℕ} {b : ℤ} {v : Finset (ℤ × ℤ)}
    {x1 x2 : ℤ × ℤ} {rho cR : ℤ} (hx1 : 0 < x1.1) (hx2 : 0 < x2.1) (hne : x1.1 ≠ x2.1)
    (hrho_sq : x1.1 * x2.1 = rho ^ 2)
    (hmid : x1.1 * x2.2 + x2.1 * x1.2 + 2 * (m : ℤ) = 2 * rho * cR)
    (hconst : x1.2 * x2.2 + b = cR ^ 2)
    (hT1 : (x1.1 - x2.1) ^ 2 * (b * x1.1 - 2 * (m : ℤ) * x1.2) = (m : ℤ) ^ 2 * (x1.1 + 4 * x2.1 - 4 * rho))
    (hT2 : (x1.1 - x2.1) ^ 2 * (b * x2.1 - 2 * (m : ℤ) * x2.2) = (m : ℤ) ^ 2 * (4 * x1.1 + x2.1 - 4 * rho))
    (hv : v = {x1, x2, (x1.1 + x2.1 - 2 * rho, x1.2 + x2.2 - 2 * cR),
      (x1.1 + x2.1 + 2 * rho, x1.2 + x2.2 + 2 * cR)}) :
    Nonempty (BaseData m b v) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨⟨x2.1, x2.2, x1.1, x1.2, rho, cR, hx2, hx1, hlt,
      by rw [mul_comm]; exact hrho_sq, by linarith only [hmid], by rw [mul_comm]; exact hconst,
      by rw [show (x2.1 - x1.1) ^ 2 = (x1.1 - x2.1) ^ 2 by ring]; linarith only [hT2],
      by rw [show (x2.1 - x1.1) ^ 2 = (x1.1 - x2.1) ^ 2 by ring]; linarith only [hT1], ?_⟩⟩
    rw [hv]
    have h1 : (x2.1 + x1.1 - 2 * rho, x2.2 + x1.2 - 2 * cR) =
        (x1.1 + x2.1 - 2 * rho, x1.2 + x2.2 - 2 * cR) := by ext <;> ring
    have h2 : (x2.1 + x1.1 + 2 * rho, x2.2 + x1.2 + 2 * cR) =
        (x1.1 + x2.1 + 2 * rho, x1.2 + x2.2 + 2 * cR) := by ext <;> ring
    rw [h1, h2]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · exact ⟨⟨x1.1, x1.2, x2.1, x2.2, rho, cR, hx1, hx2, hgt, hrho_sq, hmid, hconst, hT1, hT2, hv⟩⟩

private lemma single_S_core {m : ℕ} {b A0 A1 B1 A2 B2 P1 a1 P2 a2 j0 eps : ℤ}
    (hA0 : 0 < A0) (heps : eps = 1 ∨ eps = -1)
    (hP1 : P1 ^ 2 = A0 * A1) (hP2 : P2 ^ 2 = A0 * A2)
    (ha1 : a1 ^ 2 = A0 * (b * A1 - 2 * (m : ℤ) * B1))
    (ha2 : a2 ^ 2 = A0 * (b * A2 - 2 * (m : ℤ) * B2))
    (hP1P2 : P1 * P2 = A0 * j0)
    (h2w : |2 * (P1 * a1 - P2 * a2)| = A0 * (2 * (m : ℤ)))
    (hd_eq : P1 * a2 - P2 * a1 = 2 * eps * (P1 * a1 - P2 * a2)) :
    (A1 - A2) ^ 2 * (b * A1 - 2 * (m : ℤ) * B1) = (m : ℤ) ^ 2 * (A1 + 4 * A2 - 4 * (-eps * j0)) ∧
    (A1 - A2) ^ 2 * (b * A2 - 2 * (m : ℤ) * B2) = (m : ℤ) ^ 2 * (4 * A1 + A2 - 4 * (-eps * j0)) := by
  have heps2 : eps ^ 2 = 1 := by rcases heps with rfl | rfl <;> norm_num
  have hw2 : (P1 * a1 - P2 * a2) ^ 2 = A0 ^ 2 * (m : ℤ) ^ 2 := by
    have h4 : (2 * (P1 * a1 - P2 * a2)) ^ 2 = (A0 * (2 * (m : ℤ))) ^ 2 := by rw [← sq_abs, h2w]
    linarith
  have h1 : (P1 ^ 2 - P2 ^ 2) * a1 = (P1 * a1 - P2 * a2) * (P1 + 2 * eps * P2) := by
    have : (P1 ^ 2 - P2 ^ 2) * a1 = P1 * (P1 * a1 - P2 * a2) + P2 * (P1 * a2 - P2 * a1) := by ring
    rw [this, hd_eq]; ring
  have h2 : (P1 ^ 2 - P2 ^ 2) * a2 = (P1 * a1 - P2 * a2) * (P2 + 2 * eps * P1) := by
    have : (P1 ^ 2 - P2 ^ 2) * a2 = P2 * (P1 * a1 - P2 * a2) + P1 * (P1 * a2 - P2 * a1) := by ring
    rw [this, hd_eq]; ring
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 3 (ne_of_gt hA0))
    have hsq := congr_arg (fun z : ℤ => z ^ 2) h1
    calc A0 ^ 3 * ((A1 - A2) ^ 2 * (b * A1 - 2 * (m : ℤ) * B1))
        = (A0 * A1 - A0 * A2) ^ 2 * (A0 * (b * A1 - 2 * (m : ℤ) * B1)) := by ring
      _ = ((P1 ^ 2 - P2 ^ 2) * a1) ^ 2 := by rw [← hP1, ← hP2, ← ha1]; ring
      _ = ((P1 * a1 - P2 * a2) * (P1 + 2 * eps * P2)) ^ 2 := hsq
      _ = (P1 * a1 - P2 * a2) ^ 2 * (P1 ^ 2 + 4 * eps ^ 2 * P2 ^ 2 + 4 * eps * (P1 * P2)) := by ring
      _ = (A0 ^ 2 * (m : ℤ) ^ 2) * (A0 * A1 + 4 * 1 * (A0 * A2) + 4 * eps * (A0 * j0)) := by
          rw [hw2, hP1, hP2, heps2, hP1P2]
      _ = A0 ^ 3 * ((m : ℤ) ^ 2 * (A1 + 4 * A2 - 4 * (-eps * j0))) := by ring
  · apply mul_left_cancel₀ (pow_ne_zero 3 (ne_of_gt hA0))
    have hsq := congr_arg (fun z : ℤ => z ^ 2) h2
    calc A0 ^ 3 * ((A1 - A2) ^ 2 * (b * A2 - 2 * (m : ℤ) * B2))
        = (A0 * A1 - A0 * A2) ^ 2 * (A0 * (b * A2 - 2 * (m : ℤ) * B2)) := by ring
      _ = ((P1 ^ 2 - P2 ^ 2) * a2) ^ 2 := by rw [← hP1, ← hP2, ← ha2]; ring
      _ = ((P1 * a1 - P2 * a2) * (P2 + 2 * eps * P1)) ^ 2 := hsq
      _ = (P1 * a1 - P2 * a2) ^ 2 * (P2 ^ 2 + 4 * eps ^ 2 * P1 ^ 2 + 4 * eps * (P1 * P2)) := by ring
      _ = (A0 ^ 2 * (m : ℤ) ^ 2) * (A0 * A2 + 4 * 1 * (A0 * A1) + 4 * eps * (A0 * j0)) := by
          rw [hw2, hP1, hP2, heps2, hP1P2]
      _ = A0 ^ 3 * ((m : ℤ) ^ 2 * (4 * A1 + A2 - 4 * (-eps * j0))) := by ring

private lemma single_S_comp {m : ℕ} {b A0 j0 l0 P1 a1 P2 a2 : ℤ} {x1 x2 x : ℤ × ℤ} {P a s : ℤ}
    (hA0 : 0 < A0) (hN : 0 < A0 * (2 * (m : ℤ))) (hs : s ^ 2 = 1)
    (hP1 : P1 ^ 2 = A0 * x1.1) (hP2 : P2 ^ 2 = A0 * x2.1)
    (ha1 : a1 ^ 2 = A0 * (b * x1.1 - 2 * (m : ℤ) * x1.2))
    (ha2 : a2 ^ 2 = A0 * (b * x2.1 - 2 * (m : ℤ) * x2.2))
    (hP1P2 : P1 * P2 = A0 * j0)
    (hl0_eq : A0 * (2 * (m : ℤ)) * l0 = b * P1 * P2 - a1 * a2)
    (hPx : P ^ 2 = A0 * x.1) (hax : a ^ 2 = A0 * (b * x.1 - 2 * (m : ℤ) * x.2))
    (hPs : P ^ 2 = (P1 + s * P2) ^ 2) (has : a ^ 2 = (a1 + s * a2) ^ 2) :
    x = (x1.1 + x2.1 + 2 * s * j0, x1.2 + x2.2 + 2 * s * l0) := by
  have hAx : x.1 = x1.1 + x2.1 + 2 * s * j0 := by
    apply mul_left_cancel₀ (ne_of_gt hA0)
    calc A0 * x.1 = (P1 + s * P2) ^ 2 := hPx.symm.trans hPs
      _ = P1 ^ 2 + s ^ 2 * P2 ^ 2 + 2 * s * (P1 * P2) := by ring
      _ = A0 * (x1.1 + x2.1 + 2 * s * j0) := by rw [hP1, hP2, hs, hP1P2]; ring
  have hBx : x.2 = x1.2 + x2.2 + 2 * s * l0 := by
    apply mul_left_cancel₀ (ne_of_gt hN)
    have ha_exp : A0 * (b * x.1 - 2 * (m : ℤ) * x.2) =
        A0 * (b * x1.1 - 2 * (m : ℤ) * x1.2) + A0 * (b * x2.1 - 2 * (m : ℤ) * x2.2) + 2 * s * (a1 * a2) := by
      calc A0 * (b * x.1 - 2 * (m : ℤ) * x.2) = (a1 + s * a2) ^ 2 := hax.symm.trans has
        _ = a1 ^ 2 + s ^ 2 * a2 ^ 2 + 2 * s * (a1 * a2) := by ring
        _ = _ := by rw [ha1, ha2, hs]; ring
    rw [hAx] at ha_exp
    have hbP : b * P1 * P2 = A0 * b * j0 := by rw [mul_assoc, hP1P2]; ring
    have hsub : A0 * (2 * (m : ℤ)) * l0 = A0 * b * j0 - a1 * a2 := by linarith only [hl0_eq, hbP]
    have hmul_s : A0 * (2 * (m : ℤ)) * (2 * s * l0) = 2 * s * (A0 * b * j0 - a1 * a2) := by
      calc A0 * (2 * (m : ℤ)) * (2 * s * l0) = 2 * s * (A0 * (2 * (m : ℤ)) * l0) := by ring
        _ = 2 * s * (A0 * b * j0 - a1 * a2) := by rw [hsub]
    linarith only [ha_exp, hmul_s]
  exact Prod.ext hAx hBx

private lemma single_S_extract {m : ℕ} {b A0 : ℤ} {v : Finset (ℤ × ℤ)}
    (hm : 0 < m) (hA0 : 0 < A0)
    {x1 x2 x3 x4 : ℤ × ℤ} {P1 a1 P2 a2 P3 a3 P4 a4 : ℤ}
    (hv : v = {x1, x2, x3, x4}) (hcard : v.card = 4)
    (hx1 : 0 < x1.1) (hx2 : 0 < x2.1)
    (hP1 : P1 ^ 2 = A0 * x1.1) (hP2 : P2 ^ 2 = A0 * x2.1)
    (hP3 : P3 ^ 2 = A0 * x3.1) (hP4 : P4 ^ 2 = A0 * x4.1)
    (ha1 : a1 ^ 2 = A0 * (b * x1.1 - 2 * (m : ℤ) * x1.2))
    (ha2 : a2 ^ 2 = A0 * (b * x2.1 - 2 * (m : ℤ) * x2.2))
    (ha3 : a3 ^ 2 = A0 * (b * x3.1 - 2 * (m : ℤ) * x3.2))
    (ha4 : a4 ^ 2 = A0 * (b * x4.1 - 2 * (m : ℤ) * x4.2))
    (hsq12 : ∃ j l : ℤ, x1.1 * x2.1 = j ^ 2 ∧ x1.1 * x2.2 + x2.1 * x1.2 + 2 * (m : ℤ) = 2 * j * l ∧
      x1.2 * x2.2 + b = l ^ 2)
    (h12 : |P1 * a2 - P2 * a1| = A0 * (2 * (m : ℤ)))
    (h13 : |P1 * a3 - P3 * a1| = A0 * (2 * (m : ℤ)))
    (h23 : |P2 * a3 - P3 * a2| = A0 * (2 * (m : ℤ)))
    (h14 : |P1 * a4 - P4 * a1| = A0 * (2 * (m : ℤ)))
    (h24 : |P2 * a4 - P4 * a2| = A0 * (2 * (m : ℤ)))
    (h34 : |P3 * a4 + P4 * a3| = A0 * (2 * (m : ℤ))) :
    Nonempty (BaseData m b v) := by
  have hN : 0 < A0 * (2 * (m : ℤ)) := by positivity
  rcases cramer_basis hN h12 h13 h23 with ⟨e31, e32, h31s, h32s, hP3e, ha3e⟩
  rcases cramer_basis hN h12 h14 h24 with ⟨e41, e42, h41s, h42s, hP4e, ha4e⟩
  have h34_neq : x3 ≠ x4 := by
    intro heq; rw [heq] at hv
    have hc : v.card ≤ 3 := by
      rw [hv]
      have : ({x1, x2, x4, x4} : Finset (ℤ × ℤ)) = {x1, x2, x4} := by ext z; simp
      rw [this]
      exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
        (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (Finset.card_singleton _).le)))
    omega
  have hsq34_neq : (P3 ^ 2, a3 ^ 2) ≠ (P4 ^ 2, a4 ^ 2) := by
    intro heq
    have hP34 : P3 ^ 2 = P4 ^ 2 := congr_arg Prod.fst heq
    have ha34 : a3 ^ 2 = a4 ^ 2 := congr_arg Prod.snd heq
    have hAeq : x3.1 = x4.1 := mul_left_cancel₀ (ne_of_gt hA0) (hP3.symm.trans (hP34.trans hP4))
    have hBeq : x3.2 = x4.2 := by
      have h2 := mul_left_cancel₀ (ne_of_gt hA0) (ha3.symm.trans (ha34.trans ha4))
      rw [hAeq] at h2
      have h2m : (2 * (m : ℤ)) ≠ 0 := by positivity
      exact mul_left_cancel₀ h2m (by linarith only [h2])
    exact h34_neq (Prod.ext hAeq hBeq)
  set s3 := e31 * e32
  set s4 := e41 * e42
  have hP3' : e31 * P3 = P1 + s3 * P2 := by rw [hP3e]; rcases h31s with rfl | rfl <;> dsimp [s3] <;> ring
  have ha3' : e31 * a3 = a1 + s3 * a2 := by rw [ha3e]; rcases h31s with rfl | rfl <;> dsimp [s3] <;> ring
  have hP4' : e41 * P4 = P1 + s4 * P2 := by rw [hP4e]; rcases h41s with rfl | rfl <;> dsimp [s4] <;> ring
  have ha4' : e41 * a4 = a1 + s4 * a2 := by rw [ha4e]; rcases h41s with rfl | rfl <;> dsimp [s4] <;> ring
  have hs3 : s3 = 1 ∨ s3 = -1 := by rcases h31s with rfl | rfl <;> rcases h32s with rfl | rfl <;> simp [s3]
  have hs4 : s4 = 1 ∨ s4 = -1 := by rcases h41s with rfl | rfl <;> rcases h42s with rfl | rfl <;> simp [s4]
  have hs_ne : s3 ≠ s4 := by
    intro hss; apply hsq34_neq; refine Prod.ext ?_ ?_
    · have h1 : (e31 * P3) ^ 2 = P3 ^ 2 := by rcases h31s with rfl | rfl <;> ring
      have h2 : (e41 * P4) ^ 2 = P4 ^ 2 := by rcases h41s with rfl | rfl <;> ring
      rw [← h1, ← h2, hP3', hP4', hss]
    · have h1 : (e31 * a3) ^ 2 = a3 ^ 2 := by rcases h31s with rfl | rfl <;> ring
      have h2 : (e41 * a4) ^ 2 = a4 ^ 2 := by rcases h41s with rfl | rfl <;> ring
      rw [← h1, ← h2, ha3', ha4', hss]
  have hs_prod : s3 * s4 = -1 ∧ s3 + s4 = 0 := by
    rcases hs3 with h3 | h3 <;> rcases hs4 with h4 | h4 <;> simp_all
  have h2w : |2 * (P1 * a1 - P2 * a2)| = A0 * (2 * (m : ℤ)) := by
    have hmul : (e31 * P3) * (e41 * a4) + (e41 * P4) * (e31 * a3) = 2 * (P1 * a1 - P2 * a2) := by
      rw [hP3', ha3', hP4', ha4']
      calc (P1 + s3 * P2) * (a1 + s4 * a2) + (P1 + s4 * P2) * (a1 + s3 * a2)
          = 2 * P1 * a1 + (s3 + s4) * (P1 * a2 + P2 * a1) + 2 * (s3 * s4) * P2 * a2 := by ring
        _ = 2 * (P1 * a1 - P2 * a2) := by rw [hs_prod.1, hs_prod.2]; ring
    have habs : |(e31 * P3) * (e41 * a4) + (e41 * P4) * (e31 * a3)| = |P3 * a4 + P4 * a3| := by
      rw [show (e31 * P3) * (e41 * a4) + (e41 * P4) * (e31 * a3) = (e31 * e41) * (P3 * a4 + P4 * a3) by ring,
        abs_mul]
      rcases h31s with rfl | rfl <;> rcases h41s with rfl | rfl <;> norm_num
    rw [← hmul, habs, h34]
  have hA1_ne_A2 : x1.1 ≠ x2.1 := by
    intro hAeq
    have h1 : 4 * (P1 ^ 2 - P2 ^ 2) * (a1 ^ 2 - a2 ^ 2) =
        (2 * (P1 * a1 - P2 * a2)) ^ 2 - 4 * (P1 * a2 - P2 * a1) ^ 2 := by ring
    have hPeq : P1 ^ 2 - P2 ^ 2 = 0 := by rw [hP1, hP2, hAeq, sub_self]
    have hd2 : (P1 * a2 - P2 * a1) ^ 2 = (A0 * (2 * (m : ℤ))) ^ 2 := by rw [← sq_abs, h12]
    have hw2 : (2 * (P1 * a1 - P2 * a2)) ^ 2 = (A0 * (2 * (m : ℤ))) ^ 2 := by rw [← sq_abs, h2w]
    rw [hPeq, hd2, hw2] at h1
    nlinarith only [h1, sq_pos_of_pos hN]
  rcases hsq12 with ⟨j, l, hj, hjl, hl⟩
  have hP1P2_sq : (P1 * P2) ^ 2 = (A0 * j) ^ 2 := by
    calc (P1 * P2) ^ 2 = P1 ^ 2 * P2 ^ 2 := by ring
      _ = (A0 * x1.1) * (A0 * x2.1) := by rw [hP1, hP2]
      _ = A0 ^ 2 * j ^ 2 := by rw [← hj]; ring
      _ = (A0 * j) ^ 2 := by ring
  obtain ⟨j0, l0, hP1P2, hj0, hjl0, hl0⟩ :
      ∃ j0 l0 : ℤ, P1 * P2 = A0 * j0 ∧ x1.1 * x2.1 = j0 ^ 2 ∧
        x1.1 * x2.2 + x2.1 * x1.2 + 2 * (m : ℤ) = 2 * j0 * l0 ∧ x1.2 * x2.2 + b = l0 ^ 2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hP1P2_sq with h | h
    · exact ⟨j, l, h, hj, hjl, hl⟩
    · exact ⟨-j, -l, by linarith only [h], by rw [neg_sq]; exact hj,
        by linarith only [hjl], by rw [neg_sq]; exact hl⟩
  have hj0_ne : j0 ≠ 0 := by intro h0; rw [h0] at hj0; nlinarith only [hj0, hx1, hx2]
  have hl0_eq : A0 * (2 * (m : ℤ)) * l0 = b * P1 * P2 - a1 * a2 := by
    have h2Aj : 2 * (A0 * j0) ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero (ne_of_gt hA0) hj0_ne)
    apply mul_left_cancel₀ h2Aj
    have hd2 : (P1 * a2 - P2 * a1) ^ 2 = (A0 * (2 * (m : ℤ))) ^ 2 := by rw [← sq_abs, h12]
    calc 2 * (A0 * j0) * (A0 * (2 * (m : ℤ)) * l0)
        = A0 ^ 2 * (2 * (m : ℤ)) * (2 * j0 * l0) := by ring
      _ = A0 ^ 2 * (2 * (m : ℤ)) * (x1.1 * x2.2 + x2.1 * x1.2 + 2 * (m : ℤ)) := by rw [hjl0]
      _ = 2 * b * P1 ^ 2 * P2 ^ 2 + (A0 * (2 * (m : ℤ))) ^ 2 - P1 ^ 2 * a2 ^ 2 - P2 ^ 2 * a1 ^ 2 := by
          rw [hP1, hP2, ha1, ha2]; ring
      _ = 2 * b * P1 ^ 2 * P2 ^ 2 + (P1 * a2 - P2 * a1) ^ 2 - P1 ^ 2 * a2 ^ 2 - P2 ^ 2 * a1 ^ 2 := by
          rw [← hd2]
      _ = 2 * (P1 * P2) * (b * P1 * P2 - a1 * a2) := by ring
      _ = 2 * (A0 * j0) * (b * P1 * P2 - a1 * a2) := by rw [hP1P2]
  have hx3_eq : x3 = (x1.1 + x2.1 + 2 * s3 * j0, x1.2 + x2.2 + 2 * s3 * l0) :=
    single_S_comp hA0 hN (by rcases hs3 with h | h <;> simp [h]) hP1 hP2 ha1 ha2 hP1P2 hl0_eq hP3 ha3
      (by have : (e31 * P3) ^ 2 = P3 ^ 2 := by rcases h31s with rfl | rfl <;> ring
          rw [← this, hP3'])
      (by have : (e31 * a3) ^ 2 = a3 ^ 2 := by rcases h31s with rfl | rfl <;> ring
          rw [← this, ha3'])
  have hx4_eq : x4 = (x1.1 + x2.1 + 2 * s4 * j0, x1.2 + x2.2 + 2 * s4 * l0) :=
    single_S_comp hA0 hN (by rcases hs4 with h | h <;> simp [h]) hP1 hP2 ha1 ha2 hP1P2 hl0_eq hP4 ha4
      (by have : (e41 * P4) ^ 2 = P4 ^ 2 := by rcases h41s with rfl | rfl <;> ring
          rw [← this, hP4'])
      (by have : (e41 * a4) ^ 2 = a4 ^ 2 := by rcases h41s with rfl | rfl <;> ring
          rw [← this, ha4'])
  obtain ⟨eps, heps, hd_eq⟩ : ∃ eps : ℤ, (eps = 1 ∨ eps = -1) ∧
      P1 * a2 - P2 * a1 = 2 * eps * (P1 * a1 - P2 * a2) := by
    rcases abs_eq_abs.mp (h12.trans h2w.symm) with h | h
    · exact ⟨1, Or.inl rfl, by linarith only [h]⟩
    · exact ⟨-1, Or.inr rfl, by linarith only [h]⟩
  have ⟨hT1_eq, hT2_eq⟩ := single_S_core (m := m) hA0 heps hP1 hP2 ha1 ha2 hP1P2 h2w hd_eq
  have hsigns : (s3 * j0 = -(-eps * j0) ∧ s3 * l0 = -(-eps * l0) ∧ s4 * j0 = -eps * j0 ∧ s4 * l0 = -eps * l0) ∨
      (s3 * j0 = -eps * j0 ∧ s3 * l0 = -eps * l0 ∧ s4 * j0 = -(-eps * j0) ∧ s4 * l0 = -(-eps * l0)) := by
    rcases heps with rfl | rfl <;> rcases hs3 with h3 | h3 <;> rcases hs4 with h4 | h4
    all_goals try (exfalso; exact hs_ne (h3.trans h4.symm))
    all_goals (rw [h3, h4])
    · left; exact ⟨by ring, by ring, by ring, by ring⟩
    · right; exact ⟨by ring, by ring, by ring, by ring⟩
    · right; exact ⟨by ring, by ring, by ring, by ring⟩
    · left; exact ⟨by ring, by ring, by ring, by ring⟩
  have heps2 : eps ^ 2 = 1 := by rcases heps with rfl | rfl <;> norm_num
  have hrho_sq : x1.1 * x2.1 = (-eps * j0) ^ 2 := by rw [mul_pow, neg_sq, heps2, one_mul]; exact hj0
  have hmid : x1.1 * x2.2 + x2.1 * x1.2 + 2 * (m : ℤ) = 2 * (-eps * j0) * (-eps * l0) := by
    calc x1.1 * x2.2 + x2.1 * x1.2 + 2 * (m : ℤ) = 2 * j0 * l0 := hjl0
      _ = 2 * eps ^ 2 * j0 * l0 := by rw [heps2, mul_one]
      _ = 2 * (-eps * j0) * (-eps * l0) := by ring
  have hconst : x1.2 * x2.2 + b = (-eps * l0) ^ 2 := by rw [mul_pow, neg_sq, heps2, one_mul]; exact hl0
  have hv_pair : v = {x1, x2,
      (x1.1 + x2.1 - 2 * (-eps * j0), x1.2 + x2.2 - 2 * (-eps * l0)),
      (x1.1 + x2.1 + 2 * (-eps * j0), x1.2 + x2.2 + 2 * (-eps * l0))} := by
    rw [hv, hx3_eq, hx4_eq]
    rcases hsigns with ⟨a, b', c', d'⟩ | ⟨a, b', c', d'⟩
    · have h3 : (x1.1 + x2.1 + 2 * s3 * j0, x1.2 + x2.2 + 2 * s3 * l0) =
          (x1.1 + x2.1 - 2 * (-eps * j0), x1.2 + x2.2 - 2 * (-eps * l0)) :=
        Prod.ext (by linarith only [a]) (by linarith only [b'])
      have h4 : (x1.1 + x2.1 + 2 * s4 * j0, x1.2 + x2.2 + 2 * s4 * l0) =
          (x1.1 + x2.1 + 2 * (-eps * j0), x1.2 + x2.2 + 2 * (-eps * l0)) :=
        Prod.ext (by linarith only [c']) (by linarith only [d'])
      rw [h3, h4]
    · have h3 : (x1.1 + x2.1 + 2 * s3 * j0, x1.2 + x2.2 + 2 * s3 * l0) =
          (x1.1 + x2.1 + 2 * (-eps * j0), x1.2 + x2.2 + 2 * (-eps * l0)) :=
        Prod.ext (by linarith only [a]) (by linarith only [b'])
      have h4 : (x1.1 + x2.1 + 2 * s4 * j0, x1.2 + x2.2 + 2 * s4 * l0) =
          (x1.1 + x2.1 - 2 * (-eps * j0), x1.2 + x2.2 - 2 * (-eps * l0)) :=
        Prod.ext (by linarith only [c']) (by linarith only [d'])
      rw [h3, h4, Finset.pair_comm]
  exact BaseData.mk_ordered (rho := -eps * j0) (cR := -eps * l0)
    hx1 hx2 hA1_ne_A2 hrho_sq hmid hconst hT1_eq hT2_eq hv_pair

private lemma quad_base_pair {m : ℕ} {b : ℤ} {c : ℕ} (hm : 0 < m)
    {v : Finset (ℤ × ℤ)} (hv : v ∈ classSet m b c) :
    Nonempty (BaseData m b v) := by
  rcases hv with ⟨hcard, hpos, hpair, _⟩
  obtain ⟨x0, x1, x2, x3, h01, h02, h03, h12, h13, h23, hveq⟩ := Finset.card_eq_four.mp hcard
  let xs : Fin 4 → ℤ × ℤ := fin4 x0 x1 x2 x3
  have hmem : ∀ i : Fin 4, xs i ∈ v := by intro i; fin_cases i <;> simp [xs, fin4, hveq]
  have hinj : Function.Injective xs := by
    intro i j hij
    change fin4 x0 x1 x2 x3 i = fin4 x0 x1 x2 x3 j at hij
    fin_cases i <;> fin_cases j <;> simp only [fin4] at hij
    all_goals first | rfl | exact absurd hij h01 | exact absurd hij.symm h01 |
      exact absurd hij h02 | exact absurd hij.symm h02 |
      exact absurd hij h03 | exact absurd hij.symm h03 |
      exact absurd hij h12 | exact absurd hij.symm h12 |
      exact absurd hij h13 | exact absurd hij.symm h13 |
      exact absurd hij h23 | exact absurd hij.symm h23
  have hpos_i : ∀ i : Fin 4, 0 < (xs i).1 := fun i => hpos _ (hmem i)
  have hpair_ij : ∀ i j : Fin 4, i ≠ j →
      ∃ j0 l0 : ℤ, (xs i).1 * (xs j).1 = j0 ^ 2 ∧
        (xs i).1 * (xs j).2 + (xs j).1 * (xs i).2 + 2 * (m : ℤ) = 2 * j0 * l0 ∧
        (xs i).2 * (xs j).2 + b = l0 ^ 2 := fun i j hij =>
    pair_sq_iff.mp (hpair _ (hmem i) _ (hmem j) (fun heq => hij (hinj heq)))
  set A0 := x0.1
  have hA0 : 0 < A0 := hpos_i 0
  have hexP : ∀ i : Fin 4, ∃ P : ℤ, 0 < P ∧ P ^ 2 = A0 * (xs i).1 := by
    intro i
    by_cases hi : i = 0
    · subst hi; exact ⟨A0, hA0, by dsimp [xs, fin4, A0]; ring⟩
    · rcases hpair_ij 0 i (Ne.symm hi) with ⟨j0, _, hj0, _, _⟩
      have hjne : j0 ≠ 0 := by
        intro h0; rw [h0] at hj0
        have h0p := hpos_i 0; have hip := hpos_i i
        nlinarith only [hj0, h0p, hip]
      exact ⟨|j0|, abs_pos.mpr hjne, by rw [sq_abs]; exact hj0.symm⟩
  choose P hPpos hPsq using hexP
  have hexA : ∀ i : Fin 4, ∃ a : ℤ,
      a ^ 2 = A0 * (b * (xs i).1 - 2 * (m : ℤ) * (xs i).2) := by
    intro i
    obtain ⟨k, hki⟩ : ∃ k : Fin 4, k ≠ i := by
      by_cases hi : i = 0
      · exact ⟨1, by rw [hi]; decide⟩
      · exact ⟨0, Ne.symm hi⟩
    rcases hpair_ij i k (Ne.symm hki) with ⟨j0, l0, hj0, hjl0, hl0⟩
    set Ai := (xs i).1; set Bi := (xs i).2
    have hAi : 0 < Ai := hpos_i i
    have hAT : Ai * (b * Ai - 2 * (m : ℤ) * Bi) = (Ai * l0 - Bi * j0) ^ 2 := by
      have : (Ai * l0 - Bi * j0) ^ 2 = Ai ^ 2 * l0 ^ 2 - Ai * Bi * (2 * j0 * l0) + Bi ^ 2 * j0 ^ 2 := by ring
      rw [this, ← hl0, ← hjl0, ← hj0]; ring
    have hdvd2 : Ai ^ 2 ∣ (P i * (Ai * l0 - Bi * j0)) ^ 2 := by
      refine ⟨A0 * (b * Ai - 2 * (m : ℤ) * Bi), ?_⟩
      calc (P i * (Ai * l0 - Bi * j0)) ^ 2 = (P i) ^ 2 * (Ai * l0 - Bi * j0) ^ 2 := by ring
        _ = (A0 * Ai) * (Ai * (b * Ai - 2 * (m : ℤ) * Bi)) := by rw [hPsq i, hAT]
        _ = Ai ^ 2 * (A0 * (b * Ai - 2 * (m : ℤ) * Bi)) := by ring
    obtain ⟨a, ha⟩ := int_sq_dvd_sq hdvd2
    refine ⟨a, mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hAi)) ?_⟩
    calc Ai ^ 2 * a ^ 2 = (Ai * a) ^ 2 := by ring
      _ = (P i * (Ai * l0 - Bi * j0)) ^ 2 := by rw [← ha]
      _ = (P i) ^ 2 * (Ai * l0 - Bi * j0) ^ 2 := by ring
      _ = (A0 * Ai) * (Ai * (b * Ai - 2 * (m : ℤ) * Bi)) := by rw [hPsq i, hAT]
      _ = Ai ^ 2 * (A0 * (b * Ai - 2 * (m : ℤ) * Bi)) := by ring
  choose a0 ha0sq using hexA
  have h2m : 0 < 2 * (m : ℤ) := by positivity
  have hedge : ∀ (f : Fin 4 → ℤ), (∀ i, (f i) ^ 2 = A0 * (b * (xs i).1 - 2 * (m : ℤ) * (xs i).2)) →
      ∀ i j : Fin 4, i ≠ j →
      |P i * f j - P j * f i| = A0 * (2 * (m : ℤ)) ∨
      |P i * f j + P j * f i| = A0 * (2 * (m : ℤ)) := fun f hf i j hij =>
    edge_D_or_S_pos hA0 h2m (hPsq i) (hPsq j) (hf i) (hf j) (hpair_ij i j hij)
  have horient : ∀ i : Fin 4, i ≠ 0 → ∃ ai : ℤ, ai ^ 2 = (a0 i) ^ 2 ∧
      |P 0 * ai - P i * a0 0| = A0 * (2 * (m : ℤ)) := by
    intro i hi
    rcases hedge a0 ha0sq 0 i (Ne.symm hi) with hD | hS
    · exact ⟨a0 i, rfl, hD⟩
    · refine ⟨-(a0 i), neg_sq _, ?_⟩
      rw [show P 0 * (-a0 i) - P i * a0 0 = -(P 0 * a0 i + P i * a0 0) by ring, abs_neg]; exact hS
  obtain ⟨a1, ha1_sq, hD01⟩ := horient 1 (by decide)
  obtain ⟨a2, ha2_sq, hD02⟩ := horient 2 (by decide)
  obtain ⟨a3, ha3_sq, hD03⟩ := horient 3 (by decide)
  let a : Fin 4 → ℤ := fin4 (a0 0) a1 a2 a3
  have hasq : ∀ i : Fin 4, (a i) ^ 2 = A0 * (b * (xs i).1 - 2 * (m : ℤ) * (xs i).2) := by
    intro i; fin_cases i
    · exact ha0sq 0
    · dsimp [a, fin4]; rw [ha1_sq]; exact ha0sq 1
    · dsimp [a, fin4]; rw [ha2_sq]; exact ha0sq 2
    · dsimp [a, fin4]; rw [ha3_sq]; exact ha0sq 3
  have hD01' : |P 0 * a 1 - P 1 * a 0| = A0 * (2 * (m : ℤ)) := hD01
  have hD02' : |P 0 * a 2 - P 2 * a 0| = A0 * (2 * (m : ℤ)) := hD02
  have hD03' : |P 0 * a 3 - P 3 * a 0| = A0 * (2 * (m : ℤ)) := hD03
  have h12DS := hedge a hasq 1 2 (by decide)
  have h13DS := hedge a hasq 1 3 (by decide)
  have h23DS := hedge a hasq 2 3 (by decide)
  have hN : 0 < A0 * (2 * (m : ℤ)) := by positivity
  have hsymmD : ∀ u1 v1 u2 v2 : ℤ, |u2 * v1 - u1 * v2| = |u1 * v2 - u2 * v1| := fun u1 v1 u2 v2 => by
    rw [← abs_neg]; congr 1; ring
  have run_extract : ∀ (i0 i1 i2 i3 : Fin 4) (s0 s1 s2 s3 : ℤ),
      s0 ^ 2 = 1 → s1 ^ 2 = 1 → s2 ^ 2 = 1 → s3 ^ 2 = 1 →
      v = {xs i0, xs i1, xs i2, xs i3} → i0 ≠ i1 →
      |P i0 * (s1 * a i1) - P i1 * (s0 * a i0)| = A0 * (2 * (m : ℤ)) →
      |P i0 * (s2 * a i2) - P i2 * (s0 * a i0)| = A0 * (2 * (m : ℤ)) →
      |P i1 * (s2 * a i2) - P i2 * (s1 * a i1)| = A0 * (2 * (m : ℤ)) →
      |P i0 * (s3 * a i3) - P i3 * (s0 * a i0)| = A0 * (2 * (m : ℤ)) →
      |P i1 * (s3 * a i3) - P i3 * (s1 * a i1)| = A0 * (2 * (m : ℤ)) →
      |P i2 * (s3 * a i3) + P i3 * (s2 * a i2)| = A0 * (2 * (m : ℤ)) →
      Nonempty (BaseData m b v) := fun i0 i1 i2 i3 s0 s1 s2 s3 hs0 hs1 hs2 hs3 hvp hi01
      hd01 hd02 hd12 hd03 hd13 hs23 =>
    single_S_extract hm hA0 hvp hcard (hpos_i i0) (hpos_i i1)
      (hPsq i0) (hPsq i1) (hPsq i2) (hPsq i3)
      (by rw [mul_pow, hs0, one_mul]; exact hasq i0)
      (by rw [mul_pow, hs1, one_mul]; exact hasq i1)
      (by rw [mul_pow, hs2, one_mul]; exact hasq i2)
      (by rw [mul_pow, hs3, one_mul]; exact hasq i3)
      (hpair_ij i0 i1 hi01) hd01 hd02 hd12 hd03 hd13 hs23
  rcases h12DS with h12D | h12S <;> rcases h13DS with h13D | h13S <;> rcases h23DS with h23D | h23S
  · exact False.elim (all_D_impossible hN hD01' hD02' h12D hD03' h13D h23D)
  · exact run_extract 0 1 2 3 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hveq (by decide) (by simp only [one_mul]; exact hD01') (by simp only [one_mul]; exact hD02')
      (by simp only [one_mul]; exact h12D) (by simp only [one_mul]; exact hD03')
      (by simp only [one_mul]; exact h13D) (by simp only [one_mul]; exact h23S)
  · exact run_extract 0 2 1 3 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hveq]; ext z; simp only [xs, fin4, Finset.mem_insert, Finset.mem_singleton]; tauto)
      (by decide) (by simp only [one_mul]; exact hD02') (by simp only [one_mul]; exact hD01')
      (by simp only [one_mul]; rw [hsymmD]; exact h12D)
      (by simp only [one_mul]; exact hD03') (by simp only [one_mul]; exact h23D)
      (by simp only [one_mul]; exact h13S)
  · exact run_extract 1 2 0 3 1 1 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hveq]; ext z; simp only [xs, fin4, Finset.mem_insert, Finset.mem_singleton]; tauto)
      (by decide) (by simp only [one_mul]; exact h12D)
      (by simp only [one_mul]; rw [hsymmD]; exact hD01')
      (by simp only [one_mul]; rw [hsymmD]; exact hD02')
      (by rw [show P 1 * (-1 * a 3) - P 3 * (1 * a 1) = -(P 1 * a 3 + P 3 * a 1) by ring, abs_neg]; exact h13S)
      (by rw [show P 2 * (-1 * a 3) - P 3 * (1 * a 2) = -(P 2 * a 3 + P 3 * a 2) by ring, abs_neg]; exact h23S)
      (by rw [show P 0 * (-1 * a 3) + P 3 * (1 * a 0) = -(P 0 * a 3 - P 3 * a 0) by ring, abs_neg]; exact hD03')
  · exact run_extract 0 3 1 2 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hveq]; ext z; simp only [xs, fin4, Finset.mem_insert, Finset.mem_singleton]; tauto)
      (by decide) (by simp only [one_mul]; exact hD03') (by simp only [one_mul]; exact hD01')
      (by simp only [one_mul]; rw [hsymmD]; exact h13D)
      (by simp only [one_mul]; exact hD02')
      (by simp only [one_mul]; rw [hsymmD]; exact h23D)
      (by simp only [one_mul]; exact h12S)
  · exact run_extract 1 3 0 2 1 1 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hveq]; ext z; simp only [xs, fin4, Finset.mem_insert, Finset.mem_singleton]; tauto)
      (by decide) (by simp only [one_mul]; exact h13D)
      (by simp only [one_mul]; rw [hsymmD]; exact hD01')
      (by simp only [one_mul]; rw [hsymmD]; exact hD03')
      (by rw [show P 1 * (-1 * a 2) - P 2 * (1 * a 1) = -(P 1 * a 2 + P 2 * a 1) by ring, abs_neg]; exact h12S)
      (by rw [show P 3 * (-1 * a 2) - P 2 * (1 * a 3) = -(P 2 * a 3 + P 3 * a 2) by ring, abs_neg]; exact h23S)
      (by rw [show P 0 * (-1 * a 2) + P 2 * (1 * a 0) = -(P 0 * a 2 - P 2 * a 0) by ring, abs_neg]; exact hD02')
  · exact run_extract 2 3 0 1 1 1 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hveq]; ext z; simp only [xs, fin4, Finset.mem_insert, Finset.mem_singleton]; tauto)
      (by decide) (by simp only [one_mul]; exact h23D)
      (by simp only [one_mul]; rw [hsymmD]; exact hD02')
      (by simp only [one_mul]; rw [hsymmD]; exact hD03')
      (by rw [show P 2 * (-1 * a 1) - P 1 * (1 * a 2) = -(P 1 * a 2 + P 2 * a 1) by ring, abs_neg]; exact h12S)
      (by rw [show P 3 * (-1 * a 1) - P 1 * (1 * a 3) = -(P 1 * a 3 + P 3 * a 1) by ring, abs_neg]; exact h13S)
      (by rw [show P 0 * (-1 * a 1) + P 1 * (1 * a 0) = -(P 0 * a 1 - P 1 * a 0) by ring, abs_neg]; exact hD01')
  · exfalso
    apply all_S_impossible hN (hPpos 0) (hPpos 1) (hPpos 2) (hPpos 3)
      (a1 := -a 0) (a2 := a 1) (a3 := a 2) (a4 := a 3)
    · rw [show P 0 * a 1 + P 1 * (-a 0) = P 0 * a 1 - P 1 * a 0 by ring]; exact hD01'
    · rw [show P 0 * a 2 + P 2 * (-a 0) = P 0 * a 2 - P 2 * a 0 by ring]; exact hD02'
    · rw [show P 0 * a 3 + P 3 * (-a 0) = P 0 * a 3 - P 3 * a 0 by ring]; exact hD03'
    · exact h12S
    · exact h13S
    · exact h23S
    · intro i j hij heq
      have hPfin : ∀ r : Fin 4, fin4 (P 0) (P 1) (P 2) (P 3) r = P r := fun r => by fin_cases r <;> rfl
      have hafin : ∀ r : Fin 4, fin4 (-a 0) (a 1) (a 2) (a 3) r ^ 2 = (a r) ^ 2 := fun r => by
        fin_cases r <;> simp [fin4]
      have hsqP : (P i) ^ 2 = (P j) ^ 2 := by
        have h1 := congr_arg Prod.fst heq; dsimp only at h1; rwa [hPfin i, hPfin j] at h1
      have hsqa : (a i) ^ 2 = (a j) ^ 2 := by
        have h2 := congr_arg Prod.snd heq; dsimp only at h2; rwa [hafin i, hafin j] at h2
      rw [hPsq i, hPsq j] at hsqP
      rw [hasq i, hasq j] at hsqa
      have hAeq := mul_left_cancel₀ (ne_of_gt hA0) hsqP
      have hTeq := mul_left_cancel₀ (ne_of_gt hA0) hsqa
      rw [hAeq] at hTeq
      have hBeq : (xs i).2 = (xs j).2 := mul_left_cancel₀ (ne_of_gt h2m) (by linarith only [hTeq])
      exact hij (hinj (Prod.ext hAeq hBeq))

private lemma base_pair_unique {v : Finset (ℤ × ℤ)} (hcard : v.card = 4)
    (hpos : ∀ x ∈ v, 0 < x.1)
    {x1 x2 x3 x4 y1 y2 y3 y4 : ℤ × ℤ}
    (hv1 : v = {x1, x2, x3, x4}) (hv2 : v = {y1, y2, y3, y4})
    (hxgt : x2.1 < x1.1) (hygt : y2.1 < y1.1)
    (hsumx : x3.1 + x4.1 = 2 * (x1.1 + x2.1) ∧ x3.2 + x4.2 = 2 * (x1.2 + x2.2))
    (hsumy : y3.1 + y4.1 = 2 * (y1.1 + y2.1) ∧ y3.2 + y4.2 = 2 * (y1.2 + y2.2)) :
    x1 = y1 ∧ x2 = y2 := by
  have hdisj : ∀ a b c d : ℤ × ℤ, ({a, b, c, d} : Finset (ℤ × ℤ)).card = 4 →
      ∑ z ∈ ({a, b, c, d} : Finset (ℤ × ℤ)), z.1 = a.1 + b.1 + c.1 + d.1 ∧
      ∑ z ∈ ({a, b, c, d} : Finset (ℤ × ℤ)), z.2 = a.2 + b.2 + c.2 + d.2 := by
    intro a b c d hc
    have h1 : a ∉ ({b, c, d} : Finset (ℤ × ℤ)) := by
      intro hm; rw [Finset.insert_eq_of_mem hm] at hc
      have := le_trans (Finset.card_insert_le b {c, d})
        (Nat.succ_le_succ (le_trans (Finset.card_insert_le c {d}) (Nat.succ_le_succ (Finset.card_singleton d).le)))
      omega
    have hc3 : ({b, c, d} : Finset (ℤ × ℤ)).card = 3 := by rw [Finset.card_insert_of_notMem h1] at hc; omega
    have h2 : b ∉ ({c, d} : Finset (ℤ × ℤ)) := by
      intro hm; rw [Finset.insert_eq_of_mem hm] at hc3
      have := le_trans (Finset.card_insert_le c {d}) (Nat.succ_le_succ (Finset.card_singleton d).le)
      omega
    have hc2 : ({c, d} : Finset (ℤ × ℤ)).card = 2 := by rw [Finset.card_insert_of_notMem h2] at hc3; omega
    have h3 : c ∉ ({d} : Finset (ℤ × ℤ)) := by intro hm; rw [Finset.insert_eq_of_mem hm] at hc2; simp at hc2
    exact ⟨by rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]; ring,
      by rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]; ring⟩
  have hs1 := hdisj x1 x2 x3 x4 (by rw [← hv1]; exact hcard)
  have hs2 := hdisj y1 y2 y3 y4 (by rw [← hv2]; exact hcard)
  rw [← hv1] at hs1; rw [← hv2] at hs2
  have hsum1 : x1.1 + x2.1 = y1.1 + y2.1 := by linarith [hs1.1, hs2.1, hsumx.1, hsumy.1]
  have hsum2 : x1.2 + x2.2 = y1.2 + y2.2 := by linarith [hs1.2, hs2.2, hsumx.2, hsumy.2]
  have hy1m : y1 ∈ ({x1, x2, x3, x4} : Finset (ℤ × ℤ)) := by rw [← hv1, hv2]; simp
  have hy2m : y2 ∈ ({x1, x2, x3, x4} : Finset (ℤ × ℤ)) := by rw [← hv1, hv2]; simp
  have hx1p : 0 < x1.1 := hpos x1 (by rw [hv1]; simp)
  have hx2p : 0 < x2.1 := hpos x2 (by rw [hv1]; simp)
  have hy1ne2 : y1 ≠ y2 := fun h => by rw [h] at hygt; exact lt_irrefl _ hygt
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy1m hy2m
  have hpair_eq : (y1 = x1 ∧ y2 = x2) ∨ (y1 = x2 ∧ y2 = x1) := by
    rcases hy1m with rfl | rfl | rfl | rfl
    · left; exact ⟨rfl, Prod.ext (by linarith) (by linarith)⟩
    · right; exact ⟨rfl, Prod.ext (by linarith) (by linarith)⟩
    · rcases hy2m with rfl | rfl | rfl | rfl
      · right; exact ⟨Prod.ext (by linarith) (by linarith), rfl⟩
      · left; exact ⟨Prod.ext (by linarith) (by linarith), rfl⟩
      · exact False.elim (hy1ne2 rfl)
      · exfalso; linarith [hsum1, hsumx.1, hx1p, hx2p]
    · rcases hy2m with rfl | rfl | rfl | rfl
      · right; exact ⟨Prod.ext (by linarith) (by linarith), rfl⟩
      · left; exact ⟨Prod.ext (by linarith) (by linarith), rfl⟩
      · exfalso; linarith [hsum1, hsumx.1, hx1p, hx2p]
      · exact False.elim (hy1ne2 rfl)
  rcases hpair_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1.symm, h2.symm⟩
  · exfalso; rw [h1, h2] at hygt; linarith


private lemma local_div_iff {g f k s t : ℕ} {h u v : ℤ}
    (hf : f = 1 ∨ f = 3) (hk : k = 1 ∨ k = 2)
    (hcop_sft : Nat.Coprime s (f * t))
    (hpar : s * t % 2 = k % 2)
    (huv_diff : u - v = (k : ℤ) * s)
    (huv_sum : u + v = (f : ℤ) * k * t)
    (hcop_uv : Nat.Coprime u.natAbs v.natAbs) :
    ((2 * ((k : ℤ) ^ 2 * s * t)) ∣ (h * u ^ 2 - (g : ℤ) * ((4 - (f : ℤ)) * u - 2 * ((k : ℤ) * t)) ^ 2) ∧
     (2 * ((k : ℤ) ^ 2 * s * t)) ∣ (h * v ^ 2 - (g : ℤ) * ((4 - (f : ℤ)) * v - 2 * ((k : ℤ) * t)) ^ 2)) ↔
    ((2 : ℤ) ∣ h - g ∧ ((k : ℤ) ^ 3 * s) ∣ (f : ℤ) ^ 2 * h - g ∧
      ((k : ℤ) ^ 3 * t) ∣ h - (4 - (f : ℤ)) ^ 2 * g) := by
  set e : ℤ := 4 - (f : ℤ)
  set q0 : ℤ := (k : ℤ) * t
  set wu : ℤ := e * u - 2 * q0
  set wv : ℤ := e * v - 2 * q0
  set Hu : ℤ := h * u ^ 2 - (g : ℤ) * wu ^ 2
  set Hv : ℤ := h * v ^ 2 - (g : ℤ) * wv ^ 2
  set M : ℤ := (k : ℤ) ^ 2 * s * t
  set S0 : ℤ := (f : ℤ) ^ 2 * h - g
  set T0 : ℤ := h - e ^ 2 * g
  set Ds : ℤ := 2 * (k : ℤ) ^ 2 * s
  set Dt : ℤ := 2 * (k : ℤ) ^ 2 * t
  have hef : (f : ℤ) * e = 3 := by rcases hf with rfl | rfl <;> norm_num [e]
  have hfwu : (f : ℤ) * wu = u - 2 * v := by
    have : (f : ℤ) * q0 = u + v := by dsimp [q0]; linarith [huv_sum]
    calc (f : ℤ) * wu = ((f : ℤ) * e) * u - 2 * ((f : ℤ) * q0) := by dsimp [wu]; ring
      _ = u - 2 * v := by rw [hef, this]; ring
  have hfwv : (f : ℤ) * wv = v - 2 * u := by
    have : (f : ℤ) * q0 = u + v := by dsimp [q0]; linarith [huv_sum]
    calc (f : ℤ) * wv = ((f : ℤ) * e) * v - 2 * ((f : ℤ) * q0) := by dsimp [wv]; ring
      _ = v - 2 * u := by rw [hef, this]; ring
  have hid1u : (f : ℤ) ^ 2 * Hu = S0 * u ^ 2 + 4 * (g : ℤ) * v * (u - v) := by
    calc (f : ℤ) ^ 2 * Hu = (f : ℤ) ^ 2 * h * u ^ 2 - (g : ℤ) * ((f : ℤ) * wu) ^ 2 := by dsimp [Hu]; ring
      _ = (f : ℤ) ^ 2 * h * u ^ 2 - (g : ℤ) * (u - 2 * v) ^ 2 := by rw [hfwu]
      _ = S0 * u ^ 2 + 4 * (g : ℤ) * v * (u - v) := by dsimp [S0]; ring
  have hid1v : (f : ℤ) ^ 2 * Hv = S0 * v ^ 2 + 4 * (g : ℤ) * u * (v - u) := by
    calc (f : ℤ) ^ 2 * Hv = (f : ℤ) ^ 2 * h * v ^ 2 - (g : ℤ) * ((f : ℤ) * wv) ^ 2 := by dsimp [Hv]; ring
      _ = (f : ℤ) ^ 2 * h * v ^ 2 - (g : ℤ) * (v - 2 * u) ^ 2 := by rw [hfwv]
      _ = S0 * v ^ 2 + 4 * (g : ℤ) * u * (v - u) := by dsimp [S0]; ring
  have hid2u : Hu = S0 * wu ^ 2 + 4 * h * v * (u - v) := by
    have : S0 * wu ^ 2 + 4 * h * v * (u - v) =
        h * (((f : ℤ) * wu) ^ 2 + 4 * v * (u - v)) - (g : ℤ) * wu ^ 2 := by dsimp [S0]; ring
    rw [this, hfwu]; dsimp [Hu]; ring
  have hid2v : Hv = S0 * wv ^ 2 + 4 * h * u * (v - u) := by
    have : S0 * wv ^ 2 + 4 * h * u * (v - u) =
        h * (((f : ℤ) * wv) ^ 2 + 4 * u * (v - u)) - (g : ℤ) * wv ^ 2 := by dsimp [S0]; ring
    rw [this, hfwv]; dsimp [Hv]; ring
  have hid3u : Hu = T0 * u ^ 2 + 4 * (g : ℤ) * q0 * (e * u - q0) := by dsimp [Hu, T0, wu]; ring
  have hid3v : Hv = T0 * v ^ 2 + 4 * (g : ℤ) * q0 * (e * v - q0) := by dsimp [Hv, T0, wv]; ring
  have hDs_4uv : Ds ∣ 4 * (u - v) := by
    rw [huv_diff]; rcases hk with rfl | rfl
    · exact ⟨2, by dsimp [Ds]; ring⟩
    · exact ⟨1, by dsimp [Ds]; ring⟩
  have hDt_4q0 : Dt ∣ 4 * q0 := by
    dsimp [q0]; rcases hk with rfl | rfl
    · exact ⟨2, by dsimp [Dt]; ring⟩
    · exact ⟨1, by dsimp [Dt]; ring⟩
  have hDs_2M : Ds ∣ 2 * M := ⟨t, by dsimp [Ds, M]; ring⟩
  have hDt_2M : Dt ∣ 2 * M := ⟨s, by dsimp [Dt, M]; ring⟩
  have hcop_uv2 : Nat.Coprime (u ^ 2).natAbs (v ^ 2).natAbs := by
    rw [Int.natAbs_pow, Int.natAbs_pow]; exact (hcop_uv.pow_left 2).pow_right 2
  constructor
  · rintro ⟨hHu, hHv⟩
    have hDs_S0u : Ds ∣ S0 * u ^ 2 := by
      have h1 : Ds ∣ (f : ℤ) ^ 2 * Hu := dvd_mul_of_dvd_right (dvd_trans hDs_2M hHu) _
      rw [hid1u] at h1
      rcases hDs_4uv with ⟨q, hq⟩
      exact (dvd_add_left ⟨(g : ℤ) * v * q, by
        calc 4 * (g : ℤ) * v * (u - v) = (g : ℤ) * v * (4 * (u - v)) := by ring
          _ = (g : ℤ) * v * (Ds * q) := by rw [hq]
          _ = Ds * ((g : ℤ) * v * q) := by ring⟩).mp h1
    have hDs_S0v : Ds ∣ S0 * v ^ 2 := by
      have h1 : Ds ∣ (f : ℤ) ^ 2 * Hv := dvd_mul_of_dvd_right (dvd_trans hDs_2M hHv) _
      rw [hid1v] at h1
      rcases hDs_4uv with ⟨q, hq⟩
      exact (dvd_add_left ⟨-(g : ℤ) * u * q, by
        calc 4 * (g : ℤ) * u * (v - u) = -(g : ℤ) * u * (4 * (u - v)) := by ring
          _ = -(g : ℤ) * u * (Ds * q) := by rw [hq]
          _ = Ds * (-(g : ℤ) * u * q) := by ring⟩).mp h1
    have hDs_S0 : Ds ∣ S0 := int_dvd_of_dvd_mul_coprime hcop_uv2 hDs_S0u hDs_S0v
    have hDt_T0u : Dt ∣ T0 * u ^ 2 := by
      have h1 : Dt ∣ Hu := dvd_trans hDt_2M hHu
      rw [hid3u] at h1
      rcases hDt_4q0 with ⟨q, hq⟩
      exact (dvd_add_left ⟨(g : ℤ) * (e * u - q0) * q, by
        calc 4 * (g : ℤ) * q0 * (e * u - q0) = (g : ℤ) * (e * u - q0) * (4 * q0) := by ring
          _ = (g : ℤ) * (e * u - q0) * (Dt * q) := by rw [hq]
          _ = Dt * ((g : ℤ) * (e * u - q0) * q) := by ring⟩).mp h1
    have hDt_T0v : Dt ∣ T0 * v ^ 2 := by
      have h1 : Dt ∣ Hv := dvd_trans hDt_2M hHv
      rw [hid3v] at h1
      rcases hDt_4q0 with ⟨q, hq⟩
      exact (dvd_add_left ⟨(g : ℤ) * (e * v - q0) * q, by
        calc 4 * (g : ℤ) * q0 * (e * v - q0) = (g : ℤ) * (e * v - q0) * (4 * q0) := by ring
          _ = (g : ℤ) * (e * v - q0) * (Dt * q) := by rw [hq]
          _ = Dt * ((g : ℤ) * (e * v - q0) * q) := by ring⟩).mp h1
    have hDt_T0 : Dt ∣ T0 := int_dvd_of_dvd_mul_coprime hcop_uv2 hDt_T0u hDt_T0v
    have hkDs : (k : ℤ) ^ 3 * s ∣ Ds := by
      rcases hk with rfl | rfl
      · exact ⟨2, by dsimp [Ds]; ring⟩
      · exact ⟨1, by dsimp [Ds]; ring⟩
    have hkDt : (k : ℤ) ^ 3 * t ∣ Dt := by
      rcases hk with rfl | rfl
      · exact ⟨2, by dsimp [Dt]; ring⟩
      · exact ⟨1, by dsimp [Dt]; ring⟩
    refine ⟨?_, dvd_trans hkDs hDs_S0, dvd_trans hkDt hDt_T0⟩
    have h2S0 : (2 : ℤ) ∣ S0 := dvd_trans ⟨(k : ℤ) ^ 2 * s, by dsimp [Ds]; ring⟩ hDs_S0
    rcases h2S0 with ⟨q, hq⟩
    rcases hf with rfl | rfl
    · exact ⟨q, by dsimp [S0] at hq; linarith only [hq]⟩
    · exact ⟨q - 4 * h, by dsimp [S0] at hq; linarith only [hq]⟩
  · rintro ⟨h2hg, hk3s, hk3t⟩
    have hDs_S0 : Ds ∣ S0 := by
      rcases hk with rfl | rfl
      · have hs_odd : s % 2 = 1 := (odd_of_mul_odd hpar).1
        have h2S0 : (2 : ℤ) ∣ S0 := by
          rcases h2hg with ⟨q, hq⟩
          rcases hf with rfl | rfl
          · exact ⟨q, by dsimp [S0]; linarith only [hq]⟩
          · exact ⟨q + 4 * h, by dsimp [S0]; linarith only [hq]⟩
        have hcop2s : Nat.Coprime (2 : ℤ).natAbs (s : ℤ).natAbs := by
          simpa using coprime_two_of_odd hs_odd
        simpa [Ds] using int_mul_dvd_of_coprime hcop2s h2S0 (by simpa using hk3s)
      · simpa [Ds] using hk3s
    have hDt_T0 : Dt ∣ T0 := by
      rcases hk with rfl | rfl
      · have ht_odd : t % 2 = 1 := (odd_of_mul_odd hpar).2
        have h2T0 : (2 : ℤ) ∣ T0 := by
          rcases h2hg with ⟨q, hq⟩
          rcases hf with rfl | rfl
          · exact ⟨q - 4 * g, by dsimp [T0, e]; linarith only [hq]⟩
          · exact ⟨q, by dsimp [T0, e]; linarith only [hq]⟩
        have hcop2t : Nat.Coprime (2 : ℤ).natAbs (t : ℤ).natAbs := by
          simpa using coprime_two_of_odd ht_odd
        simpa [Dt] using int_mul_dvd_of_coprime hcop2t h2T0 (by simpa using hk3t)
      · simpa [Dt] using hk3t
    have hcop_st : Nat.Coprime s t := Nat.Coprime.coprime_mul_left_right hcop_sft
    have hcombine : ∀ Z : ℤ, Ds ∣ Z → Dt ∣ Z → 2 * M ∣ Z := by
      intro Z ⟨q1, hq1⟩ ⟨q2, hq2⟩
      have hpos_2k2 : (2 * (k : ℤ) ^ 2) ≠ 0 := by rcases hk with rfl | rfl <;> norm_num
      have heq : (s : ℤ) * q1 = (t : ℤ) * q2 := by
        apply mul_left_cancel₀ hpos_2k2
        calc 2 * (k : ℤ) ^ 2 * ((s : ℤ) * q1) = Ds * q1 := by dsimp [Ds]; ring
          _ = Dt * q2 := hq1.symm.trans hq2
          _ = 2 * (k : ℤ) ^ 2 * ((t : ℤ) * q2) := by dsimp [Dt]; ring
      have ht_q1 : (t : ℤ) ∣ q1 := int_dvd_of_coprime_mul (by simpa using hcop_st.symm) ⟨q2, heq⟩
      rcases ht_q1 with ⟨q, hq⟩
      exact ⟨q, by rw [hq1, hq]; dsimp [Ds, M]; ring⟩
    constructor
    · apply hcombine
      · rw [hid2u]; rcases hDs_4uv with ⟨q, hq⟩
        exact dvd_add (dvd_mul_of_dvd_left hDs_S0 _) ⟨h * v * q, by
          calc 4 * h * v * (u - v) = h * v * (4 * (u - v)) := by ring
            _ = h * v * (Ds * q) := by rw [hq]
            _ = Ds * (h * v * q) := by ring⟩
      · rw [hid3u]; rcases hDt_4q0 with ⟨q, hq⟩
        exact dvd_add (dvd_mul_of_dvd_left hDt_T0 _) ⟨(g : ℤ) * (e * u - q0) * q, by
          calc 4 * (g : ℤ) * q0 * (e * u - q0) = (g : ℤ) * (e * u - q0) * (4 * q0) := by ring
            _ = (g : ℤ) * (e * u - q0) * (Dt * q) := by rw [hq]
            _ = Dt * ((g : ℤ) * (e * u - q0) * q) := by ring⟩
    · apply hcombine
      · rw [hid2v]; rcases hDs_4uv with ⟨q, hq⟩
        exact dvd_add (dvd_mul_of_dvd_left hDs_S0 _) ⟨-h * u * q, by
          calc 4 * h * u * (v - u) = -h * u * (4 * (u - v)) := by ring
            _ = -h * u * (Ds * q) := by rw [hq]
            _ = Ds * (-h * u * q) := by ring⟩
      · rw [hid3v]; rcases hDt_4q0 with ⟨q, hq⟩
        exact dvd_add (dvd_mul_of_dvd_left hDt_T0 _) ⟨(g : ℤ) * (e * v - q0) * q, by
          calc 4 * (g : ℤ) * q0 * (e * v - q0) = (g : ℤ) * (e * v - q0) * (4 * q0) := by ring
            _ = (g : ℤ) * (e * v - q0) * (Dt * q) := by rw [hq]
            _ = Dt * ((g : ℤ) * (e * v - q0) * q) := by ring⟩


private def forwardQuad (b : ℤ) (c : ℕ) (w : TParam) : Finset (ℤ × ℤ) :=
  let g := w.1; let f := w.2.1; let k := w.2.2.1; let s := w.2.2.2.1; let t := w.2.2.2.2
  let h : ℤ := b / (g : ℤ)
  let e : ℤ := 4 - (f : ℤ)
  let M : ℤ := (k : ℤ) ^ 2 * s * t
  let d : ℤ := 2 * ((g : ℤ) * M)
  let u : ℤ := ((k : ℤ) * ((s : ℤ) + (f : ℤ) * t)) / 2
  let v : ℤ := ((k : ℤ) * ((f : ℤ) * t - (s : ℤ))) / 2
  let wu : ℤ := e * u - 2 * ((k : ℤ) * t)
  let wv : ℤ := e * v - 2 * ((k : ℤ) * t)
  let B : ℤ := (h * u ^ 2 - (g : ℤ) * wu ^ 2) / (2 * M)
  let D : ℤ := (h * v ^ 2 - (g : ℤ) * wv ^ 2) / (2 * M)
  let z1 : ℤ := (g : ℤ) * wu
  let z2 : ℤ := -(g : ℤ) * wv
  let cR : ℤ := (b * u * v + z1 * z2) / d
  {((c : ℤ) * u ^ 2, B), ((c : ℤ) * v ^ 2, D),
   ((c : ℤ) * (u - v) ^ 2, B + D - 2 * cR), ((c : ℤ) * (u + v) ^ 2, B + D + 2 * cR)}

private lemma uv_from_param {f k s t : ℕ} (hf : f = 1 ∨ f = 3) (hk : k = 1 ∨ k = 2)
    (hs : 0 < s) (ht : 0 < t) (hcop : Nat.Coprime s (f * t))
    (hpar : s * t % 2 = k % 2) (hne1 : s ≠ f * t) (hne2 : f * t ≠ 3 * s) :
    let u : ℤ := ((k : ℤ) * ((s : ℤ) + (f : ℤ) * t)) / 2
    let v : ℤ := ((k : ℤ) * ((f : ℤ) * t - (s : ℤ))) / 2
    u - v = (k : ℤ) * s ∧ u + v = (f : ℤ) * k * t ∧
    0 < u ∧ v ≠ 0 ∧ v ^ 2 < u ^ 2 ∧ u - 2 * v ≠ 0 ∧ 2 * u - v ≠ 0 ∧
    Nat.Coprime u.natAbs v.natAbs := by
  dsimp only
  set u : ℤ := ((k : ℤ) * ((s : ℤ) + (f : ℤ) * t)) / 2
  set v : ℤ := ((k : ℤ) * ((f : ℤ) * t - (s : ℤ))) / 2
  have h2u : 2 * u = (k : ℤ) * ((s : ℤ) + (f : ℤ) * t) := by
    apply Int.mul_ediv_cancel'
    rcases hk with rfl | rfl
    · obtain ⟨hs1, ht1⟩ := odd_of_mul_odd hpar
      rcases hf with rfl | rfl
      · exact ⟨((s + t) / 2 : ℕ), by omega⟩
      · exact ⟨((s + 3 * t) / 2 : ℕ), by omega⟩
    · exact ⟨(s : ℤ) + (f : ℤ) * t, by ring⟩
  have h2v : 2 * v = (k : ℤ) * ((f : ℤ) * t - (s : ℤ)) := by
    apply Int.mul_ediv_cancel'
    rcases hk with rfl | rfl
    · obtain ⟨hs1, ht1⟩ := odd_of_mul_odd hpar
      rcases hf with rfl | rfl
      · exact ⟨((t : ℤ) - s) / 2, by omega⟩
      · exact ⟨(3 * (t : ℤ) - s) / 2, by omega⟩
    · exact ⟨(f : ℤ) * t - (s : ℤ), by ring⟩
  have hdiff : u - v = (k : ℤ) * s := by
    have : 2 * (u - v) = 2 * ((k : ℤ) * s) := by
      calc 2 * (u - v) = 2 * u - 2 * v := by ring
        _ = (k : ℤ) * ((s : ℤ) + (f : ℤ) * t) - (k : ℤ) * ((f : ℤ) * t - (s : ℤ)) := by rw [h2u, h2v]
        _ = 2 * ((k : ℤ) * s) := by ring
    omega
  have hsum : u + v = (f : ℤ) * k * t := by
    have : 2 * (u + v) = 2 * ((f : ℤ) * k * t) := by
      calc 2 * (u + v) = 2 * u + 2 * v := by ring
        _ = (k : ℤ) * ((s : ℤ) + (f : ℤ) * t) + (k : ℤ) * ((f : ℤ) * t - (s : ℤ)) := by rw [h2u, h2v]
        _ = 2 * ((f : ℤ) * k * t) := by ring
    omega
  have hkpos : (0 : ℤ) < k := by rcases hk with rfl | rfl <;> norm_num
  have hfpos : (0 : ℤ) < f := by rcases hf with rfl | rfl <;> norm_num
  have hs_z : (0 : ℤ) < s := by exact_mod_cast hs
  have ht_z : (0 : ℤ) < t := by exact_mod_cast ht
  have hu_pos : 0 < u := by
    have h1 : 0 < (k : ℤ) * s := mul_pos hkpos hs_z
    have h2 : 0 < (f : ℤ) * k * t := mul_pos (mul_pos hfpos hkpos) ht_z
    linarith only [hdiff, hsum, h1, h2]
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 : (k : ℤ) * ((f : ℤ) * t - (s : ℤ)) = 0 := by linarith
    have h2 : (f : ℤ) * t = s := by
      rcases mul_eq_zero.mp h1 with hk0 | hsub
      · linarith
      · linarith
    exact hne1 (by exact_mod_cast h2.symm)
  have hsq_lt : v ^ 2 < u ^ 2 := by
    have : 0 < (u - v) * (u + v) := by rw [hdiff, hsum]; positivity
    nlinarith
  have hu2v : u - 2 * v ≠ 0 := by
    intro h0
    have h1 : (k : ℤ) * (3 * (s : ℤ) - (f : ℤ) * t) = 0 := by
      calc (k : ℤ) * (3 * (s : ℤ) - (f : ℤ) * t) = 3 * (u - v) - (u + v) := by
            rw [hdiff, hsum]; ring
        _ = 2 * (u - 2 * v) := by ring
        _ = 0 := by rw [h0]; ring
    have h2 : 3 * (s : ℤ) = (f : ℤ) * t := by
      rcases mul_eq_zero.mp h1 with hk0 | hsub
      · linarith
      · linarith
    exact hne2 (by exact_mod_cast h2.symm)
  have h2uv : 2 * u - v ≠ 0 := by nlinarith
  have hcop_uv : Nat.Coprime u.natAbs v.natAbs := by
    set p := Nat.gcd u.natAbs v.natAbs
    have hpu : (p : ℤ) ∣ u := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hpv : (p : ℤ) ∣ v := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    have hp_ks : p ∣ k * s := Int.ofNat_dvd.mp (by simpa [Nat.cast_mul, ← hdiff] using dvd_sub hpu hpv)
    have hp_kft : p ∣ k * (f * t) := Int.ofNat_dvd.mp (by
      have : u + v = ((k * (f * t) : ℕ) : ℤ) := by rw [hsum]; push_cast; ring
      simpa [← this] using dvd_add hpu hpv)
    have hp_k : p ∣ k := by
      have hg : Nat.gcd (k * s) (k * (f * t)) = k := by rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
      rw [← hg]; exact Nat.dvd_gcd hp_ks hp_kft
    rcases hk with rfl | rfl
    · exact Nat.eq_one_of_dvd_one hp_k
    · have hu_eq : u = (s : ℤ) + (f : ℤ) * t := by
        have : 2 * u = 2 * ((s : ℤ) + (f : ℤ) * t) := by simpa using h2u
        linarith
      have hst_even : s * t % 2 = 0 := by simpa using hpar
      have hnot_both : ¬ (s % 2 = 0 ∧ (f * t) % 2 = 0) := by
        rintro ⟨hse, hfte⟩
        have h2d : 2 ∣ Nat.gcd s (f * t) :=
          Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hse) (Nat.dvd_of_mod_eq_zero hfte)
        rw [hcop.gcd_eq_one] at h2d; omega
      have hu_odd : u % 2 = 1 := by
        rw [hu_eq]
        have hst0 := even_of_mul_even hst_even
        rcases hf with rfl | rfl <;> rcases hst0 with hse | hte <;> omega
      have hp_ne2 : p ≠ 2 := by intro hp2; rw [hp2] at hpu; omega
      have hp_pos : 0 < p := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (ne_of_gt hu_pos))
      have hp_le : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp_k
      omega
  exact ⟨hdiff, hsum, hu_pos, hv_ne, hsq_lt, hu2v, h2uv, hcop_uv⟩

private lemma forward_canonical_identities {g f k s t : ℕ} {b u v : ℤ}
    (hgpos : 0 < g) (hgb : (g : ℤ) ∣ b) (hf : f = 1 ∨ f = 3) (hk : k = 1 ∨ k = 2)
    (hspos : 0 < s) (htpos : 0 < t)
    (hdiff : u - v = (k : ℤ) * s) (hsum : u + v = (f : ℤ) * k * t)
    (h2M_Hu : (2 * ((k : ℤ) ^ 2 * s * t)) ∣
      (b / (g : ℤ) * u ^ 2 - (g : ℤ) * ((4 - (f : ℤ)) * u - 2 * ((k : ℤ) * t)) ^ 2))
    (h2M_Hv : (2 * ((k : ℤ) ^ 2 * s * t)) ∣
      (b / (g : ℤ) * v ^ 2 - (g : ℤ) * ((4 - (f : ℤ)) * v - 2 * ((k : ℤ) * t)) ^ 2)) :
    let h : ℤ := b / (g : ℤ)
    let e : ℤ := 4 - (f : ℤ)
    let M : ℤ := (k : ℤ) ^ 2 * s * t
    let d : ℤ := 2 * ((g : ℤ) * M)
    let wu : ℤ := e * u - 2 * ((k : ℤ) * t)
    let wv : ℤ := e * v - 2 * ((k : ℤ) * t)
    let B : ℤ := (h * u ^ 2 - (g : ℤ) * wu ^ 2) / (2 * M)
    let D : ℤ := (h * v ^ 2 - (g : ℤ) * wv ^ 2) / (2 * M)
    let z1 : ℤ := (g : ℤ) * wu
    let z2 : ℤ := -(g : ℤ) * wv
    let cR : ℤ := (b * u * v + z1 * z2) / d
    d * B = b * u ^ 2 - z1 ^ 2 ∧ d * D = b * v ^ 2 - z2 ^ 2 ∧
    u * z2 + v * z1 = d ∧ d * cR = b * u * v + z1 * z2 ∧
    u ^ 2 * D + v ^ 2 * B + d = 2 * (u * v) * cR ∧ B * D + b = cR ^ 2 ∧
    (u - v) ^ 2 * (B + D + 2 * cR) + (u + v) ^ 2 * (B + D - 2 * cR) + d =
      2 * (u ^ 2 - v ^ 2) * (B - D - e * g) ∧
    (B + D - 2 * cR) * (B + D + 2 * cR) + b = (B - D - e * g) ^ 2 ∧
    (f : ℤ) * wu = u - 2 * v ∧ (f : ℤ) * wv = v - 2 * u := by
  dsimp only
  set h : ℤ := b / (g : ℤ)
  set e : ℤ := 4 - (f : ℤ)
  set M : ℤ := (k : ℤ) ^ 2 * s * t
  set d : ℤ := 2 * ((g : ℤ) * M)
  set wu : ℤ := e * u - 2 * ((k : ℤ) * t)
  set wv : ℤ := e * v - 2 * ((k : ℤ) * t)
  set B : ℤ := (h * u ^ 2 - (g : ℤ) * wu ^ 2) / (2 * M)
  set D : ℤ := (h * v ^ 2 - (g : ℤ) * wv ^ 2) / (2 * M)
  set z1 : ℤ := (g : ℤ) * wu
  set z2 : ℤ := -(g : ℤ) * wv
  set cR : ℤ := (b * u * v + z1 * z2) / d
  have hbg : (g : ℤ) * h = b := Int.mul_ediv_cancel' hgb
  have hef : (f : ℤ) * e = 3 := by rcases hf with rfl | rfl <;> norm_num [e]
  have hfne : (f : ℤ) ≠ 0 := by rcases hf with rfl | rfl <;> norm_num
  have hMpos : 0 < M := by rcases hk with rfl | rfl <;> dsimp [M] <;> positivity
  have hdpos : 0 < d := by dsimp [d]; positivity
  have h2MB : 2 * M * B = h * u ^ 2 - (g : ℤ) * wu ^ 2 := Int.mul_ediv_cancel' h2M_Hu
  have h2MD : 2 * M * D = h * v ^ 2 - (g : ℤ) * wv ^ 2 := Int.mul_ediv_cancel' h2M_Hv
  have hfwu : (f : ℤ) * wu = u - 2 * v := by
    calc (f : ℤ) * wu = ((f : ℤ) * e) * u - 2 * ((f : ℤ) * k * t) := by dsimp [wu]; ring
      _ = 3 * u - 2 * (u + v) := by rw [hef, hsum]
      _ = u - 2 * v := by ring
  have hfwv : (f : ℤ) * wv = v - 2 * u := by
    calc (f : ℤ) * wv = ((f : ℤ) * e) * v - 2 * ((f : ℤ) * k * t) := by dsimp [wv]; ring
      _ = 3 * v - 2 * (u + v) := by rw [hef, hsum]
      _ = v - 2 * u := by ring
  have hDelta : u ^ 2 - v ^ 2 = (f : ℤ) * M := by
    calc u ^ 2 - v ^ 2 = (u - v) * (u + v) := by ring
      _ = ((k : ℤ) * s) * ((f : ℤ) * k * t) := by rw [hdiff, hsum]
      _ = (f : ℤ) * M := by dsimp [M]; ring
  have hdB : d * B = b * u ^ 2 - z1 ^ 2 := by
    calc d * B = (g : ℤ) * (2 * M * B) := by dsimp [d]; ring
      _ = (g : ℤ) * (h * u ^ 2 - (g : ℤ) * wu ^ 2) := by rw [h2MB]
      _ = ((g : ℤ) * h) * u ^ 2 - ((g : ℤ) * wu) ^ 2 := by ring
      _ = b * u ^ 2 - z1 ^ 2 := by rw [hbg]
  have hdD : d * D = b * v ^ 2 - z2 ^ 2 := by
    calc d * D = (g : ℤ) * (2 * M * D) := by dsimp [d]; ring
      _ = (g : ℤ) * (h * v ^ 2 - (g : ℤ) * wv ^ 2) := by rw [h2MD]
      _ = ((g : ℤ) * h) * v ^ 2 - (-(g : ℤ) * wv) ^ 2 := by ring
      _ = b * v ^ 2 - z2 ^ 2 := by rw [hbg]
  have huz : u * z2 + v * z1 = d := by
    apply mul_left_cancel₀ hfne
    calc (f : ℤ) * (u * z2 + v * z1)
        = (g : ℤ) * (v * ((f : ℤ) * wu) - u * ((f : ℤ) * wv)) := by dsimp [z1, z2]; ring
      _ = 2 * (g : ℤ) * (u ^ 2 - v ^ 2) := by rw [hfwu, hfwv]; ring
      _ = (f : ℤ) * d := by rw [hDelta]; dsimp [d]; ring
  have hd_dvd : d ∣ b * u * v + z1 * z2 := by
    apply int_sq_dvd_sq
    refine ⟨B * D + b, ?_⟩
    calc (b * u * v + z1 * z2) ^ 2
        = (b * u ^ 2 - z1 ^ 2) * (b * v ^ 2 - z2 ^ 2) + b * (u * z2 + v * z1) ^ 2 := by ring
      _ = d ^ 2 * (B * D + b) := by rw [← hdB, ← hdD, huz]; ring
  have hdcR : d * cR = b * u * v + z1 * z2 := Int.mul_ediv_cancel' hd_dvd
  have hconst : B * D + b = cR ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hdpos))
    calc d ^ 2 * (B * D + b) = (d * B) * (d * D) + b * d ^ 2 := by ring
      _ = (b * u ^ 2 - z1 ^ 2) * (b * v ^ 2 - z2 ^ 2) + b * (u * z2 + v * z1) ^ 2 := by rw [hdB, hdD, huz]
      _ = (d * cR) ^ 2 := by rw [hdcR]; ring
      _ = d ^ 2 * cR ^ 2 := by ring
  have hmid : u ^ 2 * D + v ^ 2 * B + d = 2 * (u * v) * cR := by
    apply mul_left_cancel₀ (ne_of_gt hdpos)
    calc d * (u ^ 2 * D + v ^ 2 * B + d)
        = u ^ 2 * (d * D) + v ^ 2 * (d * B) + d ^ 2 := by ring
      _ = u ^ 2 * (b * v ^ 2 - z2 ^ 2) + v ^ 2 * (b * u ^ 2 - z1 ^ 2) + (u * z2 + v * z1) ^ 2 := by
          rw [hdD, hdB, huz]
      _ = 2 * u * v * (d * cR) := by rw [hdcR]; ring
      _ = d * (2 * (u * v) * cR) := by ring
  have hwu_wv : wu ^ 2 - wv ^ 2 = -e * M := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hfne)
    calc (f : ℤ) ^ 2 * (wu ^ 2 - wv ^ 2) = ((f : ℤ) * wu) ^ 2 - ((f : ℤ) * wv) ^ 2 := by ring
      _ = -3 * (u ^ 2 - v ^ 2) := by rw [hfwu, hfwv]; ring
      _ = -((f : ℤ) * e) * ((f : ℤ) * M) := by rw [hef, hDelta]
      _ = (f : ℤ) ^ 2 * (-e * M) := by ring
  have h2BD : 2 * (B - D) = (f : ℤ) * h + e * (g : ℤ) := by
    apply mul_left_cancel₀ (ne_of_gt hMpos)
    calc M * (2 * (B - D)) = 2 * M * B - 2 * M * D := by ring
      _ = h * (u ^ 2 - v ^ 2) - (g : ℤ) * (wu ^ 2 - wv ^ 2) := by rw [h2MB, h2MD]; ring
      _ = M * ((f : ℤ) * h + e * (g : ℤ)) := by rw [hDelta, hwu_wv]; ring
  have hlast_const : (B - D) ^ 2 - 3 * b = (B - D - e * (g : ℤ)) ^ 2 := by
    have hsub : (B - D) ^ 2 - (B - D - e * (g : ℤ)) ^ 2 = 3 * b := by
      calc (B - D) ^ 2 - (B - D - e * (g : ℤ)) ^ 2 = e * (g : ℤ) * (2 * (B - D) - e * (g : ℤ)) := by ring
        _ = e * (g : ℤ) * ((f : ℤ) * h) := by rw [h2BD]; ring
        _ = ((f : ℤ) * e) * ((g : ℤ) * h) := by ring
        _ = 3 * b := by rw [hef, hbg]
    linarith
  have hlast_mid : (u - v) ^ 2 * (B + D + 2 * cR) + (u + v) ^ 2 * (B + D - 2 * cR) + d =
      2 * (u ^ 2 - v ^ 2) * (B - D - e * (g : ℤ)) := by
    have h3d : 3 * d = 2 * (u ^ 2 - v ^ 2) * (e * (g : ℤ)) := by
      calc 3 * d = 2 * ((f : ℤ) * e) * ((g : ℤ) * M) := by rw [hef]; dsimp [d]; ring
        _ = 2 * (u ^ 2 - v ^ 2) * (e * (g : ℤ)) := by rw [hDelta]; ring
    linarith [hmid, h3d]
  have hlast_c : (B + D - 2 * cR) * (B + D + 2 * cR) + b = (B - D - e * (g : ℤ)) ^ 2 := by
    have : (B + D - 2 * cR) * (B + D + 2 * cR) + b = (B + D) ^ 2 - 4 * cR ^ 2 + b := by ring
    rw [this, ← hconst]; linarith
  exact ⟨hdB, hdD, huz, hdcR, hmid, hconst, hlast_mid, hlast_c, hfwu, hfwv⟩

private lemma forward_mem {m : ℕ} {b : ℤ} {c : ℕ} (hm : 0 < m)
    {w : TParam} (hw : w ∈ paramSet m b c) :
    forwardQuad b c w ∈ classSet m b c := by
  rcases w with ⟨g, f, k, s, t⟩
  rcases hw with ⟨⟨hgpos, hgb, hf, hk, _, h2hg, hspos, htpos, _, hcop_sft,
    hk3s, hk3t, hpar, hne1, hne2⟩, hmc⟩
  have hcpos : 0 < c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    rw [hc0] at hmc; simp only [zero_mul] at hmc; omega
  obtain ⟨hdiff, hsum, hu_pos, hv_ne, hsq_lt, hu2v, h2uv, hcop_uv⟩ :=
    uv_from_param hf hk hspos htpos hcop_sft hpar hne1 hne2
  obtain ⟨h2M_Hu, h2M_Hv⟩ :=
    (local_div_iff hf hk hcop_sft hpar hdiff hsum hcop_uv).mpr ⟨h2hg, hk3s, hk3t⟩
  have hids := forward_canonical_identities hgpos hgb hf hk hspos htpos hdiff hsum h2M_Hu h2M_Hv
  dsimp only [forwardQuad]
  set h : ℤ := b / (g : ℤ)
  set e : ℤ := 4 - (f : ℤ)
  set M : ℤ := (k : ℤ) ^ 2 * s * t
  set d : ℤ := 2 * ((g : ℤ) * M)
  set u : ℤ := ((k : ℤ) * ((s : ℤ) + (f : ℤ) * t)) / 2
  set v : ℤ := ((k : ℤ) * ((f : ℤ) * t - (s : ℤ))) / 2
  set wu : ℤ := e * u - 2 * ((k : ℤ) * t)
  set wv : ℤ := e * v - 2 * ((k : ℤ) * t)
  set B : ℤ := (h * u ^ 2 - (g : ℤ) * wu ^ 2) / (2 * M)
  set D : ℤ := (h * v ^ 2 - (g : ℤ) * wv ^ 2) / (2 * M)
  set z1 : ℤ := (g : ℤ) * wu
  set z2 : ℤ := -(g : ℤ) * wv
  set cR : ℤ := (b * u * v + z1 * z2) / d
  obtain ⟨hdB, hdD, huz, hdcR, hmid, hconst, hlast_mid, hlast_c, hfwu, hfwv⟩ := hids
  have hdpos : 0 < d := by rcases hk with rfl | rfl <;> dsimp [d, M] <;> positivity
  have hm_eq : 2 * (m : ℤ) = (c : ℤ) * d := by
    have : (m : ℤ) = ((c * g * k ^ 2 * s * t : ℕ) : ℤ) := by exact_mod_cast hmc
    push_cast at this; dsimp [d, M]; linarith
  have hz1_ne : z1 ≠ 0 := by
    intro h0
    have h1 : (f : ℤ) * z1 = (g : ℤ) * (u - 2 * v) := by dsimp [z1]; rw [mul_left_comm, hfwu]
    rw [h0, mul_zero] at h1
    rcases mul_eq_zero.mp h1.symm with hg0 | h2
    · omega
    · exact hu2v h2
  have hz2_ne : z2 ≠ 0 := by
    intro h0
    have h1 : (f : ℤ) * z2 = (g : ℤ) * (2 * u - v) := by
      calc (f : ℤ) * z2 = -(g : ℤ) * ((f : ℤ) * wv) := by dsimp [z2]; ring
        _ = (g : ℤ) * (2 * u - v) := by rw [hfwv]; ring
    rw [h0, mul_zero] at h1
    rcases mul_eq_zero.mp h1.symm with hg0 | h2
    · omega
    · exact h2uv h2
  set y1 : ℤ × ℤ := ((c : ℤ) * u ^ 2, B)
  set y2 : ℤ × ℤ := ((c : ℤ) * v ^ 2, D)
  set y3 : ℤ × ℤ := ((c : ℤ) * (u - v) ^ 2, B + D - 2 * cR)
  set y4 : ℤ × ℤ := ((c : ℤ) * (u + v) ^ 2, B + D + 2 * cR)
  have hcne : (c : ℤ) ≠ 0 := by positivity
  have h12 : y1 ≠ y2 := fun h0 => by
    have h1 : (c : ℤ) * u ^ 2 = (c : ℤ) * v ^ 2 := congr_arg Prod.fst h0
    have h2 : u ^ 2 = v ^ 2 := mul_left_cancel₀ hcne h1
    linarith only [h2, hsq_lt]
  have h34 : y3 ≠ y4 := fun h0 => by
    have h1 := congr_arg Prod.fst h0; dsimp [y3, y4] at h1
    have h2 : 4 * (c : ℤ) * u * v = 0 := by linarith
    have : 4 * (c : ℤ) * u ≠ 0 := by positivity
    exact hv_ne ((mul_eq_zero.mp h2).resolve_left this)
  have hno_eq_y2 : ∀ sig : ℤ, sig ^ 2 = 1 →
      ((c : ℤ) * (u + sig * v) ^ 2, B + D + 2 * sig * cR) ≠ y2 := by
    intro sig hsig heq
    have h1 : (u + sig * v) ^ 2 = v ^ 2 := mul_left_cancel₀ hcne (congr_arg Prod.fst heq)
    have h2 : B + D + 2 * sig * cR = D := congr_arg Prod.snd heq
    have hu_eq : u ^ 2 = -2 * sig * u * v := by
      have : u ^ 2 + 2 * sig * u * v + sig ^ 2 * v ^ 2 = v ^ 2 := by linarith
      rw [hsig, one_mul] at this; linarith
    have hzero : u ^ 2 * cR - B * u * v = 0 := by
      have hB_eq : B = -2 * sig * cR := by linarith
      rw [hu_eq, hB_eq]; ring
    have hdz : u * z1 * d = 0 := by
      calc u * z1 * d = u * z1 * (u * z2 + v * z1) := by rw [huz]
        _ = u ^ 2 * (b * u * v + z1 * z2) - u * v * (b * u ^ 2 - z1 ^ 2) := by ring
        _ = d * (u ^ 2 * cR - B * u * v) := by rw [← hdcR, ← hdB]; ring
        _ = 0 := by rw [hzero, mul_zero]
    exact hz1_ne ((mul_eq_zero.mp ((mul_eq_zero.mp hdz).resolve_right (ne_of_gt hdpos))).resolve_left (ne_of_gt hu_pos))
  have hno_eq_y1 : ∀ sig : ℤ, sig ^ 2 = 1 →
      ((c : ℤ) * (u + sig * v) ^ 2, B + D + 2 * sig * cR) ≠ y1 := by
    intro sig hsig heq
    have h1 : (u + sig * v) ^ 2 = u ^ 2 := mul_left_cancel₀ hcne (congr_arg Prod.fst heq)
    have h2 : B + D + 2 * sig * cR = B := congr_arg Prod.snd heq
    have hv_eq : v ^ 2 = -2 * sig * u * v := by
      have : u ^ 2 + 2 * sig * u * v + sig ^ 2 * v ^ 2 = u ^ 2 := by linarith
      rw [hsig, one_mul] at this; linarith
    have hzero : v ^ 2 * cR - D * u * v = 0 := by
      have hD_eq : D = -2 * sig * cR := by linarith
      rw [hv_eq, hD_eq]; ring
    have hdz : v * z2 * d = 0 := by
      calc v * z2 * d = v * z2 * (u * z2 + v * z1) := by rw [huz]
        _ = v ^ 2 * (b * u * v + z1 * z2) - u * v * (b * v ^ 2 - z2 ^ 2) := by ring
        _ = d * (v ^ 2 * cR - D * u * v) := by rw [← hdcR, ← hdD]; ring
        _ = 0 := by rw [hzero, mul_zero]
    exact hz2_ne ((mul_eq_zero.mp ((mul_eq_zero.mp hdz).resolve_right (ne_of_gt hdpos))).resolve_left hv_ne)
  have h13 : y1 ≠ y3 := fun h0 => hno_eq_y1 (-1) (by norm_num)
    (by rw [h0]; exact Prod.ext (by dsimp [y3]; ring) (by dsimp [y3]; ring))
  have h14 : y1 ≠ y4 := fun h0 => hno_eq_y1 1 (by norm_num)
    (by rw [h0]; exact Prod.ext (by dsimp [y4]; ring) (by dsimp [y4]))
  have h23 : y2 ≠ y3 := fun h0 => hno_eq_y2 (-1) (by norm_num)
    (by rw [h0]; exact Prod.ext (by dsimp [y3]; ring) (by dsimp [y3]; ring))
  have h24 : y2 ≠ y4 := fun h0 => hno_eq_y2 1 (by norm_num)
    (by rw [h0]; exact Prod.ext (by dsimp [y4]; ring) (by dsimp [y4]))
  have hcard4 : ({y1, y2, y3, y4} : Finset (ℤ × ℤ)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]),
      Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
  have hpos_all : ∀ x ∈ ({y1, y2, y3, y4} : Finset (ℤ × ℤ)), 0 < x.1 := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · dsimp [y1]; positivity
    · dsimp [y2]; have : 0 < v ^ 2 := sq_pos_of_ne_zero hv_ne; positivity
    · dsimp [y3]
      have h3p : 0 < (u - v) ^ 2 := by rw [hdiff]; rcases hk with rfl | rfl <;> positivity
      positivity
    · dsimp [y4]
      have h4p : 0 < (u + v) ^ 2 := by
        rw [hsum]; rcases hf with rfl | rfl <;> rcases hk with rfl | rfl <;> positivity
      positivity
  have hscale : ∀ {a1 b1 a2 b2 j l : ℤ},
      a1 * a2 = j ^ 2 → a1 * b2 + a2 * b1 + d = 2 * j * l → b1 * b2 + b = l ^ 2 →
      ∃ R : Polynomial ℤ, linPoly ((c : ℤ) * a1, b1) * linPoly ((c : ℤ) * a2, b2) +
        linPoly (2 * (m : ℤ), b) = R ^ 2 := by
    intro a1 b1 a2 b2 j l hj hjl hl
    rw [pair_sq_iff]
    refine ⟨(c : ℤ) * j, l, ?_, ?_, hl⟩
    · calc (c : ℤ) * a1 * ((c : ℤ) * a2) = (c : ℤ) ^ 2 * (a1 * a2) := by ring
        _ = ((c : ℤ) * j) ^ 2 := by rw [hj]; ring
    · calc (c : ℤ) * a1 * b2 + (c : ℤ) * a2 * b1 + 2 * (m : ℤ)
          = (c : ℤ) * (a1 * b2 + a2 * b1 + d) := by rw [hm_eq]; ring
        _ = 2 * ((c : ℤ) * j) * l := by rw [hjl]; ring
  have hsym : ∀ x y : ℤ × ℤ,
      (∃ R, linPoly x * linPoly y + linPoly (2 * (m : ℤ), b) = R ^ 2) →
      (∃ R, linPoly y * linPoly x + linPoly (2 * (m : ℤ), b) = R ^ 2) := fun _ _ ⟨R, hR⟩ =>
    ⟨R, by rw [mul_comm]; exact hR⟩
  have hp12 := hscale (j := u * v) (l := cR) (by ring) hmid hconst
  have hp13 := hscale (a1 := u ^ 2) (b1 := B) (a2 := (u - v) ^ 2) (b2 := B + D - 2 * cR)
    (j := u * (u - v)) (l := B - cR) (by ring) (by linarith only [hmid]) (by linarith only [hconst])
  have hp14 := hscale (a1 := u ^ 2) (b1 := B) (a2 := (u + v) ^ 2) (b2 := B + D + 2 * cR)
    (j := u * (u + v)) (l := B + cR) (by ring) (by linarith only [hmid]) (by linarith only [hconst])
  have hp23 := hscale (a1 := v ^ 2) (b1 := D) (a2 := (u - v) ^ 2) (b2 := B + D - 2 * cR)
    (j := v * (v - u)) (l := D - cR) (by ring) (by linarith only [hmid]) (by linarith only [hconst])
  have hp24 := hscale (a1 := v ^ 2) (b1 := D) (a2 := (u + v) ^ 2) (b2 := B + D + 2 * cR)
    (j := v * (u + v)) (l := D + cR) (by ring) (by linarith only [hmid]) (by linarith only [hconst])
  have hp34 := hscale (a1 := (u - v) ^ 2) (b1 := B + D - 2 * cR) (a2 := (u + v) ^ 2)
    (b2 := B + D + 2 * cR) (j := u ^ 2 - v ^ 2) (l := B - D - e * g) (by ring) hlast_mid hlast_c
  have hcontent : Nat.gcd (2 * m) (({y1, y2, y3, y4} : Finset (ℤ × ℤ)).gcd fun x => x.1.natAbs) = c := by
    apply Nat.dvd_antisymm
    · have h1 : (({y1, y2, y3, y4} : Finset (ℤ × ℤ)).gcd fun x => x.1.natAbs) ∣ c * u.natAbs ^ 2 := by
        have hd := Finset.gcd_dvd (s := ({y1, y2, y3, y4} : Finset (ℤ × ℤ)))
          (f := fun x : ℤ × ℤ => x.1.natAbs) (b := y1) (by simp)
        rwa [show y1.1.natAbs = c * u.natAbs ^ 2 by
          dsimp [y1]; rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]] at hd
      have h2 : (({y1, y2, y3, y4} : Finset (ℤ × ℤ)).gcd fun x => x.1.natAbs) ∣ c * v.natAbs ^ 2 := by
        have hd := Finset.gcd_dvd (s := ({y1, y2, y3, y4} : Finset (ℤ × ℤ)))
          (f := fun x : ℤ × ℤ => x.1.natAbs) (b := y2) (by simp)
        rwa [show y2.1.natAbs = c * v.natAbs ^ 2 by
          dsimp [y2]; rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]] at hd
      have hgc : Nat.gcd (c * u.natAbs ^ 2) (c * v.natAbs ^ 2) = c := by
        rw [Nat.gcd_mul_left, ((hcop_uv.pow_left 2).pow_right 2).gcd_eq_one, mul_one]
      exact dvd_trans (Nat.gcd_dvd_right _ _) (by rw [← hgc]; exact Nat.dvd_gcd h1 h2)
    · refine Nat.dvd_gcd ⟨2 * g * k ^ 2 * s * t, by rw [hmc]; ring⟩ (Finset.dvd_gcd ?_)
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨u.natAbs ^ 2, by dsimp [y1]; rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]⟩
      · exact ⟨v.natAbs ^ 2, by dsimp [y2]; rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]⟩
      · exact ⟨(u - v).natAbs ^ 2, by dsimp [y3]; rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]⟩
      · exact ⟨(u + v).natAbs ^ 2, by dsimp [y4]; rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]⟩
  exact ⟨hcard4, hpos_all, pair_symm_four hsym hp12 hp13 hp14 hp23 hp24 hp34, hcontent⟩


private structure CanonData (m : ℕ) (b : ℤ) (c : ℕ) (v : Finset (ℤ × ℤ)) where
  m0 : ℕ
  u : ℤ
  v0 : ℤ
  B1 : ℤ
  B2 : ℤ
  cR : ℤ
  hc_pos : 0 < c
  hm0_pos : 0 < m0
  hm_mul : c * m0 = m
  hu_pos : 0 < u
  hv_ne : v0 ≠ 0
  huv_diff_pos : 0 < u - v0
  huv_sum_pos : 0 < u + v0
  hu_ne_2v : u ≠ 2 * v0
  hcop_uv : Nat.Coprime u.natAbs v0.natAbs
  hT1 : (u ^ 2 - v0 ^ 2) ^ 2 * (b * u ^ 2 - 2 * (m0 : ℤ) * B1) = ((m0 : ℤ) * (u - 2 * v0)) ^ 2
  hT2 : (u ^ 2 - v0 ^ 2) ^ 2 * (b * v0 ^ 2 - 2 * (m0 : ℤ) * B2) = ((m0 : ℤ) * (2 * u - v0)) ^ 2
  hmid : u ^ 2 * B2 + v0 ^ 2 * B1 + 2 * (m0 : ℤ) = 2 * (u * v0) * cR
  hv_eq : v = {((c : ℤ) * u ^ 2, B1), ((c : ℤ) * v0 ^ 2, B2),
    ((c : ℤ) * (u - v0) ^ 2, B1 + B2 - 2 * cR), ((c : ℤ) * (u + v0) ^ 2, B1 + B2 + 2 * cR)}

private lemma base_to_canon {m : ℕ} {b : ℤ} {c : ℕ} (hm : 0 < m)
    {v : Finset (ℤ × ℤ)} (hv : v ∈ classSet m b c) (bd : BaseData m b v) :
    Nonempty (CanonData m b c v) := by
  rcases hv with ⟨hcard, _, _, hcontent⟩
  have hA1_nat : bd.A1 = (bd.A1.natAbs : ℤ) := (Int.natAbs_of_nonneg (le_of_lt bd.hA1_pos)).symm
  have hA2_nat : bd.A2 = (bd.A2.natAbs : ℤ) := (Int.natAbs_of_nonneg (le_of_lt bd.hA2_pos)).symm
  set c1 := Nat.gcd bd.A1.natAbs bd.A2.natAbs
  have hc1_pos : 0 < c1 := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (ne_of_gt bd.hA1_pos))
  have hc1_A1 : (c1 : ℤ) ∣ bd.A1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hc1_A2 : (c1 : ℤ) ∣ bd.A2 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hc1_rho : (c1 : ℤ) ∣ bd.rho := by
    apply int_sq_dvd_sq
    rw [sq, ← bd.hrho_sq]
    exact mul_dvd_mul hc1_A1 hc1_A2
  have hc1_2m : c1 ∣ 2 * m := by
    have h1 : (c1 : ℤ) ∣ 2 * (m : ℤ) := by
      rw [show 2 * (m : ℤ) = 2 * bd.rho * bd.cR - bd.A1 * bd.B2 - bd.A2 * bd.B1 by linarith only [bd.hmid]]
      exact dvd_sub (dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hc1_rho 2) _)
        (dvd_mul_of_dvd_left hc1_A1 _)) (dvd_mul_of_dvd_left hc1_A2 _)
    exact Int.ofNat_dvd.mp (by simpa [Nat.cast_mul] using h1)
  have hc_eq : c = c1 := by
    rw [← hcontent]
    apply Nat.dvd_antisymm
    · have h1 : (v.gcd fun x => x.1.natAbs) ∣ bd.A1.natAbs :=
        Finset.gcd_dvd (s := v) (f := fun x : ℤ × ℤ => x.1.natAbs) (mem_of_eq_four bd.hv_eq).1
      have h2 : (v.gcd fun x => x.1.natAbs) ∣ bd.A2.natAbs :=
        Finset.gcd_dvd (s := v) (f := fun x : ℤ × ℤ => x.1.natAbs) (mem_of_eq_four bd.hv_eq).2.1
      exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd h1 h2)
    · refine Nat.dvd_gcd hc1_2m (Finset.dvd_gcd ?_)
      intro x hx; rw [bd.hv_eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Nat.gcd_dvd_left _ _
      · exact Nat.gcd_dvd_right _ _
      · exact Int.natCast_dvd.mp (dvd_sub (dvd_add hc1_A1 hc1_A2) (dvd_mul_of_dvd_right hc1_rho 2))
      · exact Int.natCast_dvd.mp (dvd_add (dvd_add hc1_A1 hc1_A2) (dvd_mul_of_dvd_right hc1_rho 2))
  have hc_pos : 0 < c := hc_eq ▸ hc1_pos
  set A1' := bd.A1.natAbs / c
  set A2' := bd.A2.natAbs / c
  set rho' := bd.rho / (c : ℤ)
  have hA1' : (c : ℤ) * (A1' : ℤ) = bd.A1 := by
    have : c * A1' = bd.A1.natAbs := Nat.mul_div_cancel' (hc_eq ▸ Nat.gcd_dvd_left _ _)
    rw [hA1_nat]; exact_mod_cast this
  have hA2' : (c : ℤ) * (A2' : ℤ) = bd.A2 := by
    have : c * A2' = bd.A2.natAbs := Nat.mul_div_cancel' (hc_eq ▸ Nat.gcd_dvd_right _ _)
    rw [hA2_nat]; exact_mod_cast this
  have hrho' : (c : ℤ) * rho' = bd.rho := Int.mul_ediv_cancel' (hc_eq ▸ hc1_rho)
  have hcop_A' : Nat.Coprime A1' A2' := by dsimp [A1', A2']; rw [hc_eq]; exact Nat.coprime_div_gcd_div_gcd hc1_pos
  have hA1'_gt : A2' < A1' := by
    have : (A2' : ℤ) < (A1' : ℤ) := by nlinarith [bd.hA1_gt, hc_pos]
    omega
  set n0 := 2 * m / c
  have hn0 : c * n0 = 2 * m := Nat.mul_div_cancel' (hc_eq ▸ hc1_2m)
  have h2_dvd_n0 : 2 ∣ n0 := by
    have h4 : 4 * (bd.A1 - bd.A2) * ((b * bd.A1 - 2 * (m : ℤ) * bd.B1) -
        (b * bd.A2 - 2 * (m : ℤ) * bd.B2)) = -3 * (2 * (m : ℤ)) ^ 2 := by
      have hd_ne : bd.A1 - bd.A2 ≠ 0 := by linarith [bd.hA1_gt]
      have hcancel : (bd.A1 - bd.A2) * ((b * bd.A1 - 2 * (m : ℤ) * bd.B1) -
          (b * bd.A2 - 2 * (m : ℤ) * bd.B2)) = -3 * (m : ℤ) ^ 2 :=
        mul_left_cancel₀ hd_ne (by linarith [bd.hT1, bd.hT2])
      linarith
    have hn0_int : (c : ℤ) * (n0 : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hn0
    have h4'' : 4 * ((A1' : ℤ) - (A2' : ℤ)) *
        ((b * (A1' : ℤ) - (n0 : ℤ) * bd.B1) - (b * (A2' : ℤ) - (n0 : ℤ) * bd.B2)) =
        -3 * (n0 : ℤ) ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (by positivity : (c : ℤ) ≠ 0))
      calc (c : ℤ) ^ 2 * (4 * ((A1' : ℤ) - (A2' : ℤ)) *
            ((b * (A1' : ℤ) - (n0 : ℤ) * bd.B1) - (b * (A2' : ℤ) - (n0 : ℤ) * bd.B2)))
          = 4 * (bd.A1 - bd.A2) * ((b * bd.A1 - 2 * (m : ℤ) * bd.B1) -
              (b * bd.A2 - 2 * (m : ℤ) * bd.B2)) := by rw [← hA1', ← hA2', ← hn0_int]; ring
        _ = (c : ℤ) ^ 2 * (-3 * (n0 : ℤ) ^ 2) := by rw [h4, ← hn0_int]; ring
    have h2n : 2 ∣ n0 ^ 2 := Int.ofNat_dvd.mp ⟨-(2 * ((A1' : ℤ) - (A2' : ℤ)) *
      ((b * (A1' : ℤ) - (n0 : ℤ) * bd.B1) - (b * (A2' : ℤ) - (n0 : ℤ) * bd.B2)) + (n0 : ℤ) ^ 2), by
      push_cast; linarith⟩
    have hmod : n0 % 2 = 0 := by
      by_contra hodd
      have h1 : n0 % 2 = 1 := by omega
      have hsq : n0 ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, h1]
      rcases h2n with ⟨q, hq⟩; omega
    exact Nat.dvd_of_mod_eq_zero hmod
  set m0 := n0 / 2
  have hm0_mul : c * m0 = m := by
    have h2m0 : 2 * m0 = n0 := Nat.mul_div_cancel' h2_dvd_n0
    have h2cm : 2 * (c * m0) = 2 * m := by
      calc 2 * (c * m0) = c * (2 * m0) := by ring
        _ = c * n0 := by rw [h2m0]
        _ = 2 * m := hn0
    omega
  have hm0_pos : 0 < m0 := by
    by_contra h0
    have hm00 : m0 = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm00, mul_zero] at hm0_mul
    exact Nat.ne_of_gt hm hm0_mul.symm
  have hprod_sq : A1' * A2' = rho'.natAbs ^ 2 := by
    have h1 : (c : ℤ) ^ 2 * ((A1' : ℤ) * (A2' : ℤ)) = (c : ℤ) ^ 2 * rho' ^ 2 := by
      calc (c : ℤ) ^ 2 * ((A1' : ℤ) * (A2' : ℤ)) = bd.A1 * bd.A2 := by rw [← hA1', ← hA2']; ring
        _ = bd.rho ^ 2 := bd.hrho_sq
        _ = ((c : ℤ) * rho') ^ 2 := by rw [← hrho']
        _ = (c : ℤ) ^ 2 * rho' ^ 2 := by ring
    have h2 := mul_left_cancel₀ (pow_ne_zero 2 (by positivity : (c : ℤ) ≠ 0)) h1
    have h3 : ((A1' * A2' : ℕ) : ℤ) = ((rho'.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq]; exact h2
    exact_mod_cast h3
  set uNat := Nat.gcd A1' rho'.natAbs
  set vNat := Nat.gcd A2' rho'.natAbs
  have hA1'_sq : A1' = uNat ^ 2 := coprime_mul_eq_sq hcop_A' hprod_sq
  have hA2'_sq : A2' = vNat ^ 2 := coprime_mul_eq_sq hcop_A'.symm (by rw [mul_comm]; exact hprod_sq)
  have hA1'_pos : 0 < A1' := by
    have : 0 < (A1' : ℤ) := by nlinarith only [hA1', bd.hA1_pos, hc_pos]
    omega
  have hA2'_pos : 0 < A2' := by
    have : 0 < (A2' : ℤ) := by nlinarith only [hA2', bd.hA2_pos, hc_pos]
    omega
  have huNat_pos : 0 < uNat := by
    by_contra h0
    have h1 : uNat = 0 := Nat.eq_zero_of_not_pos h0
    rw [h1] at hA1'_sq; norm_num at hA1'_sq; omega
  have hvNat_pos : 0 < vNat := by
    by_contra h0
    have h1 : vNat = 0 := Nat.eq_zero_of_not_pos h0
    rw [h1] at hA2'_sq; norm_num at hA2'_sq; omega
  have huNat_gt : vNat < uNat := by nlinarith only [hA1'_sq, hA2'_sq, hA1'_gt]
  have hcop_uvNat : Nat.Coprime uNat vNat := nat_coprime_of_sq (by rw [← hA1'_sq, ← hA2'_sq]; exact hcop_A')
  have hrho'_abs : rho'.natAbs = uNat * vNat := by
    have hsq : rho'.natAbs ^ 2 = (uNat * vNat) ^ 2 := by rw [← hprod_sq, hA1'_sq, hA2'_sq]; ring
    have h1 : (rho'.natAbs : ℤ) ^ 2 = ((uNat * vNat : ℕ) : ℤ) ^ 2 := by exact_mod_cast hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with heq | hneg
    · exact Int.ofNat.inj heq
    · omega
  set u : ℤ := (uNat : ℤ)
  set v0 : ℤ := if 0 ≤ rho' then (vNat : ℤ) else -(vNat : ℤ)
  have hu_pos : 0 < u := by positivity
  have hv_natAbs : v0.natAbs = vNat := by by_cases h : 0 ≤ rho' <;> simp [v0, h]
  have hcop_uv : Nat.Coprime u.natAbs v0.natAbs := by simpa [u, hv_natAbs] using hcop_uvNat
  have hu_sq : u ^ 2 = (A1' : ℤ) := by rw [hA1'_sq, Nat.cast_pow]
  have hv_sq : v0 ^ 2 = (A2' : ℤ) := by rw [hA2'_sq, Nat.cast_pow]; by_cases h : 0 ≤ rho' <;> simp [v0, h]
  have hrho'_eq : rho' = u * v0 := by
    by_cases h : 0 ≤ rho'
    · have h1 : rho' = (rho'.natAbs : ℤ) := (Int.natAbs_of_nonneg h).symm
      rw [h1, hrho'_abs, Nat.cast_mul]; simp [u, v0, h]
    · have h1 : rho' = -(rho'.natAbs : ℤ) := by
        have hlt : rho' < 0 := not_le.mp h
        have h2 := Int.natAbs_of_nonneg (le_of_lt (neg_pos.mpr hlt))
        rw [Int.natAbs_neg] at h2; linarith only [h2]
      rw [h1, hrho'_abs, Nat.cast_mul]; simp [u, v0, h]
  have huv_diff_pos : 0 < u - v0 := by
    have : v0 ≤ (vNat : ℤ) := by by_cases h : 0 ≤ rho' <;> simp [v0, h]
    omega
  have huv_sum_pos : 0 < u + v0 := by
    have : -(vNat : ℤ) ≤ v0 := by by_cases h : 0 ≤ rho' <;> simp [v0, h]
    omega
  have hv_ne : v0 ≠ 0 := by intro h0; rw [h0] at hv_natAbs; omega
  have hm_int : (m : ℤ) = (c : ℤ) * (m0 : ℤ) := by exact_mod_cast hm0_mul.symm
  have hT1' : (u ^ 2 - v0 ^ 2) ^ 2 * (b * u ^ 2 - 2 * (m0 : ℤ) * bd.B1) = ((m0 : ℤ) * (u - 2 * v0)) ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 (by positivity : (c : ℤ) ≠ 0))
    calc (c : ℤ) ^ 3 * ((u ^ 2 - v0 ^ 2) ^ 2 * (b * u ^ 2 - 2 * (m0 : ℤ) * bd.B1))
        = (bd.A1 - bd.A2) ^ 2 * (b * bd.A1 - 2 * (m : ℤ) * bd.B1) := by
          rw [← hA1', ← hA2', ← hu_sq, ← hv_sq, hm_int]; ring
      _ = (c : ℤ) ^ 3 * ((m0 : ℤ) * (u - 2 * v0)) ^ 2 := by
          rw [bd.hT1, ← hA1', ← hA2', ← hu_sq, ← hv_sq, ← hrho', hrho'_eq, hm_int]; ring
  have hT2' : (u ^ 2 - v0 ^ 2) ^ 2 * (b * v0 ^ 2 - 2 * (m0 : ℤ) * bd.B2) = ((m0 : ℤ) * (2 * u - v0)) ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 (by positivity : (c : ℤ) ≠ 0))
    calc (c : ℤ) ^ 3 * ((u ^ 2 - v0 ^ 2) ^ 2 * (b * v0 ^ 2 - 2 * (m0 : ℤ) * bd.B2))
        = (bd.A1 - bd.A2) ^ 2 * (b * bd.A2 - 2 * (m : ℤ) * bd.B2) := by
          rw [← hA1', ← hA2', ← hu_sq, ← hv_sq, hm_int]; ring
      _ = (c : ℤ) ^ 3 * ((m0 : ℤ) * (2 * u - v0)) ^ 2 := by
          rw [bd.hT2, ← hA1', ← hA2', ← hu_sq, ← hv_sq, ← hrho', hrho'_eq, hm_int]; ring
  have hmid' : u ^ 2 * bd.B2 + v0 ^ 2 * bd.B1 + 2 * (m0 : ℤ) = 2 * (u * v0) * bd.cR := by
    apply mul_left_cancel₀ (by positivity : (c : ℤ) ≠ 0)
    calc (c : ℤ) * (u ^ 2 * bd.B2 + v0 ^ 2 * bd.B1 + 2 * (m0 : ℤ))
        = bd.A1 * bd.B2 + bd.A2 * bd.B1 + 2 * (m : ℤ) := by
          rw [← hA1', ← hA2', ← hu_sq, ← hv_sq, hm_int]; ring
      _ = (c : ℤ) * (2 * (u * v0) * bd.cR) := by rw [bd.hmid, ← hrho', hrho'_eq]; ring
  have hu_ne_2v : u ≠ 2 * v0 := by
    intro hu2v
    have hDpos : 0 < u ^ 2 - v0 ^ 2 := by nlinarith only [huv_diff_pos, huv_sum_pos]
    have hT1_zero : b * u ^ 2 - 2 * (m0 : ℤ) * bd.B1 = 0 :=
      (mul_eq_zero.mp (by rw [hT1', hu2v]; ring)).resolve_left (pow_ne_zero 2 (ne_of_gt hDpos))
    have h1 : 4 * v0 ^ 2 * bd.B2 + v0 ^ 2 * bd.B1 + 2 * (m0 : ℤ) = 4 * v0 ^ 2 * bd.cR := by
      rw [hu2v] at hmid'; linarith only [hmid']
    have h2 : 4 * b * v0 ^ 2 = 2 * (m0 : ℤ) * bd.B1 := by rw [hu2v] at hT1_zero; linarith only [hT1_zero]
    have h3 : v0 ^ 2 * (bd.B1 - 2 * bd.cR) ^ 2 = 0 := by
      have hsq : 4 * v0 ^ 2 * (bd.B1 * bd.B2 + b) = 4 * v0 ^ 2 * bd.cR ^ 2 := by rw [bd.hconst]
      have h4B2 : 4 * v0 ^ 2 * bd.B2 = 4 * v0 ^ 2 * bd.cR - v0 ^ 2 * bd.B1 - 2 * (m0 : ℤ) := by
        linarith only [h1]
      have hcalc : 4 * v0 ^ 2 * (bd.B1 * bd.B2 + b) = bd.B1 * (4 * v0 ^ 2 * bd.B2) + 4 * b * v0 ^ 2 := by
        ring
      rw [h4B2, h2] at hcalc
      linarith only [hsq, hcalc]
    have hB1_2cR : bd.B1 = 2 * bd.cR := by
      have hsq0 := (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 hv_ne)
      linarith only [sq_eq_zero_iff.mp hsq0]
    have hpair : (bd.A1 + bd.A2 - 2 * bd.rho, bd.B1 + bd.B2 - 2 * bd.cR) = (bd.A2, bd.B2) := by
      ext
      · rw [← hA1', ← hA2', ← hu_sq, ← hv_sq, ← hrho', hrho'_eq, hu2v]; ring
      · linarith only [hB1_2cR]
    have hle : v.card ≤ 3 := by
      rw [bd.hv_eq, hpair]
      have : ({(bd.A1, bd.B1), (bd.A2, bd.B2), (bd.A2, bd.B2),
          (bd.A1 + bd.A2 + 2 * bd.rho, bd.B1 + bd.B2 + 2 * bd.cR)} : Finset (ℤ × ℤ)) =
          {(bd.A1, bd.B1), (bd.A2, bd.B2),
            (bd.A1 + bd.A2 + 2 * bd.rho, bd.B1 + bd.B2 + 2 * bd.cR)} := by ext z; simp
      rw [this]
      exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
        (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (Finset.card_singleton _).le)))
    omega
  refine ⟨⟨m0, u, v0, bd.B1, bd.B2, bd.cR, hc_pos, hm0_pos, hm0_mul, hu_pos, hv_ne,
    huv_diff_pos, huv_sum_pos, hu_ne_2v, hcop_uv, hT1', hT2', hmid', ?_⟩⟩
  have h1 : bd.A1 = (c : ℤ) * u ^ 2 := by rw [hu_sq, hA1']
  have h2 : bd.A2 = (c : ℤ) * v0 ^ 2 := by rw [hv_sq, hA2']
  have h3 : bd.A1 + bd.A2 - 2 * bd.rho = (c : ℤ) * (u - v0) ^ 2 := by
    rw [← hA1', ← hA2', ← hu_sq, ← hv_sq, ← hrho', hrho'_eq]; ring
  have h4 : bd.A1 + bd.A2 + 2 * bd.rho = (c : ℤ) * (u + v0) ^ 2 := by
    rw [← hA1', ← hA2', ← hu_sq, ← hv_sq, ← hrho', hrho'_eq]; ring
  exact bd.hv_eq.trans (by rw [h3, h4, h1, h2])

private lemma canon_to_param {m : ℕ} {b : ℤ} {c : ℕ} {v : Finset (ℤ × ℤ)}
    (cd : CanonData m b c v) :
    ∃ w : TParam, w ∈ paramSet m b c ∧ forwardQuad b c w = v := by
  set m0 := cd.m0; set u := cd.u; set v0 := cd.v0
  set T1' : ℤ := b * u ^ 2 - 2 * (m0 : ℤ) * cd.B1
  set T2' : ℤ := b * v0 ^ 2 - 2 * (m0 : ℤ) * cd.B2
  set Delta' : ℤ := u ^ 2 - v0 ^ 2
  have hDelta'_pos : 0 < Delta' := by nlinarith [cd.huv_diff_pos, cd.huv_sum_pos]
  have hD_u2v : Delta' ∣ (m0 : ℤ) * (u - 2 * v0) := int_sq_dvd_sq ⟨T1', cd.hT1.symm⟩
  have hD_2uv : Delta' ∣ (m0 : ℤ) * (2 * u - v0) := int_sq_dvd_sq ⟨T2', cd.hT2.symm⟩
  have hD_3m0 : Delta' ∣ 3 * (m0 : ℤ) := by
    have h1 : Delta' ∣ 3 * (m0 : ℤ) * u := by
      rw [show 3 * (m0 : ℤ) * u = 2 * ((m0 : ℤ) * (2 * u - v0)) - (m0 : ℤ) * (u - 2 * v0) by ring]
      exact dvd_sub (dvd_mul_of_dvd_right hD_2uv 2) hD_u2v
    have h2 : Delta' ∣ 3 * (m0 : ℤ) * v0 := by
      rw [show 3 * (m0 : ℤ) * v0 = (m0 : ℤ) * (2 * u - v0) - 2 * ((m0 : ℤ) * (u - 2 * v0)) by ring]
      exact dvd_sub hD_2uv (dvd_mul_of_dvd_right hD_u2v 2)
    exact int_dvd_of_dvd_mul_coprime cd.hcop_uv h1 h2
  set DeltaNat := Delta'.natAbs
  have hDeltaNat_cast : (DeltaNat : ℤ) = Delta' := Int.natAbs_of_nonneg (le_of_lt hDelta'_pos)
  set MNat := Nat.gcd m0 DeltaNat
  have hMNat_pos : 0 < MNat := Nat.gcd_pos_of_pos_left _ cd.hm0_pos
  set g := m0 / MNat
  set f := DeltaNat / MNat
  have hgM : g * MNat = m0 := by rw [mul_comm]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hfM : f * MNat = DeltaNat := by rw [mul_comm]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hg_pos : 0 < g := by
    by_contra h0; have h1 : g = 0 := Nat.eq_zero_of_not_pos h0
    rw [h1, zero_mul] at hgM; exact Nat.ne_of_gt cd.hm0_pos hgM.symm
  have hf_pos : 0 < f := by
    by_contra h0; have h1 : f = 0 := Nat.eq_zero_of_not_pos h0
    rw [h1, zero_mul] at hfM; omega
  have hcop_fg : Nat.Coprime f g := (Nat.coprime_div_gcd_div_gcd hMNat_pos).symm
  have hf_13 : f = 1 ∨ f = 3 := by
    have hd : DeltaNat ∣ 3 * m0 := Int.ofNat_dvd.mp (by rw [hDeltaNat_cast]; simpa using hD_3m0)
    have hf3g : f ∣ 3 * g := by
      rcases hd with ⟨q, hq⟩
      refine ⟨q, Nat.eq_of_mul_eq_mul_left hMNat_pos ?_⟩
      calc MNat * (3 * g) = 3 * (g * MNat) := by ring
        _ = 3 * m0 := by rw [hgM]
        _ = (f * MNat) * q := by rw [hq, ← hfM]
        _ = MNat * (f * q) := by ring
    have hf3 : f ∣ 3 := hcop_fg.dvd_of_dvd_mul_right hf3g
    have hle : f ≤ 3 := Nat.le_of_dvd (by norm_num) hf3
    have hne2 : f ≠ 2 := by intro h2; rw [h2] at hf3; omega
    omega
  have hf_dvd_uv : (f : ℤ) ∣ u + v0 := by
    rcases hf_13 with h1 | h3
    · rw [h1]; exact one_dvd _
    · have hfg_dvd : (f : ℤ) ∣ (g : ℤ) * (u - 2 * v0) := by
        rcases hD_u2v with ⟨q, hq⟩
        refine ⟨q, mul_left_cancel₀ (by positivity : (MNat : ℤ) ≠ 0) ?_⟩
        calc (MNat : ℤ) * ((g : ℤ) * (u - 2 * v0)) = (m0 : ℤ) * (u - 2 * v0) := by rw [← hgM]; push_cast; ring
          _ = (MNat : ℤ) * ((f : ℤ) * q) := by rw [hq, ← hDeltaNat_cast, ← hfM]; push_cast; ring
      have hf_u2v : (f : ℤ) ∣ u - 2 * v0 := int_dvd_of_coprime_mul (by simpa using hcop_fg) hfg_dvd
      rw [h3] at hf_u2v ⊢
      rcases hf_u2v with ⟨q, hq⟩
      exact ⟨q + v0, by push_cast at hq ⊢; linarith only [hq]⟩
  have hg_dvd_b : (g : ℤ) ∣ b := by
    have hf2T1 : (f : ℤ) ^ 2 * T1' = (g : ℤ) ^ 2 * (u - 2 * v0) ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (by positivity : (MNat : ℤ) ≠ 0))
      calc (MNat : ℤ) ^ 2 * ((f : ℤ) ^ 2 * T1') = Delta' ^ 2 * T1' := by rw [← hDeltaNat_cast, ← hfM]; push_cast; ring
        _ = ((m0 : ℤ) * (u - 2 * v0)) ^ 2 := cd.hT1
        _ = (MNat : ℤ) ^ 2 * ((g : ℤ) ^ 2 * (u - 2 * v0) ^ 2) := by rw [← hgM]; push_cast; ring
    have hf2T2 : (f : ℤ) ^ 2 * T2' = (g : ℤ) ^ 2 * (2 * u - v0) ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (by positivity : (MNat : ℤ) ≠ 0))
      calc (MNat : ℤ) ^ 2 * ((f : ℤ) ^ 2 * T2') = Delta' ^ 2 * T2' := by rw [← hDeltaNat_cast, ← hfM]; push_cast; ring
        _ = ((m0 : ℤ) * (2 * u - v0)) ^ 2 := cd.hT2
        _ = (MNat : ℤ) ^ 2 * ((g : ℤ) ^ 2 * (2 * u - v0) ^ 2) := by rw [← hgM]; push_cast; ring
    have hcop_gf2 : Nat.Coprime (g : ℤ).natAbs ((f : ℤ) ^ 2).natAbs := by
      rw [Int.natAbs_pow]; simpa using hcop_fg.symm.pow_right 2
    have hg_T1 : (g : ℤ) ∣ T1' := int_dvd_of_coprime_mul hcop_gf2 ⟨(g : ℤ) * (u - 2 * v0) ^ 2, by linarith only [hf2T1]⟩
    have hg_T2 : (g : ℤ) ∣ T2' := int_dvd_of_coprime_mul hcop_gf2 ⟨(g : ℤ) * (2 * u - v0) ^ 2, by linarith only [hf2T2]⟩
    have hg_m0 : (g : ℤ) ∣ (m0 : ℤ) := ⟨(MNat : ℤ), by rw [← hgM]; push_cast; ring⟩
    have hg_bu2 : (g : ℤ) ∣ b * u ^ 2 := by
      rw [show b * u ^ 2 = T1' + 2 * (m0 : ℤ) * cd.B1 by dsimp [T1']; ring]
      exact dvd_add hg_T1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hg_m0 2) _)
    have hg_bv2 : (g : ℤ) ∣ b * v0 ^ 2 := by
      rw [show b * v0 ^ 2 = T2' + 2 * (m0 : ℤ) * cd.B2 by dsimp [T2']; ring]
      exact dvd_add hg_T2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hg_m0 2) _)
    have hcop_uv2 : Nat.Coprime (u ^ 2).natAbs (v0 ^ 2).natAbs := by
      rw [Int.natAbs_pow, Int.natAbs_pow]; exact (cd.hcop_uv.pow_left 2).pow_right 2
    exact int_dvd_of_dvd_mul_coprime hcop_uv2 hg_bu2 hg_bv2
  set dNat := (u - v0).natAbs
  set sNat := (u + v0).natAbs
  have hdNat_cast : (dNat : ℤ) = u - v0 := Int.natAbs_of_nonneg (le_of_lt cd.huv_diff_pos)
  have hsNat_cast : (sNat : ℤ) = u + v0 := Int.natAbs_of_nonneg (le_of_lt cd.huv_sum_pos)
  have hdNat_pos : 0 < dNat := by have := cd.huv_diff_pos; omega
  set k := Nat.gcd dNat sNat
  have hk_pos : 0 < k := Nat.gcd_pos_of_pos_left _ hdNat_pos
  have hk_12 : k = 1 ∨ k = 2 := by
    have hk_d : (k : ℤ) ∣ u - v0 := by rw [← hdNat_cast]; exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hk_s : (k : ℤ) ∣ u + v0 := by rw [← hsNat_cast]; exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
    have hk_2u : k ∣ 2 * u.natAbs := by
      have : (k : ℤ) ∣ 2 * u := by rw [show 2 * u = (u - v0) + (u + v0) by ring]; exact dvd_add hk_d hk_s
      simpa [Int.natAbs_mul] using Int.natCast_dvd.mp this
    have hk_2v : k ∣ 2 * v0.natAbs := by
      have : (k : ℤ) ∣ 2 * v0 := by rw [show 2 * v0 = (u + v0) - (u - v0) by ring]; exact dvd_sub hk_s hk_d
      simpa [Int.natAbs_mul] using Int.natCast_dvd.mp this
    have hk_2 : k ∣ 2 := by
      have hg2 : Nat.gcd (2 * u.natAbs) (2 * v0.natAbs) = 2 := by
        rw [Nat.gcd_mul_left, cd.hcop_uv.gcd_eq_one, mul_one]
      rw [← hg2]; exact Nat.dvd_gcd hk_2u hk_2v
    have hle : k ≤ 2 := Nat.le_of_dvd (by norm_num) hk_2
    omega
  set s := dNat / k
  have hks : k * s = dNat := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hs_pos : 0 < s := by
    by_contra h0; have h1 : s = 0 := Nat.eq_zero_of_not_pos h0; rw [h1, mul_zero] at hks; omega
  have hfk_dvd : f * k ∣ sNat := by
    have hcop_fk : Nat.Coprime f k := by
      rcases hf_13 with hf0 | hf0 <;> rcases hk_12 with hk0 | hk0 <;> rw [hf0, hk0] <;> decide
    exact hcop_fk.mul_dvd_of_dvd_of_dvd (Int.ofNat_dvd.mp (by rw [hsNat_cast]; exact hf_dvd_uv)) (Nat.gcd_dvd_right _ _)
  set t := sNat / (f * k)
  have hfkt : f * k * t = sNat := Nat.mul_div_cancel' hfk_dvd
  have ht_pos : 0 < t := by
    by_contra h0; have h1 : t = 0 := Nat.eq_zero_of_not_pos h0
    have hsNat_pos : 0 < sNat := by have := cd.huv_sum_pos; omega
    rw [h1, mul_zero] at hfkt; omega
  have hcop_sft : Nat.Coprime s (f * t) := by
    have h1 : Nat.Coprime (dNat / k) (sNat / k) := Nat.coprime_div_gcd_div_gcd hk_pos
    have h2 : sNat / k = f * t := by
      rw [← show k * (f * t) = sNat by linarith only [hfkt], Nat.mul_div_cancel_left _ hk_pos]
    rw [← h2]; exact h1
  have hM_eq : MNat = k ^ 2 * s * t := by
    have hD_prod : DeltaNat = dNat * sNat := by
      have : (DeltaNat : ℤ) = (dNat : ℤ) * (sNat : ℤ) := by
        rw [hDeltaNat_cast, hdNat_cast, hsNat_cast]; dsimp [Delta']; ring
      exact_mod_cast this
    exact Nat.eq_of_mul_eq_mul_left hf_pos (by calc f * MNat = dNat * sNat := hfM.trans hD_prod
      _ = (k * s) * (f * k * t) := by rw [hks, hfkt]
      _ = f * (k ^ 2 * s * t) := by ring)
  have hm_prod : m = c * g * k ^ 2 * s * t := by
    calc m = c * m0 := cd.hm_mul.symm
      _ = c * (g * (k ^ 2 * s * t)) := by rw [← hgM, hM_eq]
      _ = c * g * k ^ 2 * s * t := by ring
  have hdiff_eq : u - v0 = (k : ℤ) * s := by rw [← hdNat_cast, ← hks, Nat.cast_mul]
  have hsum_eq : u + v0 = (f : ℤ) * k * t := by rw [← hsNat_cast, ← hfkt]; push_cast; ring
  have hpar : s * t % 2 = k % 2 := by
    rcases hk_12 with hk1 | hk2
    · rw [hk1]
      have hd_odd : dNat % 2 = 1 := by
        by_contra hev
        have hd2 : 2 ∣ dNat := Nat.dvd_of_mod_eq_zero (by omega)
        have hs2 : 2 ∣ sNat := by
          rcases Int.ofNat_dvd.mpr hd2 with ⟨q, hq⟩
          exact Int.ofNat_dvd.mp ⟨q + v0, by push_cast at hq ⊢; linarith only [hq, hdNat_cast, hsNat_cast]⟩
        have h2k : 2 ∣ k := Nat.dvd_gcd hd2 hs2
        omega
      have hs_odd : sNat % 2 = 1 := by omega
      rw [← hks, hk1, one_mul] at hd_odd
      rw [← hfkt, hk1, mul_one] at hs_odd
      have ht_odd : t % 2 = 1 := by
        rcases hf_13 with hf0 | hf0 <;> (rw [hf0] at hs_odd; omega)
      rw [Nat.mul_mod, hd_odd, ht_odd]
    · rw [hk2]
      have hu_odd : u.natAbs % 2 = 1 := by
        by_contra hev
        have hu2 : 2 ∣ u.natAbs := Nat.dvd_of_mod_eq_zero (by omega)
        have h2d : 2 ∣ dNat := by rw [← hks, hk2]; exact dvd_mul_right 2 s
        have hv2 : 2 ∣ v0.natAbs := by
          have : (2 : ℤ) ∣ v0 := by
            rw [show v0 = u - (u - v0) by ring]
            exact dvd_sub (Int.natCast_dvd.mpr hu2) (by rw [← hdNat_cast]; exact Int.ofNat_dvd.mpr h2d)
          exact Int.natCast_dvd.mp this
        have h2g : 2 ∣ Nat.gcd u.natAbs v0.natAbs := Nat.dvd_gcd hu2 hv2
        rw [cd.hcop_uv.gcd_eq_one] at h2g; omega
      have hu_eq : (u.natAbs : ℤ) = (s : ℤ) + (f : ℤ) * t := by
        have h2u : 2 * u = 2 * ((s : ℤ) + (f : ℤ) * t) := by
          rw [hk2] at hdiff_eq hsum_eq; push_cast at hdiff_eq hsum_eq; linarith only [hdiff_eq, hsum_eq]
        rw [Int.natAbs_of_nonneg (le_of_lt cd.hu_pos)]; linarith only [h2u]
      have hsf_odd : (s + f * t) % 2 = 1 := by omega
      have hst0 : s % 2 = 0 ∨ t % 2 = 0 := by
        rcases hf_13 with hf0 | hf0 <;> (rw [hf0] at hsf_odd; omega)
      rw [Nat.mul_mod]
      rcases hst0 with h0 | h0 <;> simp [h0]
  have hne1 : s ≠ f * t := by
    intro h0
    have : 2 * v0 = (k : ℤ) * ((f : ℤ) * t - s) := by linarith only [hdiff_eq, hsum_eq]
    have h' : (f : ℤ) * t = s := by exact_mod_cast h0.symm
    rw [h', sub_self, mul_zero] at this; exact cd.hv_ne (by linarith only [this])
  have hne2 : f * t ≠ 3 * s := by
    intro h0
    have : 2 * (u - 2 * v0) = (k : ℤ) * (3 * (s : ℤ) - (f : ℤ) * t) := by linarith only [hdiff_eq, hsum_eq]
    have h' : (f : ℤ) * t = 3 * s := by exact_mod_cast h0
    rw [h', sub_self, mul_zero] at this; exact cd.hu_ne_2v (by linarith only [this])
  set h : ℤ := b / (g : ℤ)
  have hbg : (g : ℤ) * h = b := Int.mul_ediv_cancel' hg_dvd_b
  set e : ℤ := 4 - (f : ℤ)
  have hef : (f : ℤ) * e = 3 := by rcases hf_13 with hf0 | hf0 <;> (dsimp [e]; rw [hf0]; norm_num)
  set wu : ℤ := e * u - 2 * ((k : ℤ) * t)
  set wv : ℤ := e * v0 - 2 * ((k : ℤ) * t)
  have hfwu : (f : ℤ) * wu = u - 2 * v0 := by
    calc (f : ℤ) * wu = ((f : ℤ) * e) * u - 2 * ((f : ℤ) * k * t) := by dsimp [wu]; ring
      _ = u - 2 * v0 := by rw [hef, ← hsum_eq]; ring
  have hfwv : (f : ℤ) * wv = v0 - 2 * u := by
    calc (f : ℤ) * wv = ((f : ℤ) * e) * v0 - 2 * ((f : ℤ) * k * t) := by dsimp [wv]; ring
      _ = v0 - 2 * u := by rw [hef, ← hsum_eq]; ring
  have hm0_z : (m0 : ℤ) = (g : ℤ) * (MNat : ℤ) := by exact_mod_cast hgM.symm
  have hD_z : Delta' = (f : ℤ) * (MNat : ℤ) := by rw [← hDeltaNat_cast, ← hfM, Nat.cast_mul]
  have hT1'_eq : T1' = (g : ℤ) ^ 2 * wu ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hDelta'_pos))
    calc Delta' ^ 2 * T1' = ((m0 : ℤ) * (u - 2 * v0)) ^ 2 := cd.hT1
      _ = ((g : ℤ) * (MNat : ℤ) * ((f : ℤ) * wu)) ^ 2 := by rw [hm0_z, ← hfwu]
      _ = Delta' ^ 2 * ((g : ℤ) ^ 2 * wu ^ 2) := by rw [hD_z]; ring
  have hT2'_eq : T2' = (g : ℤ) ^ 2 * wv ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hDelta'_pos))
    calc Delta' ^ 2 * T2' = ((m0 : ℤ) * (2 * u - v0)) ^ 2 := cd.hT2
      _ = ((g : ℤ) * (MNat : ℤ) * (-(f : ℤ) * wv)) ^ 2 := by
          rw [hm0_z, show 2 * u - v0 = -(f : ℤ) * wv by linarith only [hfwv]]
      _ = Delta' ^ 2 * ((g : ℤ) ^ 2 * wv ^ 2) := by rw [hD_z]; ring
  set M : ℤ := (k : ℤ) ^ 2 * s * t
  have hM_cast : (MNat : ℤ) = M := by rw [hM_eq]; push_cast; rfl
  have hm0_c : (m0 : ℤ) = (g : ℤ) * M := by rw [hm0_z, hM_cast]
  have h2MB1 : 2 * M * cd.B1 = h * u ^ 2 - (g : ℤ) * wu ^ 2 := by
    apply mul_left_cancel₀ (by positivity : (g : ℤ) ≠ 0)
    have h1 : b * u ^ 2 - 2 * (m0 : ℤ) * cd.B1 = (g : ℤ) ^ 2 * wu ^ 2 := hT1'_eq
    have h2 : ((g : ℤ) * h) * u ^ 2 - 2 * ((g : ℤ) * M) * cd.B1 = (g : ℤ) ^ 2 * wu ^ 2 := by
      rw [hbg, ← hm0_c]; exact h1
    linarith only [h2]
  have h2MB2 : 2 * M * cd.B2 = h * v0 ^ 2 - (g : ℤ) * wv ^ 2 := by
    apply mul_left_cancel₀ (by positivity : (g : ℤ) ≠ 0)
    have h1 : b * v0 ^ 2 - 2 * (m0 : ℤ) * cd.B2 = (g : ℤ) ^ 2 * wv ^ 2 := hT2'_eq
    have h2 : ((g : ℤ) * h) * v0 ^ 2 - 2 * ((g : ℤ) * M) * cd.B2 = (g : ℤ) ^ 2 * wv ^ 2 := by
      rw [hbg, ← hm0_c]; exact h1
    linarith only [h2]
  obtain ⟨h2hg, hk3s, hk3t⟩ :=
    (local_div_iff hf_13 hk_12 hcop_sft hpar hdiff_eq hsum_eq cd.hcop_uv).mp
      ⟨⟨cd.B1, h2MB1.symm⟩, ⟨cd.B2, h2MB2.symm⟩⟩
  refine ⟨(g, f, k, s, t),
    ⟨⟨hg_pos, hg_dvd_b, hf_13, hk_12, hcop_fg, h2hg, hs_pos, ht_pos,
      ⟨c, by rw [hm_prod]; ring⟩, hcop_sft, hk3s, hk3t, hpar, hne1, hne2⟩, hm_prod⟩, ?_⟩
  dsimp only [forwardQuad]
  have hu_rec : ((k : ℤ) * ((s : ℤ) + (f : ℤ) * t)) / 2 = u := by
    rw [show (k : ℤ) * ((s : ℤ) + (f : ℤ) * t) = 2 * u by linarith only [hdiff_eq, hsum_eq]]
    exact Int.mul_ediv_cancel_left u (by norm_num)
  have hv_rec : ((k : ℤ) * ((f : ℤ) * t - (s : ℤ))) / 2 = v0 := by
    rw [show (k : ℤ) * ((f : ℤ) * t - (s : ℤ)) = 2 * v0 by linarith only [hdiff_eq, hsum_eq]]
    exact Int.mul_ediv_cancel_left v0 (by norm_num)
  have hMpos : 0 < M := by rw [← hM_cast]; exact Nat.cast_pos.mpr hMNat_pos
  have h2M_ne : 2 * M ≠ 0 := by linarith only [hMpos]
  have hB_rec : (h * u ^ 2 - (g : ℤ) * wu ^ 2) / (2 * M) = cd.B1 := by
    rw [← h2MB1, Int.mul_ediv_cancel_left _ h2M_ne]
  have hD_rec : (h * v0 ^ 2 - (g : ℤ) * wv ^ 2) / (2 * M) = cd.B2 := by
    rw [← h2MB2, Int.mul_ediv_cancel_left _ h2M_ne]
  have hcR_rec : (b * u * v0 + (g : ℤ) * wu * (-(g : ℤ) * wv)) / (2 * ((g : ℤ) * M)) = cd.cR := by
    set d0 : ℤ := 2 * ((g : ℤ) * M)
    have hd0_eq : d0 = 2 * (m0 : ℤ) := by dsimp [d0]; rw [hm0_c]
    have hd0_ne : d0 ≠ 0 := by rw [hd0_eq]; have := cd.hm0_pos; positivity
    have huz : u * (-(g : ℤ) * wv) + v0 * ((g : ℤ) * wu) = d0 := by
      apply mul_left_cancel₀ (by positivity : (f : ℤ) ≠ 0)
      calc (f : ℤ) * (u * (-(g : ℤ) * wv) + v0 * ((g : ℤ) * wu))
          = (g : ℤ) * (v0 * ((f : ℤ) * wu) - u * ((f : ℤ) * wv)) := by ring
        _ = 2 * (g : ℤ) * Delta' := by rw [hfwu, hfwv]; dsimp [Delta']; ring
        _ = (f : ℤ) * d0 := by rw [hD_z, hM_cast]; dsimp [d0]; ring
    have hnum : b * u * v0 + (g : ℤ) * wu * (-(g : ℤ) * wv) = d0 * cd.cR := by
      have h2uv_ne : 2 * u * v0 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt cd.hu_pos)) cd.hv_ne
      apply mul_left_cancel₀ h2uv_ne
      have hdB1 : d0 * cd.B1 = b * u ^ 2 - ((g : ℤ) * wu) ^ 2 := by
        rw [hd0_eq]; dsimp [T1'] at hT1'_eq; linarith only [hT1'_eq]
      have hdB2 : d0 * cd.B2 = b * v0 ^ 2 - (-(g : ℤ) * wv) ^ 2 := by
        rw [hd0_eq]; dsimp [T2'] at hT2'_eq; linarith only [hT2'_eq]
      have hmid_d : u ^ 2 * cd.B2 + v0 ^ 2 * cd.B1 + d0 = 2 * (u * v0) * cd.cR := by
        rw [hd0_eq]; exact cd.hmid
      calc 2 * u * v0 * (b * u * v0 + (g : ℤ) * wu * (-(g : ℤ) * wv))
          = u ^ 2 * (b * v0 ^ 2 - (-(g : ℤ) * wv) ^ 2) + v0 ^ 2 * (b * u ^ 2 - ((g : ℤ) * wu) ^ 2) +
              (u * (-(g : ℤ) * wv) + v0 * ((g : ℤ) * wu)) ^ 2 := by ring
        _ = d0 * (u ^ 2 * cd.B2 + v0 ^ 2 * cd.B1 + d0) := by rw [← hdB2, ← hdB1, huz]; ring
        _ = d0 * (2 * (u * v0) * cd.cR) := by rw [hmid_d]
        _ = 2 * u * v0 * (d0 * cd.cR) := by ring
    rw [hnum, Int.mul_ediv_cancel_left _ hd0_ne]
  simp only [hu_rec, hv_rec]
  rw [show (b / (g : ℤ) * u ^ 2 - (g : ℤ) * ((4 - (f : ℤ)) * u - 2 * ((k : ℤ) * t)) ^ 2) /
      (2 * ((k : ℤ) ^ 2 * s * t)) = cd.B1 from hB_rec,
    show (b / (g : ℤ) * v0 ^ 2 - (g : ℤ) * ((4 - (f : ℤ)) * v0 - 2 * ((k : ℤ) * t)) ^ 2) /
      (2 * ((k : ℤ) ^ 2 * s * t)) = cd.B2 from hD_rec,
    show (b * u * v0 + (g : ℤ) * ((4 - (f : ℤ)) * u - 2 * ((k : ℤ) * t)) *
      (-(g : ℤ) * ((4 - (f : ℤ)) * v0 - 2 * ((k : ℤ) * t)))) /
      (2 * ((g : ℤ) * ((k : ℤ) ^ 2 * s * t))) = cd.cR from hcR_rec]
  exact cd.hv_eq.symm

private lemma forward_T1_eq {g f k s t : ℕ} {b u v : ℤ}
    (hgb : (g : ℤ) ∣ b) (hf : f = 1 ∨ f = 3) (hk : k = 1 ∨ k = 2)
    (hcop : Nat.Coprime s (f * t)) (hpar : s * t % 2 = k % 2)
    (hdiff : u - v = (k : ℤ) * s) (hsum : u + v = (f : ℤ) * k * t)
    (hcop_uv : Nat.Coprime u.natAbs v.natAbs)
    (h2hg : (2 : ℤ) ∣ b / (g : ℤ) - g)
    (hk3s : ((k : ℤ) ^ 3 * s) ∣ (f : ℤ) ^ 2 * (b / (g : ℤ)) - g)
    (hk3t : ((k : ℤ) ^ 3 * t) ∣ b / (g : ℤ) - (4 - (f : ℤ)) ^ 2 * g) :
    (u ^ 2 - v ^ 2) ^ 2 * (b * u ^ 2 - 2 * ((g : ℤ) * ((k : ℤ) ^ 2 * s * t)) *
      ((b / (g : ℤ) * u ^ 2 - (g : ℤ) * ((4 - (f : ℤ)) * u - 2 * ((k : ℤ) * t)) ^ 2) /
        (2 * ((k : ℤ) ^ 2 * s * t)))) =
      (((g : ℤ) * ((k : ℤ) ^ 2 * s * t)) * (u - 2 * v)) ^ 2 := by
  obtain ⟨hdiv, _⟩ := (local_div_iff hf hk hcop hpar hdiff hsum hcop_uv).mpr ⟨h2hg, hk3s, hk3t⟩
  have hcancel := Int.mul_ediv_cancel' hdiv
  have hbg : (g : ℤ) * (b / (g : ℤ)) = b := Int.mul_ediv_cancel' hgb
  have hef : (f : ℤ) * (4 - (f : ℤ)) = 3 := by rcases hf with rfl | rfl <;> norm_num
  have hfwu : (f : ℤ) * ((4 - (f : ℤ)) * u - 2 * ((k : ℤ) * t)) = u - 2 * v := by
    calc (f : ℤ) * ((4 - (f : ℤ)) * u - 2 * ((k : ℤ) * t))
        = ((f : ℤ) * (4 - (f : ℤ))) * u - 2 * ((f : ℤ) * k * t) := by ring
      _ = u - 2 * v := by rw [hef, ← hsum]; ring
  have hD : u ^ 2 - v ^ 2 = (f : ℤ) * ((k : ℤ) ^ 2 * s * t) := by
    calc u ^ 2 - v ^ 2 = (u - v) * (u + v) := by ring
      _ = ((k : ℤ) * s) * ((f : ℤ) * k * t) := by rw [hdiff, hsum]
      _ = (f : ℤ) * ((k : ℤ) ^ 2 * s * t) := by ring
  have hT : b * u ^ 2 - 2 * ((g : ℤ) * ((k : ℤ) ^ 2 * s * t)) *
      ((b / (g : ℤ) * u ^ 2 - (g : ℤ) * ((4 - (f : ℤ)) * u - 2 * ((k : ℤ) * t)) ^ 2) /
        (2 * ((k : ℤ) ^ 2 * s * t))) =
      (g : ℤ) ^ 2 * ((4 - (f : ℤ)) * u - 2 * ((k : ℤ) * t)) ^ 2 := by
    have hmul : 2 * ((g : ℤ) * ((k : ℤ) ^ 2 * s * t)) *
        ((b / (g : ℤ) * u ^ 2 - (g : ℤ) * ((4 - (f : ℤ)) * u - 2 * ((k : ℤ) * t)) ^ 2) /
          (2 * ((k : ℤ) ^ 2 * s * t))) =
        (g : ℤ) * (b / (g : ℤ) * u ^ 2 - (g : ℤ) * ((4 - (f : ℤ)) * u - 2 * ((k : ℤ) * t)) ^ 2) := by
      calc 2 * ((g : ℤ) * ((k : ℤ) ^ 2 * s * t)) *
            ((b / (g : ℤ) * u ^ 2 - (g : ℤ) * ((4 - (f : ℤ)) * u - 2 * ((k : ℤ) * t)) ^ 2) /
              (2 * ((k : ℤ) ^ 2 * s * t)))
          = (g : ℤ) * (2 * ((k : ℤ) ^ 2 * s * t) *
              ((b / (g : ℤ) * u ^ 2 - (g : ℤ) * ((4 - (f : ℤ)) * u - 2 * ((k : ℤ) * t)) ^ 2) /
                (2 * ((k : ℤ) ^ 2 * s * t)))) := by ring
        _ = (g : ℤ) * (b / (g : ℤ) * u ^ 2 - (g : ℤ) * ((4 - (f : ℤ)) * u - 2 * ((k : ℤ) * t)) ^ 2) := by
            rw [hcancel]
    calc b * u ^ 2 - 2 * ((g : ℤ) * ((k : ℤ) ^ 2 * s * t)) *
          ((b / (g : ℤ) * u ^ 2 - (g : ℤ) * ((4 - (f : ℤ)) * u - 2 * ((k : ℤ) * t)) ^ 2) /
            (2 * ((k : ℤ) ^ 2 * s * t)))
        = b * u ^ 2 -
            (g : ℤ) * (b / (g : ℤ) * u ^ 2 - (g : ℤ) * ((4 - (f : ℤ)) * u - 2 * ((k : ℤ) * t)) ^ 2) := by
            rw [hmul]
      _ = ((g : ℤ) * (b / (g : ℤ))) * u ^ 2 -
            (g : ℤ) * (b / (g : ℤ) * u ^ 2 - (g : ℤ) * ((4 - (f : ℤ)) * u - 2 * ((k : ℤ) * t)) ^ 2) := by
            rw [hbg]
      _ = (g : ℤ) ^ 2 * ((4 - (f : ℤ)) * u - 2 * ((k : ℤ) * t)) ^ 2 := by ring
  rw [hT, hD]
  calc ((f : ℤ) * ((k : ℤ) ^ 2 * s * t)) ^ 2 * ((g : ℤ) ^ 2 * ((4 - (f : ℤ)) * u - 2 * ((k : ℤ) * t)) ^ 2)
      = (((g : ℤ) * ((k : ℤ) ^ 2 * s * t)) * ((f : ℤ) * ((4 - (f : ℤ)) * u - 2 * ((k : ℤ) * t)))) ^ 2 := by ring
    _ = _ := by rw [hfwu]

private lemma forward_injective {m : ℕ} {b : ℤ} {c : ℕ} (hm : 0 < m)
    {w1 w2 : TParam} (hw1 : w1 ∈ paramSet m b c) (hw2 : w2 ∈ paramSet m b c)
    (heq : forwardQuad b c w1 = forwardQuad b c w2) : w1 = w2 := by
  rcases w1 with ⟨g1, f1, k1, s1, t1⟩
  rcases w2 with ⟨g2, f2, k2, s2, t2⟩
  have hmem := forward_mem hm hw1
  rcases hw1 with ⟨⟨hg1p, hgb1, hf1, hk1, hcop_fg1, h2hg1, hs1p, ht1p, _, hcop_sft1,
    hk3s1, hk3t1, hpar1, hne11, hne12⟩, hmc1⟩
  rcases hw2 with ⟨⟨hg2p, hgb2, hf2, hk2, hcop_fg2, h2hg2, hs2p, ht2p, _, hcop_sft2,
    hk3s2, hk3t2, hpar2, hne21, hne22⟩, hmc2⟩
  dsimp only at hg1p hgb1 hf1 hk1 hcop_fg1 h2hg1 hs1p ht1p hcop_sft1 hk3s1 hk3t1 hpar1 hne11 hne12 hmc1
  dsimp only at hg2p hgb2 hf2 hk2 hcop_fg2 h2hg2 hs2p ht2p hcop_sft2 hk3s2 hk3t2 hpar2 hne21 hne22 hmc2
  have hcpos : 0 < c := by
    by_contra h0
    have hc0 : c = 0 := Nat.eq_zero_of_not_pos h0
    rw [hc0] at hmc1; simp only [zero_mul] at hmc1; exact Nat.ne_of_gt hm hmc1
  obtain ⟨hdiff1, hsum1, hu1_pos, _, hsq1_lt, _, _, hcop_uv1⟩ :=
    uv_from_param hf1 hk1 hs1p ht1p hcop_sft1 hpar1 hne11 hne12
  obtain ⟨hdiff2, hsum2, hu2_pos, _, hsq2_lt, _, _, hcop_uv2⟩ :=
    uv_from_param hf2 hk2 hs2p ht2p hcop_sft2 hpar2 hne21 hne22
  set u1 : ℤ := ((k1 : ℤ) * ((s1 : ℤ) + (f1 : ℤ) * t1)) / 2
  set v1 : ℤ := ((k1 : ℤ) * ((f1 : ℤ) * t1 - (s1 : ℤ))) / 2
  set u2 : ℤ := ((k2 : ℤ) * ((s2 : ℤ) + (f2 : ℤ) * t2)) / 2
  set v2 : ℤ := ((k2 : ℤ) * ((f2 : ℤ) * t2 - (s2 : ℤ))) / 2
  have hc_z : (0 : ℤ) < c := Nat.cast_pos.mpr hcpos
  have hbase := base_pair_unique hmem.1 hmem.2.1 rfl heq
    (by dsimp; nlinarith only [hsq1_lt, hc_z]) (by dsimp; nlinarith only [hsq2_lt, hc_z])
    (by constructor <;> dsimp <;> ring) (by constructor <;> dsimp <;> ring)
  have hu_sq_eq : u1 ^ 2 = u2 ^ 2 := mul_left_cancel₀ (ne_of_gt hc_z) (congr_arg Prod.fst hbase.1)
  have hv_sq_eq : v1 ^ 2 = v2 ^ 2 := mul_left_cancel₀ (ne_of_gt hc_z) (congr_arg Prod.fst hbase.2)
  have hu_eq : u1 = u2 := by nlinarith only [hu1_pos, hu2_pos, hu_sq_eq]
  have hB_eq : (b / (g1 : ℤ) * u1 ^ 2 - (g1 : ℤ) * ((4 - (f1 : ℤ)) * u1 - 2 * ((k1 : ℤ) * t1)) ^ 2) /
      (2 * ((k1 : ℤ) ^ 2 * s1 * t1)) =
      (b / (g2 : ℤ) * u2 ^ 2 - (g2 : ℤ) * ((4 - (f2 : ℤ)) * u2 - 2 * ((k2 : ℤ) * t2)) ^ 2) /
      (2 * ((k2 : ℤ) ^ 2 * s2 * t2)) := congr_arg Prod.snd hbase.1
  have hm0_nat : g1 * (k1 ^ 2 * s1 * t1) = g2 * (k2 ^ 2 * s2 * t2) := by
    have h1 : c * (g1 * (k1 ^ 2 * s1 * t1)) = m := by rw [hmc1]; ring
    have h2 : c * (g2 * (k2 ^ 2 * s2 * t2)) = m := by rw [hmc2]; ring
    exact Nat.eq_of_mul_eq_mul_left hcpos (h1.trans h2.symm)
  have hm0_eq : (g1 : ℤ) * ((k1 : ℤ) ^ 2 * s1 * t1) = (g2 : ℤ) * ((k2 : ℤ) ^ 2 * s2 * t2) := by
    exact_mod_cast hm0_nat
  have h1 := forward_T1_eq hgb1 hf1 hk1 hcop_sft1 hpar1 hdiff1 hsum1 hcop_uv1 h2hg1 hk3s1 hk3t1
  have h2 := forward_T1_eq hgb2 hf2 hk2 hcop_sft2 hpar2 hdiff2 hsum2 hcop_uv2 h2hg2 hk3s2 hk3t2
  have hm0_pos : (0 : ℤ) < (g1 : ℤ) * ((k1 : ℤ) ^ 2 * s1 * t1) := by rcases hk1 with rfl | rfl <;> positivity
  have hsq_u2v : (u1 - 2 * v1) ^ 2 = (u2 - 2 * v2) ^ 2 := by
    have hR : ((g1 : ℤ) * ((k1 : ℤ) ^ 2 * s1 * t1) * (u1 - 2 * v1)) ^ 2 =
        ((g1 : ℤ) * ((k1 : ℤ) ^ 2 * s1 * t1) * (u2 - 2 * v2)) ^ 2 := by
      calc ((g1 : ℤ) * ((k1 : ℤ) ^ 2 * s1 * t1) * (u1 - 2 * v1)) ^ 2
          = (u1 ^ 2 - v1 ^ 2) ^ 2 * (b * u1 ^ 2 - 2 * ((g1 : ℤ) * ((k1 : ℤ) ^ 2 * s1 * t1)) *
              ((b / (g1 : ℤ) * u1 ^ 2 - (g1 : ℤ) * ((4 - (f1 : ℤ)) * u1 - 2 * ((k1 : ℤ) * t1)) ^ 2) /
                (2 * ((k1 : ℤ) ^ 2 * s1 * t1)))) := h1.symm
        _ = (u2 ^ 2 - v2 ^ 2) ^ 2 * (b * u2 ^ 2 - 2 * ((g2 : ℤ) * ((k2 : ℤ) ^ 2 * s2 * t2)) *
              ((b / (g2 : ℤ) * u2 ^ 2 - (g2 : ℤ) * ((4 - (f2 : ℤ)) * u2 - 2 * ((k2 : ℤ) * t2)) ^ 2) /
                (2 * ((k2 : ℤ) ^ 2 * s2 * t2)))) := by rw [hB_eq, hu_eq, hv_sq_eq, hm0_eq]
        _ = ((g2 : ℤ) * ((k2 : ℤ) ^ 2 * s2 * t2) * (u2 - 2 * v2)) ^ 2 := h2
        _ = ((g1 : ℤ) * ((k1 : ℤ) ^ 2 * s1 * t1) * (u2 - 2 * v2)) ^ 2 := by rw [← hm0_eq]
    exact mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hm0_pos)) (by linarith only [hR])
  have hv_eq : v1 = v2 := by
    have h4 : 4 * u1 * v1 = 4 * u1 * v2 := by
      rw [hu_eq] at hsq_u2v
      have h4' : 4 * u2 * v1 = 4 * u2 * v2 := by linarith only [hsq_u2v, hv_sq_eq]
      rw [hu_eq]; exact h4'
    exact mul_left_cancel₀ (by linarith only [hu1_pos] : 4 * u1 ≠ 0) h4
  have hD_nat : f1 * (k1 ^ 2 * s1 * t1) = f2 * (k2 ^ 2 * s2 * t2) := by
    have h1' : ((f1 * (k1 ^ 2 * s1 * t1) : ℕ) : ℤ) = u1 ^ 2 - v1 ^ 2 := by
      push_cast; calc (f1 : ℤ) * ((k1 : ℤ) ^ 2 * s1 * t1) = ((k1 : ℤ) * s1) * ((f1 : ℤ) * k1 * t1) := by ring
        _ = (u1 - v1) * (u1 + v1) := by rw [hdiff1, hsum1]
        _ = u1 ^ 2 - v1 ^ 2 := by ring
    have h2' : ((f2 * (k2 ^ 2 * s2 * t2) : ℕ) : ℤ) = u2 ^ 2 - v2 ^ 2 := by
      push_cast; calc (f2 : ℤ) * ((k2 : ℤ) ^ 2 * s2 * t2) = ((k2 : ℤ) * s2) * ((f2 : ℤ) * k2 * t2) := by ring
        _ = (u2 - v2) * (u2 + v2) := by rw [hdiff2, hsum2]
        _ = u2 ^ 2 - v2 ^ 2 := by ring
    rw [hu_eq, hv_eq] at h1'; exact_mod_cast h1'.trans h2'.symm
  have hM_eq : k1 ^ 2 * s1 * t1 = k2 ^ 2 * s2 * t2 := by
    have hg1 : Nat.gcd (g1 * (k1 ^ 2 * s1 * t1)) (f1 * (k1 ^ 2 * s1 * t1)) = k1 ^ 2 * s1 * t1 := by
      rw [Nat.gcd_mul_right, hcop_fg1.symm.gcd_eq_one, one_mul]
    have hg2 : Nat.gcd (g2 * (k2 ^ 2 * s2 * t2)) (f2 * (k2 ^ 2 * s2 * t2)) = k2 ^ 2 * s2 * t2 := by
      rw [Nat.gcd_mul_right, hcop_fg2.symm.gcd_eq_one, one_mul]
    rw [← hg1, hm0_nat, hD_nat, hg2]
  have hM1_pos : 0 < k1 ^ 2 * s1 * t1 := by rcases hk1 with rfl | rfl <;> positivity
  have hg_eq : g1 = g2 := Nat.eq_of_mul_eq_mul_right hM1_pos (by rw [← hM_eq] at hm0_nat; exact hm0_nat)
  have hf_eq : f1 = f2 := Nat.eq_of_mul_eq_mul_right hM1_pos (by rw [← hM_eq] at hD_nat; exact hD_nat)
  have hks_eq : k1 * s1 = k2 * s2 := by
    have : ((k1 * s1 : ℕ) : ℤ) = ((k2 * s2 : ℕ) : ℤ) := by push_cast; rw [← hdiff1, ← hdiff2, hu_eq, hv_eq]
    exact_mod_cast this
  have hkft_eq : k1 * (f1 * t1) = k2 * (f2 * t2) := by
    have : ((k1 * (f1 * t1) : ℕ) : ℤ) = ((k2 * (f2 * t2) : ℕ) : ℤ) := by
      push_cast; linarith only [hsum1, hsum2, hu_eq, hv_eq]
    exact_mod_cast this
  have hk_eq : k1 = k2 := by
    have hg1 : Nat.gcd (k1 * s1) (k1 * (f1 * t1)) = k1 := by rw [Nat.gcd_mul_left, hcop_sft1.gcd_eq_one, mul_one]
    have hg2 : Nat.gcd (k2 * s2) (k2 * (f2 * t2)) = k2 := by rw [Nat.gcd_mul_left, hcop_sft2.gcd_eq_one, mul_one]
    rw [← hg1, hks_eq, hkft_eq, hg2]
  have hk1p : 0 < k1 := by rcases hk1 with rfl | rfl <;> omega
  have hf1p : 0 < f1 := by rcases hf1 with rfl | rfl <;> omega
  have hs_eq : s1 = s2 := Nat.eq_of_mul_eq_mul_left (hk_eq ▸ hk1p) (by rw [hk_eq] at hks_eq; exact hks_eq)
  have ht_eq : t1 = t2 := by
    rw [hk_eq, hf_eq] at hkft_eq
    exact Nat.eq_of_mul_eq_mul_left (hf_eq ▸ hf1p) (Nat.eq_of_mul_eq_mul_left (hk_eq ▸ hk1p) hkft_eq)
  simp [hg_eq, hf_eq, hk_eq, hs_eq, ht_eq]

private lemma paramSet_finite {m : ℕ} {b : ℤ} {c : ℕ} (hm : 0 < m) :
    (paramSet m b c).Finite := by
  let B : Finset TParam :=
    (((((Finset.Icc 0 m) ×ˢ (Finset.Icc 0 3)) ×ˢ (Finset.Icc 0 2)) ×ˢ
      (Finset.Icc 0 m)) ×ˢ (Finset.Icc 0 m)).image
      (fun p => (p.1.1.1.1, p.1.1.1.2, p.1.1.2, p.1.2, p.2))
  refine B.finite_toSet.subset ?_
  rintro ⟨g, f, k, s, t⟩ ⟨⟨hgpos, _, hf, hk, _, _, hspos, htpos, hdvd, _, _, _, _, _, _⟩, _⟩
  dsimp only at hgpos hf hk hspos htpos hdvd
  simp only [Finset.mem_coe, B, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  have hle_prod : g * k ^ 2 * s * t ≤ m := Nat.le_of_dvd hm hdvd
  have hk2pos : 1 ≤ k ^ 2 := by rcases hk with rfl | rfl <;> norm_num
  have hg_le : g ≤ m := by
    have : g * 1 * 1 * 1 ≤ g * k ^ 2 * s * t := by gcongr <;> omega
    linarith only [this, hle_prod]
  have hs_le : s ≤ m := by
    have : 1 * 1 * s * 1 ≤ g * k ^ 2 * s * t := by gcongr <;> omega
    linarith only [this, hle_prod]
  have ht_le : t ≤ m := by
    have : 1 * 1 * 1 * t ≤ g * k ^ 2 * s * t := by gcongr <;> omega
    linarith only [this, hle_prod]
  refine ⟨((((g, f), k), s), t), ?_, rfl⟩
  dsimp only
  refine ⟨⟨⟨⟨⟨Nat.zero_le _, hg_le⟩, ⟨Nat.zero_le _, by rcases hf with rfl | rfl <;> omega⟩⟩,
    ⟨Nat.zero_le _, by rcases hk with rfl | rfl <;> omega⟩⟩,
    ⟨Nat.zero_le _, hs_le⟩⟩, ⟨Nat.zero_le _, ht_le⟩⟩

private theorem main_bijection (m : ℕ) (b : ℤ) (c : ℕ) (hm : 0 < m) :
    (paramSet m b c).Finite ∧ Nonempty (paramSet m b c ≃ classSet m b c) := by
  refine ⟨paramSet_finite hm, ?_⟩
  let f : paramSet m b c → classSet m b c := fun w => ⟨forwardQuad b c w.1, forward_mem hm w.2⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro w1 w2 heq
      exact Subtype.ext (forward_injective hm w1.2 w2.2 (congr_arg Subtype.val heq))
    · intro v
      obtain ⟨bd⟩ := quad_base_pair hm v.2
      obtain ⟨cd⟩ := base_to_canon hm v.2 bd
      obtain ⟨w, hw, hfw⟩ := canon_to_param cd
      exact ⟨⟨w, hw⟩, Subtype.ext hfw⟩
  exact ⟨Equiv.ofBijective f hbij⟩

end QuadBij

theorem Conjectures.CenterManuscripts.QuadContentBijection : (by
  classical
  exact let T := ℕ × ℕ × ℕ × ℕ × ℕ; let row := fun (m : ℕ) (b : ℤ) (w : T) => let g := w.1; let f := w.2.1; let k := w.2.2.1; let s := w.2.2.2.1; let t := w.2.2.2.2; let h := b / g; 0 < g ∧ (g : ℤ) ∣ b ∧ (f = 1 ∨ f = 3) ∧ (k = 1 ∨ k = 2) ∧ Nat.Coprime f g ∧ (2 : ℤ) ∣ h-g ∧ 0 < s ∧ 0 < t ∧ g*k^2*s*t ∣ m ∧ Nat.Coprime s (f*t) ∧ ((k:ℤ)^3*s) ∣ (f:ℤ)^2*h-g ∧ ((k:ℤ)^3*t) ∣ h-(4-(f:ℤ))^2*g ∧ s*t % 2 = k % 2 ∧ s ≠ f*t ∧ f*t ≠ 3*s; let L := fun x : ℤ × ℤ => Polynomial.C x.1*Polynomial.X + Polynomial.C x.2; let classes := fun (m : ℕ) (b : ℤ) (c : ℕ) => {v : Finset (ℤ × ℤ) | v.card = 4 ∧ (∀ x ∈ v, 0 < x.1) ∧ (∀ x ∈ v, ∀ y ∈ v, x ≠ y → ∃ R : Polynomial ℤ, L x * L y + L (2*m,b) = R^2) ∧ Nat.gcd (2*m) (v.gcd fun x => x.1.natAbs) = c}; ∀ (m : ℕ) (b : ℤ) (c : ℕ), 0 < m → let W := {w : T | row m b w ∧ m = c*w.1*w.2.2.1^2*w.2.2.2.1*w.2.2.2.2}; W.Finite ∧ Nonempty (W ≃ classes m b c)) := by
  dsimp only
  intro m b c hm
  exact QuadBij.main_bijection m b c hm
