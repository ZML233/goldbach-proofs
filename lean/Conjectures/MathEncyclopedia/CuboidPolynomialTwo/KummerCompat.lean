import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.Defs
import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.KummerCert
import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.KummerAlgCore
import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.KummerIdeals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kummer Compatibility Theorems for `T`-Translation and Duplication on `FCurve`

Proves:
1. Constructors for degree-0, degree-1, and degree-2 Mumford divisors and the general
   3-term Bezout ideal composition lemma `ideal_mul_of_bezout`.
2. Full `IdealEquiv` compatibility for translation by the 2-torsion divisor `T`:
   `kummerCoords_add_T`.
3. Full `IdealEquiv` compatibility for doubling `2 * P`: `kummerCoords_double`.
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

open Polynomial

/-! ## Section 1: Mumford Constructors and Ideal Composition Helpers -/

/-- Zero Mumford divisor `(1, 0)`. -/
noncomputable def mumfordZero : Mumford FCurve where
  U := 1
  V := 0
  monic := Polynomial.monic_one
  degU := by simp
  degV := Or.inl rfl
  dvd := one_dvd _

lemma mumfordZero_toIdeal : mumfordZero.toIdeal = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  unfold Mumford.toIdeal mumfordZero
  dsimp
  rw [map_one]
  exact Ideal.subset_span (Or.inl rfl)

lemma kummerCoords_mumfordZero : kummerCoords mumfordZero = vec4 0 0 0 1 := by
  unfold kummerCoords mumfordZero
  simp

/-- Degree-1 Mumford divisor `(X - C c, C y)` where `y ^ 2 = FEval c`. -/
noncomputable def mumfordDeg1 (c y : ℚ) (hy : y ^ 2 = FEval c) : Mumford FCurve where
  U := Polynomial.X - Polynomial.C c
  V := Polynomial.C y
  monic := Polynomial.monic_X_sub_C c
  degU := by simp
  degV := Or.inr (by
    rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_C]
    norm_num)
  dvd := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, eval_FCurve,
      Polynomial.eval_pow, Polynomial.eval_C, hy, sub_self]

lemma mumfordDeg1_toIdeal (c y : ℚ) (hy : y ^ 2 = FEval c) :
    (mumfordDeg1 c y hy).toIdeal = pointIdeal c y := rfl

lemma kummerCoords_mumfordDeg1 (c y : ℚ) (hy : y ^ 2 = FEval c) :
    kummerCoords (mumfordDeg1 c y hy) = vec4 0 1 c (c ^ 2) := by
  unfold kummerCoords mumfordDeg1
  dsimp
  have hd : (Polynomial.X - Polynomial.C c).natDegree = 1 := Polynomial.natDegree_X_sub_C c
  rw [hd]
  simp only [Nat.one_ne_zero, ↓reduceIte, Polynomial.coeff_X_zero,
    Polynomial.coeff_C_zero, zero_sub, neg_neg]

lemma monic_quadratic_poly (s₁ s₂ : ℚ) :
    (Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂).Monic := by
  have h1 : (Polynomial.X ^ 2 : Polynomial ℚ).Monic := Polynomial.monic_X_pow 2
  have hdeg : (-Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂).degree < (Polynomial.X ^ 2 : Polynomial ℚ).degree := by
    calc (-Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂).degree
        ≤ max (-Polynomial.C s₁ * Polynomial.X).degree (Polynomial.C s₂).degree := Polynomial.degree_add_le _ _
      _ < (Polynomial.X ^ 2 : Polynomial ℚ).degree := by
          rw [Polynomial.degree_X_pow]
          apply max_lt
          · calc (-Polynomial.C s₁ * Polynomial.X).degree
                ≤ (-Polynomial.C s₁).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
              _ ≤ 0 + 1 := by
                  rw [Polynomial.degree_neg, Polynomial.degree_X]
                  have hc : (Polynomial.C s₁).degree ≤ 0 := Polynomial.degree_C_le
                  exact add_le_add hc le_rfl
              _ < (2 : WithBot ℕ) := by decide
          · calc (Polynomial.C s₂).degree ≤ 0 := Polynomial.degree_C_le
              _ < (2 : WithBot ℕ) := by decide
  have heq : Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ =
      Polynomial.X ^ 2 + (-Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂) := by ring
  rw [heq]
  exact h1.add_of_left hdeg

lemma natDegree_quadratic_poly (s₁ s₂ : ℚ) :
    (Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂).natDegree = 2 := by
  have heq : Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ =
      Polynomial.X ^ 2 + (-Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂) := by ring
  rw [heq]
  have hdeg : (-Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂).natDegree < (Polynomial.X ^ 2 : Polynomial ℚ).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    calc (-Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂).natDegree
        ≤ max (-Polynomial.C s₁ * Polynomial.X).natDegree (Polynomial.C s₂).natDegree := Polynomial.natDegree_add_le _ _
      _ ≤ max 1 0 := by
          apply max_le_max
          · calc (-Polynomial.C s₁ * Polynomial.X).natDegree
                ≤ (-Polynomial.C s₁).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
              _ = 1 := by simp [Polynomial.natDegree_neg, Polynomial.natDegree_C, Polynomial.natDegree_X]
          · simp [Polynomial.natDegree_C]
      _ < 2 := by norm_num
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg, Polynomial.natDegree_X_pow]

lemma natDegree_linear_lt_two (v₁ v₀ : ℚ) :
    (Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀).natDegree < 2 := by
  calc (Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀).natDegree
      ≤ max (Polynomial.C v₁ * Polynomial.X).natDegree (Polynomial.C v₀).natDegree := Polynomial.natDegree_add_le _ _
    _ ≤ max 1 0 := by
        apply max_le_max
        · calc (Polynomial.C v₁ * Polynomial.X).natDegree
              ≤ (Polynomial.C v₁).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
            _ = 1 := by simp [Polynomial.natDegree_C, Polynomial.natDegree_X]
        · simp [Polynomial.natDegree_C]
    _ < 2 := by norm_num

/-- Degree-2 Mumford divisor `(X ^ 2 - C s₁ * X + C s₂, C v₁ * X + C v₀)`. -/
noncomputable def mumfordDeg2 (s₁ s₂ v₁ v₀ : ℚ)
    (hdvd : Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ ∣
      FCurve - (Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀) ^ 2) : Mumford FCurve where
  U := Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂
  V := Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀
  monic := monic_quadratic_poly s₁ s₂
  degU := by rw [natDegree_quadratic_poly]
  degV := Or.inr (by rw [natDegree_quadratic_poly]; exact natDegree_linear_lt_two v₁ v₀)
  dvd := hdvd

lemma kummerCoords_mumfordDeg2 (s₁ s₂ v₁ v₀ : ℚ)
    (hdvd : Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ ∣
      FCurve - (Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀) ^ 2) :
    kummerCoords (mumfordDeg2 s₁ s₂ v₁ v₀ hdvd) =
      vec4 1 s₁ s₂ (v₁ ^ 2 - (s₁ ^ 3 + 16 * s₁ ^ 2 - s₁ * s₂ - 48 * s₁ + 48)) := by
  unfold kummerCoords mumfordDeg2
  dsimp
  rw [natDegree_quadratic_poly]
  simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_C]

lemma dvd_sub_sq_of_reduce {U W U' V' : Polynomial ℚ} {c : ℚ}
    (hfac : FCurve - W ^ 2 = Polynomial.C c * U * U') (hV' : U' ∣ V' + W) :
    U' ∣ FCurve - V' ^ 2 := by
  obtain ⟨q, hq⟩ := hV'
  refine ⟨Polynomial.C c * U - (V' - W) * q, ?_⟩
  have h1 : FCurve - V' ^ 2 = (FCurve - W ^ 2) - (V' - W) * (V' + W) := by ring
  rw [h1, hfac, hq]
  ring

/-- General ideal multiplication lemma using a 3-term Bezout relation
`a * U₁ + b * U₂ + c * (V₁ + V₂) = 1`. Covers both coprime and non-coprime cases. -/
lemma ideal_mul_of_bezout {U₁ V₁ U₂ V₂ W a b c : Polynomial ℚ}
    (hbez : a * U₁ + b * U₂ + c * (V₁ + V₂) = 1)
    (hW1 : U₁ ∣ W - V₁) (hW2 : U₂ ∣ W - V₂)
    (hW : U₁ * U₂ ∣ FCurve - W ^ 2) :
    Ideal.span ({ofP U₁, wGen - ofP V₁} : Set (CoordRing FCurve)) *
      Ideal.span ({ofP U₂, wGen - ofP V₂} : Set (CoordRing FCurve)) =
      Ideal.span ({ofP (U₁ * U₂), wGen - ofP W} : Set (CoordRing FCurve)) := by
  obtain ⟨q₁, hq₁⟩ := hW1
  obtain ⟨q₂, hq₂⟩ := hW2
  obtain ⟨q, hq⟩ := hW
  have hV1 : V₁ = W - U₁ * q₁ := by linear_combination -hq₁
  have hV2 : V₂ = W - U₂ * q₂ := by linear_combination -hq₂
  have hF : FCurve = W ^ 2 + U₁ * U₂ * q := by linear_combination hq
  apply le_antisymm
  · rw [Ideal.mul_le]
    intro x hx y hy
    rw [Ideal.mem_span_pair] at hx hy
    obtain ⟨s₁, t₁, rfl⟩ := hx
    obtain ⟨s₂, t₂, rfl⟩ := hy
    set K := Ideal.span ({ofP (U₁ * U₂), wGen - ofP W} : Set (CoordRing FCurve))
    have h11 : ofP U₁ * ofP U₂ ∈ K := by
      rw [← map_mul]; exact Ideal.subset_span (Or.inl rfl)
    have h12 : ofP U₁ * (wGen - ofP V₂) ∈ K := by
      have heq : ofP U₁ * (wGen - ofP V₂) =
          ofP U₁ * (wGen - ofP W) + ofP q₂ * ofP (U₁ * U₂) := by
        rw [hV2, map_sub, map_mul, map_mul]; ring
      rw [heq]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
    have h21 : (wGen - ofP V₁) * ofP U₂ ∈ K := by
      have heq : (wGen - ofP V₁) * ofP U₂ =
          ofP U₂ * (wGen - ofP W) + ofP q₁ * ofP (U₁ * U₂) := by
        rw [hV1, map_sub, map_mul, map_mul]; ring
      rw [heq]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
    have h22 : (wGen - ofP V₁) * (wGen - ofP V₂) ∈ K := by
      have heq : (wGen - ofP V₁) * (wGen - ofP V₂) =
          ofP (q + q₁ * q₂) * ofP (U₁ * U₂) +
          ofP (U₁ * q₁ + U₂ * q₂ - 2 * W) * (wGen - ofP W) := by
        rw [hV1, hV2]
        apply CoordRing.ext
        · simp only [CoordRing.sub_re, CoordRing.sub_im, CoordRing.add_re, CoordRing.mul_re,
            ofPoly_re_eq, ofPoly_im_eq, genW_re_eq, genW_im_eq]
          linear_combination hF
        · simp only [CoordRing.sub_re, CoordRing.sub_im, CoordRing.add_im, CoordRing.mul_im,
            ofPoly_re_eq, ofPoly_im_eq, genW_re_eq, genW_im_eq]
          ring
      rw [heq]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl)))
    have hexp : (s₁ * ofP U₁ + t₁ * (wGen - ofP V₁)) * (s₂ * ofP U₂ + t₂ * (wGen - ofP V₂)) =
        (s₁ * s₂) * (ofP U₁ * ofP U₂) + (s₁ * t₂) * (ofP U₁ * (wGen - ofP V₂)) +
        (t₁ * s₂) * ((wGen - ofP V₁) * ofP U₂) + (t₁ * t₂) * ((wGen - ofP V₁) * (wGen - ofP V₂)) := by ring
    rw [hexp]
    exact Ideal.add_mem _
      (Ideal.add_mem _
        (Ideal.add_mem _ (Ideal.mul_mem_left _ _ h11) (Ideal.mul_mem_left _ _ h12))
        (Ideal.mul_mem_left _ _ h21))
      (Ideal.mul_mem_left _ _ h22)
  · rw [Ideal.span_le]
    intro z hz
    rcases hz with rfl | rfl
    · rw [map_mul]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inl rfl))
    · set I₁ := Ideal.span ({ofP U₁, wGen - ofP V₁} : Set (CoordRing FCurve))
      set I₂ := Ideal.span ({ofP U₂, wGen - ofP V₂} : Set (CoordRing FCurve))
      have hU12 : ofP (U₁ * U₂) ∈ I₁ * I₂ := by
        rw [map_mul]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inl rfl))
      have hU1W : ofP U₁ * (wGen - ofP W) ∈ I₁ * I₂ := by
        have heq : ofP U₁ * (wGen - ofP W) =
            ofP U₁ * (wGen - ofP V₂) - ofP q₂ * ofP (U₁ * U₂) := by
          rw [hV2, map_sub, map_mul, map_mul]; ring
        rw [heq]
        exact Ideal.sub_mem _
          (Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inr rfl)))
          (Ideal.mul_mem_left _ _ hU12)
      have hU2W : ofP U₂ * (wGen - ofP W) ∈ I₁ * I₂ := by
        have heq : ofP U₂ * (wGen - ofP W) =
            (wGen - ofP V₁) * ofP U₂ - ofP q₁ * ofP (U₁ * U₂) := by
          rw [hV1, map_sub, map_mul, map_mul]; ring
        rw [heq]
        exact Ideal.sub_mem _
          (Ideal.mul_mem_mul (Ideal.subset_span (Or.inr rfl)) (Ideal.subset_span (Or.inl rfl)))
          (Ideal.mul_mem_left _ _ hU12)
      have hVW : ofP (V₁ + V₂) * (wGen - ofP W) ∈ I₁ * I₂ := by
        have heq : ofP (V₁ + V₂) * (wGen - ofP W) =
            ofP (q + q₁ * q₂) * ofP (U₁ * U₂) - (wGen - ofP V₁) * (wGen - ofP V₂) := by
          rw [hV1, hV2]
          apply CoordRing.ext
          · simp only [CoordRing.sub_re, CoordRing.sub_im, CoordRing.mul_re,
              ofPoly_re_eq, ofPoly_im_eq, genW_re_eq, genW_im_eq]
            linear_combination hF
          · simp only [CoordRing.sub_re, CoordRing.sub_im, CoordRing.mul_im,
              ofPoly_re_eq, ofPoly_im_eq, genW_re_eq, genW_im_eq]
            ring
        rw [heq]
        exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hU12)
          (Ideal.mul_mem_mul (Ideal.subset_span (Or.inr rfl)) (Ideal.subset_span (Or.inr rfl)))
      have hcomb : wGen - ofP W =
          ofP a * (ofP U₁ * (wGen - ofP W)) +
          ofP b * (ofP U₂ * (wGen - ofP W)) +
          ofP c * (ofP (V₁ + V₂) * (wGen - ofP W)) := by
        have h1 : (ofP (a * U₁ + b * U₂ + c * (V₁ + V₂)) : CoordRing FCurve) = 1 := by
          rw [hbez, map_one]
        calc wGen - ofP W
            = 1 * (wGen - ofP W) := (one_mul _).symm
          _ = ofP (a * U₁ + b * U₂ + c * (V₁ + V₂)) * (wGen - ofP W) := by rw [h1]
          _ = _ := by rw [map_add, map_add, map_mul, map_mul, map_mul]; ring
      rw [hcomb]
      exact Ideal.add_mem _
        (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hU1W) (Ideal.mul_mem_left _ _ hU2W))
        (Ideal.mul_mem_left _ _ hVW)

lemma T_ideal_eq_span :
    T_ideal = Ideal.span ({ofP Polynomial.X, wGen - ofP 0} : Set (CoordRing FCurve)) := by
  unfold T_ideal pointIdeal
  simp only [map_zero, sub_zero]

lemma idealEquiv_of_mul_principal_left {I J : Ideal (CoordRing FCurve)} {p : Polynomial ℚ}
    (hp : p ≠ 0) (heq : I = Ideal.span {ofP p} * J) : IdealEquiv I J := by
  refine ⟨1, ofP p, one_ne_zero, (ofPoly_eq_zero_iff p).not.mpr hp, ?_⟩
  rw [Ideal.span_singleton_one, Ideal.top_mul, heq]

/-- Concrete divisor `2 * P2 = (X ^ 2 - 4 X + 4, 12 X - 16)`. -/
noncomputable def mumford2P2 : Mumford FCurve :=
  mumfordDeg2 4 4 12 (-16) (by
    refine ⟨Polynomial.X ^ 3 + Polynomial.C 20 * Polynomial.X ^ 2 + Polynomial.C 28 * Polynomial.X + Polynomial.C (-64), ?_⟩
    simp only [FCurve, qU, map_neg, map_ofNat]; ring)

/-- Concrete divisor `3 * P2 = (X ^ 2 - 3 X + 2, -7 X + 6)`. -/
noncomputable def mumford3P2 : Mumford FCurve :=
  mumfordDeg2 3 2 (-7) 6 (by
    refine ⟨Polynomial.X ^ 3 + Polynomial.C 19 * Polynomial.X ^ 2 + Polynomial.C 7 * Polynomial.X + Polynomial.C (-18), ?_⟩
    simp only [FCurve, qU, map_neg, map_ofNat]; ring)

lemma kummerCoords_mumford2P2 : kummerCoords mumford2P2 = vec4 1 4 4 (-16) := by
  unfold mumford2P2
  rw [kummerCoords_mumfordDeg2]
  norm_num

lemma kummerCoords_mumford3P2 : kummerCoords mumford3P2 = vec4 1 3 2 (-20) := by
  unfold mumford3P2
  rw [kummerCoords_mumfordDeg2]
  norm_num

lemma P2_ideal_sq_eq : P2_ideal * P2_ideal = mumford2P2.toIdeal := by
  have hcop : IsCoprime (Polynomial.X - Polynomial.C (2 : ℚ)) (Polynomial.C (8 : ℚ)) := by
    refine ⟨0, Polynomial.C (1 / 8 : ℚ), ?_⟩
    rw [zero_mul, zero_add, ← map_mul]; norm_num
  have hdvd : Polynomial.X - Polynomial.C (2 : ℚ) ∣ FCurve - (Polynomial.C (8 : ℚ)) ^ 2 := by
    refine ⟨Polynomial.X ^ 4 + Polynomial.C 18 * Polynomial.X ^ 3 + Polynomial.C (-12 : ℚ) * Polynomial.X ^ 2 +
      Polynomial.C 24 * Polynomial.X + Polynomial.C 32, ?_⟩
    simp only [FCurve, qU, map_neg, map_ofNat]; ring
  have hw1 : Polynomial.X - Polynomial.C (2 : ℚ) ∣
      (Polynomial.C 12 * Polynomial.X + Polynomial.C (-16 : ℚ)) - Polynomial.C 8 := by
    refine ⟨Polynomial.C 12, ?_⟩; simp only [map_neg, map_ofNat]; ring
  have hw2 : (Polynomial.X - Polynomial.C (2 : ℚ)) ^ 2 ∣
      FCurve - (Polynomial.C 12 * Polynomial.X + Polynomial.C (-16 : ℚ)) ^ 2 := by
    refine ⟨Polynomial.X ^ 3 + Polynomial.C 20 * Polynomial.X ^ 2 + Polynomial.C 28 * Polynomial.X + Polynomial.C (-64), ?_⟩
    simp only [FCurve, qU, map_neg, map_ofNat]; ring
  have hsq := ideal_sq_of_coprime hcop hdvd hw1 hw2
  have hUeq : (Polynomial.X - Polynomial.C (2 : ℚ)) ^ 2 =
      Polynomial.X ^ 2 - Polynomial.C 4 * Polynomial.X + Polynomial.C 4 := by
    simp only [map_ofNat]; ring
  rw [hUeq, sq] at hsq
  exact hsq

lemma idealEquiv_2P2_mul_P2 : IdealEquiv (mumford2P2.toIdeal * P2_ideal) mumford3P2.toIdeal := by
  set U₁ : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C 4 * Polynomial.X + Polynomial.C 4
  set V₁ : Polynomial ℚ := Polynomial.C 12 * Polynomial.X + Polynomial.C (-16 : ℚ)
  set U₂ : Polynomial ℚ := Polynomial.X - Polynomial.C (2 : ℚ)
  set V₂ : Polynomial ℚ := Polynomial.C (8 : ℚ)
  set W : Polynomial ℚ := Polynomial.C 5 * Polynomial.X ^ 2 - Polynomial.C 8 * Polynomial.X + Polynomial.C 4
  have hbez : (0 : Polynomial ℚ) * U₁ + Polynomial.C (-3 / 4 : ℚ) * U₂ + Polynomial.C (1 / 16 : ℚ) * (V₁ + V₂) = 1 := by
    have h1 : Polynomial.C (-3 / 4 : ℚ) * U₂ + Polynomial.C (1 / 16 : ℚ) * (V₁ + V₂) =
        Polynomial.C ((-3 / 4 : ℚ) + (1 / 16 : ℚ) * 12) * Polynomial.X +
        Polynomial.C ((-3 / 4 : ℚ) * (-2) + (1 / 16 : ℚ) * (-8)) := by
      simp only [U₂, V₁, V₂, map_add, map_mul, map_neg, map_ofNat]; ring
    rw [zero_mul, zero_add, h1]; norm_num
  have hW1 : U₁ ∣ W - V₁ := ⟨Polynomial.C 5, by simp only [U₁, V₁, W, map_neg, map_ofNat]; ring⟩
  have hW2 : U₂ ∣ W - V₂ := ⟨Polynomial.C 5 * Polynomial.X + Polynomial.C 2, by simp only [U₂, V₂, W, map_ofNat]; ring⟩
  have hfac : FCurve - W ^ 2 = Polynomial.C (1 : ℚ) * (U₁ * U₂) *
      (Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + Polynomial.C 2) := by
    simp only [FCurve, qU, U₁, U₂, W, map_one, map_neg, map_ofNat]; ring
  have hW : U₁ * U₂ ∣ FCurve - W ^ 2 := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + Polynomial.C 2, ?_⟩
    rw [hfac, map_one, one_mul]
  have hmul : mumford2P2.toIdeal * P2_ideal =
      Ideal.span ({ofP (U₁ * U₂), wGen - ofP W} : Set (CoordRing FCurve)) :=
    ideal_mul_of_bezout hbez hW1 hW2 hW
  rw [hmul]
  have hU3_ne : (Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + Polynomial.C 2 : Polynomial ℚ) ≠ 0 :=
    (monic_quadratic_poly 3 2).ne_zero
  have hV3 : Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + Polynomial.C 2 ∣
      (Polynomial.C (-7 : ℚ) * Polynomial.X + Polynomial.C 6) + W :=
    ⟨Polynomial.C 5, by simp only [W, map_neg, map_ofNat]; ring⟩
  exact idealEquiv_reduce_step one_ne_zero hU3_ne hfac hV3

/-! ## Section 2: Translation by `T` (`kummerCoords_add_T`) -/

/-- Compatibility of `kummerCoords` with translation by the 2-torsion divisor `T`. -/
theorem kummerCoords_add_T {m₁ m₂ : Mumford FCurve}
    (h : IdealEquiv (m₁.toIdeal * T_ideal) m₂.toIdeal) :
    ∃ lam : ℚ, lam ≠ 0 ∧ ∀ j : Fin 4, M_T (kummerCoords m₁) j = lam * kummerCoords m₂ j := by
  by_cases h0 : m₁.U.natDegree = 0
  · have hU : m₁.U = 1 := eq_one_of_monic_deg_zero m₁.monic h0
    have hV : m₁.V = 0 := by rcases m₁.degV with hv | hv; exact hv; omega
    have hm1_eq : m₁ = mumfordZero := mumford_ext hU hV
    have hT_m : T_ideal = (mumfordDeg1 0 0 (by unfold FEval; norm_num)).toIdeal := rfl
    have heq2 : m₂ = mumfordDeg1 0 0 (by unfold FEval; norm_num) := by
      apply mumford_eq_of_idealEquiv
      rw [hm1_eq, mumfordZero_toIdeal, Ideal.top_mul, hT_m] at h
      exact idealEquiv_symm h
    refine ⟨-1, by norm_num, ?_⟩
    intro j
    rw [hm1_eq, heq2, kummerCoords_mumfordZero, kummerCoords_mumfordDeg1]
    match j with
    | 0 => unfold M_T vec4; norm_num
    | 1 => unfold M_T vec4; norm_num
    | 2 => unfold M_T vec4; norm_num
    | 3 => unfold M_T vec4; norm_num
  · by_cases h1 : m₁.U.natDegree = 1
    · set c := -m₁.U.coeff 0
      set y := m₁.V.coeff 0
      have hU : m₁.U = Polynomial.X - Polynomial.C c := eq_linear_of_monic_deg_one m₁.monic h1
      have hV : m₁.V = Polynomial.C y :=
        eq_const_of_deg_lt_one (by rcases m₁.degV with hv | hv; exact Or.inl hv; exact Or.inr (by omega))
      have hy : y ^ 2 = FEval c := by
        obtain ⟨q, hq⟩ := m₁.dvd
        have hev := congrArg (Polynomial.eval c) hq
        rw [Polynomial.eval_sub, eval_FCurve, Polynomial.eval_pow, hV, Polynomial.eval_C,
          hU, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, zero_mul] at hev
        linarith
      have hm1_eq : m₁ = mumfordDeg1 c y hy := mumford_ext hU hV
      by_cases hc0 : c = 0
      · have hy0 : y = 0 := by
          rw [hc0] at hy; unfold FEval at hy; nlinarith
        have hm1T : m₁.toIdeal = T_ideal := by
          rw [hm1_eq, mumfordDeg1_toIdeal, hc0, hy0]; rfl
        have heq2 : m₂ = mumfordZero := by
          apply mumford_eq_of_idealEquiv
          rw [hm1T, T_ideal_sq] at h
          rw [mumfordZero_toIdeal]
          exact idealEquiv_trans (idealEquiv_symm h)
            ⟨1, ofP Polynomial.X, one_ne_zero,
              (ofPoly_eq_zero_iff Polynomial.X).not.mpr Polynomial.X_ne_zero, by simp⟩
        refine ⟨16, by norm_num, ?_⟩
        intro j
        rw [hm1_eq, kummerCoords_mumfordDeg1, hc0, heq2, kummerCoords_mumfordZero]
        match j with
        | 0 => unfold M_T vec4; norm_num
        | 1 => unfold M_T vec4; norm_num
        | 2 => unfold M_T vec4; norm_num
        | 3 => unfold M_T vec4; norm_num
      · -- deg 1, c ≠ 0: m₁ * T = (X*(X - c), (y/c)*X)
        have hcop : IsCoprime (Polynomial.X - Polynomial.C c) Polynomial.X := by
          refine ⟨Polynomial.C (-c⁻¹), Polynomial.C (c⁻¹), ?_⟩
          have h1' : Polynomial.C (-c⁻¹) * (Polynomial.X - Polynomial.C c) + Polynomial.C (c⁻¹) * Polynomial.X =
              Polynomial.C (c⁻¹ * c) := by simp only [map_neg, map_mul]; ring
          rw [h1', inv_mul_cancel₀ hc0, map_one]
        have hdX : Polynomial.X ∣ FCurve - (0 : Polynomial ℚ) ^ 2 := by
          rw [zero_pow (by norm_num), sub_zero]; exact dvd_mul_right _ _
        have hd_c : Polynomial.X - Polynomial.C c ∣ FCurve - (Polynomial.C y) ^ 2 :=
          (mumfordDeg1 c y hy).dvd
        have hU2_eq : (Polynomial.X - Polynomial.C c) * Polynomial.X =
            Polynomial.X ^ 2 - Polynomial.C c * Polynomial.X + Polynomial.C 0 := by
          simp only [map_zero, add_zero]; ring
        have hW : Polynomial.X - Polynomial.C c ∣ Polynomial.C (y / c) * Polynomial.X - Polynomial.C y := by
          refine ⟨Polynomial.C (y / c), ?_⟩
          have hcy : (y / c) * c = y := div_mul_cancel₀ y hc0
          calc Polynomial.C (y / c) * Polynomial.X - Polynomial.C y
              = Polynomial.C (y / c) * Polynomial.X - Polynomial.C ((y / c) * c) := by rw [hcy]
            _ = (Polynomial.X - Polynomial.C c) * Polynomial.C (y / c) := by rw [map_mul]; ring
        have hWX : Polynomial.X ∣ Polynomial.C (y / c) * Polynomial.X - 0 := by
          rw [sub_zero]; exact dvd_mul_left _ _
        have hmul : m₁.toIdeal * T_ideal =
            Ideal.span ({ofP (Polynomial.X ^ 2 - Polynomial.C c * Polynomial.X + Polynomial.C 0),
              wGen - ofP (Polynomial.C (y / c) * Polynomial.X + Polynomial.C 0)} : Set (CoordRing FCurve)) := by
          rw [hm1_eq, mumfordDeg1_toIdeal, T_ideal_eq_span]
          unfold pointIdeal
          have hstep := ideal_mul_of_coprime hcop hd_c hdX hW hWX
          change Ideal.span ({ofP (Polynomial.X - Polynomial.C c), wGen - ofP (Polynomial.C y)} : Set (CoordRing FCurve)) *
            Ideal.span ({ofP Polynomial.X, wGen - ofP 0} : Set (CoordRing FCurve)) = _ at hstep
          rw [hU2_eq] at hstep
          simpa only [map_zero, add_zero] using hstep
        have hdvd2 : Polynomial.X ^ 2 - Polynomial.C c * Polynomial.X + Polynomial.C 0 ∣
            FCurve - (Polynomial.C (y / c) * Polynomial.X + Polynomial.C 0) ^ 2 := by
          rw [← hU2_eq, map_zero, add_zero]
          apply IsCoprime.mul_dvd hcop
          · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, eval_FCurve,
              Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
              div_mul_cancel₀ y hc0, hy, sub_self]
          · have hX2 : Polynomial.X ∣ (Polynomial.C (y / c) * Polynomial.X) ^ 2 :=
              ⟨Polynomial.C (y / c) ^ 2 * Polynomial.X, by ring⟩
            exact dvd_sub (dvd_mul_right _ _) hX2
        set m_cand := mumfordDeg2 c 0 (y / c) 0 hdvd2
        have heq2 : m₂ = m_cand := by
          apply mumford_eq_of_idealEquiv
          rw [hmul] at h
          exact idealEquiv_symm h
        refine ⟨-c, neg_ne_zero.mpr hc0, ?_⟩
        intro j
        rw [hm1_eq, heq2, kummerCoords_mumfordDeg1, kummerCoords_mumfordDeg2]
        have hk3 : (y / c) ^ 2 - (c ^ 3 + 16 * c ^ 2 - c * 0 - 48 * c + 48) = -16 / c := by
          unfold FEval at hy
          field_simp [hc0]
          linear_combination hy
        rw [hk3]
        match j with
        | 0 => unfold M_T vec4; ring
        | 1 => unfold M_T vec4; ring
        | 2 => unfold M_T vec4; ring
        | 3 => unfold M_T vec4; field_simp [hc0]
    · -- deg 2
      have h2 : m₁.U.natDegree = 2 := by have := m₁.degU; omega
      set s₁ := -m₁.U.coeff 1
      set s₂ := m₁.U.coeff 0
      set v₁ := m₁.V.coeff 1
      set v₀ := m₁.V.coeff 0
      have hU : m₁.U = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ :=
        eq_quadratic_of_monic_deg_two m₁.monic h2
      have hV : m₁.V = Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀ :=
        eq_linear_of_deg_lt_two (by rcases m₁.degV with hv | hv; exact Or.inl hv; exact Or.inr (by omega))
      obtain ⟨hA, hB⟩ := mumford_deg2_eqs m₁ h2
      have hA' : 2 * v₁ * v₀ = deg2A s₁ s₂ v₁ := hA
      have hB' : v₀ ^ 2 = deg2B s₁ s₂ v₁ := hB
      have hk1 : kummerCoords m₁ = vec4 1 s₁ s₂ (v₁ ^ 2 - (s₁ ^ 3 + 16 * s₁ ^ 2 - s₁ * s₂ - 48 * s₁ + 48)) := by
        unfold kummerCoords; rw [h2]; simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]; rfl
      by_cases hs2 : s₂ = 0
      · -- deg 2, s₂ = 0: m₁ = T * (X - s₁, v₁*s₁), so m₁ * T ~ (X - s₁, v₁*s₁)
        have hv0 : v₀ = 0 := by
          have hB0 := hB'
          rw [hs2] at hB0
          unfold deg2B at hB0
          have : v₀ ^ 2 = 0 := by linarith
          exact mul_self_eq_zero.mp (by rwa [← sq])
        have hs1_ne : s₁ ≠ 0 := by
          intro hs10
          have hA0 := hA'
          rw [hs2, hv0, hs10] at hA0
          unfold deg2A at hA0
          norm_num at hA0
        have hU_fac : m₁.U = Polynomial.X * (Polynomial.X - Polynomial.C s₁) := by
          rw [hU, hs2, map_zero, add_zero]; ring
        have hV_lin : m₁.V = Polynomial.C v₁ * Polynomial.X := by
          rw [hV, hv0, map_zero, add_zero]
        have hy : (v₁ * s₁) ^ 2 = FEval s₁ := by
          obtain ⟨q, hq⟩ := m₁.dvd
          have hev := congrArg (Polynomial.eval s₁) hq
          rw [Polynomial.eval_sub, eval_FCurve, Polynomial.eval_pow, hV_lin, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, hU_fac, Polynomial.eval_mul, Polynomial.eval_mul,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, mul_zero, zero_mul] at hev
          linarith
        have hcopX : IsCoprime Polynomial.X (Polynomial.X - Polynomial.C s₁) := by
          refine ⟨Polynomial.C (s₁⁻¹), Polynomial.C (-s₁⁻¹), ?_⟩
          have h1' : Polynomial.C (s₁⁻¹) * Polynomial.X + Polynomial.C (-s₁⁻¹) * (Polynomial.X - Polynomial.C s₁) =
              Polynomial.C (s₁⁻¹ * s₁) := by simp only [map_neg, map_mul]; ring
          rw [h1', inv_mul_cancel₀ hs1_ne, map_one]
        have hdX : Polynomial.X ∣ FCurve - (0 : Polynomial ℚ) ^ 2 := by
          rw [zero_pow (by norm_num), sub_zero]; exact dvd_mul_right _ _
        have hm1_fac : m₁.toIdeal = T_ideal * (mumfordDeg1 s₁ (v₁ * s₁) hy).toIdeal := by
          rw [T_ideal_eq_span, mumfordDeg1_toIdeal]
          unfold Mumford.toIdeal pointIdeal
          rw [hU_fac]
          have hd_s1 : Polynomial.X - Polynomial.C s₁ ∣ FCurve - (Polynomial.C (v₁ * s₁)) ^ 2 :=
            (mumfordDeg1 s₁ (v₁ * s₁) hy).dvd
          refine (ideal_mul_of_coprime hcopX hdX hd_s1 ?_ ?_).symm
          · rw [hV_lin, sub_zero]; exact dvd_mul_left _ _
          · rw [hV_lin]; refine ⟨Polynomial.C v₁, ?_⟩; simp only [map_mul]; ring
        have heq2 : m₂ = mumfordDeg1 s₁ (v₁ * s₁) hy := by
          apply mumford_eq_of_idealEquiv
          have hprod : m₁.toIdeal * T_ideal =
              Ideal.span {ofP Polynomial.X} * (mumfordDeg1 s₁ (v₁ * s₁) hy).toIdeal := by
            rw [hm1_fac]
            calc (T_ideal * (mumfordDeg1 s₁ (v₁ * s₁) hy).toIdeal) * T_ideal
                = (T_ideal * T_ideal) * (mumfordDeg1 s₁ (v₁ * s₁) hy).toIdeal := by ring
              _ = Ideal.span {ofP Polynomial.X} * (mumfordDeg1 s₁ (v₁ * s₁) hy).toIdeal := by rw [T_ideal_sq]
          exact idealEquiv_trans (idealEquiv_symm h)
            (idealEquiv_of_mul_principal_left Polynomial.X_ne_zero hprod)
        have hk3_val : v₁ ^ 2 - (s₁ ^ 3 + 16 * s₁ ^ 2 - s₁ * s₂ - 48 * s₁ + 48) = -16 / s₁ := by
          have hA0 := hA'
          rw [hs2, hv0] at hA0
          unfold deg2A at hA0
          rw [hs2]
          field_simp [hs1_ne]
          linarith
        refine ⟨16 / s₁, div_ne_zero (by norm_num) hs1_ne, ?_⟩
        intro j
        rw [hk1, hk3_val, hs2, heq2, kummerCoords_mumfordDeg1]
        match j with
        | 0 => unfold M_T vec4; ring
        | 1 => unfold M_T vec4; field_simp [hs1_ne]
        | 2 => unfold M_T vec4; field_simp [hs1_ne]
        | 3 => unfold M_T vec4; field_simp [hs1_ne]
      · -- deg 2, s₂ ≠ 0: 1-step reduction of (X * U₁, V₁ - (v₀/s₂)*U₁)
        set k₃ := v₁ ^ 2 - (s₁ ^ 3 + 16 * s₁ ^ 2 - s₁ * s₂ - 48 * s₁ + 48)
        set s1n := k₃ / s₂
        set s2n := -16 / s₂
        set v1n := (v₀ * (s1n - s₁) - v₁ * s₂) / s₂
        set v0n := -v₀ * s2n / s₂
        set W : Polynomial ℚ := m₁.V - Polynomial.C (v₀ / s₂) * m₁.U
        set U_new : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C s1n * Polynomial.X + Polynomial.C s2n
        set V_new : Polynomial ℚ := Polynomial.C v1n * Polynomial.X + Polynomial.C v0n
        have hcop : IsCoprime m₁.U Polynomial.X := by
          refine ⟨Polynomial.C (s₂⁻¹), Polynomial.C (-s₂⁻¹) * (Polynomial.X - Polynomial.C s₁), ?_⟩
          rw [hU]
          have h1' : Polynomial.C (s₂⁻¹) * (Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂) +
              Polynomial.C (-s₂⁻¹) * (Polynomial.X - Polynomial.C s₁) * Polynomial.X =
              Polynomial.C (s₂⁻¹ * s₂) := by simp only [map_neg, map_mul]; ring
          rw [h1', inv_mul_cancel₀ hs2, map_one]
        have hdX : Polynomial.X ∣ FCurve - (0 : Polynomial ℚ) ^ 2 := by
          rw [zero_pow (by norm_num), sub_zero]; exact dvd_mul_right _ _
        have hW1 : m₁.U ∣ W - m₁.V := ⟨-Polynomial.C (v₀ / s₂), by simp only [W]; ring⟩
        have hW2 : Polynomial.X ∣ W - 0 := by
          rw [sub_zero]
          refine ⟨Polynomial.C (-v₀ / s₂) * Polynomial.X + Polynomial.C (v₁ + v₀ * s₁ / s₂), ?_⟩
          simp only [W, hU, hV]
          have hvs : (v₀ / s₂) * s₂ = v₀ := div_mul_cancel₀ v₀ hs2
          have h1' : Polynomial.C v₀ - Polynomial.C (v₀ / s₂) * Polynomial.C s₂ = 0 := by
            rw [← map_mul, hvs, sub_self]
          calc Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀ -
                Polynomial.C (v₀ / s₂) * (Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂)
              = Polynomial.C (-v₀ / s₂) * Polynomial.X ^ 2 +
                Polynomial.C (v₁ + v₀ * s₁ / s₂) * Polynomial.X +
                (Polynomial.C v₀ - Polynomial.C (v₀ / s₂) * Polynomial.C s₂) := by
                  simp only [div_eq_mul_inv, map_add, map_neg, map_mul]; ring
            _ = Polynomial.X * (Polynomial.C (-v₀ / s₂) * Polynomial.X + Polynomial.C (v₁ + v₀ * s₁ / s₂)) := by
                  rw [h1', add_zero]; ring
        have hmul : m₁.toIdeal * T_ideal =
            Ideal.span ({ofP (m₁.U * Polynomial.X), wGen - ofP W} : Set (CoordRing FCurve)) := by
          rw [T_ideal_eq_span]
          exact ideal_mul_of_coprime hcop m₁.dvd hdX hW1 hW2
        have hfac : FCurve - W ^ 2 = Polynomial.C (1 : ℚ) * (m₁.U * Polynomial.X) * U_new := by
          have hs2_sq : s₂ ^ 2 ≠ 0 := pow_ne_zero 2 hs2
          have hC_ne : (Polynomial.C (s₂ ^ 2) : Polynomial ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr hs2_sq
          apply mul_left_cancel₀ hC_ne
          have hhc0 : Polynomial.C (v₀ ^ 2 - deg2B s₁ s₂ v₁) = 0 := by
            rw [hB', sub_self, map_zero]
          have hhc1 : Polynomial.C (2 * v₁ * v₀ - deg2A s₁ s₂ v₁) = 0 := by
            rw [hA', sub_self, map_zero]
          have hscaled : Polynomial.C (s₂ ^ 2) * (FCurve - W ^ 2 - Polynomial.C (1 : ℚ) * (m₁.U * Polynomial.X) * U_new) =
              -(Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C s₁) ^ 2) * Polynomial.C (v₀ ^ 2 - deg2B s₁ s₂ v₁) +
              (Polynomial.X ^ 2 * Polynomial.C s₂ * (Polynomial.X - Polynomial.C s₁)) * Polynomial.C (2 * v₁ * v₀ - deg2A s₁ s₂ v₁) := by
            have hW_s : Polynomial.C s₂ * W = Polynomial.C s₂ * (Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀) -
                Polynomial.C v₀ * (Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂) := by
              simp only [W, hU, hV]
              have : Polynomial.C s₂ * Polynomial.C (v₀ / s₂) = Polynomial.C v₀ := by
                rw [← map_mul, mul_div_cancel₀ v₀ hs2]
              calc Polynomial.C s₂ * (Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀ -
                    Polynomial.C (v₀ / s₂) * (Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂))
                  = Polynomial.C s₂ * (Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀) -
                    (Polynomial.C s₂ * Polynomial.C (v₀ / s₂)) * (Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂) := by ring
                _ = _ := by rw [this]
            have hUn_s : Polynomial.C s₂ * U_new = Polynomial.C s₂ * Polynomial.X ^ 2 - Polynomial.C k₃ * Polynomial.X + Polynomial.C (-16 : ℚ) := by
              simp only [U_new, s1n, s2n]
              have h1' : Polynomial.C s₂ * Polynomial.C (k₃ / s₂) = Polynomial.C k₃ := by
                rw [← map_mul, mul_div_cancel₀ k₃ hs2]
              have h2' : Polynomial.C s₂ * Polynomial.C (-16 / s₂) = Polynomial.C (-16 : ℚ) := by
                rw [← map_mul, mul_div_cancel₀ (-16 : ℚ) hs2]
              calc Polynomial.C s₂ * (Polynomial.X ^ 2 - Polynomial.C (k₃ / s₂) * Polynomial.X + Polynomial.C (-16 / s₂))
                  = Polynomial.C s₂ * Polynomial.X ^ 2 - (Polynomial.C s₂ * Polynomial.C (k₃ / s₂)) * Polynomial.X +
                    Polynomial.C s₂ * Polynomial.C (-16 / s₂) := by ring
                _ = _ := by rw [h1', h2']
            have hstep : Polynomial.C (s₂ ^ 2) * (FCurve - W ^ 2 - Polynomial.C (1 : ℚ) * (m₁.U * Polynomial.X) * U_new) =
                Polynomial.C (s₂ ^ 2) * FCurve - (Polynomial.C s₂ * W) ^ 2 -
                Polynomial.C s₂ * (m₁.U * Polynomial.X) * (Polynomial.C s₂ * U_new) := by
              simp only [map_pow, map_one]; ring
            rw [hstep, hW_s, hUn_s, hU]
            simp only [FCurve, qU, k₃, deg2A, deg2B, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
            ring
          rw [hhc0, hhc1, mul_zero, mul_zero, add_zero] at hscaled
          rw [mul_sub] at hscaled
          exact sub_eq_zero.mp hscaled
        have hV_new : U_new ∣ V_new + W := by
          refine ⟨-Polynomial.C (v₀ / s₂), ?_⟩
          have h1' : (v₀ / s₂) * s₂ = v₀ := div_mul_cancel₀ v₀ hs2
          have h2' : v1n = (v₀ / s₂) * (s1n - s₁) - v₁ := by
            simp only [v1n]; field_simp [hs2]
          have h3' : v0n = -(v₀ / s₂) * s2n := by
            simp only [v0n]; field_simp [hs2]
          simp only [U_new, V_new, W, hU, hV, h2', h3']
          have h4' : Polynomial.C v₀ - Polynomial.C (v₀ / s₂) * Polynomial.C s₂ = 0 := by
            rw [← map_mul, h1', sub_self]
          calc Polynomial.C ((v₀ / s₂) * (s1n - s₁) - v₁) * Polynomial.X +
                Polynomial.C (-(v₀ / s₂) * s2n) +
                (Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀ -
                  Polynomial.C (v₀ / s₂) * (Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂))
              = -Polynomial.C (v₀ / s₂) * (Polynomial.X ^ 2 - Polynomial.C s1n * Polynomial.X + Polynomial.C s2n) +
                (Polynomial.C v₀ - Polynomial.C (v₀ / s₂) * Polynomial.C s₂) := by
                  simp only [map_sub, map_mul, map_neg]; ring
            _ = (Polynomial.X ^ 2 - Polynomial.C s1n * Polynomial.X + Polynomial.C s2n) * -Polynomial.C (v₀ / s₂) := by
                  rw [h4', add_zero]; ring
        have hdvd_new : U_new ∣ FCurve - V_new ^ 2 := dvd_sub_sq_of_reduce hfac hV_new
        set m_cand := mumfordDeg2 s1n s2n v1n v0n hdvd_new
        have heq2 : m₂ = m_cand := by
          apply mumford_eq_of_idealEquiv
          rw [hmul] at h
          exact idealEquiv_trans (idealEquiv_symm h)
            (idealEquiv_reduce_step one_ne_zero (monic_quadratic_poly s1n s2n).ne_zero hfac hV_new)
        have hk3_new : v1n ^ 2 - (s1n ^ 3 + 16 * s1n ^ 2 - s1n * s2n - 48 * s1n + 48) = -16 * s₁ / s₂ := by
          field_simp [hs2]
          simp only [v1n, s1n, s2n]
          field_simp [hs2]
          have hc0 : v₀ ^ 2 - deg2B s₁ s₂ v₁ = 0 := sub_eq_zero.mpr hB'
          have hc1 : 2 * v₁ * v₀ - deg2A s₁ s₂ v₁ = 0 := sub_eq_zero.mpr hA'
          simp only [k₃, deg2A, deg2B] at hc0 hc1 ⊢
          linear_combination ((s₁ ^ 3 + 16 * s₁ ^ 2 - 48 * s₁ - v₁ ^ 2 + 48) ^ 2) * hc0 +
            (s₂ ^ 2 * (s₁ ^ 3 + 16 * s₁ ^ 2 - 48 * s₁ - v₁ ^ 2 + 48)) * hc1
        refine ⟨-s₂, neg_ne_zero.mpr hs2, ?_⟩
        intro j
        rw [hk1, heq2, kummerCoords_mumfordDeg2, hk3_new]
        match j with
        | 0 => unfold M_T vec4; ring
        | 1 => unfold M_T vec4; simp only [s1n, k₃]; field_simp [hs2]
        | 2 => unfold M_T vec4; simp only [s2n]; field_simp [hs2]
        | 3 => unfold M_T vec4; field_simp [hs2]

/-! ## Section 3: Duplication (`kummerCoords_double`) -/

/-- Helper for `double` on a degree-1 Mumford divisor `(X - c, y)` with `c ≠ 0`. -/
lemma kummerCoords_double_deg1_ne_zero {c y : ℚ} {m₂ : Mumford FCurve}
    (hc : c ≠ 0) (hy : y ^ 2 = FEval c)
    (h : IdealEquiv ((mumfordDeg1 c y hy).toIdeal ^ 2) m₂.toIdeal) :
    ∃ lam : ℚ, lam ≠ 0 ∧ ∀ j : Fin 4,
      delta j (vec4 0 1 c (c ^ 2)) = lam * kummerCoords m₂ j := by
  have hFc_ne : FEval c ≠ 0 := by
    intro h0; exact hc ((FEval_eq_zero_iff c).mp h0)
  have hy_ne : y ≠ 0 := by
    intro hy0; rw [hy0, zero_pow (by norm_num)] at hy; exact hFc_ne hy.symm
  set Fpc := 5 * c ^ 4 + 64 * c ^ 3 - 144 * c ^ 2 + 96 * c - 16
  set v1n := Fpc / (2 * y)
  set v0n := y - c * v1n
  set U₂ : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (2 * c) * Polynomial.X + Polynomial.C (c ^ 2)
  set V₂ : Polynomial ℚ := Polynomial.C v1n * Polynomial.X + Polynomial.C v0n
  have hU2_fac : (Polynomial.X - Polynomial.C c) ^ 2 = U₂ := by
    simp only [U₂, map_mul, map_pow, map_ofNat]; ring
  have hcop : IsCoprime (Polynomial.X - Polynomial.C c) (Polynomial.C y) := by
    refine ⟨0, Polynomial.C (y⁻¹), ?_⟩
    rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hy_ne, map_one]
  have hW1 : Polynomial.X - Polynomial.C c ∣ V₂ - Polynomial.C y := by
    refine ⟨Polynomial.C v1n, ?_⟩
    simp only [V₂, v0n, map_sub, map_mul]; ring
  have hW2 : U₂ ∣ FCurve - V₂ ^ 2 := by
    set Q : Polynomial ℚ := Polynomial.X ^ 3 + Polynomial.C (2 * c + 16) * Polynomial.X ^ 2 +
      Polynomial.C (3 * c ^ 2 + 32 * c - 48) * Polynomial.X +
      Polynomial.C (4 * c ^ 3 + 48 * c ^ 2 - 96 * c - v1n ^ 2 + 48)
    refine ⟨Q, ?_⟩
    have h4y2 : 4 * y ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr h4y2)
    have hv1_2 : 2 * y * v1n = Fpc := by simp only [v1n]; field_simp [hy_ne]
    have hv1_sq : 4 * y ^ 2 * v1n ^ 2 = Fpc ^ 2 := by
      have : 4 * y ^ 2 * v1n ^ 2 = (2 * y * v1n) ^ 2 := by ring
      rw [this, hv1_2]
    have hv0_eq : 2 * y * v0n = 2 * y ^ 2 - c * Fpc := by
      simp only [v0n]; linear_combination -c * hv1_2
    have hL : Polynomial.C (4 * y ^ 2) * (FCurve - V₂ ^ 2) =
        Polynomial.C (4 * y ^ 2) * FCurve - (Polynomial.C (2 * y * v1n) * Polynomial.X + Polynomial.C (2 * y * v0n)) ^ 2 := by
      simp only [V₂, map_mul, map_pow, map_ofNat]; ring
    have hR : Polynomial.C (4 * y ^ 2) * (U₂ * Q) =
        U₂ * (Polynomial.C (4 * y ^ 2) * Polynomial.X ^ 3 +
          Polynomial.C (4 * y ^ 2 * (2 * c + 16)) * Polynomial.X ^ 2 +
          Polynomial.C (4 * y ^ 2 * (3 * c ^ 2 + 32 * c - 48)) * Polynomial.X +
          Polynomial.C (4 * y ^ 2 * (4 * c ^ 3 + 48 * c ^ 2 - 96 * c + 48) - 4 * y ^ 2 * v1n ^ 2)) := by
      simp only [Q, map_add, map_sub, map_mul, map_ofNat]; ring
    rw [hL, hR, hv1_2, hv0_eq, hv1_sq, hy]
    simp only [FCurve, qU, FEval, Fpc, U₂, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    ring
  have hmul : (mumfordDeg1 c y hy).toIdeal ^ 2 =
      Ideal.span ({ofP U₂, wGen - ofP V₂} : Set (CoordRing FCurve)) := by
    rw [mumfordDeg1_toIdeal]
    unfold pointIdeal
    have hd_c : Polynomial.X - Polynomial.C c ∣ FCurve - (Polynomial.C y) ^ 2 :=
      (mumfordDeg1 c y hy).dvd
    have hstep := ideal_sq_of_coprime hcop hd_c hW1 (by rwa [hU2_fac])
    rwa [hU2_fac] at hstep
  have hm2_eq : m₂ = mumfordDeg2 (2 * c) (c ^ 2) v1n v0n hW2 := by
    apply mumford_eq_of_idealEquiv
    rw [hmul] at h
    exact idealEquiv_symm h
  refine ⟨4 * FEval c, mul_ne_zero (by norm_num) hFc_ne, ?_⟩
  intro j
  rw [hm2_eq, kummerCoords_mumfordDeg2]
  match j with
  | 0 => unfold delta FEval vec4; ring
  | 1 => unfold delta FEval vec4; ring
  | 2 => unfold delta FEval vec4; ring
  | 3 =>
    have hv1_sq : 4 * FEval c * v1n ^ 2 = Fpc ^ 2 := by
      rw [← hy]
      simp only [v1n]
      field_simp [hy_ne]
      ring
    have h3 : delta 3 (vec4 0 1 c (c ^ 2)) =
        Fpc ^ 2 - 4 * FEval c * ((2 * c) ^ 3 + 16 * (2 * c) ^ 2 - 2 * c * c ^ 2 - 48 * (2 * c) + 48) := by
      unfold delta FEval vec4; simp only [Fpc]; ring
    rw [h3, ← hv1_sq]
    unfold vec4
    ring

/-- Compatibility of `kummerCoords` with doubling `2 * P` via the quartics `delta`. -/
theorem kummerCoords_double {m₁ m₂ : Mumford FCurve}
    (h : IdealEquiv (m₁.toIdeal ^ 2) m₂.toIdeal) :
    ∃ lam : ℚ, lam ≠ 0 ∧ ∀ j : Fin 4, delta j (kummerCoords m₁) = lam * kummerCoords m₂ j := by
  by_cases h0 : m₁.U.natDegree = 0
  · have hU : m₁.U = 1 := eq_one_of_monic_deg_zero m₁.monic h0
    have hV : m₁.V = 0 := by rcases m₁.degV with hv | hv; exact hv; omega
    have hm1_eq : m₁ = mumfordZero := mumford_ext hU hV
    have hm2_eq : m₂ = mumfordZero := by
      apply mumford_eq_of_idealEquiv
      rw [hm1_eq, sq, mumfordZero_toIdeal, Ideal.top_mul] at h
      rw [mumfordZero_toIdeal]
      exact idealEquiv_symm h
    refine ⟨1, one_ne_zero, ?_⟩
    intro j
    rw [hm1_eq, hm2_eq, kummerCoords_mumfordZero]
    match j with
    | 0 => unfold delta vec4; norm_num
    | 1 => unfold delta vec4; norm_num
    | 2 => unfold delta vec4; norm_num
    | 3 => unfold delta vec4; norm_num
  · by_cases h1 : m₁.U.natDegree = 1
    · set c := -m₁.U.coeff 0
      set y := m₁.V.coeff 0
      have hU : m₁.U = Polynomial.X - Polynomial.C c := eq_linear_of_monic_deg_one m₁.monic h1
      have hV : m₁.V = Polynomial.C y :=
        eq_const_of_deg_lt_one (by rcases m₁.degV with hv | hv; exact Or.inl hv; exact Or.inr (by omega))
      have hy : y ^ 2 = FEval c := by
        obtain ⟨q, hq⟩ := m₁.dvd
        have hev := congrArg (Polynomial.eval c) hq
        rw [Polynomial.eval_sub, eval_FCurve, Polynomial.eval_pow, hV, Polynomial.eval_C,
          hU, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, zero_mul] at hev
        linarith
      have hm1_eq : m₁ = mumfordDeg1 c y hy := mumford_ext hU hV
      by_cases hc0 : c = 0
      · have hy0 : y = 0 := by rw [hc0] at hy; unfold FEval at hy; nlinarith
        have hm1T : m₁.toIdeal = T_ideal := by rw [hm1_eq, mumfordDeg1_toIdeal, hc0, hy0]; rfl
        have hm2_eq : m₂ = mumfordZero := by
          apply mumford_eq_of_idealEquiv
          rw [sq, hm1T, T_ideal_sq] at h
          rw [mumfordZero_toIdeal]
          exact idealEquiv_trans (idealEquiv_symm h)
            ⟨1, ofP Polynomial.X, one_ne_zero,
              (ofPoly_eq_zero_iff Polynomial.X).not.mpr Polynomial.X_ne_zero, by simp⟩
        refine ⟨256, by norm_num, ?_⟩
        intro j
        rw [hm1_eq, kummerCoords_mumfordDeg1, hc0, hm2_eq, kummerCoords_mumfordZero]
        match j with
        | 0 => unfold delta vec4; norm_num
        | 1 => unfold delta vec4; norm_num
        | 2 => unfold delta vec4; norm_num
        | 3 => unfold delta vec4; norm_num
      · rw [hm1_eq] at h ⊢
        rw [kummerCoords_mumfordDeg1]
        exact kummerCoords_double_deg1_ne_zero hc0 hy h
    · -- deg 2
      have h2 : m₁.U.natDegree = 2 := by have := m₁.degU; omega
      set s₁ := -m₁.U.coeff 1
      set s₂ := m₁.U.coeff 0
      set v₁ := m₁.V.coeff 1
      set v₀ := m₁.V.coeff 0
      have hU : m₁.U = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ :=
        eq_quadratic_of_monic_deg_two m₁.monic h2
      have hV : m₁.V = Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀ :=
        eq_linear_of_deg_lt_two (by rcases m₁.degV with hv | hv; exact Or.inl hv; exact Or.inr (by omega))
      obtain ⟨hA, hB⟩ := mumford_deg2_eqs m₁ h2
      have hA' : 2 * v₁ * v₀ = deg2A s₁ s₂ v₁ := hA
      have hB' : v₀ ^ 2 = deg2B s₁ s₂ v₁ := hB
      have hk1 : kummerCoords m₁ = vec4 1 s₁ s₂ (v₁ ^ 2 - (s₁ ^ 3 + 16 * s₁ ^ 2 - s₁ * s₂ - 48 * s₁ + 48)) := by
        unfold kummerCoords; rw [h2]; simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]; rfl
      by_cases hs2 : s₂ = 0
      · -- deg 2, s₂ = 0: m₁ = T * (X - s₁, v₁*s₁), so m₁^2 ~ (X - s₁, v₁*s₁)^2!
        have hv0 : v₀ = 0 := by
          have hB0 := hB'
          rw [hs2] at hB0
          unfold deg2B at hB0
          have : v₀ ^ 2 = 0 := by linarith
          exact mul_self_eq_zero.mp (by rwa [← sq])
        have hs1_ne : s₁ ≠ 0 := by
          intro hs10
          have hA0 := hA'
          rw [hs2, hv0, hs10] at hA0
          unfold deg2A at hA0
          norm_num at hA0
        have hU_fac : m₁.U = Polynomial.X * (Polynomial.X - Polynomial.C s₁) := by
          rw [hU, hs2, map_zero, add_zero]; ring
        have hV_lin : m₁.V = Polynomial.C v₁ * Polynomial.X := by
          rw [hV, hv0, map_zero, add_zero]
        have hy : (v₁ * s₁) ^ 2 = FEval s₁ := by
          obtain ⟨q, hq⟩ := m₁.dvd
          have hev := congrArg (Polynomial.eval s₁) hq
          rw [Polynomial.eval_sub, eval_FCurve, Polynomial.eval_pow, hV_lin, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, hU_fac, Polynomial.eval_mul, Polynomial.eval_mul,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, mul_zero, zero_mul] at hev
          linarith
        have hcopX : IsCoprime Polynomial.X (Polynomial.X - Polynomial.C s₁) := by
          refine ⟨Polynomial.C (s₁⁻¹), Polynomial.C (-s₁⁻¹), ?_⟩
          have h1' : Polynomial.C (s₁⁻¹) * Polynomial.X + Polynomial.C (-s₁⁻¹) * (Polynomial.X - Polynomial.C s₁) =
              Polynomial.C (s₁⁻¹ * s₁) := by simp only [map_neg, map_mul]; ring
          rw [h1', inv_mul_cancel₀ hs1_ne, map_one]
        have hdX : Polynomial.X ∣ FCurve - (0 : Polynomial ℚ) ^ 2 := by
          rw [zero_pow (by norm_num), sub_zero]; exact dvd_mul_right _ _
        have hm1_fac : m₁.toIdeal = T_ideal * (mumfordDeg1 s₁ (v₁ * s₁) hy).toIdeal := by
          rw [T_ideal_eq_span, mumfordDeg1_toIdeal]
          unfold Mumford.toIdeal pointIdeal
          rw [hU_fac]
          have hd_s1 : Polynomial.X - Polynomial.C s₁ ∣ FCurve - (Polynomial.C (v₁ * s₁)) ^ 2 :=
            (mumfordDeg1 s₁ (v₁ * s₁) hy).dvd
          refine (ideal_mul_of_coprime hcopX hdX hd_s1 ?_ ?_).symm
          · rw [hV_lin, sub_zero]; exact dvd_mul_left _ _
          · rw [hV_lin]; refine ⟨Polynomial.C v₁, ?_⟩; simp only [map_mul]; ring
        have hsq_eq : IdealEquiv ((mumfordDeg1 s₁ (v₁ * s₁) hy).toIdeal ^ 2) m₂.toIdeal := by
          have hprod : m₁.toIdeal ^ 2 =
              Ideal.span {ofP Polynomial.X} * ((mumfordDeg1 s₁ (v₁ * s₁) hy).toIdeal ^ 2) := by
            rw [sq, sq, hm1_fac]
            calc (T_ideal * (mumfordDeg1 s₁ (v₁ * s₁) hy).toIdeal) * (T_ideal * (mumfordDeg1 s₁ (v₁ * s₁) hy).toIdeal)
                = (T_ideal * T_ideal) * ((mumfordDeg1 s₁ (v₁ * s₁) hy).toIdeal * (mumfordDeg1 s₁ (v₁ * s₁) hy).toIdeal) := by ring
              _ = _ := by rw [T_ideal_sq]
          exact idealEquiv_trans
            (idealEquiv_symm (idealEquiv_of_mul_principal_left Polynomial.X_ne_zero hprod)) h
        obtain ⟨lam₁, hlam₁, hdel₁⟩ := kummerCoords_double_deg1_ne_zero hs1_ne hy hsq_eq
        have hk3_val : v₁ ^ 2 - (s₁ ^ 3 + 16 * s₁ ^ 2 - s₁ * s₂ - 48 * s₁ + 48) = -16 / s₁ := by
          have hA0 := hA'
          rw [hs2, hv0] at hA0
          unfold deg2A at hA0
          rw [hs2]
          field_simp [hs1_ne]
          linarith
        refine ⟨(256 / s₁ ^ 4) * lam₁, mul_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero 4 hs1_ne)) hlam₁, ?_⟩
        intro j
        rw [hk1, hk3_val, hs2]
        have hrel : delta j (vec4 1 s₁ 0 (-16 / s₁)) = (256 / s₁ ^ 4) * delta j (vec4 0 1 s₁ (s₁ ^ 2)) := by
          match j with
          | 0 => unfold delta vec4; field_simp [hs1_ne]; ring
          | 1 => unfold delta vec4; field_simp [hs1_ne]; ring
          | 2 => unfold delta vec4; field_simp [hs1_ne]; ring
          | 3 => unfold delta vec4; field_simp [hs1_ne]; ring
        rw [hrel, hdel₁ j]
        ring
      · -- deg 2, s₂ ≠ 0: Cantor doubling!
        set det := dblDet s₁ s₂ v₁ v₀
        set r1n := dblR1Num s₁ s₂ v₁ v₀
        set r0n := dblR0Num s₁ s₂ v₁ v₀
        have hres_ne := resultant_ne_zero_of_mumford_deg2 m₁ h2 hs2
        dsimp only at hres_ne
        have hdet : det ≠ 0 := by
          intro h0
          apply hres_ne
          unfold det dblDet at h0
          change s₂ * v₁ ^ 2 + s₁ * v₁ * v₀ + v₀ ^ 2 = 0
          linarith
        set r₁ := r1n / det
        set r₀ := r0n / det
        set W : Polynomial ℚ := m₁.V + m₁.U * (Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀)
        set L₁ := 3 * s₁ ^ 2 + 32 * s₁ - 2 * s₂ - 48
        set L₀ := s₁ ^ 3 + 16 * s₁ ^ 2 - 4 * s₁ * s₂ - 48 * s₁ - 32 * s₂ - v₁ ^ 2 + 48
        set Q_poly : Polynomial ℚ := Polynomial.X ^ 3 + Polynomial.C (s₁ + 16) * Polynomial.X ^ 2 +
          Polynomial.C (s₁ ^ 2 + 16 * s₁ - s₂ - 48) * Polynomial.X +
          Polynomial.C (s₁ ^ 3 + 16 * s₁ ^ 2 - 2 * s₁ * s₂ - 48 * s₁ - 16 * s₂ - v₁ ^ 2 + 48)
        have hF_div : FCurve - m₁.V ^ 2 = m₁.U * Q_poly := by
          have hCc0 : Polynomial.C (v₀ ^ 2 - deg2B s₁ s₂ v₁) = 0 := by rw [hB', sub_self, map_zero]
          have hCc1 : Polynomial.C (2 * v₁ * v₀ - deg2A s₁ s₂ v₁) = 0 := by rw [hA', sub_self, map_zero]
          have hdiff : (FCurve - m₁.V ^ 2) - m₁.U * Q_poly =
              -Polynomial.X * Polynomial.C (2 * v₁ * v₀ - deg2A s₁ s₂ v₁) -
              Polynomial.C (v₀ ^ 2 - deg2B s₁ s₂ v₁) := by
            rw [hU, hV]
            simp only [FCurve, qU, Q_poly, deg2A, deg2B, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
            ring
          rw [hCc0, hCc1, mul_zero, sub_zero] at hdiff
          exact sub_eq_zero.mp hdiff
        have hQ_rem : Q_poly = m₁.U * (Polynomial.X + Polynomial.C (2 * s₁ + 16)) +
            (Polynomial.C L₁ * Polynomial.X + Polynomial.C L₀) := by
          rw [hU]
          simp only [Q_poly, L₁, L₀, map_add, map_sub, map_mul, map_pow, map_ofNat]
          ring
        have hVR_id : 2 * m₁.V * (Polynomial.C r1n * Polynomial.X + Polynomial.C r0n) -
            Polynomial.C det * (Polynomial.C L₁ * Polynomial.X + Polynomial.C L₀) =
            m₁.U * Polynomial.C (2 * v₁ * r1n) := by
          rw [hU, hV]
          simp only [det, r1n, r0n, L₁, L₀, dblDet, dblR1Num, dblR0Num,
            map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
          ring
        have hVR_div : 2 * m₁.V * (Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀) =
            (Polynomial.C L₁ * Polynomial.X + Polynomial.C L₀) + m₁.U * Polynomial.C (2 * v₁ * r₁) := by
          apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hdet)
          have hr1_c : Polynomial.C det * Polynomial.C r₁ = Polynomial.C r1n := by
            rw [← map_mul]; simp only [r₁, mul_div_cancel₀ _ hdet]
          have hr0_c : Polynomial.C det * Polynomial.C r₀ = Polynomial.C r0n := by
            rw [← map_mul]; simp only [r₀, mul_div_cancel₀ _ hdet]
          have h2vr1 : Polynomial.C det * Polynomial.C (2 * v₁ * r₁) = Polynomial.C (2 * v₁ * r1n) := by
            rw [← map_mul]; congr 1; simp only [r₁]; field_simp [hdet]
          have hL : Polynomial.C det * (2 * m₁.V * (Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀)) =
              2 * m₁.V * (Polynomial.C r1n * Polynomial.X + Polynomial.C r0n) := by
            calc Polynomial.C det * (2 * m₁.V * (Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀))
                = 2 * m₁.V * ((Polynomial.C det * Polynomial.C r₁) * Polynomial.X +
                    Polynomial.C det * Polynomial.C r₀) := by ring
              _ = _ := by rw [hr1_c, hr0_c]
          have hR : Polynomial.C det * ((Polynomial.C L₁ * Polynomial.X + Polynomial.C L₀) +
                m₁.U * Polynomial.C (2 * v₁ * r₁)) =
              Polynomial.C det * (Polynomial.C L₁ * Polynomial.X + Polynomial.C L₀) +
                m₁.U * Polynomial.C (2 * v₁ * r1n) := by
            calc Polynomial.C det * ((Polynomial.C L₁ * Polynomial.X + Polynomial.C L₀) +
                  m₁.U * Polynomial.C (2 * v₁ * r₁))
                = Polynomial.C det * (Polynomial.C L₁ * Polynomial.X + Polynomial.C L₀) +
                  m₁.U * (Polynomial.C det * Polynomial.C (2 * v₁ * r₁)) := by ring
              _ = _ := by rw [h2vr1]
          rw [hL, hR]
          linear_combination hVR_id
        have hfac_poly : FCurve - W ^ 2 = m₁.U ^ 2 *
            (Polynomial.C (-r₁ ^ 2) * Polynomial.X ^ 2 +
              Polynomial.C (1 - 2 * r₁ * r₀) * Polynomial.X +
              Polynomial.C (2 * s₁ + 16 - 2 * v₁ * r₁ - r₀ ^ 2)) := by
          have h1' : FCurve - W ^ 2 =
              (FCurve - m₁.V ^ 2) - m₁.U * (2 * m₁.V * (Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀)) -
              m₁.U ^ 2 * (Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀) ^ 2 := by
            simp only [W]; ring
          rw [h1', hF_div, hQ_rem, hVR_div]
          simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat]
          ring
        have hcop := isCoprime_of_mumford_deg2_s2_ne_zero m₁ h2 hs2
        have hsq_ideal : m₁.toIdeal ^ 2 =
            Ideal.span ({ofP (m₁.U ^ 2), wGen - ofP W} : Set (CoordRing FCurve)) :=
          ideal_sq_of_coprime hcop m₁.dvd
            ⟨Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀, by simp only [W]; ring⟩
            ⟨_, hfac_poly⟩
        have hNL_id : r0n ^ 2 + s₁ * r0n * r1n + s₂ * r1n ^ 2 = det * dblNL s₁ s₂ v₁ := by
          simp only [det, r1n, r0n, dblDet, dblR1Num, dblR0Num, dblNL]; ring
        have hNL : dblNL s₁ s₂ v₁ = det * (r₀ ^ 2 + s₁ * r₀ * r₁ + s₂ * r₁ ^ 2) := by
          apply mul_left_cancel₀ hdet
          calc det * dblNL s₁ s₂ v₁
              = r0n ^ 2 + s₁ * r0n * r1n + s₂ * r1n ^ 2 := hNL_id.symm
            _ = det * (det * (r₀ ^ 2 + s₁ * r₀ * r₁ + s₂ * r₁ ^ 2)) := by
                simp only [r₁, r₀]; field_simp [hdet]
        have hd0 := double_deg2_delta_0 s₁ s₂ v₁ v₀ hA' hB'
        have hd1 := double_deg2_delta_1 s₁ s₂ v₁ v₀ hA' hB'
        have hd2 := double_deg2_delta_2 s₁ s₂ v₁ v₀ hA' hB'
        have hd3 := double_deg2_delta_3 s₁ s₂ v₁ v₀ hA' hB'
        dsimp only at hd0 hd1 hd2 hd3
        change delta 0 (vec4 1 s₁ s₂ (v₁ ^ 2 - (s₁ ^ 3 + 16 * s₁ ^ 2 - s₁ * s₂ - 48 * s₁ + 48))) = r1n ^ 2 at hd0
        change delta 1 (vec4 1 s₁ s₂ (v₁ ^ 2 - (s₁ ^ 3 + 16 * s₁ ^ 2 - s₁ * s₂ - 48 * s₁ + 48))) = det ^ 2 - 2 * r1n * r0n at hd1
        change delta 2 (vec4 1 s₁ s₂ (v₁ ^ 2 - (s₁ ^ 3 + 16 * s₁ ^ 2 - s₁ * s₂ - 48 * s₁ + 48))) =
          -(2 * s₁ + 16) * det ^ 2 + 2 * v₁ * det * r1n + r0n ^ 2 at hd2
        change delta 3 (vec4 1 s₁ s₂ (v₁ ^ 2 - (s₁ ^ 3 + 16 * s₁ ^ 2 - s₁ * s₂ - 48 * s₁ + 48))) =
          dblNL s₁ s₂ v₁ ^ 2 - 2 * v₁ * r1n * dblNL s₁ s₂ v₁ - (4 * s₁ + 32) * det * dblNL s₁ s₂ v₁ +
            (6 * s₁ ^ 2 + 64 * s₁ - 6 * s₂ - 96) * r0n * r1n + 2 * v₁ * r0n * det +
            (6 * s₁ * s₂ + 64 * s₂ + v₁ ^ 2 - 48) * r1n ^ 2 - (2 * s₁ + 32) * v₁ * r1n * det +
            (s₁ ^ 2 + 32 * s₁ + 2 * s₂ + 304) * det ^ 2 at hd3
        by_cases hr1 : r1n = 0
        · -- Subcase r1n = 0: degree-1 result!
          have hr1_zero : r₁ = 0 := by simp only [r₁, hr1, zero_div]
          set c_new := r₀ ^ 2 - 2 * s₁ - 16
          have hfac : FCurve - W ^ 2 = Polynomial.C (1 : ℚ) * m₁.U ^ 2 * (Polynomial.X - Polynomial.C c_new) := by
            rw [hfac_poly, hr1_zero]
            have hz2 : (0 : ℚ) ^ 2 = 0 := by norm_num
            rw [hz2]
            have h1c : (-(0 : ℚ)) = 0 := by norm_num
            have h2c : 1 - 2 * (0 : ℚ) * r₀ = 1 := by ring
            have h3c : 2 * s₁ + 16 - 2 * v₁ * 0 - r₀ ^ 2 = -c_new := by simp only [c_new]; ring
            rw [h1c, h2c, h3c, map_zero, zero_mul, zero_add, map_one, one_mul, one_mul, map_neg]
            ring
          set y_new := -W.eval c_new
          have hV_new : Polynomial.X - Polynomial.C c_new ∣ Polynomial.C y_new + W := by
            rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_C]
            simp only [y_new]; ring
          have hdvd_new : Polynomial.X - Polynomial.C c_new ∣ FCurve - (Polynomial.C y_new) ^ 2 :=
            dvd_sub_sq_of_reduce hfac hV_new
          have hy_new : y_new ^ 2 = FEval c_new := by
            obtain ⟨q, hq⟩ := hdvd_new
            have hev := congrArg (Polynomial.eval c_new) hq
            rw [Polynomial.eval_sub, eval_FCurve, Polynomial.eval_pow, Polynomial.eval_C,
              Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
              sub_self, zero_mul] at hev
            linarith
          have hm2_eq : m₂ = mumfordDeg1 c_new y_new hy_new := by
            apply mumford_eq_of_idealEquiv
            rw [hsq_ideal] at h
            exact idealEquiv_trans (idealEquiv_symm h)
              (idealEquiv_reduce_step one_ne_zero (Polynomial.monic_X_sub_C c_new).ne_zero hfac hV_new)
          have h2vr0 : 2 * v₁ * r₀ = L₁ := by
            rw [hr1_zero, map_zero, zero_mul, zero_add, mul_zero, map_zero, mul_zero, add_zero, hV] at hVR_div
            have h2v : (2 : Polynomial ℚ) * (Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀) * Polynomial.C r₀ =
                Polynomial.C (2 * v₁ * r₀) * Polynomial.X + Polynomial.C (2 * v₀ * r₀) := by
              simp only [map_mul, map_ofNat]; ring
            rw [h2v] at hVR_div
            have hc1 := congrArg (fun p : Polynomial ℚ => p.coeff 1) hVR_div
            simp at hc1
            exact hc1
          refine ⟨det ^ 2, pow_ne_zero 2 hdet, ?_⟩
          intro j
          rw [hk1, hm2_eq, kummerCoords_mumfordDeg1]
          match j with
          | 0 => rw [hd0, hr1]; unfold vec4; ring
          | 1 => rw [hd1, hr1]; unfold vec4; ring
          | 2 =>
            rw [hd2, hr1]
            unfold vec4
            have hr0_eq : r0n = det * r₀ := by simp only [r₀, mul_div_cancel₀ _ hdet]
            rw [hr0_eq]; simp only [c_new]; ring
          | 3 =>
            rw [hd3, hr1, hNL, hr1_zero]
            unfold vec4
            have hr0_eq : r0n = det * r₀ := by simp only [r₀, mul_div_cancel₀ _ hdet]
            rw [hr0_eq]
            simp only [c_new, L₁] at h2vr0 ⊢
            linear_combination det ^ 2 * h2vr0
        · -- Subcase r1n ≠ 0: degree-2 result!
          have hr1_ne : r₁ ≠ 0 := div_ne_zero hr1 hdet
          set s1_new := (1 - 2 * r₁ * r₀) / r₁ ^ 2
          set s2_new := (r₀ ^ 2 + 2 * v₁ * r₁ - 2 * s₁ - 16) / r₁ ^ 2
          set v1_new := (-r₀ ^ 2 * r₁ ^ 2 - r₀ * r₁ ^ 3 * s₁ + 3 * r₀ * r₁ - r₁ ^ 4 * s₂ +
            r₁ ^ 3 * v₁ - r₁ ^ 2 * s₁ - 16 * r₁ ^ 2 - 1) / r₁ ^ 3
          set v0_new := (-r₀ ^ 3 * r₁ - r₀ ^ 2 * r₁ ^ 2 * s₁ + r₀ ^ 2 - r₀ * r₁ ^ 3 * s₂ -
            2 * r₀ * r₁ ^ 2 * v₁ + 2 * r₀ * r₁ * s₁ + 16 * r₀ * r₁ - 2 * r₁ ^ 3 * s₁ * v₁ -
            r₁ ^ 3 * v₀ + 2 * r₁ ^ 2 * s₁ ^ 2 + 16 * r₁ ^ 2 * s₁ + 2 * r₁ * v₁ - 2 * s₁ - 16) / r₁ ^ 3
          set U_new : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C s1_new * Polynomial.X + Polynomial.C s2_new
          set V_new : Polynomial ℚ := Polynomial.C v1_new * Polynomial.X + Polynomial.C v0_new
          have hfac : FCurve - W ^ 2 = Polynomial.C (-r₁ ^ 2) * m₁.U ^ 2 * U_new := by
            rw [hfac_poly]
            have h1' : -r₁ ^ 2 * (-s1_new) = 1 - 2 * r₁ * r₀ := by simp only [s1_new]; field_simp [hr1_ne]
            have h2' : -r₁ ^ 2 * s2_new = 2 * s₁ + 16 - 2 * v₁ * r₁ - r₀ ^ 2 := by
              simp only [s2_new]; field_simp [hr1_ne]; ring
            have hpoly : Polynomial.C (-r₁ ^ 2) * U_new =
                Polynomial.C (-r₁ ^ 2) * Polynomial.X ^ 2 + Polynomial.C (1 - 2 * r₁ * r₀) * Polynomial.X +
                Polynomial.C (2 * s₁ + 16 - 2 * v₁ * r₁ - r₀ ^ 2) := by
              simp only [U_new]
              rw [mul_add, mul_sub, ← mul_assoc, ← map_mul, ← map_mul]
              have h1'' : -r₁ ^ 2 * s1_new = -(1 - 2 * r₁ * r₀) := by linarith
              rw [h1'', h2']
              simp only [map_neg, map_sub, map_add, map_mul, map_one, map_ofNat]
              ring
            calc m₁.U ^ 2 * (Polynomial.C (-r₁ ^ 2) * Polynomial.X ^ 2 + Polynomial.C (1 - 2 * r₁ * r₀) * Polynomial.X +
                  Polynomial.C (2 * s₁ + 16 - 2 * v₁ * r₁ - r₀ ^ 2))
                = m₁.U ^ 2 * (Polynomial.C (-r₁ ^ 2) * U_new) := by rw [hpoly]
              _ = Polynomial.C (-r₁ ^ 2) * m₁.U ^ 2 * U_new := by ring
          have hV_new : U_new ∣ V_new + W := by
            refine ⟨Polynomial.C r₁ * Polynomial.X + Polynomial.C (1 / r₁ - r₀ - r₁ * s₁), ?_⟩
            have hr1_3 : r₁ ^ 3 ≠ 0 := pow_ne_zero 3 hr1_ne
            apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hr1_3)
            have hv1_c : r₁ ^ 3 * v1_new = -r₀ ^ 2 * r₁ ^ 2 - r₀ * r₁ ^ 3 * s₁ + 3 * r₀ * r₁ - r₁ ^ 4 * s₂ +
                r₁ ^ 3 * v₁ - r₁ ^ 2 * s₁ - 16 * r₁ ^ 2 - 1 := mul_div_cancel₀ _ hr1_3
            have hv0_c : r₁ ^ 3 * v0_new = -r₀ ^ 3 * r₁ - r₀ ^ 2 * r₁ ^ 2 * s₁ + r₀ ^ 2 - r₀ * r₁ ^ 3 * s₂ -
                2 * r₀ * r₁ ^ 2 * v₁ + 2 * r₀ * r₁ * s₁ + 16 * r₀ * r₁ - 2 * r₁ ^ 3 * s₁ * v₁ -
                r₁ ^ 3 * v₀ + 2 * r₁ ^ 2 * s₁ ^ 2 + 16 * r₁ ^ 2 * s₁ + 2 * r₁ * v₁ - 2 * s₁ - 16 :=
              mul_div_cancel₀ _ hr1_3
            have hq0_c : r₁ ^ 3 * (1 / r₁ - r₀ - r₁ * s₁) = r₁ ^ 2 - r₁ ^ 3 * r₀ - r₁ ^ 4 * s₁ := by
              field_simp [hr1_ne]
            have hs1_c : r₁ ^ 3 * s1_new = r₁ * (1 - 2 * r₁ * r₀) := by simp only [s1_new]; field_simp [hr1_ne]
            have hs2_c : r₁ ^ 3 * s2_new = r₁ * (r₀ ^ 2 + 2 * v₁ * r₁ - 2 * s₁ - 16) := by
              simp only [s2_new]; field_simp [hr1_ne]
            have hs1q_c : r₁ ^ 3 * (s1_new * (1 / r₁ - r₀ - r₁ * s₁)) =
                (1 - 2 * r₁ * r₀) * (1 - r₁ * r₀ - r₁ ^ 2 * s₁) := by
              simp only [s1_new]; field_simp [hr1_ne]
            have hs2q_c : r₁ ^ 3 * (s2_new * (1 / r₁ - r₀ - r₁ * s₁)) =
                (r₀ ^ 2 + 2 * v₁ * r₁ - 2 * s₁ - 16) * (1 - r₁ * r₀ - r₁ ^ 2 * s₁) := by
              simp only [s2_new]; field_simp [hr1_ne]
            have hL : Polynomial.C (r₁ ^ 3) * (V_new + W) =
                Polynomial.C (r₁ ^ 3 * v1_new) * Polynomial.X + Polynomial.C (r₁ ^ 3 * v0_new) +
                Polynomial.C (r₁ ^ 3) * (Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀ +
                  (Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂) *
                    (Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀)) := by
              simp only [V_new, W, hU, hV, map_mul]; ring
            have hR : Polynomial.C (r₁ ^ 3) * (U_new * (Polynomial.C r₁ * Polynomial.X + Polynomial.C (1 / r₁ - r₀ - r₁ * s₁))) =
                Polynomial.C (r₁ ^ 3) * Polynomial.C r₁ * Polynomial.X ^ 3 +
                (Polynomial.C (r₁ ^ 3 * (1 / r₁ - r₀ - r₁ * s₁)) - Polynomial.C (r₁ ^ 3 * s1_new) * Polynomial.C r₁) * Polynomial.X ^ 2 +
                (Polynomial.C (r₁ ^ 3 * s2_new) * Polynomial.C r₁ - Polynomial.C (r₁ ^ 3 * (s1_new * (1 / r₁ - r₀ - r₁ * s₁)))) * Polynomial.X +
                Polynomial.C (r₁ ^ 3 * (s2_new * (1 / r₁ - r₀ - r₁ * s₁))) := by
              simp only [U_new, map_mul]; ring
            rw [hL, hR, hv1_c, hv0_c, hq0_c, hs1_c, hs2_c, hs1q_c, hs2q_c]
            simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat]
            ring
          have hdvd_new : U_new ∣ FCurve - V_new ^ 2 := dvd_sub_sq_of_reduce hfac hV_new
          set m_cand := mumfordDeg2 s1_new s2_new v1_new v0_new hdvd_new
          have hm2_eq : m₂ = m_cand := by
            apply mumford_eq_of_idealEquiv
            rw [hsq_ideal] at h
            exact idealEquiv_trans (idealEquiv_symm h)
              (idealEquiv_reduce_step (neg_ne_zero.mpr (pow_ne_zero 2 hr1_ne))
                (monic_quadratic_poly s1_new s2_new).ne_zero hfac hV_new)
          refine ⟨r1n ^ 2, pow_ne_zero 2 hr1, ?_⟩
          have hr1_eq : r1n = det * r₁ := by simp only [r₁, mul_div_cancel₀ _ hdet]
          have hr0_eq : r0n = det * r₀ := by simp only [r₀, mul_div_cancel₀ _ hdet]
          intro j
          rw [hk1, hm2_eq, kummerCoords_mumfordDeg2]
          match j with
          | 0 => rw [hd0]; unfold vec4; ring
          | 1 =>
            rw [hd1, hr1_eq, hr0_eq]
            unfold vec4; simp only [s1_new]; field_simp [hr1_ne]
          | 2 =>
            rw [hd2, hr1_eq, hr0_eq]
            unfold vec4; simp only [s2_new]; field_simp [hr1_ne]; ring
          | 3 =>
            rw [hd3, hNL, hr1_eq, hr0_eq]
            unfold vec4
            simp only [s1_new, s2_new, v1_new]
            field_simp [hr1_ne]
            ring

end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
