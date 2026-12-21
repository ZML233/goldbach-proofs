import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Basic
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.ExactIdentities
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Helpers
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Engine
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure01
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure02

/-
Copyright (c) 2026 Changlong Du. All rights reserved.
Released under the MIT License (adapted from 429349613/fq-char3-two-point-chowla,
commit d994ebab3f4e2baceafb299592dad49486b52fb1).
-/

set_option maxHeartbeats 2000000 in
section
open scoped BigOperators Classical Polynomial ComplexConjugate
open Polynomial Finset Filter UniqueFactorizationMonoid
open OddTwin OddTwin.ExactIdentities OddTwin.Char3SingleRowAndReflection OddTwin.Char3ReflectionEngine
open Cslib.NumberTheory

namespace OddTwin.Char3Prop26Closure
noncomputable section
variable {F : Type*} [Field F]

section Lemma25WeakReflection
/-- For any fixed reduced 4-tuple `(Ā₁, Ā₂, Ā₃, Ā₄)` of monic polynomials with lcm `D` and
degrees `a_ν`, counting `(r̄₁, r̄₂, r̄₃, r̄₄) ∈ V(h₁) × V(h₂) × V(h₃) × V(h₄)` solving
`fourTupleNumerator = 0` via the forward order `(1, 2, 3, 4)` gives `≤ q^(∑ (h_ν - b_ν))`. -/
theorem card_reduced_fourTuple_order_le [Fintype F]
    {A₁ A₂ A₃ A₄ : F[X]} (h1 : A₁.Monic) (h2 : A₂.Monic) (h3 : A₃.Monic) (h4 : A₄.Monic)
    (h₁ h₂ h₃ h₄ : ℕ) :
    let S := AsymmetricRough.factorSet (A₁ * A₂ * A₃ * A₄)
    let v (B p : F[X]) := (normalizedFactors B).count p
    let b₁ := ∑ p ∈ S, v A₁ p * p.natDegree
    let b₂ := ∑ p ∈ S, (v A₂ p - v A₁ p) * p.natDegree
    let b₃ := ∑ p ∈ S, (v A₃ p - max (v A₁ p) (v A₂ p)) * p.natDegree
    let b₄ := ∑ p ∈ S, (v A₄ p - max (max (v A₁ p) (v A₂ p)) (v A₃ p)) * p.natDegree
    ((Finset.univ : Finset (V F h₁ × V F h₂ × V F h₃ × V F h₄)).filter
      (fun r => fourTupleNumerator A₁ A₂ A₃ A₄ r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val = 0)).card ≤
      (Fintype.card F) ^ ((h₁ - b₁) + (h₂ - b₂) + (h₃ - b₃) + (h₄ - b₄)) := by
  dsimp only
  have hprod_ne : A₁ * A₂ * A₃ * A₄ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h1.ne_zero h2.ne_zero) h3.ne_zero) h4.ne_zero
  let S := AsymmetricRough.factorSet (A₁ * A₂ * A₃ * A₄)
  have hS : ∀ p ∈ S, p.Monic ∧ Irreducible p := fun p hp =>
    let h := (AsymmetricRough.mem_factorSet hprod_ne).mp hp; ⟨h.2.1, h.1⟩
  let v (B p : F[X]) := (normalizedFactors B).count p
  let D₁ := A₁
  let D₂ := ∏ p ∈ S, p ^ max (v A₁ p) (v A₂ p)
  let D₃ := ∏ p ∈ S, p ^ max (max (v A₁ p) (v A₂ p)) (v A₃ p)
  let D₄ := monicLcm4 A₁ A₂ A₃ A₄
  let B₁ := A₁
  let B₂ := ∏ p ∈ S, p ^ (v A₂ p - v A₁ p)
  let B₃ := ∏ p ∈ S, p ^ (v A₃ p - max (v A₁ p) (v A₂ p))
  let B₄ := ∏ p ∈ S, p ^ (v A₄ p - max (max (v A₁ p) (v A₂ p)) (v A₃ p))
  obtain ⟨hD₂m, hD₂c⟩ := normalizedFactors_prod_prime_pow_count hS (fun p => max (v A₁ p) (v A₂ p))
  obtain ⟨hD₃m, hD₃c⟩ := normalizedFactors_prod_prime_pow_count hS
    (fun p => max (max (v A₁ p) (v A₂ p)) (v A₃ p))
  obtain ⟨hD₄m, hD₄c, hd1, hd2, hd3, hd4⟩ := monicLcm4_props h1 h2 h3 h4
  obtain ⟨hB₂m, hB₂c⟩ := normalizedFactors_prod_prime_pow_count hS (fun p => v A₂ p - v A₁ p)
  obtain ⟨hB₃m, hB₃c⟩ := normalizedFactors_prod_prime_pow_count hS
    (fun p => v A₃ p - max (v A₁ p) (v A₂ p))
  obtain ⟨hB₄m, hB₄c⟩ := normalizedFactors_prod_prime_pow_count hS
    (fun p => v A₄ p - max (max (v A₁ p) (v A₂ p)) (v A₃ p))
  -- Exact degrees of `B₁, B₂, B₃, B₄`.
  have hsub1 : AsymmetricRough.factorSet A₁ ⊆ S := fun p hp =>
    Multiset.mem_toFinset.mpr (Multiset.mem_of_le
      ((dvd_iff_normalizedFactors_le_normalizedFactors h1.ne_zero hprod_ne).mp ⟨A₂ * A₃ * A₄, by ring⟩)
      (Multiset.mem_toFinset.mp hp))
  have hdegB1 : B₁.natDegree = ∑ p ∈ S, v A₁ p * p.natDegree :=
    natDegree_eq_sum_count_mul_natDegree hS h1 hsub1
  have hdegB2 : B₂.natDegree = ∑ p ∈ S, (v A₂ p - v A₁ p) * p.natDegree := by
    rw [natDegree_prod_of_monic S _ (fun p hp => (hS p hp).1.pow _)]
    exact Finset.sum_congr rfl fun p hp => (hS p hp).1.natDegree_pow _
  have hdegB3 : B₃.natDegree = ∑ p ∈ S, (v A₃ p - max (v A₁ p) (v A₂ p)) * p.natDegree := by
    rw [natDegree_prod_of_monic S _ (fun p hp => (hS p hp).1.pow _)]
    exact Finset.sum_congr rfl fun p hp => (hS p hp).1.natDegree_pow _
  have hdegB4 : B₄.natDegree = ∑ p ∈ S, (v A₄ p - max (max (v A₁ p) (v A₂ p)) (v A₃ p)) * p.natDegree := by
    rw [natDegree_prod_of_monic S _ (fun p hp => (hS p hp).1.pow _)]
    exact Finset.sum_congr rfl fun p hp => (hS p hp).1.natDegree_pow _
  -- Helper: monic `X` with `X.count p = 0` off `S` and `Y` monic with matching counts are equal.
  have h_eq_of_cnt : ∀ {X Y : F[X]}, X.Monic → Y.Monic →
      (∀ p, (normalizedFactors X).count p = (normalizedFactors Y).count p) → X = Y := by
    intro X Y hXm hYm hEq
    have hnf : normalizedFactors X = normalizedFactors Y := by ext p; exact hEq p
    have h1' := prod_normalizedFactors_eq hXm.ne_zero
    have h2' := prod_normalizedFactors_eq hYm.ne_zero
    rw [hXm.normalize_eq_self, hnf] at h1'; rw [hYm.normalize_eq_self] at h2'
    exact h1'.symm.trans h2'
  have h0off : ∀ {B : F[X]}, B.Monic → B ∣ A₁ * A₂ * A₃ * A₄ → ∀ p ∉ S, v B p = 0 := by
    intro B hBm hBd p hp
    refine Multiset.count_eq_zero_of_notMem fun hm => hp ?_
    exact Multiset.mem_toFinset.mpr (Multiset.mem_of_le
      ((dvd_iff_normalizedFactors_le_normalizedFactors hBm.ne_zero hprod_ne).mp hBd) hm)
  have hD₁_mul_B₂ : D₁ * B₂ = D₂ := h_eq_of_cnt (h1.mul hB₂m) hD₂m fun p => by
    rw [normalizedFactors_mul h1.ne_zero hB₂m.ne_zero, Multiset.count_add, hB₂c p, hD₂c p]
    by_cases hp : p ∈ S
    · simp only [hp, ite_true]; dsimp only [D₁, v]; omega
    · simp only [hp, ite_false, add_zero]; exact h0off h1 ⟨A₂ * A₃ * A₄, by ring⟩ p hp
  have hD₂_mul_B₃ : D₂ * B₃ = D₃ := h_eq_of_cnt (hD₂m.mul hB₃m) hD₃m fun p => by
    rw [normalizedFactors_mul hD₂m.ne_zero hB₃m.ne_zero, Multiset.count_add, hD₂c p, hB₃c p, hD₃c p]
    by_cases hp : p ∈ S <;> simp [hp]; omega
  have hD₃_mul_B₄ : D₃ * B₄ = D₄ := h_eq_of_cnt (hD₃m.mul hB₄m) hD₄m fun p => by
    rw [normalizedFactors_mul hD₃m.ne_zero hB₄m.ne_zero, Multiset.count_add, hD₃c p, hB₄c p, hD₄c p]
    by_cases hp : p ∈ S
    · simp only [hp, ite_true]; dsimp only [v]; omega
    · simp only [hp, ite_false, add_zero]
      change 0 = max (max (v A₁ p) (v A₂ p)) (max (v A₃ p) (v A₄ p))
      rw [h0off h1 ⟨A₂ * A₃ * A₄, by ring⟩ p hp, h0off h2 ⟨A₁ * A₃ * A₄, by ring⟩ p hp,
        h0off h3 ⟨A₁ * A₂ * A₄, by ring⟩ p hp, h0off h4 ⟨A₁ * A₂ * A₃, by ring⟩ p hp]
      simp
  -- Helper: coprimality of `B_k` with `D_k / A_k`.
  have hcop_of_disj : ∀ {X Y : F[X]}, X.Monic → Y.Monic →
      (∀ p, (normalizedFactors X).count p = 0 ∨ (normalizedFactors Y).count p = 0) →
      IsCoprime X Y := by
    intro X Y hXm hYm hdisj
    rw [← isRelPrime_iff_isCoprime]
    intro p hpX hpY
    by_contra hnu
    have hp0 : p ≠ 0 := fun hz => hXm.ne_zero (zero_dvd_iff.mp (hz ▸ hpX))
    obtain ⟨q, hqi, hqp⟩ := WfDvdMonoid.exists_irreducible_factor hnu hp0
    let q' := normalize q
    have hq'i : Irreducible q' := (normalize_associated q).symm.irreducible hqi
    have hq'm : q'.Monic := Polynomial.monic_normalize hqi.ne_zero
    have hq'X : q' ∈ normalizedFactors X := (Polynomial.mem_normalizedFactors_iff hXm.ne_zero).mpr
      ⟨hq'i, hq'm, (normalize_associated q).dvd_iff_dvd_left.mpr (hqp.trans hpX)⟩
    have hq'Y : q' ∈ normalizedFactors Y := (Polynomial.mem_normalizedFactors_iff hYm.ne_zero).mpr
      ⟨hq'i, hq'm, (normalize_associated q).dvd_iff_dvd_left.mpr (hqp.trans hpY)⟩
    rcases hdisj q' with h0 | h0
    · exact absurd (Multiset.count_pos.mpr hq'X) (by omega)
    · exact absurd (Multiset.count_pos.mpr hq'Y) (by omega)
  have hA1D1 : A₁ ∣ D₁ := dvd_refl _
  have hA2D2 : A₂ ∣ D₂ := (dvd_iff_normalizedFactors_le_normalizedFactors h2.ne_zero hD₂m.ne_zero).mpr
    (Multiset.le_iff_count.mpr fun p => by
      rw [hD₂c p]; by_cases hp : p ∈ S
      · simp only [hp, ite_true]; exact le_max_right _ _
      · simp only [hp, ite_false]; exact Nat.le_of_eq (h0off h2 ⟨A₁ * A₃ * A₄, by ring⟩ p hp))
  have hA3D3 : A₃ ∣ D₃ := (dvd_iff_normalizedFactors_le_normalizedFactors h3.ne_zero hD₃m.ne_zero).mpr
    (Multiset.le_iff_count.mpr fun p => by
      rw [hD₃c p]; by_cases hp : p ∈ S
      · simp only [hp, ite_true]; exact le_max_right _ _
      · simp only [hp, ite_false]; exact Nat.le_of_eq (h0off h3 ⟨A₁ * A₂ * A₄, by ring⟩ p hp))
  have hA1D3 : A₁ ∣ D₃ := (dvd_iff_normalizedFactors_le_normalizedFactors h1.ne_zero hD₃m.ne_zero).mpr
    (Multiset.le_iff_count.mpr fun p => by
      rw [hD₃c p]; by_cases hp : p ∈ S
      · simp only [hp, ite_true]; exact le_trans (le_max_left _ _) (le_max_left _ _)
      · simp only [hp, ite_false]; exact Nat.le_of_eq (h0off h1 ⟨A₂ * A₃ * A₄, by ring⟩ p hp))
  have hA2D3 : A₂ ∣ D₃ := (dvd_iff_normalizedFactors_le_normalizedFactors h2.ne_zero hD₃m.ne_zero).mpr
    (Multiset.le_iff_count.mpr fun p => by
      rw [hD₃c p]; by_cases hp : p ∈ S
      · simp only [hp, ite_true]; exact le_trans (le_max_right _ _) (le_max_left _ _)
      · simp only [hp, ite_false]; exact Nat.le_of_eq (h0off h2 ⟨A₁ * A₃ * A₄, by ring⟩ p hp))
  have hA1D2 : A₁ ∣ D₂ := ⟨B₂, hD₁_mul_B₂.symm⟩
  -- Coprimality `IsCoprime B_k (D_k / A_k)` for `k = 2, 3, 4`.
  have hcnt_div' : ∀ {D B : F[X]}, D.Monic → B.Monic → B ∣ D → ∀ p,
      (normalizedFactors (D / B)).count p = (normalizedFactors D).count p - (normalizedFactors B).count p := by
    intro D B hDm hBm hBD p
    have hmul := EuclideanDomain.mul_div_cancel' hBm.ne_zero hBD
    have hqm := hBm.of_mul_monic_left (hmul.symm ▸ hDm)
    have hnf := congrArg (Multiset.count p ∘ normalizedFactors) hmul
    simp only [Function.comp_apply, normalizedFactors_mul hBm.ne_zero hqm.ne_zero, Multiset.count_add] at hnf
    omega
  have hcop4 : IsCoprime B₄ (D₄ / A₄) :=
    hcop_of_disj hB₄m (h4.of_mul_monic_left ((EuclideanDomain.mul_div_cancel' h4.ne_zero hd4).symm ▸ hD₄m)) fun p => by
      rw [hB₄c p, hcnt_div' hD₄m h4 hd4 p, hD₄c p]
      by_cases hp : p ∈ S
      · simp only [hp, ite_true]; dsimp only [v]; omega
      · left; simp [hp]
  have hcop3 : IsCoprime B₃ (D₃ / A₃) :=
    hcop_of_disj hB₃m (h3.of_mul_monic_left ((EuclideanDomain.mul_div_cancel' h3.ne_zero hA3D3).symm ▸ hD₃m)) fun p => by
      rw [hB₃c p, hcnt_div' hD₃m h3 hA3D3 p, hD₃c p]
      by_cases hp : p ∈ S
      · simp only [hp, ite_true]; dsimp only [v]; omega
      · left; simp [hp]
  have hcop2 : IsCoprime B₂ (D₂ / A₂) :=
    hcop_of_disj hB₂m (h2.of_mul_monic_left ((EuclideanDomain.mul_div_cancel' h2.ne_zero hA2D2).symm ▸ hD₂m)) fun p => by
      rw [hB₂c p, hcnt_div' hD₂m h2 hA2D2 p, hD₂c p]
      by_cases hp : p ∈ S
      · simp only [hp, ite_true]; dsimp only [v]; omega
      · left; simp [hp]
  -- Equivalence of `fourTupleNumerator = 0` with `r₁ (D₄/A₁) + r₂ (D₄/A₂) - r₃ (D₄/A₃) - r₄ (D₄/A₄) = 0`.
  have hD4eq : ∀ (r₁ r₂ r₃ r₄ : F[X]),
      fourTupleNumerator A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ = 0 →
      r₁ * (D₄ / A₁) + r₂ * (D₄ / A₂) - r₃ * (D₄ / A₃) - r₄ * (D₄ / A₄) = 0 := by
    intro r₁ r₂ r₃ r₄ hz
    apply mul_left_cancel₀ hprod_ne
    rw [mul_zero]
    have e1 := EuclideanDomain.mul_div_cancel' h1.ne_zero hd1
    have e2 := EuclideanDomain.mul_div_cancel' h2.ne_zero hd2
    have e3 := EuclideanDomain.mul_div_cancel' h3.ne_zero hd3
    have e4 := EuclideanDomain.mul_div_cancel' h4.ne_zero hd4
    unfold fourTupleNumerator at hz
    linear_combination (r₁ * A₂ * A₃ * A₄) * e1 + (r₂ * A₁ * A₃ * A₄) * e2 -
      (r₃ * A₁ * A₂ * A₄) * e3 - (r₄ * A₁ * A₂ * A₃) * e4 + D₄ * hz
  -- Now count `(r₁, r₂, r₃, r₄)` sequentially from `r₄` down to `r₁` using `card_V_dvd_sub_le`!
  let Sol : Finset (V F h₁ × V F h₂ × V F h₃ × V F h₄) :=
    Finset.univ.filter fun r =>
      fourTupleNumerator A₁ A₂ A₃ A₄ r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val = 0
  let S4 : Finset (V F h₄) := Finset.univ.filter fun r₄ => B₄ ∣ r₄.val
  let S3 (r₄ : V F h₄) : Finset (V F h₃) :=
    Finset.univ.filter fun r₃ => ∃ r₁ : V F h₁, ∃ r₂ : V F h₂, (r₁, r₂, r₃, r₄) ∈ Sol
  let S2 (r₄ : V F h₄) (r₃ : V F h₃) : Finset (V F h₂) :=
    Finset.univ.filter fun r₂ => ∃ r₁ : V F h₁, (r₁, r₂, r₃, r₄) ∈ Sol
  let S1 (r₄ : V F h₄) (r₃ : V F h₃) (r₂ : V F h₂) : Finset (V F h₁) :=
    Finset.univ.filter fun r₁ => (r₁, r₂, r₃, r₄) ∈ Sol
  have hS4_card : S4.card ≤ (Fintype.card F) ^ (h₄ - B₄.natDegree) := by
    simpa only [S4, sub_zero] using card_V_dvd_sub_le hB₄m.ne_zero 0 h₄
  have hS3_card : ∀ r₄, (S3 r₄).card ≤ (Fintype.card F) ^ (h₃ - B₃.natDegree) := by
    intro r₄
    by_cases hne : (S3 r₄).Nonempty
    · obtain ⟨r₃₀, hr₃₀⟩ := hne
      obtain ⟨r₁₀, r₂₀, hsol₀⟩ := (Finset.mem_filter.mp hr₃₀).2
      have heq₀ := hD4eq _ _ _ _ (Finset.mem_filter.mp hsol₀).2
      have hsub : S3 r₄ ⊆ (Finset.univ : Finset (V F h₃)).filter (fun r₃ => B₃ ∣ r₃.val - r₃₀.val) := by
        intro r₃ hr₃
        obtain ⟨r₁, r₂, hsol⟩ := (Finset.mem_filter.mp hr₃).2
        have heq := hD4eq _ _ _ _ (Finset.mem_filter.mp hsol).2
        have hdiff : (r₁.val - r₁₀.val) * (D₄ / A₁) + (r₂.val - r₂₀.val) * (D₄ / A₂) =
            (r₃.val - r₃₀.val) * (D₄ / A₃) := by linear_combination heq - heq₀
        -- Divide `hdiff` by `B₄` (since `D₄ = D₃ * B₄` and `A_k ∣ D₃` for `k = 1, 2, 3`).
        have hdivB4 : ∀ {B : F[X]}, B.Monic → B ∣ D₃ → D₄ / B = (D₃ / B) * B₄ := by
          intro B hBm hBD3
          apply mul_left_cancel₀ hBm.ne_zero
          rw [EuclideanDomain.mul_div_cancel' hBm.ne_zero (hBD3.trans ⟨B₄, hD₃_mul_B₄.symm⟩),
            ← mul_assoc, EuclideanDomain.mul_div_cancel' hBm.ne_zero hBD3, hD₃_mul_B₄]
        rw [hdivB4 h1 hA1D3, hdivB4 h2 hA2D3, hdivB4 h3 hA3D3] at hdiff
        have hdiff3 : (r₁.val - r₁₀.val) * (D₃ / A₁) + (r₂.val - r₂₀.val) * (D₃ / A₂) =
            (r₃.val - r₃₀.val) * (D₃ / A₃) := by
          apply mul_right_cancel₀ hB₄m.ne_zero; linear_combination hdiff
        have hB3_1 : B₃ ∣ D₃ / A₁ := by
          refine ⟨D₂ / A₁, ?_⟩
          apply mul_left_cancel₀ h1.ne_zero
          rw [EuclideanDomain.mul_div_cancel' h1.ne_zero hA1D3, mul_comm B₃, ← mul_assoc,
            EuclideanDomain.mul_div_cancel' h1.ne_zero hA1D2, hD₂_mul_B₃]
        have hB3_2 : B₃ ∣ D₃ / A₂ := by
          refine ⟨D₂ / A₂, ?_⟩
          apply mul_left_cancel₀ h2.ne_zero
          rw [EuclideanDomain.mul_div_cancel' h2.ne_zero hA2D3, mul_comm B₃, ← mul_assoc,
            EuclideanDomain.mul_div_cancel' h2.ne_zero hA2D2, hD₂_mul_B₃]
        have hB3dvd : B₃ ∣ (r₃.val - r₃₀.val) * (D₃ / A₃) := by
          rw [← hdiff3]
          exact dvd_add (dvd_mul_of_dvd_right hB3_1 _) (dvd_mul_of_dvd_right hB3_2 _)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcop3.dvd_of_dvd_mul_right hB3dvd⟩
      exact (Finset.card_le_card hsub).trans (card_V_dvd_sub_le hB₃m.ne_zero r₃₀.val h₃)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have hS2_card : ∀ r₄ r₃, (S2 r₄ r₃).card ≤ (Fintype.card F) ^ (h₂ - B₂.natDegree) := by
    intro r₄ r₃
    by_cases hne : (S2 r₄ r₃).Nonempty
    · obtain ⟨r₂₀, hr₂₀⟩ := hne
      obtain ⟨r₁₀, hsol₀⟩ := (Finset.mem_filter.mp hr₂₀).2
      have heq₀ := hD4eq _ _ _ _ (Finset.mem_filter.mp hsol₀).2
      have hsub : S2 r₄ r₃ ⊆ (Finset.univ : Finset (V F h₂)).filter (fun r₂ => B₂ ∣ r₂.val - r₂₀.val) := by
        intro r₂ hr₂
        obtain ⟨r₁, hsol⟩ := (Finset.mem_filter.mp hr₂).2
        have heq := hD4eq _ _ _ _ (Finset.mem_filter.mp hsol).2
        have hdiff : (r₁.val - r₁₀.val) * (D₄ / A₁) + (r₂.val - r₂₀.val) * (D₄ / A₂) = 0 := by
          linear_combination heq - heq₀
        have hdiv34 : ∀ {B : F[X]}, B.Monic → B ∣ D₂ → D₄ / B = (D₂ / B) * (B₃ * B₄) := by
          intro B hBm hBD2
          have h23 : D₂ ∣ D₃ := ⟨B₃, hD₂_mul_B₃.symm⟩
          have h34 : D₃ ∣ D₄ := ⟨B₄, hD₃_mul_B₄.symm⟩
          apply mul_left_cancel₀ hBm.ne_zero
          rw [EuclideanDomain.mul_div_cancel' hBm.ne_zero (hBD2.trans (h23.trans h34)),
            ← mul_assoc, EuclideanDomain.mul_div_cancel' hBm.ne_zero hBD2, ← mul_assoc,
            hD₂_mul_B₃, hD₃_mul_B₄]
        rw [hdiv34 h1 hA1D2, hdiv34 h2 hA2D2] at hdiff
        have hdiff2 : (r₁.val - r₁₀.val) * (D₂ / A₁) + (r₂.val - r₂₀.val) * (D₂ / A₂) = 0 := by
          apply mul_right_cancel₀ (hB₃m.mul hB₄m).ne_zero; linear_combination hdiff
        have hD2A1 : D₂ / A₁ = B₂ := by
          apply mul_left_cancel₀ h1.ne_zero
          rw [EuclideanDomain.mul_div_cancel' h1.ne_zero hA1D2]; exact hD₁_mul_B₂.symm
        have hB2dvd : B₂ ∣ (r₂.val - r₂₀.val) * (D₂ / A₂) := by
          refine ⟨-(r₁.val - r₁₀.val), ?_⟩
          rw [← hD2A1]; linear_combination hdiff2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcop2.dvd_of_dvd_mul_right hB2dvd⟩
      exact (Finset.card_le_card hsub).trans (card_V_dvd_sub_le hB₂m.ne_zero r₂₀.val h₂)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have hS1_card : ∀ r₄ r₃ r₂, (S1 r₄ r₃ r₂).card ≤ (Fintype.card F) ^ (h₁ - B₁.natDegree) := by
    intro r₄ r₃ r₂
    by_cases hne : (S1 r₄ r₃ r₂).Nonempty
    · obtain ⟨r₁₀, hr₁₀⟩ := hne
      have heq₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁₀).2).2
      have hsub : S1 r₄ r₃ r₂ ⊆ (Finset.univ : Finset (V F h₁)).filter (fun r₁ => B₁ ∣ r₁.val - r₁₀.val) := by
        intro r₁ hr₁
        have heq := (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).2).2
        have h234 : A₂ * A₃ * A₄ ≠ 0 := mul_ne_zero (mul_ne_zero h2.ne_zero h3.ne_zero) h4.ne_zero
        have hr1eq : r₁.val = r₁₀.val := by
          apply mul_right_cancel₀ h234
          unfold fourTupleNumerator at heq heq₀
          linear_combination heq - heq₀
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hr1eq, sub_self]; exact dvd_zero _⟩
      exact (Finset.card_le_card hsub).trans (card_V_dvd_sub_le h1.ne_zero r₁₀.val h₁)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  -- Every `(r₁, r₂, r₃, r₄) ∈ Sol` satisfies `r₄ ∈ S4`!
  have hSol_in_S4 : ∀ r ∈ Sol, r.2.2.2 ∈ S4 := by
    intro r hr
    have heq := hD4eq _ _ _ _ (Finset.mem_filter.mp hr).2
    have hB4_div : ∀ {B : F[X]}, B.Monic → B ∣ D₃ → B₄ ∣ D₄ / B := by
      intro B hBm hBD3
      refine ⟨D₃ / B, ?_⟩
      apply mul_left_cancel₀ hBm.ne_zero
      rw [EuclideanDomain.mul_div_cancel' hBm.ne_zero (hBD3.trans ⟨B₄, hD₃_mul_B₄.symm⟩),
        mul_comm B₄, ← mul_assoc, EuclideanDomain.mul_div_cancel' hBm.ne_zero hBD3, hD₃_mul_B₄]
    have hB4dvd : B₄ ∣ r.2.2.2.val * (D₄ / A₄) := by
      have hEq : r.2.2.2.val * (D₄ / A₄) =
          r.1.val * (D₄ / A₁) + r.2.1.val * (D₄ / A₂) - r.2.2.1.val * (D₄ / A₃) := by
        linear_combination -heq
      rw [hEq]
      exact dvd_sub (dvd_add (dvd_mul_of_dvd_right (hB4_div h1 hA1D3) _)
        (dvd_mul_of_dvd_right (hB4_div h2 hA2D3) _))
        (dvd_mul_of_dvd_right (hB4_div h3 hA3D3) _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcop4.dvd_of_dvd_mul_right hB4dvd⟩
  -- Assemble the nested-fiber count.
  let Nested :=
    S4.sigma fun r₄ => (S3 r₄).sigma fun r₃ => (S2 r₄ r₃).sigma fun r₂ => S1 r₄ r₃ r₂
  have hSol_le : Sol.card ≤ Nested.card := by
    refine Finset.card_le_card_of_injOn
      (fun r => ⟨r.2.2.2, ⟨r.2.2.1, ⟨r.2.1, r.1⟩⟩⟩)
      (fun r hr => Finset.mem_sigma.mpr ⟨hSol_in_S4 r hr,
        Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r.1, r.2.1, hr⟩⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r.1, hr⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩⟩⟩)
      (fun r₁ _ r₂ _ hEq => by
        rcases r₁ with ⟨a1, b1, c1, d1⟩
        rcases r₂ with ⟨a2, b2, c2, d2⟩
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hEq
        rfl)
  rw [← hdegB1, ← hdegB2, ← hdegB3, ← hdegB4]
  calc
    Sol.card ≤ Nested.card := hSol_le
    _ = ∑ r₄ ∈ S4, ∑ r₃ ∈ S3 r₄, ∑ r₂ ∈ S2 r₄ r₃, (S1 r₄ r₃ r₂).card := by
        simp only [Nested, Finset.card_sigma]
    _ ≤ ∑ _r₄ ∈ S4, ∑ _r₃ ∈ S3 _r₄, ∑ _r₂ ∈ S2 _r₄ _r₃, (Fintype.card F) ^ (h₁ - B₁.natDegree) :=
        Finset.sum_le_sum fun r₄ _ => Finset.sum_le_sum fun r₃ _ =>
          Finset.sum_le_sum fun r₂ _ => hS1_card r₄ r₃ r₂
    _ ≤ ∑ r₄ ∈ S4, ∑ _r₃ ∈ S3 r₄,
          (Fintype.card F) ^ (h₂ - B₂.natDegree) * (Fintype.card F) ^ (h₁ - B₁.natDegree) :=
        Finset.sum_le_sum fun r₄ _ => Finset.sum_le_sum fun r₃ _ => by
          simpa [Finset.sum_const] using Nat.mul_le_mul_right _ (hS2_card r₄ r₃)
    _ ≤ ∑ _r₄ ∈ S4,
          (Fintype.card F) ^ (h₃ - B₃.natDegree) *
            ((Fintype.card F) ^ (h₂ - B₂.natDegree) * (Fintype.card F) ^ (h₁ - B₁.natDegree)) :=
        Finset.sum_le_sum fun r₄ _ => by
          simpa [Finset.sum_const] using Nat.mul_le_mul_right _ (hS3_card r₄)
    _ ≤ (Fintype.card F) ^ (h₄ - B₄.natDegree) *
          ((Fintype.card F) ^ (h₃ - B₃.natDegree) *
            ((Fintype.card F) ^ (h₂ - B₂.natDegree) * (Fintype.card F) ^ (h₁ - B₁.natDegree))) := by
        simpa [Finset.sum_const] using Nat.mul_le_mul_right _ hS4_card
    _ = (Fintype.card F) ^ ((h₁ - B₁.natDegree) + (h₂ - B₂.natDegree) +
          (h₃ - B₃.natDegree) + (h₄ - B₄.natDegree)) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega

lemma nat_balanced_four_exp {a H e₁ e₂ e₃ e₄ dD b₁ b₂ b₃ b₄ : ℕ}
    (hDsum : b₁ + b₂ + b₃ + b₄ = dD)
    (hfwd : (b₁ - (H - e₁)) + (b₂ - (H - e₂)) + (b₃ - (H - e₃)) + (b₄ - (H - e₄)) ≤ 2 * (a - H))
    (hHa : H ≤ a) (he1 : e₁ < H) (he2 : e₂ < H) (he3 : e₃ < H) (he4 : e₄ < H) :
    ((H - e₁) - b₁) + ((H - e₂) - b₂) + ((H - e₃) - b₃) + ((H - e₄) - b₄) ≤
      2 * (a + H) - (e₁ + e₂ + e₃ + e₄) - dD := by omega

lemma nat_balanced_four_excess {a H e₁ e₂ e₃ e₄ b₁ b₂ b₃ b₄ b'₁ b'₂ b'₃ b'₄ : ℕ}
    (hHa : H ≤ a) (he1 : e₁ < H) (he2 : e₂ < H) (he3 : e₃ < H) (he4 : e₄ < H)
    (hp1 : b₁ + b'₁ ≤ a - e₁) (hp2 : b₂ + b'₂ ≤ a - e₂)
    (hp3 : b₃ + b'₃ ≤ a - e₃) (hp4 : b₄ + b'₄ ≤ a - e₄) :
    ((b₁ - (H - e₁)) + (b₂ - (H - e₂)) + (b₃ - (H - e₃)) + (b₄ - (H - e₄))) +
    ((b'₁ - (H - e₁)) + (b'₂ - (H - e₂)) + (b'₃ - (H - e₃)) + (b'₄ - (H - e₄))) ≤
      4 * (a - H) := by omega

/-- Balanced forward/reverse solution count for a reduced monic 4-tuple `(A₁, A₂, A₃, A₄)`:
using `reduced_fourTuple_max_attained_twice`, at least one of the forward order `(1, 2, 3, 4)`
or the reverse order `(4, 3, 2, 1)` gives solution count
`≤ q^(2(a + H) - (e₁ + e₂ + e₃ + e₄) - deg D)`. -/
theorem card_reduced_fourTuple_balanced_le [Fintype F] {a H : ℕ} (hHa : H ≤ a)
    {e₁ e₂ e₃ e₄ dD : ℕ} (he1 : e₁ < H) (he2 : e₂ < H) (he3 : e₃ < H) (he4 : e₄ < H)
    {A₁ A₂ A₃ A₄ : F[X]}
    (h1 : A₁.Monic) (h2 : A₂.Monic) (h3 : A₃.Monic) (h4 : A₄.Monic)
    (hd1 : A₁.natDegree = a - e₁) (hd2 : A₂.natDegree = a - e₂)
    (hd3 : A₃.natDegree = a - e₃) (hd4 : A₄.natDegree = a - e₄)
    (hDdeg : (monicLcm4 A₁ A₂ A₃ A₄).natDegree = dD) :
    ((Finset.univ : Finset (V F (H - e₁) × V F (H - e₂) × V F (H - e₃) × V F (H - e₄))).filter
      (fun r => IsCoprime A₁ r.1.val ∧ IsCoprime A₂ r.2.1.val ∧ IsCoprime A₃ r.2.2.1.val ∧
        IsCoprime A₄ r.2.2.2.val ∧
        fourTupleNumerator A₁ A₂ A₃ A₄ r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val = 0)).card ≤
      (Fintype.card F) ^ (2 * (a + H) - (e₁ + e₂ + e₃ + e₄) - dD) := by
  let Target := (Finset.univ : Finset (V F (H - e₁) × V F (H - e₂) × V F (H - e₃) × V F (H - e₄))).filter
    (fun r => IsCoprime A₁ r.1.val ∧ IsCoprime A₂ r.2.1.val ∧ IsCoprime A₃ r.2.2.1.val ∧
      IsCoprime A₄ r.2.2.2.val ∧
      fourTupleNumerator A₁ A₂ A₃ A₄ r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val = 0)
  by_cases hne : Target.Nonempty
  · obtain ⟨r₀, hr₀⟩ := hne
    obtain ⟨hc1, hc2, hc3, hc4, hz0⟩ := (Finset.mem_filter.mp hr₀).2
    have hprod_ne : A₁ * A₂ * A₃ * A₄ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero h1.ne_zero h2.ne_zero) h3.ne_zero) h4.ne_zero
    let S := AsymmetricRough.factorSet (A₁ * A₂ * A₃ * A₄)
    have hS : ∀ p ∈ S, p.Monic ∧ Irreducible p := fun p hp =>
      let h := (AsymmetricRough.mem_factorSet hprod_ne).mp hp; ⟨h.2.1, h.1⟩
    let v (B p : F[X]) := (normalizedFactors B).count p
    let b₁ := ∑ p ∈ S, v A₁ p * p.natDegree
    let b₂ := ∑ p ∈ S, (v A₂ p - v A₁ p) * p.natDegree
    let b₃ := ∑ p ∈ S, (v A₃ p - max (v A₁ p) (v A₂ p)) * p.natDegree
    let b₄ := ∑ p ∈ S, (v A₄ p - max (max (v A₁ p) (v A₂ p)) (v A₃ p)) * p.natDegree
    let b'₄ := ∑ p ∈ S, v A₄ p * p.natDegree
    let b'₃ := ∑ p ∈ S, (v A₃ p - v A₄ p) * p.natDegree
    let b'₂ := ∑ p ∈ S, (v A₂ p - max (v A₄ p) (v A₃ p)) * p.natDegree
    let b'₁ := ∑ p ∈ S, (v A₁ p - max (max (v A₄ p) (v A₃ p)) (v A₂ p)) * p.natDegree
    have hsub_A : ∀ {B : F[X]}, B.Monic → B ∣ A₁ * A₂ * A₃ * A₄ → AsymmetricRough.factorSet B ⊆ S :=
      fun hBm hBd p hp => Multiset.mem_toFinset.mpr (Multiset.mem_of_le
        ((dvd_iff_normalizedFactors_le_normalizedFactors hBm.ne_zero hprod_ne).mp hBd)
        (Multiset.mem_toFinset.mp hp))
    have ha1 : ∑ p ∈ S, v A₁ p * p.natDegree = a - e₁ :=
      (natDegree_eq_sum_count_mul_natDegree hS h1 (hsub_A h1 ⟨A₂ * A₃ * A₄, by ring⟩)).symm.trans hd1
    have ha2 : ∑ p ∈ S, v A₂ p * p.natDegree = a - e₂ :=
      (natDegree_eq_sum_count_mul_natDegree hS h2 (hsub_A h2 ⟨A₁ * A₃ * A₄, by ring⟩)).symm.trans hd2
    have ha3 : ∑ p ∈ S, v A₃ p * p.natDegree = a - e₃ :=
      (natDegree_eq_sum_count_mul_natDegree hS h3 (hsub_A h3 ⟨A₁ * A₂ * A₄, by ring⟩)).symm.trans hd3
    have ha4 : ∑ p ∈ S, v A₄ p * p.natDegree = a - e₄ :=
      (natDegree_eq_sum_count_mul_natDegree hS h4 (hsub_A h4 ⟨A₁ * A₂ * A₃, by ring⟩)).symm.trans hd4
    have hDsum : b₁ + b₂ + b₃ + b₄ = dD := by
      rw [← hDdeg]
      unfold monicLcm4
      rw [natDegree_prod_of_monic S _ (fun p hp => (hS p hp).1.pow _)]
      simp only [b₁, b₂, b₃, b₄, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(hS p hp).1.natDegree_pow]
      have hnat : v A₁ p + (v A₂ p - v A₁ p) + (v A₃ p - max (v A₁ p) (v A₂ p)) +
          (v A₄ p - max (max (v A₁ p) (v A₂ p)) (v A₃ p)) =
          max (max (v A₁ p) (v A₂ p)) (max (v A₃ p) (v A₄ p)) := by omega
      rw [← add_mul, ← add_mul, ← add_mul, hnat]
    have hDsum' : b'₄ + b'₃ + b'₂ + b'₁ = dD := by
      rw [← hDdeg]
      unfold monicLcm4
      rw [natDegree_prod_of_monic S _ (fun p hp => (hS p hp).1.pow _)]
      simp only [b'₁, b'₂, b'₃, b'₄, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(hS p hp).1.natDegree_pow]
      have hnat : v A₄ p + (v A₃ p - v A₄ p) + (v A₂ p - max (v A₄ p) (v A₃ p)) +
          (v A₁ p - max (max (v A₄ p) (v A₃ p)) (v A₂ p)) =
          max (max (v A₁ p) (v A₂ p)) (max (v A₃ p) (v A₄ p)) := by omega
      rw [← add_mul, ← add_mul, ← add_mul, hnat]
    have hpair1 : b₁ + b'₁ ≤ a - e₁ := by
      rw [← ha1]; simp only [b₁, b'₁, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      have ht := reduced_fourTuple_max_attained_twice h1 h2 h3 h4 hc1 hc2 hc3 hc4 hz0 p
      dsimp only at ht
      rw [← add_mul]; refine Nat.mul_le_mul_right _ ?_; dsimp only [v]; omega
    have hpair2 : b₂ + b'₂ ≤ a - e₂ := by
      rw [← ha2]; simp only [b₂, b'₂, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      have ht := reduced_fourTuple_max_attained_twice h1 h2 h3 h4 hc1 hc2 hc3 hc4 hz0 p
      dsimp only at ht
      rw [← add_mul]; refine Nat.mul_le_mul_right _ ?_; dsimp only [v]; omega
    have hpair3 : b₃ + b'₃ ≤ a - e₃ := by
      rw [← ha3]; simp only [b₃, b'₃, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      have ht := reduced_fourTuple_max_attained_twice h1 h2 h3 h4 hc1 hc2 hc3 hc4 hz0 p
      dsimp only at ht
      rw [← add_mul]; refine Nat.mul_le_mul_right _ ?_; dsimp only [v]; omega
    have hpair4 : b₄ + b'₄ ≤ a - e₄ := by
      rw [← ha4]; simp only [b₄, b'₄, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      have ht := reduced_fourTuple_max_attained_twice h1 h2 h3 h4 hc1 hc2 hc3 hc4 hz0 p
      dsimp only at ht
      rw [← add_mul]; refine Nat.mul_le_mul_right _ ?_; dsimp only [v]; omega
    have hexcess :
        ((b₁ - (H - e₁)) + (b₂ - (H - e₂)) + (b₃ - (H - e₃)) + (b₄ - (H - e₄))) +
        ((b'₁ - (H - e₁)) + (b'₂ - (H - e₂)) + (b'₃ - (H - e₃)) + (b'₄ - (H - e₄))) ≤
          4 * (a - H) :=
      nat_balanced_four_excess hHa he1 he2 he3 he4 hpair1 hpair2 hpair3 hpair4
    by_cases hfwd :
        (b₁ - (H - e₁)) + (b₂ - (H - e₂)) + (b₃ - (H - e₃)) + (b₄ - (H - e₄)) ≤ 2 * (a - H)
    · have hsub : Target ⊆ (Finset.univ : Finset (V F (H - e₁) × V F (H - e₂) × V F (H - e₃) × V F (H - e₄))).filter
          (fun r => fourTupleNumerator A₁ A₂ A₃ A₄ r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val = 0) :=
        fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.2.2.2.2⟩
      have hord := card_reduced_fourTuple_order_le h1 h2 h3 h4 (H - e₁) (H - e₂) (H - e₃) (H - e₄)
      have hexp : ((H - e₁) - b₁) + ((H - e₂) - b₂) + ((H - e₃) - b₃) + ((H - e₄) - b₄) ≤
          2 * (a + H) - (e₁ + e₂ + e₃ + e₄) - dD :=
        nat_balanced_four_exp hDsum hfwd hHa he1 he2 he3 he4
      exact (Finset.card_le_card hsub).trans (hord.trans (Nat.pow_le_pow_right (Fintype.card_pos (α := F)) hexp))
    · have hrev :
          (b'₁ - (H - e₁)) + (b'₂ - (H - e₂)) + (b'₃ - (H - e₃)) + (b'₄ - (H - e₄)) ≤ 2 * (a - H) := by
        exact Nat.le_of_not_lt fun hlt => hfwd (Nat.le_of_not_lt fun hlt' => by
          have : 4 * (a - H) < ((b₁ - (H - e₁)) + (b₂ - (H - e₂)) + (b₃ - (H - e₃)) + (b₄ - (H - e₄))) +
              ((b'₁ - (H - e₁)) + (b'₂ - (H - e₂)) + (b'₃ - (H - e₃)) + (b'₄ - (H - e₄))) := by
            have := Nat.add_lt_add hlt' hlt; omega
          exact not_lt_of_ge hexcess this)
      have hS_rev : AsymmetricRough.factorSet (A₄ * A₃ * A₂ * A₁) = S := by
        congr 1; ring
      have hcard_rev : Target.card ≤
          ((Finset.univ : Finset (V F (H - e₄) × V F (H - e₃) × V F (H - e₂) × V F (H - e₁))).filter
            (fun r => fourTupleNumerator A₄ A₃ A₂ A₁ r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val = 0)).card := by
        refine Finset.card_le_card_of_injOn (fun r => (r.2.2.2, r.2.2.1, r.2.1, r.1))
          (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hz := (Finset.mem_filter.mp hr).2.2.2.2.2
            unfold fourTupleNumerator at hz ⊢
            linear_combination -hz⟩)
          (fun r₁ _ r₂ _ hEq => by
            rcases r₁ with ⟨a1, b1, c1, d1⟩; rcases r₂ with ⟨a2, b2, c2, d2⟩
            simp only [Prod.mk.injEq] at hEq
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hEq; rfl)
      have hord := card_reduced_fourTuple_order_le h4 h3 h2 h1 (H - e₄) (H - e₃) (H - e₂) (H - e₁)
      rw [hS_rev] at hord
      have hexp_ord := nat_balanced_four_exp (dD := dD) (b₁ := b'₁) (b₂ := b'₂) (b₃ := b'₃) (b₄ := b'₄)
        (by rw [← hDsum']; ring) hrev hHa he1 he2 he3 he4
      have hexp : ((H - e₄) - b'₄) + ((H - e₃) - b'₃) + ((H - e₂) - b'₂) + ((H - e₁) - b'₁) ≤
          2 * (a + H) - (e₁ + e₂ + e₃ + e₄) - dD := by
        calc
          ((H - e₄) - b'₄) + ((H - e₃) - b'₃) + ((H - e₂) - b'₂) + ((H - e₁) - b'₁)
            = ((H - e₁) - b'₁) + ((H - e₂) - b'₂) + ((H - e₃) - b'₃) + ((H - e₄) - b'₄) := by ring
          _ ≤ 2 * (a + H) - (e₁ + e₂ + e₃ + e₄) - dD := hexp_ord
      exact hcard_rev.trans (hord.trans (Nat.pow_le_pow_right (Fintype.card_pos (α := F)) hexp))
  · change Target.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-- **Unconditional Diagonal (`fourTupleNumerator = 0`) 4-Tuple Counting Theorem**:
For EVERY `0 < H`, `H ≤ a`, and ANY upper bound `Mdiv` on `(monicDivisors D).card` for monic `D`
of degree `≤ 2 * a`, the number of 4-tuples `(x₁, x₂, x₃, x₄) ∈ (M F a × V F H)^4` with
`x_ν.2 ≠ 0` and `fourTupleNumerator = 0` is at most
`H ^ 4 * (2 * a + 1) * Mdiv ^ 4 * q ^ (2 * (a + H))`! -/
theorem card_fourTupleNumerator_zero_le [Fintype F] {a H Mdiv : ℕ}
    (_hH : 0 < H) (hHa : H ≤ a)
    (hMdiv : ∀ D : F[X], D.Monic → D.natDegree ≤ 2 * a → (monicDivisors D).card ≤ Mdiv) :
    ((Finset.univ : Finset ((M F a × V F H) × (M F a × V F H) × (M F a × V F H) × (M F a × V F H))).filter
      (fun t => t.1.2 ≠ 0 ∧ t.2.1.2 ≠ 0 ∧ t.2.2.1.2 ≠ 0 ∧ t.2.2.2.2 ≠ 0 ∧
        fourTupleNumerator t.1.1.val t.2.1.1.val t.2.2.1.1.val t.2.2.2.1.val
          t.1.2.val t.2.1.2.val t.2.2.1.2.val t.2.2.2.2.val = 0)).card ≤
      H ^ 4 * (2 * a + 1) * Mdiv ^ 4 * (Fintype.card F) ^ (2 * (a + H)) := by
  let q := Fintype.card F
  let DiagSet :=
    (Finset.univ : Finset ((M F a × V F H) × (M F a × V F H) × (M F a × V F H) × (M F a × V F H))).filter
      (fun t => t.1.2 ≠ 0 ∧ t.2.1.2 ≠ 0 ∧ t.2.2.1.2 ≠ 0 ∧ t.2.2.2.2 ≠ 0 ∧
        fourTupleNumerator t.1.1.val t.2.1.1.val t.2.2.1.1.val t.2.2.2.1.val
          t.1.2.val t.2.1.2.val t.2.2.1.2.val t.2.2.2.2.val = 0)
  -- For each `t ∈ DiagSet`, extract `G_ν = normalize (gcd A_ν r_ν)` of degree `e_ν < H`,
  -- reduced `Ā_ν = A_ν / G_ν`, `r̄_ν = r_ν / G_ν`, and `D = monicLcm4 Ā₁ Ā₂ Ā₃ Ā₄`.
  -- Group by `(e₁, e₂, e₃, e₄) ∈ (Fin H)^4` and `d̃ ∈ Fin (2*a + 1)`.
  let gOf (x : M F a × V F H) : F[X] := normalize (EuclideanDomain.gcd x.1.val x.2.val)
  let redA (x : M F a × V F H) : F[X] := x.1.val / gOf x
  let redR (x : M F a × V F H) : F[X] := x.2.val / gOf x
  have hg_props : ∀ (x : M F a × V F H), x.2 ≠ 0 →
      (gOf x).Monic ∧ (gOf x).natDegree < H ∧ gOf x ∣ x.1.val ∧ gOf x ∣ x.2.val ∧
      (redA x).Monic ∧ (redA x).natDegree = a - (gOf x).natDegree ∧
      redR x ∈ V F (H - (gOf x).natDegree) ∧ IsCoprime (redA x) (redR x) := by
    intro x hx
    have hx0 : x.2.val ≠ 0 := fun h => hx (Subtype.ext h)
    have hgcd_ne : EuclideanDomain.gcd x.1.val x.2.val ≠ 0 := fun hz =>
      x.1.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
    have hgm : (gOf x).Monic := Polynomial.monic_normalize hgcd_ne
    have hassoc : Associated (gOf x) (EuclideanDomain.gcd x.1.val x.2.val) := normalize_associated _
    have hg1 : gOf x ∣ x.1.val := hassoc.dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
    have hg2 : gOf x ∣ x.2.val := hassoc.dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
    have hglt : (gOf x).natDegree < H := by
      have h1 := natDegree_le_of_dvd hg2 hx0
      have h2 : x.2.val.natDegree < H := by
        have h := Polynomial.mem_degreeLT.mp x.2.2
        rwa [degree_eq_natDegree hx0, Nat.cast_lt] at h
      omega
    have hAm : (redA x).Monic := hgm.of_mul_monic_left
      ((EuclideanDomain.mul_div_cancel' hgm.ne_zero hg1).symm ▸ x.1.2.1)
    have hAd : (redA x).natDegree = a - (gOf x).natDegree := by
      have h := congrArg Polynomial.natDegree (EuclideanDomain.mul_div_cancel' hgm.ne_zero hg1)
      rw [hgm.natDegree_mul hAm, x.1.2.2] at h; omega
    have hRmem : redR x ∈ V F (H - (gOf x).natDegree) := Polynomial.mem_degreeLT.mpr (by
      have hmul := EuclideanDomain.mul_div_cancel' hgm.ne_zero hg2
      change gOf x * redR x = x.2.val at hmul
      have hrne : redR x ≠ 0 := fun hz => by rw [hz, mul_zero] at hmul; exact hx0 hmul.symm
      have hdeg := congrArg Polynomial.natDegree hmul
      rw [natDegree_mul hgm.ne_zero hrne] at hdeg
      have hxlt : x.2.val.natDegree < H := by
        have h := Polynomial.mem_degreeLT.mp x.2.2
        rwa [degree_eq_natDegree hx0, Nat.cast_lt] at h
      rw [degree_eq_natDegree hrne, Nat.cast_lt]; omega)
    have hcop : IsCoprime (redA x) (redR x) := by
      let u := EuclideanDomain.gcdA x.1.val x.2.val
      let v := EuclideanDomain.gcdB x.1.val x.2.val
      have huv : EuclideanDomain.gcd x.1.val x.2.val = x.1.val * u + x.2.val * v :=
        EuclideanDomain.gcd_eq_gcd_ab x.1.val x.2.val
      obtain ⟨w, hw⟩ := hassoc.symm
      obtain ⟨c, hcU, hc⟩ := Polynomial.isUnit_iff.mp w.isUnit
      have hgc : EuclideanDomain.gcd x.1.val x.2.val * C c = gOf x := by simpa [hc] using hw
      refine ⟨u * C c, v * C c, ?_⟩
      apply mul_left_cancel₀ hgm.ne_zero
      have h1 := EuclideanDomain.mul_div_cancel' hgm.ne_zero hg1
      have h2 := EuclideanDomain.mul_div_cancel' hgm.ne_zero hg2
      change gOf x * redA x = x.1.val at h1
      change gOf x * redR x = x.2.val at h2
      linear_combination u * C c * h1 + v * C c * h2 - C c * huv + hgc
    exact ⟨hgm, hglt, hg1, hg2, hAm, hAd, hRmem, hcop⟩
  -- For every `t ∈ DiagSet`, `deg (monicLcm4 Ā₁ Ā₂ Ā₃ Ā₄) ≤ 2 * a` and the reduced 4-tuple has `𝒩 = 0`.
  have hdiag_lcm : ∀ t ∈ DiagSet,
      let A₁ := redA t.1; let A₂ := redA t.2.1; let A₃ := redA t.2.2.1; let A₄ := redA t.2.2.2
      let D := monicLcm4 A₁ A₂ A₃ A₄
      fourTupleNumerator A₁ A₂ A₃ A₄ (redR t.1) (redR t.2.1) (redR t.2.2.1) (redR t.2.2.2) = 0 ∧
      D.Monic ∧ 2 * D.natDegree + ((gOf t.1).natDegree + (gOf t.2.1).natDegree +
        (gOf t.2.2.1).natDegree + (gOf t.2.2.2).natDegree) ≤ 4 * a := by
    intro t ht
    obtain ⟨hn1, hn2, hn3, hn4, hz⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨hg1m, _, hg1A, hg1r, hA1m, hA1d, _, hcop1⟩ := hg_props t.1 hn1
    obtain ⟨hg2m, _, hg2A, hg2r, hA2m, hA2d, _, hcop2⟩ := hg_props t.2.1 hn2
    obtain ⟨hg3m, _, hg3A, hg3r, hA3m, hA3d, _, hcop3⟩ := hg_props t.2.2.1 hn3
    obtain ⟨hg4m, _, hg4A, hg4r, hA4m, hA4d, _, hcop4⟩ := hg_props t.2.2.2 hn4
    have hred0 : fourTupleNumerator (redA t.1) (redA t.2.1) (redA t.2.2.1) (redA t.2.2.2)
        (redR t.1) (redR t.2.1) (redR t.2.2.1) (redR t.2.2.2) = 0 := by
      have hgprod_ne : gOf t.1 * gOf t.2.1 * gOf t.2.2.1 * gOf t.2.2.2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hg1m.ne_zero hg2m.ne_zero) hg3m.ne_zero) hg4m.ne_zero
      apply mul_left_cancel₀ hgprod_ne
      rw [mul_zero]
      have eA1 := EuclideanDomain.mul_div_cancel' hg1m.ne_zero hg1A
      have er1 := EuclideanDomain.mul_div_cancel' hg1m.ne_zero hg1r
      have eA2 := EuclideanDomain.mul_div_cancel' hg2m.ne_zero hg2A
      have er2 := EuclideanDomain.mul_div_cancel' hg2m.ne_zero hg2r
      have eA3 := EuclideanDomain.mul_div_cancel' hg3m.ne_zero hg3A
      have er3 := EuclideanDomain.mul_div_cancel' hg3m.ne_zero hg3r
      have eA4 := EuclideanDomain.mul_div_cancel' hg4m.ne_zero hg4A
      have er4 := EuclideanDomain.mul_div_cancel' hg4m.ne_zero hg4r
      have hEq :
          (gOf t.1 * gOf t.2.1 * gOf t.2.2.1 * gOf t.2.2.2) *
            fourTupleNumerator (redA t.1) (redA t.2.1) (redA t.2.2.1) (redA t.2.2.2)
              (redR t.1) (redR t.2.1) (redR t.2.2.1) (redR t.2.2.2) =
          fourTupleNumerator t.1.1.val t.2.1.1.val t.2.2.1.1.val t.2.2.2.1.val
            t.1.2.val t.2.1.2.val t.2.2.1.2.val t.2.2.2.2.val := by
        unfold fourTupleNumerator
        calc
          _ = (gOf t.1 * redR t.1) * (gOf t.2.1 * redA t.2.1) * (gOf t.2.2.1 * redA t.2.2.1) * (gOf t.2.2.2 * redA t.2.2.2) +
              (gOf t.2.1 * redR t.2.1) * (gOf t.1 * redA t.1) * (gOf t.2.2.1 * redA t.2.2.1) * (gOf t.2.2.2 * redA t.2.2.2) -
              (gOf t.2.2.1 * redR t.2.2.1) * (gOf t.1 * redA t.1) * (gOf t.2.1 * redA t.2.1) * (gOf t.2.2.2 * redA t.2.2.2) -
              (gOf t.2.2.2 * redR t.2.2.2) * (gOf t.1 * redA t.1) * (gOf t.2.1 * redA t.2.1) * (gOf t.2.2.1 * redA t.2.2.1) := by ring
          _ = _ := by rw [eA1, er1, eA2, er2, eA3, er3, eA4, er4]
      rw [hEq, hz]
    obtain ⟨hDm, hDc, _, _, _, _⟩ := monicLcm4_props hA1m hA2m hA3m hA4m
    have hDdeg : 2 * (monicLcm4 (redA t.1) (redA t.2.1) (redA t.2.2.1) (redA t.2.2.2)).natDegree +
        ((gOf t.1).natDegree + (gOf t.2.1).natDegree +
          (gOf t.2.2.1).natDegree + (gOf t.2.2.2).natDegree) ≤ 4 * a := by
      let S := AsymmetricRough.factorSet (redA t.1 * redA t.2.1 * redA t.2.2.1 * redA t.2.2.2)
      have hprod_ne : redA t.1 * redA t.2.1 * redA t.2.2.1 * redA t.2.2.2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hA1m.ne_zero hA2m.ne_zero) hA3m.ne_zero) hA4m.ne_zero
      have hS : ∀ p ∈ S, p.Monic ∧ Irreducible p := fun p hp =>
        let h := (AsymmetricRough.mem_factorSet hprod_ne).mp hp; ⟨h.2.1, h.1⟩
      have hD_eq : (monicLcm4 (redA t.1) (redA t.2.1) (redA t.2.2.1) (redA t.2.2.2)).natDegree =
          ∑ p ∈ S, (normalizedFactors (monicLcm4 (redA t.1) (redA t.2.1) (redA t.2.2.1) (redA t.2.2.2))).count p * p.natDegree := by
        conv_lhs => unfold monicLcm4
        rw [natDegree_prod_of_monic S _ (fun p hp => (hS p hp).1.pow _)]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(hS p hp).1.natDegree_pow, ← hDc p]
      have h2D : 2 * (monicLcm4 (redA t.1) (redA t.2.1) (redA t.2.2.1) (redA t.2.2.2)).natDegree ≤
          (redA t.1 * redA t.2.1 * redA t.2.2.1 * redA t.2.2.2).natDegree := by
        have hPdeg := natDegree_eq_sum_count_mul_natDegree hS
          (((hA1m.mul hA2m).mul hA3m).mul hA4m) (Subset.refl S)
        rw [hD_eq, hPdeg, Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        have htwice := reduced_fourTuple_max_attained_twice hA1m hA2m hA3m hA4m
          hcop1 hcop2 hcop3 hcop4 hred0 p
        have hmul_cnt : (normalizedFactors (redA t.1 * redA t.2.1 * redA t.2.2.1 * redA t.2.2.2)).count p =
            (normalizedFactors (redA t.1)).count p + (normalizedFactors (redA t.2.1)).count p +
            (normalizedFactors (redA t.2.2.1)).count p + (normalizedFactors (redA t.2.2.2)).count p := by
          rw [normalizedFactors_mul (mul_ne_zero (mul_ne_zero hA1m.ne_zero hA2m.ne_zero) hA3m.ne_zero) hA4m.ne_zero,
            normalizedFactors_mul (mul_ne_zero hA1m.ne_zero hA2m.ne_zero) hA3m.ne_zero,
            normalizedFactors_mul hA1m.ne_zero hA2m.ne_zero]
          simp only [Multiset.count_add]
        rw [hDc p, hmul_cnt, ← mul_assoc]
        refine Nat.mul_le_mul_right _ ?_
        dsimp only at htwice
        omega
      have hP_le : (redA t.1 * redA t.2.1 * redA t.2.2.1 * redA t.2.2.2).natDegree +
          ((gOf t.1).natDegree + (gOf t.2.1).natDegree +
            (gOf t.2.2.1).natDegree + (gOf t.2.2.2).natDegree) = 4 * a := by
        have hg1 := (hg_props t.1 hn1).2.1
        have hg2 := (hg_props t.2.1 hn2).2.1
        have hg3 := (hg_props t.2.2.1 hn3).2.1
        have hg4 := (hg_props t.2.2.2 hn4).2.1
        rw [((hA1m.mul hA2m).mul hA3m).natDegree_mul hA4m,
          (hA1m.mul hA2m).natDegree_mul hA3m, hA1m.natDegree_mul hA2m,
          hA1d, hA2d, hA3d, hA4d]
        omega
      omega
    exact ⟨hred0, hDm, hDdeg⟩
  -- Partition `DiagSet` by `(e₁, e₂, e₃, e₄) ∈ (Fin H)^4` and `dD ∈ Fin (2 * a + 1)`.
  let Bucket (e : Fin H × Fin H × Fin H × Fin H) (dD : Fin (2 * a + 1)) :=
    DiagSet.filter fun t =>
      (gOf t.1).natDegree = e.1.val ∧ (gOf t.2.1).natDegree = e.2.1.val ∧
      (gOf t.2.2.1).natDegree = e.2.2.1.val ∧ (gOf t.2.2.2).natDegree = e.2.2.2.val ∧
      (monicLcm4 (redA t.1) (redA t.2.1) (redA t.2.2.1) (redA t.2.2.2)).natDegree = dD.val
  have hDiagPart : DiagSet.card =
      ∑ p : (Fin H × Fin H × Fin H × Fin H) × Fin (2 * a + 1), (Bucket p.1 p.2).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext t
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Bucket, Finset.mem_filter]
      constructor
      · intro ht
        obtain ⟨hn1, hn2, hn3, hn4, _⟩ := (Finset.mem_filter.mp ht).2
        have h1 := (hg_props t.1 hn1).2.1
        have h2 := (hg_props t.2.1 hn2).2.1
        have h3 := (hg_props t.2.2.1 hn3).2.1
        have h4 := (hg_props t.2.2.2 hn4).2.1
        have hD : (monicLcm4 (redA t.1) (redA t.2.1) (redA t.2.2.1) (redA t.2.2.2)).natDegree ≤ 2 * a := by
          have h := (hdiag_lcm t ht).2.2; omega
        exact ⟨((⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩), ⟨_, Nat.lt_succ_of_le hD⟩),
          ht, rfl, rfl, rfl, rfl, rfl⟩
      · rintro ⟨_, ht, _⟩; exact ht
    · intro p₁ _ p₂ _ hne
      change Disjoint (Bucket p₁.1 p₁.2) (Bucket p₂.1 p₂.2)
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      obtain ⟨h1, h2, h3, h4, h5⟩ := (Finset.mem_filter.mp ht₁).2
      obtain ⟨h1', h2', h3', h4', h5'⟩ := (Finset.mem_filter.mp ht₂).2
      exact hne (Prod.ext (Prod.ext (Fin.ext (h1.symm.trans h1'))
        (Prod.ext (Fin.ext (h2.symm.trans h2'))
          (Prod.ext (Fin.ext (h3.symm.trans h3')) (Fin.ext (h4.symm.trans h4')))))
        (Fin.ext (h5.symm.trans h5')))
  -- Bound each bucket by `Mdiv ^ 4 * q ^ (2 * (a + H))`.
  have hBucket_le : ∀ (e : Fin H × Fin H × Fin H × Fin H) (dD : Fin (2 * a + 1)),
      (Bucket e dD).card ≤ Mdiv ^ 4 * q ^ (2 * (a + H)) := by
    intro ⟨e₁, e₂, e₃, e₄⟩ dD
    by_cases hgood : 2 * dD.val + (e₁.val + e₂.val + e₃.val + e₄.val) ≤ 4 * a
    swap
    · have hempty : Bucket (e₁, e₂, e₃, e₄) dD = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro t ht hdegs
        have h2d := (hdiag_lcm t ht).2.2
        rw [hdegs.1, hdegs.2.1, hdegs.2.2.1, hdegs.2.2.2.1, hdegs.2.2.2.2] at h2d
        exact hgood h2d
      rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    -- Each `t ∈ Bucket` is uniquely determined by `(G₁..G₄) ∈ M(e₁)×..×M(e₄)`, `D ∈ M(dD)`,
    -- `(Ā₁..Ā₄) ∈ (monicDivisors D)^4` with degrees `a - e_ν`, and reduced `(r̄₁..r̄₄)`.
    let DivTuple (D : M F dD.val) :=
      ((monicDivisors D.val).filter fun A => A.natDegree = a - e₁.val) ×ˢ
      ((monicDivisors D.val).filter fun A => A.natDegree = a - e₂.val) ×ˢ
      ((monicDivisors D.val).filter fun A => A.natDegree = a - e₃.val) ×ˢ
      ((monicDivisors D.val).filter fun A => A.natDegree = a - e₄.val)
    let RedRSet (A : F[X] × F[X] × F[X] × F[X]) :
        Finset (V F (H - e₁.val) × V F (H - e₂.val) × V F (H - e₃.val) × V F (H - e₄.val)) :=
      Finset.univ.filter fun r =>
        IsCoprime A.1 r.1.val ∧ IsCoprime A.2.1 r.2.1.val ∧
        IsCoprime A.2.2.1 r.2.2.1.val ∧ IsCoprime A.2.2.2 r.2.2.2.val ∧
        fourTupleNumerator A.1 A.2.1 A.2.2.1 A.2.2.2 r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val = 0
    -- Flat fiber partition: group `Bucket` by `(G, D)` and then by `A ∈ DivTuple D`.
    let GDFiber (GD : (M F e₁.val × M F e₂.val × M F e₃.val × M F e₄.val) × M F dD.val) :=
      (Bucket (e₁, e₂, e₃, e₄) dD).filter fun t =>
        gOf t.1 = GD.1.1.val ∧ gOf t.2.1 = GD.1.2.1.val ∧
        gOf t.2.2.1 = GD.1.2.2.1.val ∧ gOf t.2.2.2 = GD.1.2.2.2.val ∧
        monicLcm4 (redA t.1) (redA t.2.1) (redA t.2.2.1) (redA t.2.2.2) = GD.2.val
    let AFiber (GD : (M F e₁.val × M F e₂.val × M F e₃.val × M F e₄.val) × M F dD.val)
        (A : F[X] × F[X] × F[X] × F[X]) :=
      (GDFiber GD).filter fun t =>
        redA t.1 = A.1 ∧ redA t.2.1 = A.2.1 ∧ redA t.2.2.1 = A.2.2.1 ∧ redA t.2.2.2 = A.2.2.2
    have hBucket_eq_GD : (Bucket (e₁, e₂, e₃, e₄) dD).card =
        ∑ GD : (M F e₁.val × M F e₂.val × M F e₃.val × M F e₄.val) × M F dD.val, (GDFiber GD).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext t
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, GDFiber, Finset.mem_filter]
        constructor
        · intro ht
          have hDiag := (Finset.mem_filter.mp ht).1
          have hdegs := (Finset.mem_filter.mp ht).2
          have hns := (Finset.mem_filter.mp hDiag).2
          have hp1 := hg_props t.1 hns.1; have hp2 := hg_props t.2.1 hns.2.1
          have hp3 := hg_props t.2.2.1 hns.2.2.1; have hp4 := hg_props t.2.2.2 hns.2.2.2.1
          have hD := hdiag_lcm t hDiag
          exact ⟨((⟨gOf t.1, hp1.1, hdegs.1⟩, ⟨gOf t.2.1, hp2.1, hdegs.2.1⟩,
              ⟨gOf t.2.2.1, hp3.1, hdegs.2.2.1⟩, ⟨gOf t.2.2.2, hp4.1, hdegs.2.2.2.1⟩),
            ⟨monicLcm4 (redA t.1) (redA t.2.1) (redA t.2.2.1) (redA t.2.2.2), hD.2.1, hdegs.2.2.2.2⟩),
            ht, rfl, rfl, rfl, rfl, rfl⟩
        · rintro ⟨_, ht, _⟩; exact ht
      · intro GD₁ _ GD₂ _ hne
        change Disjoint (GDFiber GD₁) (GDFiber GD₂)
        rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        obtain ⟨h1, h2, h3, h4, h5⟩ := (Finset.mem_filter.mp ht₁).2
        obtain ⟨h1', h2', h3', h4', h5'⟩ := (Finset.mem_filter.mp ht₂).2
        exact hne (Prod.ext (Prod.ext (Subtype.ext (h1.symm.trans h1'))
          (Prod.ext (Subtype.ext (h2.symm.trans h2'))
            (Prod.ext (Subtype.ext (h3.symm.trans h3')) (Subtype.ext (h4.symm.trans h4')))))
          (Subtype.ext (h5.symm.trans h5')))
    have hGD_eq_A : ∀ GD : (M F e₁.val × M F e₂.val × M F e₃.val × M F e₄.val) × M F dD.val,
        (GDFiber GD).card =
          ∑ A ∈ (DivTuple GD.2).filter (fun A => monicLcm4 A.1 A.2.1 A.2.2.1 A.2.2.2 = GD.2.val),
            (AFiber GD A).card := by
      intro GD
      rw [← Finset.card_biUnion]
      · congr 1; ext t
        simp only [Finset.mem_biUnion, AFiber, Finset.mem_filter]
        constructor
        · intro htGD
          have htB := (Finset.mem_filter.mp htGD).1
          have hGeq := (Finset.mem_filter.mp htGD).2
          have hDiag := (Finset.mem_filter.mp htB).1
          have hdegs := (Finset.mem_filter.mp htB).2
          have hns := (Finset.mem_filter.mp hDiag).2
          have hp1 := hg_props t.1 hns.1; have hp2 := hg_props t.2.1 hns.2.1
          have hp3 := hg_props t.2.2.1 hns.2.2.1; have hp4 := hg_props t.2.2.2 hns.2.2.2.1
          obtain ⟨hDm, _, hd1, hd2, hd3, hd4⟩ := monicLcm4_props
            hp1.2.2.2.2.1 hp2.2.2.2.2.1 hp3.2.2.2.2.1 hp4.2.2.2.2.1
          rw [hGeq.2.2.2.2] at hDm hd1 hd2 hd3 hd4
          refine ⟨(redA t.1, redA t.2.1, redA t.2.2.1, redA t.2.2.2), ⟨?_, hGeq.2.2.2.2⟩, htGD, rfl, rfl, rfl, rfl⟩
          exact Finset.mem_product.mpr ⟨
            Finset.mem_filter.mpr ⟨(mem_monicDivisors_iff hDm.ne_zero).mpr ⟨hp1.2.2.2.2.1, hd1⟩,
              by rw [hp1.2.2.2.2.2.1, hdegs.1]⟩,
            Finset.mem_product.mpr ⟨
              Finset.mem_filter.mpr ⟨(mem_monicDivisors_iff hDm.ne_zero).mpr ⟨hp2.2.2.2.2.1, hd2⟩,
                by rw [hp2.2.2.2.2.2.1, hdegs.2.1]⟩,
              Finset.mem_product.mpr ⟨
                Finset.mem_filter.mpr ⟨(mem_monicDivisors_iff hDm.ne_zero).mpr ⟨hp3.2.2.2.2.1, hd3⟩,
                  by rw [hp3.2.2.2.2.2.1, hdegs.2.2.1]⟩,
                Finset.mem_filter.mpr ⟨(mem_monicDivisors_iff hDm.ne_zero).mpr ⟨hp4.2.2.2.2.1, hd4⟩,
                  by rw [hp4.2.2.2.2.2.1, hdegs.2.2.2.1]⟩⟩⟩⟩
        · rintro ⟨_, _, htGD, _⟩; exact htGD
      · intro A₁ _ A₂ _ hne
        change Disjoint (AFiber GD A₁) (AFiber GD A₂)
        rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        obtain ⟨h1, h2, h3, h4⟩ := (Finset.mem_filter.mp ht₁).2
        obtain ⟨h1', h2', h3', h4'⟩ := (Finset.mem_filter.mp ht₂).2
        exact hne (Prod.ext (h1.symm.trans h1')
          (Prod.ext (h2.symm.trans h2') (Prod.ext (h3.symm.trans h3') (h4.symm.trans h4'))))
    have hAFiber_le : ∀ (GD : (M F e₁.val × M F e₂.val × M F e₃.val × M F e₄.val) × M F dD.val)
        (A : F[X] × F[X] × F[X] × F[X]),
        (AFiber GD A).card ≤ (RedRSet A).card := by
      intro GD A
      let encR : ((M F a × V F H) × (M F a × V F H) × (M F a × V F H) × (M F a × V F H)) →
          V F (H - e₁.val) × V F (H - e₂.val) × V F (H - e₃.val) × V F (H - e₄.val) := fun t =>
        (if h1 : redR t.1 ∈ V F (H - e₁.val) then ⟨redR t.1, h1⟩ else 0,
         if h2 : redR t.2.1 ∈ V F (H - e₂.val) then ⟨redR t.2.1, h2⟩ else 0,
         if h3 : redR t.2.2.1 ∈ V F (H - e₃.val) then ⟨redR t.2.2.1, h3⟩ else 0,
         if h4 : redR t.2.2.2 ∈ V F (H - e₄.val) then ⟨redR t.2.2.2, h4⟩ else 0)
      have hmemR : ∀ t ∈ AFiber GD A,
          redR t.1 ∈ V F (H - e₁.val) ∧ redR t.2.1 ∈ V F (H - e₂.val) ∧
          redR t.2.2.1 ∈ V F (H - e₃.val) ∧ redR t.2.2.2 ∈ V F (H - e₄.val) := by
        intro t ht
        have htB := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
        have hdegs := (Finset.mem_filter.mp htB).2
        have hns := (Finset.mem_filter.mp (Finset.mem_filter.mp htB).1).2
        exact ⟨hdegs.1 ▸ (hg_props t.1 hns.1).2.2.2.2.2.2.1,
          hdegs.2.1 ▸ (hg_props t.2.1 hns.2.1).2.2.2.2.2.2.1,
          hdegs.2.2.1 ▸ (hg_props t.2.2.1 hns.2.2.1).2.2.2.2.2.2.1,
          hdegs.2.2.2.1 ▸ (hg_props t.2.2.2 hns.2.2.2.1).2.2.2.2.2.2.1⟩
      refine Finset.card_le_card_of_injOn encR (fun t ht => ?_) (fun t₁ ht₁ t₂ ht₂ hEq => ?_)
      · obtain ⟨hm1, hm2, hm3, hm4⟩ := hmemR t ht
        have hAeq := (Finset.mem_filter.mp ht).2
        have htB := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
        have hDiag := (Finset.mem_filter.mp htB).1
        have hns := (Finset.mem_filter.mp hDiag).2
        dsimp only [encR]
        rw [dite_eq_left hm1, dite_eq_left hm2, dite_eq_left hm3, dite_eq_left hm4]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hAeq.1, ← hAeq.2.1, ← hAeq.2.2.1, ← hAeq.2.2.2]
        exact ⟨(hg_props t.1 hns.1).2.2.2.2.2.2.2, (hg_props t.2.1 hns.2.1).2.2.2.2.2.2.2,
          (hg_props t.2.2.1 hns.2.2.1).2.2.2.2.2.2.2, (hg_props t.2.2.2 hns.2.2.2.1).2.2.2.2.2.2.2,
          (hdiag_lcm t hDiag).1⟩
      · obtain ⟨hm1a, hm2a, hm3a, hm4a⟩ := hmemR t₁ ht₁
        obtain ⟨hm1b, hm2b, hm3b, hm4b⟩ := hmemR t₂ ht₂
        simp only [encR, dite_eq_left hm1a, dite_eq_left hm2a, dite_eq_left hm3a, dite_eq_left hm4a,
          dite_eq_left hm1b, dite_eq_left hm2b, dite_eq_left hm3b, dite_eq_left hm4b] at hEq
        have hr1eq : redR t₁.1 = redR t₂.1 := congrArg (fun z => z.1.val) hEq
        have hr2eq : redR t₁.2.1 = redR t₂.2.1 := congrArg (fun z => z.2.1.val) hEq
        have hr3eq : redR t₁.2.2.1 = redR t₂.2.2.1 := congrArg (fun z => z.2.2.1.val) hEq
        have hr4eq : redR t₁.2.2.2 = redR t₂.2.2.2 := congrArg (fun z => z.2.2.2.val) hEq
        have hA1 := (Finset.mem_filter.mp ht₁).2; have hA2 := (Finset.mem_filter.mp ht₂).2
        have hG1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).2
        have hG2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2
        have hns1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).1).1).2
        have hns2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).1).1).2
        have hp1a := hg_props t₁.1 hns1.1; have hp1b := hg_props t₂.1 hns2.1
        have hp2a := hg_props t₁.2.1 hns1.2.1; have hp2b := hg_props t₂.2.1 hns2.2.1
        have hp3a := hg_props t₁.2.2.1 hns1.2.2.1; have hp3b := hg_props t₂.2.2.1 hns2.2.2.1
        have hp4a := hg_props t₁.2.2.2 hns1.2.2.2.1; have hp4b := hg_props t₂.2.2.2 hns2.2.2.2.1
        have hpair : ∀ (x y : M F a × V F H),
            (gOf x).Monic → (gOf y).Monic → gOf x ∣ x.1.val → gOf x ∣ x.2.val →
            gOf y ∣ y.1.val → gOf y ∣ y.2.val →
            gOf x = gOf y → redA x = redA y → redR x = redR y → x = y := by
          intro x y hxm hym hx1 hx2 hy1 hy2 hge hAe hRe
          refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
          · rw [← EuclideanDomain.mul_div_cancel' hxm.ne_zero hx1,
              ← EuclideanDomain.mul_div_cancel' hym.ne_zero hy1]
            exact congrArg₂ (· * ·) hge hAe
          · rw [← EuclideanDomain.mul_div_cancel' hxm.ne_zero hx2,
              ← EuclideanDomain.mul_div_cancel' hym.ne_zero hy2]
            exact congrArg₂ (· * ·) hge hRe
        exact Prod.ext
          (hpair t₁.1 t₂.1 hp1a.1 hp1b.1 hp1a.2.2.1 hp1a.2.2.2.1 hp1b.2.2.1 hp1b.2.2.2.1
            (hG1.1.trans hG2.1.symm) (hA1.1.trans hA2.1.symm) hr1eq)
          (Prod.ext
            (hpair t₁.2.1 t₂.2.1 hp2a.1 hp2b.1 hp2a.2.2.1 hp2a.2.2.2.1 hp2b.2.2.1 hp2b.2.2.2.1
              (hG1.2.1.trans hG2.2.1.symm) (hA1.2.1.trans hA2.2.1.symm) hr2eq)
            (Prod.ext
              (hpair t₁.2.2.1 t₂.2.2.1 hp3a.1 hp3b.1 hp3a.2.2.1 hp3a.2.2.2.1 hp3b.2.2.1 hp3b.2.2.2.1
                (hG1.2.2.1.trans hG2.2.2.1.symm) (hA1.2.2.1.trans hA2.2.2.1.symm) hr3eq)
              (hpair t₁.2.2.2 t₂.2.2.2 hp4a.1 hp4b.1 hp4a.2.2.1 hp4a.2.2.2.1 hp4b.2.2.1 hp4b.2.2.2.1
                (hG1.2.2.2.1.trans hG2.2.2.2.1.symm) (hA1.2.2.2.trans hA2.2.2.2.symm) hr4eq)))
    have hDiv_le : ∀ D : M F dD.val,
        ((DivTuple D).filter fun A => monicLcm4 A.1 A.2.1 A.2.2.1 A.2.2.2 = D.val).card ≤ Mdiv ^ 4 := by
      intro D
      have hDle : (monicDivisors D.val).card ≤ Mdiv :=
        hMdiv D.val D.2.1 (D.2.2.symm ▸ Nat.lt_succ_iff.mp dD.isLt)
      calc
        ((DivTuple D).filter _).card ≤ (DivTuple D).card := Finset.card_filter_le _ _
        _ ≤ (monicDivisors D.val).card * (monicDivisors D.val).card *
              (monicDivisors D.val).card * (monicDivisors D.val).card := by
            simp only [DivTuple, Finset.card_product]
            have c1 := Finset.card_filter_le (monicDivisors D.val) (fun A => A.natDegree = a - e₁.val)
            have c2 := Finset.card_filter_le (monicDivisors D.val) (fun A => A.natDegree = a - e₂.val)
            have c3 := Finset.card_filter_le (monicDivisors D.val) (fun A => A.natDegree = a - e₃.val)
            have c4 := Finset.card_filter_le (monicDivisors D.val) (fun A => A.natDegree = a - e₄.val)
            exact (Nat.mul_le_mul c1 (Nat.mul_le_mul c2 (Nat.mul_le_mul c3 c4))).trans_eq (by ring)
        _ = (monicDivisors D.val).card ^ 4 := by ring
        _ ≤ Mdiv ^ 4 := Nat.pow_le_pow_left hDle 4
    have hRedR_le : ∀ (D : M F dD.val) (A : F[X] × F[X] × F[X] × F[X]),
        A ∈ (DivTuple D).filter (fun A => monicLcm4 A.1 A.2.1 A.2.2.1 A.2.2.2 = D.val) →
        (RedRSet A).card ≤ q ^ (2 * (a + H) - (e₁.val + e₂.val + e₃.val + e₄.val) - dD.val) := by
      intro D A hA_filt
      obtain ⟨hA_mem, hAlcm⟩ := Finset.mem_filter.mp hA_filt
      obtain ⟨hA1, hA234⟩ := Finset.mem_product.mp hA_mem
      obtain ⟨hA2, hA34⟩ := Finset.mem_product.mp hA234
      obtain ⟨hA3, hA4⟩ := Finset.mem_product.mp hA34
      have hDm := D.2.1
      have hm1 := ((mem_monicDivisors_iff hDm.ne_zero).mp (Finset.mem_filter.mp hA1).1).1
      have hm2 := ((mem_monicDivisors_iff hDm.ne_zero).mp (Finset.mem_filter.mp hA2).1).1
      have hm3 := ((mem_monicDivisors_iff hDm.ne_zero).mp (Finset.mem_filter.mp hA3).1).1
      have hm4 := ((mem_monicDivisors_iff hDm.ne_zero).mp (Finset.mem_filter.mp hA4).1).1
      exact card_reduced_fourTuple_balanced_le hHa e₁.isLt e₂.isLt e₃.isLt e₄.isLt
        hm1 hm2 hm3 hm4
        (Finset.mem_filter.mp hA1).2 (Finset.mem_filter.mp hA2).2
        (Finset.mem_filter.mp hA3).2 (Finset.mem_filter.mp hA4).2
        (hAlcm.symm ▸ D.2.2)
    have hsum_le_2aH : e₁.val + e₂.val + e₃.val + e₄.val + dD.val ≤ 2 * (a + H) := by
      have he1 := e₁.isLt; have he2 := e₂.isLt; have he3 := e₃.isLt; have he4 := e₄.isLt
      omega
    have hcard_GD : Fintype.card ((M F e₁.val × M F e₂.val × M F e₃.val × M F e₄.val) × M F dD.val) =
        q ^ (e₁.val + e₂.val + e₃.val + e₄.val + dD.val) := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
        card_M, card_M, card_M, card_M, card_M, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
      congr 1; omega
    have hGDFiber_le : ∀ GD : (M F e₁.val × M F e₂.val × M F e₃.val × M F e₄.val) × M F dD.val,
        (GDFiber GD).card ≤
          Mdiv ^ 4 * q ^ (2 * (a + H) - (e₁.val + e₂.val + e₃.val + e₄.val) - dD.val) := by
      intro GD
      rw [hGD_eq_A GD]
      calc
        ∑ A ∈ (DivTuple GD.2).filter (fun A => monicLcm4 A.1 A.2.1 A.2.2.1 A.2.2.2 = GD.2.val),
            (AFiber GD A).card
          ≤ ∑ _A ∈ (DivTuple GD.2).filter (fun A => monicLcm4 A.1 A.2.1 A.2.2.1 A.2.2.2 = GD.2.val),
              q ^ (2 * (a + H) - (e₁.val + e₂.val + e₃.val + e₄.val) - dD.val) :=
            Finset.sum_le_sum fun A hA => (hAFiber_le GD A).trans (hRedR_le GD.2 A hA)
        _ ≤ Mdiv ^ 4 * q ^ (2 * (a + H) - (e₁.val + e₂.val + e₃.val + e₄.val) - dD.val) := by
            simpa [Finset.sum_const] using Nat.mul_le_mul_right _ (hDiv_le GD.2)
    rw [hBucket_eq_GD]
    calc
      ∑ GD : (M F e₁.val × M F e₂.val × M F e₃.val × M F e₄.val) × M F dD.val, (GDFiber GD).card
        ≤ ∑ _GD : (M F e₁.val × M F e₂.val × M F e₃.val × M F e₄.val) × M F dD.val,
            Mdiv ^ 4 * q ^ (2 * (a + H) - (e₁.val + e₂.val + e₃.val + e₄.val) - dD.val) :=
          Finset.sum_le_sum fun GD _ => hGDFiber_le GD
      _ = q ^ (e₁.val + e₂.val + e₃.val + e₄.val + dD.val) *
            (Mdiv ^ 4 * q ^ (2 * (a + H) - (e₁.val + e₂.val + e₃.val + e₄.val) - dD.val)) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_GD]
      _ = Mdiv ^ 4 * q ^ (2 * (a + H)) := by
          rw [show q ^ (e₁.val + e₂.val + e₃.val + e₄.val + dD.val) *
              (Mdiv ^ 4 * q ^ (2 * (a + H) - (e₁.val + e₂.val + e₃.val + e₄.val) - dD.val)) =
            Mdiv ^ 4 * (q ^ (e₁.val + e₂.val + e₃.val + e₄.val + dD.val) *
              q ^ (2 * (a + H) - (e₁.val + e₂.val + e₃.val + e₄.val) - dD.val)) by ring,
            ← pow_add]
          congr 2; omega
  change DiagSet.card ≤ _
  rw [hDiagPart]
  calc
    ∑ p : (Fin H × Fin H × Fin H × Fin H) × Fin (2 * a + 1), (Bucket p.1 p.2).card
      ≤ ∑ _p : (Fin H × Fin H × Fin H × Fin H) × Fin (2 * a + 1), Mdiv ^ 4 * q ^ (2 * (a + H)) :=
        Finset.sum_le_sum fun p _ => hBucket_le p.1 p.2
    _ = Fintype.card ((Fin H × Fin H × Fin H × Fin H) × Fin (2 * a + 1)) * (Mdiv ^ 4 * q ^ (2 * (a + H))) := by
        simp
    _ = H ^ 4 * (2 * a + 1) * Mdiv ^ 4 * q ^ (2 * (a + H)) := by
        simp only [Fintype.card_prod, Fintype.card_fin]; ring

/-- **Complete Unconditional Lemma 2.5(1) (Weak Fourth-Moment Reflection Bound over EVERY Finite Field)**:
For every finite field `F` and every `ε > 0`, there exists `C > 0` (depending only on `|F|` and `ε`)
such that for EVERY nontrivial `ψ : AddChar F ℂ`, EVERY `a, R₀, H, J : ℕ` with `0 < H`, `H ≤ a`,
`J ≤ 2 * H`, and EVERY `α : M F a → ℂ` with `∀ A, ‖α A‖ ≤ B_α` (`0 ≤ B_α`):
`reflectionKernel H J ψ α ≤ B_α^4 * C * q^(ε * (a + H)) * (q^(-J) + q^(R₀ - 2*(a + H)))`. -/
theorem lemma25_weak_reflection_bound [Fintype F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a R₀ H J : ℕ}, 0 < H → H ≤ a → J ≤ 2 * H →
      ∀ (ψ : AddChar F ℂ), ψ ≠ 1 → ∀ (α : M F a → ℂ) {B_α : ℝ}, 0 ≤ B_α →
      (∀ A : M F a, ‖α A‖ ≤ B_α) →
      reflectionKernel (R₀ := R₀) H J ψ α ≤
        B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
          ((Fintype.card F : ℝ) ^ (-(J : ℤ)) +
           (Fintype.card F : ℝ) ^ ((R₀ : ℤ) - 2 * ((a + H : ℕ) : ℤ))) := by
  let q : ℝ := Fintype.card F
  have hq1 : 1 < q := Nat.one_lt_cast.mpr (Fintype.one_lt_card (α := F))
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  -- Split `ε` cleanly: `ε₁ = ε / 16` for divisor bounds, `ε₂ = ε / 16` for polynomial prefactors.
  let ε₁ : ℝ := ε / 16
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨Cdiv, hCdiv, hdiv⟩ := card_monicDivisors_le_rpow (F := F) hε₁
  -- Polynomial prefactor bound: for every `k : ℕ`, `(k + 1 : ℝ) ≤ Cpoly * q^(ε₁ * k)`.
  let α₀ : ℝ := ε₁ * Real.log q
  have hα₀ : 0 < α₀ := mul_pos hε₁ hlogq
  let Cpoly : ℝ := max 1 α₀⁻¹
  have hCpoly_pos : 0 < Cpoly := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlin : ∀ k : ℕ, ((k : ℝ) + 1) ≤ Cpoly * q ^ (ε₁ * (k : ℝ)) := fun k => by
    have h := nat_succ_le_max_inv_mul_exp hα₀ k
    refine h.trans_eq ?_
    rw [Real.rpow_def_of_pos hq0]
    congr 2; dsimp only [α₀]; ring
  let Cdiag : ℝ := Cpoly ^ 5 * 2 * Cdiv ^ 4
  let Coff : ℝ := 2 * (1 + q) * Cpoly * Cdiv ^ 2
  refine ⟨max Cdiag Coff, lt_of_lt_of_le (by positivity : 0 < Cdiag) (le_max_left _ _), ?_⟩
  intro a R₀ H J hH hHa hJ ψ hψ α B_α hBα hα
  have hJ3 : J ≤ 3 * a + H := by omega
  have hnorm_refl : ∀ x : M F a × V F H, ‖reflCoeff ψ α x.1 x.2‖ ≤ B_α := fun ⟨A, r⟩ => by
    unfold reflCoeff
    by_cases hr : r = 0
    · simp [hr, hBα]
    · rw [ite_eq_right hr, norm_mul]
      have hψ1 : ‖ψ (-(r.val.coeff (H - 1)))‖ = 1 := by
        have hpow : (ψ (-(r.val.coeff (H - 1)))) ^ Fintype.card F = 1 := by
          obtain ⟨k, hk⟩ := addOrderOf_dvd_card (x := -(r.val.coeff (H - 1)))
          rw [← ψ.map_nsmul_eq_pow, hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero,
            ψ.map_zero_eq_one]
        have hnorm : ‖ψ (-(r.val.coeff (H - 1)))‖ ^ Fintype.card F = 1 := by
          rw [← norm_pow, hpow, norm_one]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hnorm
      rw [hψ1, mul_one]
      exact hα A
  have hnorm_refl4 : ∀ x₁ x₂ x₃ x₄ : M F a × V F H, ‖refl4Coeff ψ α x₁ x₂ x₃ x₄‖ ≤ B_α ^ 4 := by
    intro x₁ x₂ x₃ x₄
    unfold refl4Coeff
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    have h1 := hnorm_refl x₁; have h2 := hnorm_refl x₂
    have h3 := hnorm_refl x₃; have h4 := hnorm_refl x₄
    calc
      ‖reflCoeff ψ α x₁.1 x₁.2‖ * ‖reflCoeff ψ α x₂.1 x₂.2‖ *
          ‖reflCoeff ψ α x₃.1 x₃.2‖ * ‖reflCoeff ψ α x₄.1 x₄.2‖
        ≤ B_α * B_α * B_α * B_α := by gcongr
      _ = B_α ^ 4 := by ring
  -- Take norm of `reflectionKernel_eq_filtered_ramanujan_sum` and split into `𝒩 = 0` and `𝒩 ≠ 0`.
  have hEq := reflectionKernel_eq_filtered_ramanujan_sum (R₀ := R₀) hH hHa hJ3 ψ hψ α
  have hKnn := reflectionKernel_nonneg (R₀ := R₀) H J ψ α
  have hLHS_norm : q ^ (4 * (a + H) + R₀) * reflectionKernel (R₀ := R₀) H J ψ α =
      ‖(((q ^ (4 * (a + H) + R₀) * reflectionKernel (R₀ := R₀) H J ψ α : ℝ) : ℂ))‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hq0.le _) hKnn)]
  -- Flatten 4-fold sum over `T := (M F a × V F H)^4`.
  let T := (M F a × V F H) × (M F a × V F H) × (M F a × V F H) × (M F a × V F H)
  let Nof (t : T) : F[X] :=
    fourTupleNumerator t.1.1.val t.2.1.1.val t.2.2.1.1.val t.2.2.2.1.val
      t.1.2.val t.2.1.2.val t.2.2.1.2.val t.2.2.2.2.val
  let Pof (t : T) : F[X] := t.1.1.val * t.2.1.1.val * t.2.2.1.1.val * t.2.2.2.1.val
  let RamOf (t : T) : ℂ :=
    ∑ Q ∈ (Finset.univ : Finset (M F R₀)).filter (fun Q => IsCoprime Q.val (Pof t)),
      ∑ g ∈ (monicDivisors Q.val).filter (fun g => g ∣ Nof t),
        (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree
  let Term (t : T) : ℂ :=
    if Nof t ∈ V F (3 * a + H - J) then
      refl4Coeff ψ α t.1 t.2.1 t.2.2.1 t.2.2.2 * RamOf t
    else 0
  have hflat :
      (∑ x₁ : M F a × V F H, ∑ x₂ : M F a × V F H, ∑ x₃ : M F a × V F H, ∑ x₄ : M F a × V F H,
          if fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val x₁.2.val x₂.2.val x₃.2.val x₄.2.val
              ∈ V F (3 * a + H - J) then
            refl4Coeff ψ α x₁ x₂ x₃ x₄ *
              ∑ Q ∈ (Finset.univ : Finset (M F R₀)).filter (fun Q =>
                  IsCoprime Q.val (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val)),
                ∑ g ∈ (monicDivisors Q.val).filter (fun g =>
                  g ∣ fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                    x₁.2.val x₂.2.val x₃.2.val x₄.2.val),
                  (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree
          else 0) = ∑ t : T, Term t := by
    symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Fintype.sum_prod_type]
  have hnorm_sum : q ^ (4 * (a + H) + R₀) * reflectionKernel (R₀ := R₀) H J ψ α ≤
      (∑ t ∈ (Finset.univ : Finset T).filter (fun t => Nof t = 0), ‖Term t‖) +
      (∑ t ∈ (Finset.univ : Finset T).filter (fun t => Nof t ≠ 0), ‖Term t‖) := by
    rw [hLHS_norm, hEq, hflat]
    have hpart : (∑ t : T, Term t) =
        (∑ t ∈ (Finset.univ : Finset T).filter (fun t => Nof t = 0), Term t) +
        (∑ t ∈ (Finset.univ : Finset T).filter (fun t => Nof t ≠ 0), Term t) := by
      rw [← Finset.sum_union (Finset.disjoint_filter_filter_not Finset.univ Finset.univ _),
        Finset.filter_union_filter_not_eq]
    rw [hpart]
    exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
  -- Diagonal bound (`Nof t = 0`): terms with any `r_ν = 0` vanish because `refl4Coeff = 0`!
  let MdivNat : ℕ := Nat.floor (Cdiv * q ^ (ε₁ * ((2 * a : ℕ) : ℝ)))
  have hMdiv_spec : ∀ D : F[X], D.Monic → D.natDegree ≤ 2 * a → (monicDivisors D).card ≤ MdivNat := by
    intro D hDm hDdeg
    refine Nat.le_floor ?_
    refine (hdiv D hDm.ne_zero).trans (mul_le_mul_of_nonneg_left ?_ hCdiv.le)
    exact Real.rpow_le_rpow_of_exponent_le hq1.le
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hDdeg) hε₁.le)
  have hMdiv_le : (MdivNat : ℝ) ≤ Cdiv * q ^ (ε₁ * ((2 * a : ℕ) : ℝ)) :=
    Nat.floor_le (by positivity)
  have hDiag_bound :
      (∑ t ∈ (Finset.univ : Finset T).filter (fun t => Nof t = 0), ‖Term t‖) ≤
        B_α ^ 4 * Cdiag * q ^ (ε * ((a + H : ℕ) : ℝ)) * q ^ (2 * (a + H) + 2 * R₀) := by
    let DiagNZ := (Finset.univ : Finset T).filter fun t =>
      t.1.2 ≠ 0 ∧ t.2.1.2 ≠ 0 ∧ t.2.2.1.2 ≠ 0 ∧ t.2.2.2.2 ≠ 0 ∧ Nof t = 0
    have hsub : DiagNZ ⊆ (Finset.univ : Finset T).filter (fun t => Nof t = 0) := fun t ht =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2.2.2.2⟩
    have hsum_eq :
        (∑ t ∈ (Finset.univ : Finset T).filter (fun t => Nof t = 0), ‖Term t‖) =
          ∑ t ∈ DiagNZ, ‖Term t‖ := by
      symm
      refine Finset.sum_subset hsub fun t ht hnot => ?_
      have hN0 : Nof t = 0 := (Finset.mem_filter.mp ht).2
      have hzero_r : t.1.2 = 0 ∨ t.2.1.2 = 0 ∨ t.2.2.1.2 = 0 ∨ t.2.2.2.2 = 0 := by
        by_contra hall
        push Not at hall
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall.1, hall.2.1, hall.2.2.1, hall.2.2.2, hN0⟩)
      have hrc0 : refl4Coeff ψ α t.1 t.2.1 t.2.2.1 t.2.2.2 = 0 := by
        unfold refl4Coeff reflCoeff
        rcases hzero_r with h | h | h | h <;> simp [h]
      simp [Term, hrc0]
    rw [hsum_eq]
    have hpt_le : ∀ t ∈ DiagNZ, ‖Term t‖ ≤ B_α ^ 4 * q ^ (2 * R₀) := by
      intro t ht
      have hN0 : Nof t = 0 := (Finset.mem_filter.mp ht).2.2.2.2.2
      dsimp only [Term]
      split_ifs
      · rw [norm_mul]
        have hram : ‖RamOf t‖ ≤ q ^ (2 * R₀) := by
          dsimp only [RamOf]; rw [hN0]
          exact norm_sum_ramanujan_zero_le ψ hψ R₀ (Pof t)
        exact mul_le_mul (hnorm_refl4 _ _ _ _) hram (norm_nonneg _) (pow_nonneg hBα 4)
      · rw [norm_zero]; positivity
    have hcard_cast : (DiagNZ.card : ℝ) ≤
        (H : ℝ) ^ 4 * (2 * (a : ℝ) + 1) * (MdivNat : ℝ) ^ 4 * q ^ (2 * (a + H)) := by
      have hnat := card_fourTupleNumerator_zero_le hH hHa hMdiv_spec
      dsimp only [q]
      exact_mod_cast hnat
    have hH_le : (H : ℝ) ≤ Cpoly * q ^ (ε₁ * (H : ℝ)) := by
      have h := hlin H; linarith
    have h2a1_le : (2 * (a : ℝ) + 1) ≤ 2 * Cpoly * q ^ (ε₁ * (a : ℝ)) := by
      have h := hlin a; linarith
    have hpref :
        (H : ℝ) ^ 4 * (2 * (a : ℝ) + 1) * (MdivNat : ℝ) ^ 4 ≤
          Cdiag * q ^ (ε * ((a + H : ℕ) : ℝ)) := by
      have hH4 : (H : ℝ) ^ 4 ≤ (Cpoly * q ^ (ε₁ * (H : ℝ))) ^ 4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg H) hH_le 4
      have hM4 : (MdivNat : ℝ) ^ 4 ≤ (Cdiv * q ^ (ε₁ * ((2 * a : ℕ) : ℝ))) ^ 4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg MdivNat) hMdiv_le 4
      have hp1 : (q ^ (ε₁ * (H : ℝ))) ^ 4 = q ^ (4 * ε₁ * (H : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; congr 1; push_cast; ring
      have hp2 : (q ^ (ε₁ * ((2 * a : ℕ) : ℝ))) ^ 4 = q ^ (8 * ε₁ * (a : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; congr 1; push_cast; ring
      calc
        (H : ℝ) ^ 4 * (2 * (a : ℝ) + 1) * (MdivNat : ℝ) ^ 4
          ≤ (Cpoly * q ^ (ε₁ * (H : ℝ))) ^ 4 * (2 * Cpoly * q ^ (ε₁ * (a : ℝ))) *
              (Cdiv * q ^ (ε₁ * ((2 * a : ℕ) : ℝ))) ^ 4 := by gcongr
        _ = Cdiag * (q ^ (4 * ε₁ * (H : ℝ)) * q ^ (ε₁ * (a : ℝ)) * q ^ (8 * ε₁ * (a : ℝ))) := by
            dsimp only [Cdiag]
            rw [mul_pow, mul_pow, hp1, hp2]
            ring
        _ = Cdiag * q ^ (9 * ε₁ * (a : ℝ) + 4 * ε₁ * (H : ℝ)) := by
            rw [← Real.rpow_add hq0, ← Real.rpow_add hq0]; congr 2; ring
        _ ≤ Cdiag * q ^ (ε * ((a + H : ℕ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1.le ?_) (by positivity)
            dsimp only [ε₁]; push_cast
            nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) H]
    calc
      ∑ t ∈ DiagNZ, ‖Term t‖ ≤ ∑ _t ∈ DiagNZ, B_α ^ 4 * q ^ (2 * R₀) :=
          Finset.sum_le_sum hpt_le
      _ = (DiagNZ.card : ℝ) * (B_α ^ 4 * q ^ (2 * R₀)) := by simp
      _ ≤ ((H : ℝ) ^ 4 * (2 * (a : ℝ) + 1) * (MdivNat : ℝ) ^ 4 * q ^ (2 * (a + H))) *
            (B_α ^ 4 * q ^ (2 * R₀)) :=
          mul_le_mul_of_nonneg_right hcard_cast (by positivity)
      _ ≤ (Cdiag * q ^ (ε * ((a + H : ℕ) : ℝ)) * q ^ (2 * (a + H))) * (B_α ^ 4 * q ^ (2 * R₀)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpref (by positivity)) (by positivity)
      _ = B_α ^ 4 * Cdiag * q ^ (ε * ((a + H : ℕ) : ℝ)) * q ^ (2 * (a + H) + 2 * R₀) := by
          rw [pow_add]; ring
  -- Off-diagonal bound (`Nof t ≠ 0`): use `norm_sum_ramanujan_divisors_coprime_le` + `card_fourTupleNumerator_mem_V_le`.
  have hOff_bound :
      (∑ t ∈ (Finset.univ : Finset T).filter (fun t => Nof t ≠ 0), ‖Term t‖) ≤
        B_α ^ 4 * Coff * q ^ (ε * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H) - J + R₀) := by
    let OffSet := (Finset.univ : Finset T).filter fun t =>
      Nof t ≠ 0 ∧ Nof t ∈ V F (3 * a + H - J)
    have hsub : OffSet ⊆ (Finset.univ : Finset T).filter (fun t => Nof t ≠ 0) := fun t ht =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.1⟩
    have hsum_eq :
        (∑ t ∈ (Finset.univ : Finset T).filter (fun t => Nof t ≠ 0), ‖Term t‖) =
          ∑ t ∈ OffSet, ‖Term t‖ := by
      symm
      refine Finset.sum_subset hsub fun t ht hnot => ?_
      have hNne : Nof t ≠ 0 := (Finset.mem_filter.mp ht).2
      have hnotV : Nof t ∉ V F (3 * a + H - J) := fun hv =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNne, hv⟩)
      simp [Term, hnotV]
    rw [hsum_eq]
    have hpt_le : ∀ t ∈ OffSet,
        ‖Term t‖ ≤ B_α ^ 4 * (2 * Cdiv ^ 2 * q ^ (ε₁ * ((7 * a + H : ℕ) : ℝ)) * q ^ R₀) := by
      intro t ht
      have hNne : Nof t ≠ 0 := (Finset.mem_filter.mp ht).2.1
      have hPne : Pof t ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero t.1.1.2.1.ne_zero t.2.1.1.2.1.ne_zero)
          t.2.2.1.1.2.1.ne_zero) t.2.2.2.1.2.1.ne_zero
      have hNdeg : (Nof t).natDegree ≤ 3 * a + H := by
        have hm := Polynomial.mem_degreeLT.mp
          (fourTupleNumerator_mem_V t.1.1 t.2.1.1 t.2.2.1.1 t.2.2.2.1 t.1.2 t.2.1.2 t.2.2.1.2 t.2.2.2.2)
        rw [degree_eq_natDegree hNne, Nat.cast_lt] at hm
        omega
      have hPdeg : (Pof t).natDegree = 4 * a := by
        dsimp only [Pof]
        rw [((t.1.1.2.1.mul t.2.1.1.2.1).mul t.2.2.1.1.2.1).natDegree_mul t.2.2.2.1.2.1,
          (t.1.1.2.1.mul t.2.1.1.2.1).natDegree_mul t.2.2.1.1.2.1,
          t.1.1.2.1.natDegree_mul t.2.1.1.2.1,
          t.1.1.2.2, t.2.1.1.2.2, t.2.2.1.1.2.2, t.2.2.2.1.2.2]
        omega
      have hτN : ((monicDivisors (Nof t)).card : ℝ) ≤ Cdiv * q ^ (ε₁ * ((3 * a + H : ℕ) : ℝ)) :=
        (hdiv (Nof t) hNne).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hq1.le
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hNdeg) hε₁.le)) hCdiv.le)
      have h2P : (2 : ℝ) ^ (AsymmetricRough.factorSet (Pof t)).card ≤ Cdiv * q ^ (ε₁ * ((4 * a : ℕ) : ℝ)) := by
        have h1 : (2 : ℝ) ^ (AsymmetricRough.factorSet (Pof t)).card ≤ ((monicDivisors (Pof t)).card : ℝ) := by
          exact_mod_cast two_pow_card_factorSet_le_card_monicDivisors hPne
        exact h1.trans (hPdeg ▸ hdiv (Pof t) hPne)
      have hram : ‖RamOf t‖ ≤ 2 * Cdiv ^ 2 * q ^ (ε₁ * ((7 * a + H : ℕ) : ℝ)) * q ^ R₀ := by
        refine (norm_sum_ramanujan_divisors_coprime_le R₀ hPne hNne).trans ?_
        calc
          2 * q ^ R₀ * ((monicDivisors (Nof t)).card : ℝ) *
              (2 : ℝ) ^ (AsymmetricRough.factorSet (Pof t)).card
            ≤ 2 * q ^ R₀ * (Cdiv * q ^ (ε₁ * ((3 * a + H : ℕ) : ℝ))) *
                (Cdiv * q ^ (ε₁ * ((4 * a : ℕ) : ℝ))) := by gcongr
          _ = 2 * Cdiv ^ 2 * (q ^ (ε₁ * ((3 * a + H : ℕ) : ℝ)) * q ^ (ε₁ * ((4 * a : ℕ) : ℝ))) * q ^ R₀ := by
              ring
          _ = 2 * Cdiv ^ 2 * q ^ (ε₁ * ((7 * a + H : ℕ) : ℝ)) * q ^ R₀ := by
              rw [← Real.rpow_add hq0,
                show ε₁ * ((3 * a + H : ℕ) : ℝ) + ε₁ * ((4 * a : ℕ) : ℝ) =
                  ε₁ * ((7 * a + H : ℕ) : ℝ) by push_cast; ring]
      dsimp only [Term]
      rw [ite_eq_left (Finset.mem_filter.mp ht).2.2, norm_mul]
      exact mul_le_mul (hnorm_refl4 _ _ _ _) hram (norm_nonneg _) (pow_nonneg hBα 4)
    have hcard_off : (OffSet.card : ℝ) ≤ (1 + (H : ℝ) + (H : ℝ) * q) * q ^ (4 * (a + H) - J) := by
      have hsubV : OffSet ⊆ (Finset.univ : Finset T).filter (fun t => Nof t ∈ V F (3 * a + H - J)) :=
        fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩
      have hnat := (Finset.card_le_card hsubV).trans (card_fourTupleNumerator_mem_V_le hH hHa hJ)
      dsimp only [q]
      exact_mod_cast hnat
    have hHlin : (1 + (H : ℝ) + (H : ℝ) * q) ≤ (1 + q) * Cpoly * q ^ (ε₁ * (H : ℝ)) := by
      have h := hlin H
      have h1 : (1 + (H : ℝ) + (H : ℝ) * q) ≤ (1 + q) * ((H : ℝ) + 1) := by nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_left h (by positivity) |>.trans_eq (by ring))
    calc
      ∑ t ∈ OffSet, ‖Term t‖
        ≤ ∑ _t ∈ OffSet, B_α ^ 4 * (2 * Cdiv ^ 2 * q ^ (ε₁ * ((7 * a + H : ℕ) : ℝ)) * q ^ R₀) :=
          Finset.sum_le_sum hpt_le
      _ = (OffSet.card : ℝ) * (B_α ^ 4 * (2 * Cdiv ^ 2 * q ^ (ε₁ * ((7 * a + H : ℕ) : ℝ)) * q ^ R₀)) := by
          simp
      _ ≤ ((1 + (H : ℝ) + (H : ℝ) * q) * q ^ (4 * (a + H) - J)) *
            (B_α ^ 4 * (2 * Cdiv ^ 2 * q ^ (ε₁ * ((7 * a + H : ℕ) : ℝ)) * q ^ R₀)) :=
          mul_le_mul_of_nonneg_right hcard_off (by positivity)
      _ ≤ ((1 + q) * Cpoly * q ^ (ε₁ * (H : ℝ)) * q ^ (4 * (a + H) - J)) *
            (B_α ^ 4 * (2 * Cdiv ^ 2 * q ^ (ε₁ * ((7 * a + H : ℕ) : ℝ)) * q ^ R₀)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHlin (by positivity)) (by positivity)
      _ = B_α ^ 4 * Coff * (q ^ (ε₁ * (H : ℝ)) * q ^ (ε₁ * ((7 * a + H : ℕ) : ℝ))) *
            (q ^ (4 * (a + H) - J) * q ^ R₀) := by dsimp only [Coff]; ring
      _ ≤ B_α ^ 4 * Coff * q ^ (ε * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H) - J + R₀) := by
          rw [← Real.rpow_add hq0, ← pow_add]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hq1.le ?_) (by positivity)) (by positivity)
          dsimp only [ε₁]; push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) H]
  -- Combine diagonal + off-diagonal and divide by `q ^ (4 * (a + H) + R₀)`.
  have hcomb : q ^ (4 * (a + H) + R₀) * reflectionKernel (R₀ := R₀) H J ψ α ≤
      B_α ^ 4 * max Cdiag Coff * q ^ (ε * ((a + H : ℕ) : ℝ)) *
        (q ^ (4 * (a + H) - J + R₀) + q ^ (2 * (a + H) + 2 * R₀)) := by
    have hC1 : Cdiag ≤ max Cdiag Coff := le_max_left _ _
    have hC2 : Coff ≤ max Cdiag Coff := le_max_right _ _
    have hD' : B_α ^ 4 * Cdiag * q ^ (ε * ((a + H : ℕ) : ℝ)) * q ^ (2 * (a + H) + 2 * R₀) ≤
        B_α ^ 4 * max Cdiag Coff * q ^ (ε * ((a + H : ℕ) : ℝ)) * q ^ (2 * (a + H) + 2 * R₀) := by gcongr
    have hO' : B_α ^ 4 * Coff * q ^ (ε * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H) - J + R₀) ≤
        B_α ^ 4 * max Cdiag Coff * q ^ (ε * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H) - J + R₀) := by gcongr
    linarith [hnorm_sum, hDiag_bound, hOff_bound]
  have hdiv1 : q ^ (4 * (a + H) - J + R₀) / q ^ (4 * (a + H) + R₀) = q ^ (-(J : ℤ)) := by
    rw [← zpow_natCast q (4 * (a + H) - J + R₀), ← zpow_natCast q (4 * (a + H) + R₀),
      ← zpow_sub₀ hq0.ne']
    congr 1; omega
  have hdiv2 : q ^ (2 * (a + H) + 2 * R₀) / q ^ (4 * (a + H) + R₀) =
      q ^ ((R₀ : ℤ) - 2 * ((a + H : ℕ) : ℤ)) := by
    rw [← zpow_natCast q (2 * (a + H) + 2 * R₀), ← zpow_natCast q (4 * (a + H) + R₀),
      ← zpow_sub₀ hq0.ne']
    congr 1; push_cast; ring
  have hqden_pos : 0 < q ^ (4 * (a + H) + R₀) := pow_pos hq0 _
  calc
    reflectionKernel (R₀ := R₀) H J ψ α
      = (q ^ (4 * (a + H) + R₀) * reflectionKernel (R₀ := R₀) H J ψ α) / q ^ (4 * (a + H) + R₀) := by
          field_simp [hqden_pos.ne']
    _ ≤ (B_α ^ 4 * max Cdiag Coff * q ^ (ε * ((a + H : ℕ) : ℝ)) *
          (q ^ (4 * (a + H) - J + R₀) + q ^ (2 * (a + H) + 2 * R₀))) / q ^ (4 * (a + H) + R₀) :=
        div_le_div_of_nonneg_right hcomb hqden_pos.le
    _ = B_α ^ 4 * max Cdiag Coff * q ^ (ε * ((a + H : ℕ) : ℝ)) *
          (q ^ (4 * (a + H) - J + R₀) / q ^ (4 * (a + H) + R₀) +
           q ^ (2 * (a + H) + 2 * R₀) / q ^ (4 * (a + H) + R₀)) := by ring
    _ = B_α ^ 4 * max Cdiag Coff * q ^ (ε * ((a + H : ℕ) : ℝ)) *
          (q ^ (-(J : ℤ)) + q ^ ((R₀ : ℤ) - 2 * ((a + H : ℕ) : ℤ))) := by
        rw [hdiv1, hdiv2]

/-- Immediate `J = 0` specialization of Lemma 2.5(1) for `reflectionKernelAtZero`. -/
theorem reflectionKernelAtZero_weak_bound [Fintype F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a R₀ H : ℕ}, 0 < H → H ≤ a →
      ∀ (ψ : AddChar F ℂ), ψ ≠ 1 → ∀ (α : M F a → ℂ) {B_α : ℝ}, 0 ≤ B_α →
      (∀ A : M F a, ‖α A‖ ≤ B_α) →
      reflectionKernelAtZero (R₀ := R₀) H ψ α ≤
        B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
          (1 + (Fintype.card F : ℝ) ^ ((R₀ : ℤ) - 2 * ((a + H : ℕ) : ℤ))) := by
  obtain ⟨C, hC, h⟩ := lemma25_weak_reflection_bound (F := F) hε
  refine ⟨C, hC, fun {a R₀ H} hH hHa ψ hψ α {B_α} hBα hα => ?_⟩
  have h0 := h (R₀ := R₀) hH hHa (Nat.zero_le (2 * H)) ψ hψ α hBα hα
  rw [reflectionKernel_zero_eq] at h0
  simpa using h0

end Lemma25WeakReflection
end
end OddTwin.Char3Prop26Closure


end
