import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SingularSeriesMoments
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.AmplificationSecondMoment

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AmplificationEnvelope.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

open Classical in
noncomputable def independentAmplificationEnvelope (B L T : ℕ) (τ C : ℝ)
    (S R : Finset ℕ) : ℝ :=
  B * sitePairSplitAverage (auxiliaryPrimes B) S R
    (fun A D => if amplificationSplitGood B L T τ C S R A D then 1 else 0)

open Classical in
theorem independentAmplificationEnvelope_second_identity (B L T : ℕ) (τ C : ℝ) :
    (∑ S ∈ (auxiliaryPrimes B).powerset,
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1 / (p : ℝ)) S *
    ∑ R ∈ (auxiliaryPrimes B).powerset,
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1 / (p : ℝ)) R *
      (independentAmplificationEnvelope B L T τ C S R)^2) =
    (B : ℝ)^2 * twoSiteSplitProbability (auxiliaryPrimes B) (bothAmplificationSplitsGood B L T τ C) := by
  let F := fun S R A D => if amplificationSplitGood B L T τ C S R A D then (1 : ℝ) else 0
  have hp : (∑ x : TwoSiteSplit (auxiliaryPrimes B), twoSiteSplitMass (auxiliaryPrimes B) x *
      F x.site₁.val x.site₂.val x.first₁.val x.first₂.val *
      F x.site₁.val x.site₂.val x.second₁.val x.second₂.val) =
      twoSiteSplitProbability (auxiliaryPrimes B) (bothAmplificationSplitsGood B L T τ C) := by
    apply sum_congr rfl
    intro x _
    unfold F bothAmplificationSplitsGood
    by_cases h₁ : amplificationSplitGood B L T τ C x.site₁.val x.site₂.val x.first₁.val x.first₂.val <;>
    by_cases h₂ : amplificationSplitGood B L T τ C x.site₁.val x.site₂.val x.second₁.val x.second₂.val <;>
      simp only [h₁, h₂, and_self, and_false, false_and, ite_true, ite_false, mul_one, mul_zero]
  rw [← hp, twoSiteSplit_product]
  simp only [independentAmplificationEnvelope, mul_sum]
  apply sum_congr rfl
  intro S _
  apply sum_congr rfl
  intro R _
  dsimp only [F]
  ring

theorem independentAmplificationEnvelope_second_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∀ (L : ℕ) (τ C : ℝ), ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop,
      ∀ T : ℕ, 0 < T → (T : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * B) →
      (∑ S ∈ (auxiliaryPrimes B).powerset,
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1 / (p : ℝ)) S *
      ∑ R ∈ (auxiliaryPrimes B).powerset,
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1 / (p : ℝ)) R *
        (independentAmplificationEnvelope B L T τ C S R)^2) ≤ K := by
  intro L τ C
  obtain ⟨K, hK, hb⟩ := amplification_second_moment_probability hFord hM L τ C
  refine ⟨K, hK, ?_⟩
  filter_upwards [hb, eventually_gt_atTop 0] with B hB hB0
  intro T hT hTsize
  rw [independentAmplificationEnvelope_second_identity]
  have hz : (B : ℝ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Nat.ne_of_gt hB0))
  calc
    _ ≤ (B : ℝ)^2 * (K / (B : ℝ)^2) :=
      mul_le_mul_of_nonneg_left (hB T hT hTsize) (sq_nonneg _)
    _ = K := by field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AmplificationPointBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem subsetRetentionMass_sum {P S : Finset ℕ} (hS : S ⊆ P) :
    (∑ A ∈ P.powerset, subsetRetentionMass S A) = 1 := by
  have hs := subsetRetentionMass_sum_support hS (fun _ => 1)
  simp only [mul_one] at hs
  rw [hs]
  calc
    _ = ∑ A ∈ S.powerset, bernoulliSubsetMass S (fun _ => (1 / 2 : ℝ)) A := by
      apply sum_congr rfl
      intro A hA
      exact (bernoulliHalf_eq_retention (mem_powerset.mp hA)).symm
    _ = 1 := bernoulliSubsetMass_sum _ _

theorem sitePairSplitAverage_const_one {P S T : Finset ℕ} (hS : S ⊆ P) (hT : T ⊆ P) :
    sitePairSplitAverage P S T (fun _ _ => 1) = 1 := by
  unfold sitePairSplitAverage
  simp only [mul_one, ← sum_mul_sum, subsetRetentionMass_sum hS, subsetRetentionMass_sum hT]

theorem sitePairSplitAverage_mono (P S T : Finset ℕ) (F G : Finset ℕ → Finset ℕ → ℝ)
    (hFG : ∀ A ⊆ P, ∀ D ⊆ P, F A D ≤ G A D) :
    sitePairSplitAverage P S T F ≤ sitePairSplitAverage P S T G := by
  apply sum_le_sum
  intro A hA
  apply sum_le_sum
  intro D hD
  exact mul_le_mul_of_nonneg_left (hFG A (mem_powerset.mp hA) D (mem_powerset.mp hD))
    (mul_nonneg (subsetRetentionMass_nonneg _ _) (subsetRetentionMass_nonneg _ _))

open Classical in
theorem independentAmplificationEnvelope_nonneg (B L T : ℕ) (τ C : ℝ) (S R : Finset ℕ) :
    0 ≤ independentAmplificationEnvelope B L T τ C S R := by
  unfold independentAmplificationEnvelope sitePairSplitAverage
  apply mul_nonneg (Nat.cast_nonneg _)
  apply sum_nonneg
  intro A _
  apply sum_nonneg
  intro D _
  apply mul_nonneg (mul_nonneg (subsetRetentionMass_nonneg _ _) (subsetRetentionMass_nonneg _ _))
  dsimp only
  split_ifs <;> norm_num

open Classical in
theorem independentAmplificationEnvelope_le {B L T : ℕ} {τ C : ℝ} {S R : Finset ℕ}
    (hS : S ⊆ auxiliaryPrimes B) (hR : R ⊆ auxiliaryPrimes B) :
    independentAmplificationEnvelope B L T τ C S R ≤ B := by
  have hh := sitePairSplitAverage_mono (auxiliaryPrimes B) S R
    (fun A D => if amplificationSplitGood B L T τ C S R A D then (1 : ℝ) else 0)
    (fun _ _ => 1) (by intros; split_ifs <;> norm_num)
  rw [sitePairSplitAverage_const_one hS hR] at hh
  exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg B)).trans_eq (mul_one _)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/WeightedAmplification.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

open Classical in
noncomputable def independentWeightedAmplification (B L : ℕ) (τ C : ℝ)
    (w : ℕ → ℕ → ℝ) (S R : Finset ℕ) : ℝ :=
  B * sitePairSplitAverage (auxiliaryPrimes B) S R (fun A D =>
    if RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C D ∧
      RegularPrimeSet B L τ C (S \ A) ∧ RegularPrimeSet B L τ C (R \ D)
    then w (∏ p ∈ A, p) (∏ p ∈ D, p) else 0)

open Classical in
theorem independentWeightedAmplification_nonneg (B L : ℕ) (τ C : ℝ)
    (w : ℕ → ℕ → ℝ) (hw : ∀ a c, 0 ≤ w a c) (S R : Finset ℕ) :
    0 ≤ independentWeightedAmplification B L τ C w S R := by
  unfold independentWeightedAmplification sitePairSplitAverage
  apply mul_nonneg (Nat.cast_nonneg _)
  apply sum_nonneg
  intro A _
  apply sum_nonneg
  intro D _
  apply mul_nonneg (mul_nonneg (subsetRetentionMass_nonneg _ _) (subsetRetentionMass_nonneg _ _))
  dsimp only
  split_ifs
  · exact hw _ _
  · exact le_rfl

open Classical in
theorem independentWeightedAmplification_le_envelope (B L T : ℕ) (τ C : ℝ)
    (w : ℕ → ℕ → ℝ) (hw : ∀ a c, w a c ≤ 1)
    (hsupp : ∀ a c, (a, c) ∉ amplificationCoefficientPairs B T → w a c = 0)
    (S R : Finset ℕ) :
    independentWeightedAmplification B L τ C w S R ≤ independentAmplificationEnvelope B L T τ C S R := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg B)
  apply sitePairSplitAverage_mono
  intro A _ D _
  unfold amplificationSplitGood
  by_cases hr : RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C D ∧
      RegularPrimeSet B L τ C (S \ A) ∧ RegularPrimeSet B L τ C (R \ D)
  · by_cases hp : (∏ p ∈ A, p, ∏ p ∈ D, p) ∈ amplificationCoefficientPairs B T
    · simp only [hr, hp, true_and, ite_true]
      exact hw _ _
    · simp only [hr, hp, false_and, and_self, ite_true, ite_false, hsupp _ _ hp, le_refl]
  · simp only [hr, and_false, ite_false, le_refl]

theorem weightedAmplification_second_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∀ (L : ℕ) (τ C : ℝ), ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop,
      ∀ (T : ℕ) (w : ℕ → ℕ → ℝ), 0 < T → (T : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * B) →
      (∀ a c, 0 ≤ w a c ∧ w a c ≤ 1) →
      (∀ a c, (a, c) ∉ amplificationCoefficientPairs B T → w a c = 0) →
      (∑ S ∈ (auxiliaryPrimes B).powerset,
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1 / (p : ℝ)) S *
      ∑ R ∈ (auxiliaryPrimes B).powerset,
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1 / (p : ℝ)) R *
        (independentWeightedAmplification B L τ C w S R)^2) ≤ K := by
  intro L τ C
  obtain ⟨K, hK, hb⟩ := independentAmplificationEnvelope_second_bound hFord hM L τ C
  refine ⟨K, hK, ?_⟩
  filter_upwards [hb] with B hB
  intro T w hT hTsize hw hsupp
  apply le_trans _ (hB T hT hTsize)
  apply sum_le_sum
  intro S hS
  have hnonneg (A : Finset ℕ) (hA : A ⊆ auxiliaryPrimes B) :
      0 ≤ bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1 / (p : ℝ)) A := by
    apply bernoulliSubsetMass_nonneg hA
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (auxiliaryPrimes_prime B p hp).one_le
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (auxiliaryPrimes_prime B p hp).pos
    exact ⟨by positivity, (div_le_one hp0).mpr hp1⟩
  apply mul_le_mul_of_nonneg_left _ (hnonneg S (mem_powerset.mp hS))
  apply sum_le_sum
  intro R hR
  apply mul_le_mul_of_nonneg_left _ (hnonneg R (mem_powerset.mp hR))
  have hx := independentWeightedAmplification_nonneg B L τ C w (fun a c => (hw a c).1) S R
  have hy := independentAmplificationEnvelope_nonneg B L T τ C S R
  exact (sq_le_sq₀ hx hy).mpr
    (independentWeightedAmplification_le_envelope B L T τ C w (fun a c => (hw a c).2) hsupp S R)

end JointDickman

end OAI

end
