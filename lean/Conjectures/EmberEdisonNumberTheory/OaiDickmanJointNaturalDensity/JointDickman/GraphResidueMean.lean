import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TensorCutoff
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FiniteChannels
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ConditionalFairSplit
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.InteriorAmplificationWindows
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.MonotoneSumComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RegularPrefixChoices
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogErrorAllCutoffs
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.KernelDifferenceMoments
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LargeDivisorReciprocals
import Mathlib.NumberTheory.Harmonic.Bounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwoFormLocalBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BernoulliComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SampledSiteResponse

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/FairSplitChannel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open scoped BigOperators

noncomputable def fairRetentionBitMass (hit retained : Bool) : ℝ :=
  if hit then bernoulliBitMass (1 / 2) retained else if retained then 0 else 1

theorem fairRetentionBitMass_nonneg (hit retained : Bool) :
    0 ≤ fairRetentionBitMass hit retained := by
  cases hit <;> cases retained <;> norm_num [fairRetentionBitMass, bernoulliBitMass]

theorem fairRetentionBitMass_sum (hit : Bool) : ∑ retained, fairRetentionBitMass hit retained = 1 := by
  cases hit <;> norm_num [fairRetentionBitMass, bernoulliBitMass, Fintype.sum_bool]

theorem conditionalFairSplitMass_factor (hit b c : Bool) :
    conditionalFairSplitMass hit (b, c) =
      fairRetentionBitMass hit b * fairRetentionBitMass hit c := by
  cases hit <;> cases b <;> cases c <;>
    norm_num [conditionalFairSplitMass, fairRetentionBitMass, bernoulliBitMass]

theorem fairRetentionBitMass_marginal (q : ℝ) (b : Bool) :
    (∑ hit, bernoulliBitMass q hit * fairRetentionBitMass hit b) = bernoulliBitMass (q / 2) b := by
  cases b <;> simp [fairRetentionBitMass, bernoulliBitMass] <;> ring

noncomputable def bernoulliSiteMass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (x : ι → Bool) : ℝ := finiteProductMass (fun i => bernoulliBitMass (q i)) x

noncomputable def fairRetentionMass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → Bool) : ℝ := finiteProductMass (fun i => fairRetentionBitMass (x i)) y

theorem fairRetentionMass_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → Bool) : 0 ≤ fairRetentionMass x y :=
  finiteProductMass_nonneg _ (fun i => fairRetentionBitMass_nonneg (x i)) y

theorem fairRetentionMass_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → Bool) : ∑ y, fairRetentionMass x y = 1 :=
  finiteProductMass_sum _ (fun i => fairRetentionBitMass_sum (x i))

theorem bernoulliSiteMass_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) : ∑ x, bernoulliSiteMass q x = 1 :=
  finiteProductMass_sum _ (fun i => bernoulliBitMass_sum (q i))

theorem bernoulliSiteMass_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (x : ι → Bool) :
    0 ≤ bernoulliSiteMass q x :=
  finiteProductMass_nonneg _ (fun i => bernoulliBitMass_nonneg (hq i)) x

theorem fairRetentionMass_joint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (y z : ι → Bool) :
    (∑ x, bernoulliSiteMass q x * fairRetentionMass x y * fairRetentionMass x z) =
      sameSiteTwoSplitProductMass q (fun i => (y i, z i)) := by
  classical
  have hp (x : ι → Bool) :
      bernoulliSiteMass q x * fairRetentionMass x y * fairRetentionMass x z =
        ∏ i, bernoulliBitMass (q i) (x i) * fairRetentionBitMass (x i) (y i) *
          fairRetentionBitMass (x i) (z i) := by
    simp only [bernoulliSiteMass, fairRetentionMass, finiteProductMass, Finset.prod_mul_distrib]
  simp_rw [hp]
  rw [← Fintype.prod_sum (fun i hit => bernoulliBitMass (q i) hit *
    fairRetentionBitMass hit (y i) * fairRetentionBitMass hit (z i))]
  unfold sameSiteTwoSplitProductMass finiteProductMass
  apply Finset.prod_congr rfl
  intro i _
  unfold sameSiteTwoSplitMass
  apply Finset.sum_congr rfl
  intro hit _
  rw [conditionalFairSplitMass_factor]
  ring

theorem fairRetentionMass_marginal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (y : ι → Bool) :
    (∑ x, bernoulliSiteMass q x * fairRetentionMass x y) =
      bernoulliSiteMass (fun i => q i / 2) y := by
  classical
  simp only [bernoulliSiteMass, fairRetentionMass, finiteProductMass, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i hit => bernoulliBitMass (q i) hit *
    fairRetentionBitMass hit (y i))]
  simp_rw [fairRetentionBitMass_marginal]

noncomputable def fairSplitAverage {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → Bool) (f : (ι → Bool) → ℝ) : ℝ := ∑ y, fairRetentionMass x y * f y

theorem fairSplitAverage_bilinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (f g : (ι → Bool) → ℝ) :
    (∑ x, bernoulliSiteMass q x * fairSplitAverage x f * fairSplitAverage x g) =
      ∑ z, sameSiteTwoSplitProductMass q z * f (fun i => (z i).1) * g (fun i => (z i).2) := by
  classical
  calc
    _ = ∑ z, ∑ y, (∑ x, bernoulliSiteMass q x * fairRetentionMass x y * fairRetentionMass x z) *
        f y * g z := by
      unfold fairSplitAverage
      simp only [mul_assoc]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ z, ∑ y, sameSiteTwoSplitProductMass q (fun i => (y i, z i)) * f y * g z := by
      simp_rw [fairRetentionMass_joint]
    _ = ∑ y, ∑ z, sameSiteTwoSplitProductMass q (fun i => (y i, z i)) * f y * g z :=
      Finset.sum_comm
    _ = ∑ yz : (ι → Bool) × (ι → Bool),
        sameSiteTwoSplitProductMass q (fun i => (yz.1 i, yz.2 i)) * f yz.1 * g yz.2 :=
      (Fintype.sum_prod_type (fun yz : (ι → Bool) × (ι → Bool) =>
        sameSiteTwoSplitProductMass q (fun i => (yz.1 i, yz.2 i)) * f yz.1 * g yz.2)).symm
    _ = _ := ((Equiv.arrowProdEquivProdArrow ι (fun _ => Bool) (fun _ => Bool)).sum_comp
      (fun yz => sameSiteTwoSplitProductMass q (fun i => (yz.1 i, yz.2 i)) * f yz.1 * g yz.2)).symm

theorem fairSplitAverage_marginal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (f : (ι → Bool) → ℝ) :
    (∑ x, bernoulliSiteMass q x * fairSplitAverage x f) =
      ∑ y, bernoulliSiteMass (fun i => q i / 2) y * f y := by
  classical
  unfold fairSplitAverage
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [← mul_assoc]
  rw [← Finset.sum_mul, fairRetentionMass_marginal]

noncomputable def fairSplitTransition {ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (cell : (ι → Bool) → A) (x : ι → Bool) (a : A) : ℝ := by
  classical
  exact ∑ y, if cell y = a then fairRetentionMass x y else 0

theorem fairSplitTransition_eq_average {ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (cell : (ι → Bool) → A) (x : ι → Bool) (a : A) :
    fairSplitTransition cell x a = fairSplitAverage x (fun y => if cell y = a then 1 else 0) := by
  classical
  unfold fairSplitTransition fairSplitAverage
  apply Finset.sum_congr rfl
  intro y _
  split_ifs <;> simp_all

theorem fairSplitTransition_twoSplit_mass {ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (q : ι → ℝ) (cell : (ι → Bool) → A) (a b : A) :
    (∑ x, bernoulliSiteMass q x * fairSplitTransition cell x a * fairSplitTransition cell x b) =
      ∑ z, if cell (fun i => (z i).1) = a ∧ cell (fun i => (z i).2) = b then
        sameSiteTwoSplitProductMass q z else 0 := by
  classical
  simp_rw [fairSplitTransition_eq_average]
  rw [fairSplitAverage_bilinear]
  apply Finset.sum_congr rfl
  intro z _
  by_cases ha : cell (fun i => (z i).1) = a <;>
    by_cases hb : cell (fun i => (z i).2) = b <;> simp [ha, hb]


theorem fairSplitTransition_twoSplitKernel {ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (q : ι → ℝ) (cell : (ι → Bool) → A) (μ : A → ℝ) (a b : A) :
    finiteTwoSplitKernel (bernoulliSiteMass q) μ (fairSplitTransition cell) a b =
      (∑ z, if cell (fun i => (z i).1) = a ∧ cell (fun i => (z i).2) = b then
        sameSiteTwoSplitProductMass q z else 0) / (μ a * μ b) := by
  unfold finiteTwoSplitKernel
  rw [fairSplitTransition_twoSplit_mass]

noncomputable def retainedPrimeProduct (Q : Finset ℕ) (y : Q → Bool) : ℕ :=
  ∏ p, if y p then p.val else 1

theorem actualSplitProducts_eq_retained (Q : Finset ℕ) (z : Q → Bool × Bool) :
    actualSplitProducts Q z =
      (retainedPrimeProduct Q (fun p => (z p).1), retainedPrimeProduct Q (fun p => (z p).2)) := rfl


noncomputable def fairSplitPrimeCell (Q : Finset ℕ) (A : Set ℕ) (x : Q → Bool) : ℝ := by
  classical
  exact fairSplitAverage x (fun y => if retainedPrimeProduct Q y ∈ A then 1 else 0)

open Classical in
theorem fairSplitPrimeCell_eq (Q : Finset ℕ) (A : Set ℕ) (x : Q → Bool) :
    fairSplitPrimeCell Q A x =
      ∑ y, if retainedPrimeProduct Q y ∈ A then fairRetentionMass x y else 0 := by
  unfold fairSplitPrimeCell fairSplitAverage
  apply Finset.sum_congr rfl
  intro y _
  split_ifs <;> simp_all

open Classical in

theorem fairSplitPrimeCell_joint (Q : Finset ℕ) (q : Q → ℝ) (A B : Set ℕ) :
    (∑ x, bernoulliSiteMass q x * fairSplitPrimeCell Q A x * fairSplitPrimeCell Q B x) =
      ∑ z, if (actualSplitProducts Q z).1 ∈ A ∧ (actualSplitProducts Q z).2 ∈ B then
        sameSiteTwoSplitProductMass q z else 0 := by
  unfold fairSplitPrimeCell
  rw [fairSplitAverage_bilinear]
  apply Finset.sum_congr rfl
  intro z _
  rw [actualSplitProducts_eq_retained]
  by_cases ha : retainedPrimeProduct Q (fun p => (z p).1) ∈ A <;>
    by_cases hb : retainedPrimeProduct Q (fun p => (z p).2) ∈ B <;> simp [ha, hb]

open Classical in

theorem fairSplitPrimeCell_marginal (Q : Finset ℕ) (A : Set ℕ) :
    (∑ x, bernoulliSiteMass (fun p : Q => 1 / (p.val : ℝ)) x * fairSplitPrimeCell Q A x) =
      ∑ y, if retainedPrimeProduct Q y ∈ A then
        bernoulliSiteMass (fun p : Q => 1 / (2 * (p.val : ℝ))) y else 0 := by
  unfold fairSplitPrimeCell
  rw [fairSplitAverage_marginal]
  have hq : (fun p : Q => (1 / (p.val : ℝ)) / 2) = (fun p : Q => 1 / (2 * (p.val : ℝ))) := by
    funext p
    rw [div_div, mul_comm (p.val : ℝ) 2]
  rw [hq]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : retainedPrimeProduct Q y ∈ A <;> simp [h]

open Classical in

theorem fairPrimeTransition_twoSplitKernel {A : Type*} [DecidableEq A]
    (Q : Finset ℕ) (q : Q → ℝ) (cell : ℕ → A) (μ : A → ℝ) (a b : A) :
    finiteTwoSplitKernel (bernoulliSiteMass q) μ
      (fairSplitTransition (fun y => cell (retainedPrimeProduct Q y))) a b =
      (∑ z, if cell (actualSplitProducts Q z).1 = a ∧ cell (actualSplitProducts Q z).2 = b then
        sameSiteTwoSplitProductMass q z else 0) / (μ a * μ b) := by
  rw [fairSplitTransition_twoSplitKernel]
  rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/RemainingSplitRegularity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

open Classical in
theorem fair_selected_remaining_regularity_loss
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {κ : ℝ} (hκ : 0 < κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : ℕ) (τ : ℝ), 0 < L → 0 < τ →
      ∃ ε : ℕ → ℝ, (∀ B, 0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B : ℕ in atTop, ∀ (A : Finset ℕ) (C : ℝ), 0 ≤ C → A ⊆ auxiliaryPrimes B →
          (∏ p ∈ A, p : ℕ) ≤ Real.exp (κ * B) →
          (∑ R ∈ (auxiliaryPrimes B).powerset,
            if RegularPrimeSet B L τ C R then 0 else fairSelectedRemainingMass (auxiliaryPrimes B) A R) ≤
            bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1 / 2 : ℝ) / p) A *
              K * (ε B + Real.exp (-(1 / 10 : ℝ) * C)) := by
  obtain ⟨K, hK, hbound⟩ := remaining_prime_regularity_loss hM hκ
  refine ⟨K, hK, ?_⟩
  intro L τ hL hτ
  obtain ⟨ε, hε, hlim, hevent⟩ := hbound L τ hL hτ
  refine ⟨ε, hε, hlim, ?_⟩
  filter_upwards [hevent] with B hB
  intro A C hC hA hprod
  rw [fairSelectedRemainingMass_bad B L τ C hA, mul_assoc]
  apply mul_le_mul_of_nonneg_left (hB A C hC hA hprod)
  apply bernoulliSubsetMass_nonneg hA
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.two_le
  refine ⟨by positivity, ?_⟩
  exact (div_le_one (by linarith only [hp2] : (0 : ℝ) < p)).mpr (by linarith only [hp2])

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/FairSplitPairRegularity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

theorem fairSelectedRemainingMass_nonneg {P A R : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hA : A ⊆ P) (hR : R ⊆ P) :
    0 ≤ fairSelectedRemainingMass P A R := by
  unfold fairSelectedRemainingMass
  split_ifs
  · apply mul_nonneg _ (by positivity)
    apply bernoulliSubsetMass_nonneg (union_subset hA hR)
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
  · exact le_rfl

theorem fairSelectedRemainingMass_sum {P A : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hA : A ⊆ P) :
    (∑ R ∈ P.powerset, fairSelectedRemainingMass P A R) =
      bernoulliSubsetMass P (fun p => (1 / 2 : ℝ) / p) A := by
  calc
    _ = ∑ R ∈ P.powerset,
        bernoulliSubsetMass P (fun p => (1 / 2 : ℝ) / p) A *
          bernoulliSubsetMass P (remainingPrimeParameter A) R := by
      apply sum_congr rfl
      intro R hR
      exact fairSelectedRemainingMass_factor hP hA (mem_powerset.mp hR)
    _ = _ := by rw [← mul_sum, bernoulliSubsetMass_sum, mul_one]

open Classical in
noncomputable def fairRemainingPairFailure (B L : ℕ) (τ C : ℝ) (A D : Finset ℕ) : ℝ :=
  ∑ R ∈ (auxiliaryPrimes B).powerset, ∑ Q ∈ (auxiliaryPrimes B).powerset,
    if RegularPrimeSet B L τ C R ∧ RegularPrimeSet B L τ C Q then 0 else
      fairSelectedRemainingMass (auxiliaryPrimes B) A R *
        fairSelectedRemainingMass (auxiliaryPrimes B) D Q

open Classical in
theorem fairRemainingPairFailure_union (B L : ℕ) (τ C : ℝ) {A D : Finset ℕ}
    (hA : A ⊆ auxiliaryPrimes B) (hD : D ⊆ auxiliaryPrimes B) :
    fairRemainingPairFailure B L τ C A D ≤
      (∑ R ∈ (auxiliaryPrimes B).powerset,
        if RegularPrimeSet B L τ C R then 0 else fairSelectedRemainingMass (auxiliaryPrimes B) A R) *
          bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1 / 2 : ℝ) / p) D +
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1 / 2 : ℝ) / p) A *
        (∑ Q ∈ (auxiliaryPrimes B).powerset,
          if RegularPrimeSet B L τ C Q then 0 else fairSelectedRemainingMass (auxiliaryPrimes B) D Q) := by
  classical
  have hP : ∀ p ∈ auxiliaryPrimes B, p.Prime := auxiliaryPrimes_prime B
  rw [← fairSelectedRemainingMass_sum hP hD, ← fairSelectedRemainingMass_sum hP hA,
    sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
  unfold fairRemainingPairFailure
  apply sum_le_sum
  intro R hR
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro Q hQ
  have hx := fairSelectedRemainingMass_nonneg hP hA (mem_powerset.mp hR)
  have hy := fairSelectedRemainingMass_nonneg hP hD (mem_powerset.mp hQ)
  by_cases hr : RegularPrimeSet B L τ C R <;> by_cases hq : RegularPrimeSet B L τ C Q
  all_goals simp only [hr, hq, and_self, and_true, and_false, ite_true, ite_false,
    zero_mul, mul_zero, zero_add, add_zero]
  all_goals nlinarith only [mul_nonneg hx hy]


theorem fair_remaining_pair_regularity_loss
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {κ : ℝ} (hκ : 0 < κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : ℕ) (τ : ℝ), 0 < L → 0 < τ →
      ∃ ε : ℕ → ℝ, (∀ B, 0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B : ℕ in atTop, ∀ (A D : Finset ℕ) (C : ℝ), 0 ≤ C →
          A ⊆ auxiliaryPrimes B → D ⊆ auxiliaryPrimes B →
          (∏ p ∈ A, p : ℕ) ≤ Real.exp (κ * B) →
          (∏ p ∈ D, p : ℕ) ≤ Real.exp (κ * B) →
          fairRemainingPairFailure B L τ C A D ≤
            (bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1 / 2 : ℝ) / p) A *
              bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1 / 2 : ℝ) / p) D) *
                K * (ε B + Real.exp (-(1 / 10 : ℝ) * C)) := by
  obtain ⟨K, hK, hbound⟩ := fair_selected_remaining_regularity_loss hM hκ
  refine ⟨2 * K, by positivity, ?_⟩
  intro L τ hL hτ
  obtain ⟨ε, hε0, hε, hevent⟩ := hbound L τ hL hτ
  refine ⟨ε, hε0, hε, ?_⟩
  filter_upwards [hevent] with B hb
  intro A D C hC hA hD ha hd
  have hq : ∀ p ∈ auxiliaryPrimes B, 0 ≤ (1 / 2 : ℝ) / p ∧ (1 / 2 : ℝ) / p ≤ 1 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (auxiliaryPrimes_prime B p hp).two_le
    exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
  have hA0 := bernoulliSubsetMass_nonneg hA hq
  have hD0 := bernoulliSubsetMass_nonneg hD hq
  have ha' := mul_le_mul_of_nonneg_right (hb A C hC hA ha) hD0
  have hd' := mul_le_mul_of_nonneg_left (hb D C hC hD hd) hA0
  have hu := fairRemainingPairFailure_union B L τ C hA hD
  nlinarith only [hu, ha', hd']

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/AmplificationFirstMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

noncomputable def amplificationNarrowPairs (B T : ℕ) : Finset (ℕ × ℕ) :=
  (amplificationLowerC B).biUnion fun c => (amplificationLowerA T c).image fun a => (a, c)

theorem amplificationNarrowPairs_subset {B T : ℕ} (hB : 0 < B) (hT : 0 < T) :
    amplificationNarrowPairs B T ⊆ amplificationCoefficientPairs B T := by
  intro ac hac
  obtain ⟨c, hc, hca⟩ := mem_biUnion.mp hac
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hca
  exact amplificationLowerPair_mem hB hT hc ha

theorem amplificationNarrowPairs_sum (B T : ℕ) (f : ℕ × ℕ → ℝ) :
    (∑ ac ∈ amplificationNarrowPairs B T, f ac) =
      ∑ c ∈ amplificationLowerC B, ∑ a ∈ amplificationLowerA T c, f (a, c) := by
  unfold amplificationNarrowPairs
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro c _
    apply sum_image
    intro a _ b _ hab
    exact (Prod.mk.inj hab).1
  · intro c _ d _ hcd
    apply disjoint_left.mpr
    intro ac hac hdc
    obtain ⟨a, _, rfl⟩ := mem_image.mp hac
    obtain ⟨b, _, hb⟩ := mem_image.mp hdc
    exact hcd (congrArg Prod.snd hb).symm

theorem amplification_lower_c_mass
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ B : ℕ in atTop,
      d ≤ ∑ c ∈ amplificationLowerC B, primeProductMass (auxiliaryPrimes B) (1 / 2) c := by
  obtain ⟨d, E, hd, _, hbound⟩ := half_primeProduct_interval_lower hSD hM hMP
  refine ⟨d / 4, by positivity, ?_⟩
  have hlim : Tendsto (fun B : ℕ => E * (B : ℝ)^(-(80 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 80)).comp
        tendsto_natCast_atTop_atTop).const_mul E)
  filter_upwards [hbound, hlim.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < d / 4))]
    with B hb hs
  have hh := hb 1 (3 / 2) (by norm_num) (by norm_num) (by norm_num)
  simp only [mul_one, mul_comm (B : ℝ) (3 / 2), amplificationLowerC] at hh ⊢
  nlinarith only [hh, hs]


theorem amplification_first_moment_lower
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ B : ℕ in atTop, ∀ T : ℕ,
      0 < T → (T : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * B) →
      d ≤ (B : ℝ) * (∑ ac ∈ amplificationCoefficientPairs B T,
        primeProductMass (auxiliaryPrimes B) (1 / 2) ac.1 *
          primeProductMass (auxiliaryPrimes B) (1 / 2) ac.2) := by
  obtain ⟨da, hda, ha⟩ := amplification_window_mass_lower hSD hM hMP
  obtain ⟨dc, hdc, hc⟩ := amplification_lower_c_mass hSD hM hMP
  refine ⟨da * dc, mul_pos hda hdc, ?_⟩
  filter_upwards [ha, hc, eventually_gt_atTop 0] with B haB hcB hB
  intro T hT hTsize
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hrows : da / (B : ℝ) *
      (∑ c ∈ amplificationLowerC B, primeProductMass (auxiliaryPrimes B) (1 / 2) c) ≤
      ∑ ac ∈ amplificationNarrowPairs B T,
        primeProductMass (auxiliaryPrimes B) (1 / 2) ac.1 *
          primeProductMass (auxiliaryPrimes B) (1 / 2) ac.2 := by
    rw [mul_sum, amplificationNarrowPairs_sum]
    apply sum_le_sum
    intro c hc
    dsimp only
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (haB T c hT hTsize hc) (auxiliaryHalfMass_nonneg B c)
  have hsub : (∑ ac ∈ amplificationNarrowPairs B T,
      primeProductMass (auxiliaryPrimes B) (1 / 2) ac.1 *
        primeProductMass (auxiliaryPrimes B) (1 / 2) ac.2) ≤
      ∑ ac ∈ amplificationCoefficientPairs B T,
        primeProductMass (auxiliaryPrimes B) (1 / 2) ac.1 *
          primeProductMass (auxiliaryPrimes B) (1 / 2) ac.2 :=
    sum_le_sum_of_subset_of_nonneg (amplificationNarrowPairs_subset hB hT)
      (fun ac _ _ => mul_nonneg (auxiliaryHalfMass_nonneg B ac.1) (auxiliaryHalfMass_nonneg B ac.2))
  calc
    da * dc = (B : ℝ) * (da / B * dc) := by field_simp
    _ ≤ (B : ℝ) * (da / B * (∑ c ∈ amplificationLowerC B,
        primeProductMass (auxiliaryPrimes B) (1 / 2) c)) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (hrows.trans hsub) hB0.le

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/AmplificationHighCoins.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def highPrimePart (Y : ℝ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun p => Y < Real.log p)

open Classical in
noncomputable def highCoinAgreement (Y : ℝ) (S : Finset ℕ) (keep : Bool) : ℝ :=
  ∑ A ∈ S.powerset,
    if A ∩ highPrimePart Y S = (if keep then highPrimePart Y S else ∅) then
      bernoulliSubsetMass S (fun _ => (1 / 2 : ℝ)) A else 0

theorem highCoinAgreement_eq (Y : ℝ) (S : Finset ℕ) (keep : Bool) :
    highCoinAgreement Y S keep = (1 / 2 : ℝ)^(highPrimePart Y S).card := by
  unfold highCoinAgreement
  rw [bernoulliSubsetMass_projection S (highPrimePart Y S)
    (if keep then highPrimePart Y S else ∅) (filter_subset _ _)
    (by cases keep <;> simp)]
  apply bernoulliSubsetMass_half
  cases keep <;> simp


theorem regular_four_high_coin_bound {B L i : ℕ} {τ C : ℝ} {A D R Q : Finset ℕ}
    (hB : 0 < (B : ℝ)) (hY : 0 < primeTailEndpoint B i)
    (hA : RegularPrimeSet B L τ C A) (hD : RegularPrimeSet B L τ C D)
    (hR : RegularPrimeSet B L τ C R) (hQ : RegularPrimeSet B L τ C Q) :
    highCoinAgreement (primeTailEndpoint B i) A true *
      highCoinAgreement (primeTailEndpoint B i) D true *
      highCoinAgreement (primeTailEndpoint B i) R false *
      highCoinAgreement (primeTailEndpoint B i) Q false ≤
      (2 : ℝ)^(4 * C) * (primeTailEndpoint B i / B)^amplificationExponent := by
  simp_rw [highCoinAgreement_eq, ← pow_add]
  apply four_tail_coin_bound hB hY
  have ha := hA.2 i
  have hd := hD.2 i
  have hr := hR.2 i
  have hq := hQ.2 i
  simp only [Nat.cast_add]
  change 4 * ((2 / 5 : ℝ) * Real.log ((B : ℝ) / primeTailEndpoint B i) - C) ≤
    (((A.filter (fun p : ℕ => primeTailEndpoint B i < Real.log p)).card : ℝ) +
      ((D.filter (fun p : ℕ => primeTailEndpoint B i < Real.log p)).card : ℝ) +
      ((R.filter (fun p : ℕ => primeTailEndpoint B i < Real.log p)).card : ℝ)) +
      ((Q.filter (fun p : ℕ => primeTailEndpoint B i < Real.log p)).card : ℝ)
  linarith only [ha, hd, hr, hq]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/HighCoinExponent.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

theorem high_coin_cutoff_identity {B Y C : ℝ} (hB : 0 < B) (hY : 0 < Y) :
    ((1 / 2 : ℝ)^((2 / 5 : ℝ) * Real.log (B / Y) - C))^4 =
      (2 : ℝ)^(4 * C) * (Y / B)^amplificationExponent := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← Real.exp_nat_mul,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_def_of_pos (div_pos hY hB), ← Real.exp_add]
  congr 1
  have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hlog : Real.log (Y / B) = -Real.log (B / Y) := by
    rw [Real.log_div hY.ne' hB.ne', Real.log_div hB.ne' hY.ne']
    ring
  rw [hhalf, hlog]
  unfold amplificationExponent
  ring

theorem high_coin_four_factor_bound {B Y C x y : ℝ} {a d : ℕ}
    (hB : 0 < B) (hY : 0 < Y)
    (ha : (2 / 5 : ℝ) * Real.log (B / Y) - C ≤ (a : ℝ))
    (hd : (2 / 5 : ℝ) * Real.log (B / Y) - C ≤ (d : ℝ))
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxbound : x ≤ (1 / 2 : ℝ)^((2 / 5 : ℝ) * Real.log (B / Y) - C))
    (hybound : y ≤ (1 / 2 : ℝ)^((2 / 5 : ℝ) * Real.log (B / Y) - C)) :
    (1 / 2 : ℝ)^a * (1 / 2 : ℝ)^d * (x * y) ≤
      (2 : ℝ)^(4 * C) * (Y / B)^amplificationExponent := by
  let q := (1 / 2 : ℝ)^((2 / 5 : ℝ) * Real.log (B / Y) - C)
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hpa : (1 / 2 : ℝ)^a ≤ q := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ha
  have hpd : (1 / 2 : ℝ)^d ≤ q := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hd
  have h1 := mul_le_mul hpa hpd (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ)^d) hq
  have h2 := mul_le_mul hxbound hybound hy hq
  have hh := mul_le_mul h1 h2 (mul_nonneg hx hy) (mul_nonneg hq hq)
  calc
    _ ≤ q * q * (q * q) := hh
    _ = q^4 := by ring
    _ = _ := high_coin_cutoff_identity hB hY

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ConsecutiveSiteMean.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem consecutive_site_mean_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (F : Finset ℕ → Finset ℕ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hF : ∀ S ∈ P.powerset, ∀ D ∈ P.powerset, |F S D| ≤ L) :
    |(∑ n ∈ range (∏ p ∈ P, p), F (P.filter (fun p => p ∣ n)) (P.filter (fun p => p ∣ n+1))) /
        (∏ p ∈ P, (p : ℝ)) -
      ∑ S ∈ P.powerset, ∑ D ∈ P.powerset,
        bernoulliSubsetMass P (fun p => 1 / (p : ℝ)) S *
          bernoulliSubsetMass P (fun p => 1 / (p : ℝ)) D * F S D| ≤
      4*L*∑ p ∈ P, 1 / (p : ℝ)^2 := by
  classical
  let G (x : P → Bool × Bool) := F (hitSites P x).1.val (hitSites P x).2.val
  have hG (x : P → Bool × Bool) : |G x| ≤ L :=
    hF _ (hitSites P x).1.property _ (hitSites P x).2.property
  have hc := consecutive_crt_mean P hP G
  simp only [G, hitSites_consecutive] at hc
  have hi := pairHitSites_sum P (fun p => 1 / (p : ℝ)) F
  have ht := finiteMass_test_bound_of_l1
    (fun x => finiteProductMass (fun p : P => consecutiveHitMass (1 / (p.val : ℝ))) x)
    (fun x => finiteProductMass (fun p : P => independentHitMass (1 / (p.val : ℝ))) x)
    (fun x => (G x : ℂ)) hL
    (fun x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hG x)
    (consecutive_prime_product_l1 P hP)
  have ht' : |(∑ x, finiteProductMass (fun p : P => consecutiveHitMass (1 / (p.val : ℝ))) x * G x) -
      (∑ x, finiteProductMass (fun p : P => independentHitMass (1 / (p.val : ℝ))) x * G x)| ≤
        L*(4*∑ p ∈ P, 1 / (p : ℝ)^2) := by
    simpa only [← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] using ht
  rw [hc, ← hi]
  convert ht' using 1; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ResidueCentering.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open scoped BigOperators

noncomputable def finiteResidueAverage {R : Type*} [Fintype R] (f : R → ℝ) : ℝ :=
  (∑ r, f r) / Fintype.card R

theorem finiteResidueAverage_add {R : Type*} [Fintype R] (f g : R → ℝ) :
    finiteResidueAverage (fun r => f r + g r) =
      finiteResidueAverage f + finiteResidueAverage g := by
  simp [finiteResidueAverage, Finset.sum_add_distrib, add_div]

theorem finiteResidueAverage_sub {R : Type*} [Fintype R] (f g : R → ℝ) :
    finiteResidueAverage (fun r => f r - g r) =
      finiteResidueAverage f - finiteResidueAverage g := by
  simp [finiteResidueAverage, Finset.sum_sub_distrib, sub_div]

theorem finiteResidueAverage_mul_const {R : Type*} [Fintype R] (f : R → ℝ) (c : ℝ) :
    finiteResidueAverage (fun r => f r * c) = finiteResidueAverage f * c := by
  simp only [finiteResidueAverage, ← Finset.sum_mul]
  ring

theorem finiteResidueAverage_const_mul {R : Type*} [Fintype R] (f : R → ℝ) (c : ℝ) :
    finiteResidueAverage (fun r => c * f r) = c * finiteResidueAverage f := by
  simp only [finiteResidueAverage, ← Finset.mul_sum]
  ring

theorem finiteResidueAverage_div_const {R : Type*} [Fintype R] (f : R → ℝ) (c : ℝ) :
    finiteResidueAverage (fun r => f r / c) = finiteResidueAverage f / c := by
  simp only [finiteResidueAverage, ← Finset.sum_div]
  ring

theorem finiteResidueAverage_sum {S R : Type*} [Fintype S] [Fintype R] (f : S → R → ℝ) :
    finiteResidueAverage (fun r => ∑ s, f s r) = ∑ s, finiteResidueAverage (f s) := by
  unfold finiteResidueAverage
  rw [Finset.sum_comm, Finset.sum_div]

theorem finiteResidueAverage_const {R : Type*} [Fintype R] [Nonempty R] (c : ℝ) :
    finiteResidueAverage (fun _ : R => c) = c := by
  have hn : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [finiteResidueAverage, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c hn

theorem finiteResidueAverage_abs_le {R : Type*} [Fintype R] [Nonempty R]
    (f : R → ℝ) {ε : ℝ} (hf : ∀ r, |f r| ≤ ε) : |finiteResidueAverage f| ≤ ε := by
  have hn : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  calc
    |finiteResidueAverage f| = |∑ r, f r| / (Fintype.card R : ℝ) := by
      simp only [finiteResidueAverage, abs_div, abs_of_pos hn]
    _ ≤ (∑ r, |f r|) / (Fintype.card R : ℝ) :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hn.le
    _ ≤ (∑ _r : R, ε) / (Fintype.card R : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun r _ => hf r)) hn.le
    _ = ε := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_div_cancel_left₀ ε hn.ne'

noncomputable def residueCenteredTransition {Ω D R : Type*} [Fintype R]
    (p : Ω → D × R → ℝ) (s : Ω) (a : D × R) : ℝ :=
  p s a - finiteResidueAverage (fun t => p s (a.1, t))

theorem residueCenteredTransition_average {Ω D R : Type*} [Fintype R] [Nonempty R]
    (p : Ω → D × R → ℝ) (s : Ω) (d : D) :
    finiteResidueAverage (fun r => residueCenteredTransition p s (d, r)) = 0 := by
  unfold residueCenteredTransition
  change finiteResidueAverage (fun r => p s (d, r) -
    finiteResidueAverage (fun t => p s (d, t))) = 0
  rw [finiteResidueAverage_sub, finiteResidueAverage_const, sub_self]


theorem finiteChannel_residueCentered {Ω D R : Type*} [Fintype Ω] [Fintype D] [Fintype R]
    (w : Ω → ℝ) (μ : D → ℝ) (p : Ω → D × R → ℝ) (f : Ω → ℝ) (d : D) (r : R) :
    finiteChannel w (fun a : D × R => μ a.1) (residueCenteredTransition p) f (d, r) =
      finiteChannel w (fun a : D × R => μ a.1) p f (d, r) -
        finiteResidueAverage (fun t => finiteChannel w (fun a : D × R => μ a.1) p f (d, t)) := by
  have hp (s : Ω) : w s * residueCenteredTransition p s (d, r) * f s =
      w s * p s (d, r) * f s - finiteResidueAverage (fun t => w s * p s (d, t) * f s) := by
    rw [finiteResidueAverage_mul_const, finiteResidueAverage_const_mul]
    unfold residueCenteredTransition
    ring
  unfold finiteChannel
  simp_rw [hp]
  rw [Finset.sum_sub_distrib, sub_div, finiteResidueAverage_div_const, finiteResidueAverage_sum]

noncomputable def residueCenteredKernel {D R : Type*} [Fintype R]
    (K : D × R → D × R → ℝ) (a b : D × R) : ℝ :=
  K a b - finiteResidueAverage (fun t => K (a.1, t) b) -
    finiteResidueAverage (fun u => K a (b.1, u)) +
      finiteResidueAverage (fun t => finiteResidueAverage (fun u => K (a.1, t) (b.1, u)))


theorem finiteTwoSplitKernel_residueCentered {Ω D R : Type*}
    [Fintype Ω] [Fintype R] (w : Ω → ℝ) (μ : D → ℝ) (p : Ω → D × R → ℝ)
    (d e : D) (r s : R) :
    finiteTwoSplitKernel w (fun a : D × R => μ a.1) (residueCenteredTransition p) (d, r) (e, s) =
      residueCenteredKernel (finiteTwoSplitKernel w (fun a : D × R => μ a.1) p) (d, r) (e, s) := by
  have hp (x : Ω) : w x * residueCenteredTransition p x (d, r) *
      residueCenteredTransition p x (e, s) =
      w x * p x (d, r) * p x (e, s) -
        finiteResidueAverage (fun t => w x * p x (d, t) * p x (e, s)) -
        finiteResidueAverage (fun u => w x * p x (d, r) * p x (e, u)) +
        finiteResidueAverage (fun t => finiteResidueAverage (fun u => w x * p x (d, t) * p x (e, u))) := by
    simp only [finiteResidueAverage_mul_const, finiteResidueAverage_const_mul]
    unfold residueCenteredTransition
    ring
  unfold finiteTwoSplitKernel residueCenteredKernel
  simp_rw [hp, finiteResidueAverage_div_const, finiteResidueAverage_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, add_div, sub_div]

theorem residueCenteredKernel_sub_base {D R : Type*} [Fintype R] [Nonempty R]
    (K : D × R → D × R → ℝ) (G : D → D → ℝ) (d e : D) (r s : R) :
    residueCenteredKernel K (d, r) (e, s) =
      residueCenteredKernel (fun a b => K a b - G a.1 b.1) (d, r) (e, s) := by
  unfold residueCenteredKernel
  simp_rw [finiteResidueAverage_sub, finiteResidueAverage_const]
  ring


theorem residueCenteredKernel_abs_le {D R : Type*} [Fintype R] [Nonempty R]
    (K : D × R → D × R → ℝ) (G : D → D → ℝ) {ε : ℝ}
    (hK : ∀ d e r s, |K (d, r) (e, s) - G d e| ≤ ε) (d e : D) (r s : R) :
    |residueCenteredKernel K (d, r) (e, s)| ≤ 4 * ε := by
  rw [residueCenteredKernel_sub_base K G]
  unfold residueCenteredKernel
  have h₀ := hK d e r s
  have h₁ := finiteResidueAverage_abs_le (fun t => K (d, t) (e, s) - G d e)
    (fun t => hK d e t s)
  have h₂ := finiteResidueAverage_abs_le (fun u => K (d, r) (e, u) - G d e)
    (fun u => hK d e r u)
  have h₃ := finiteResidueAverage_abs_le
    (fun t => finiteResidueAverage (fun u => K (d, t) (e, u) - G d e))
    (fun t => finiteResidueAverage_abs_le _ (fun u => hK d e t u))
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h₀ h₁)) h₂)) h₃).trans
      (by ring_nf; exact le_rfl))


theorem finiteTwoSplitKernel_centered_abs_le {Ω D R : Type*}
    [Fintype Ω] [Fintype R] [Nonempty R]
    (w : Ω → ℝ) (μ : D → ℝ) (p : Ω → D × R → ℝ) (G : D → D → ℝ) {ε : ℝ}
    (hK : ∀ d e r s,
      |finiteTwoSplitKernel w (fun a : D × R => μ a.1) p (d, r) (e, s) - G d e| ≤ ε)
    (d e : D) (r s : R) :
    |finiteTwoSplitKernel w (fun a : D × R => μ a.1) (residueCenteredTransition p)
      (d, r) (e, s)| ≤ 4 * ε := by
  rw [finiteTwoSplitKernel_residueCentered]
  exact residueCenteredKernel_abs_le _ G hK d e r s

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/LowExclusiveKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open scoped BigOperators

section

variable {C E A : Type*} [Fintype C] [Fintype E] [Fintype A] [DecidableEq A]

noncomputable def optionCellMass (v : E → ℝ) (cell : E → Option A) (a : A) : ℝ :=
  ∑ e, if cell e = some a then v e else 0

omit [Fintype A] in
theorem optionCellMass_nonneg (v : E → ℝ) (cell : E → Option A)
    (hv : ∀ e, 0 ≤ v e) (a : A) : 0 ≤ optionCellMass v cell a := by
  apply Finset.sum_nonneg
  intro e _
  split_ifs <;> [exact hv e; exact le_rfl]

theorem optionCellMass_sum_le (v : E → ℝ) (cell : E → Option A)
    (hv : ∀ e, 0 ≤ v e) : (∑ a, optionCellMass v cell a) ≤ ∑ e, v e := by
  unfold optionCellMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e _
  cases h : cell e with
  | none => simpa [h] using hv e
  | some a => simp

noncomputable def lowExclusiveProbability (v : E → ℝ) (low : E → Prop)
    [DecidablePred low] : ℝ := ∑ e, if low e then v e else 0

theorem lowExclusiveProbability_nonneg (v : E → ℝ) (low : E → Prop)
    [DecidablePred low] (hv : ∀ e, 0 ≤ v e) : 0 ≤ lowExclusiveProbability v low := by
  apply Finset.sum_nonneg
  intro e _
  split_ifs <;> [exact hv e; exact le_rfl]

noncomputable def independentCellMarginal (w : C → ℝ) (v : E → ℝ)
    (cell : C → E → Option A) (a : A) : ℝ :=
  ∑ c, w c * optionCellMass v (cell c) a


noncomputable def lowExclusiveMass (w : C → ℝ) (v : E → ℝ)
    (cell : C → E → Option A) (low : E → Prop) [DecidablePred low] (a b : A) : ℝ :=
  ∑ c, w c * optionCellMass v (cell c) a *
    optionCellMass (fun e => if low e then v e else 0) (cell c) b

omit [Fintype A] in
theorem lowExclusiveMass_nonneg (w : C → ℝ) (v : E → ℝ)
    (cell : C → E → Option A) (low : E → Prop) [DecidablePred low]
    (hw : ∀ c, 0 ≤ w c) (hv : ∀ e, 0 ≤ v e) (a b : A) :
    0 ≤ lowExclusiveMass w v cell low a b := by
  apply Finset.sum_nonneg
  intro c _
  exact mul_nonneg (mul_nonneg (hw c) (optionCellMass_nonneg v (cell c) hv a))
    (optionCellMass_nonneg _ (cell c) (fun e => by split_ifs <;> [exact hv e; exact le_rfl]) b)

omit [Fintype A] in

theorem lowExclusiveMass_eq_triple (w : C → ℝ) (v : E → ℝ)
    (cell : C → E → Option A) (low : E → Prop) [DecidablePred low] (a b : A) :
    lowExclusiveMass w v cell low a b =
      ∑ c, ∑ e₂, ∑ e₁, if low e₂ ∧ cell c e₁ = some a ∧ cell c e₂ = some b then
        w c * v e₁ * v e₂ else 0 := by
  unfold lowExclusiveMass optionCellMass
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro e₂ _
  apply Finset.sum_congr rfl
  intro e₁ _
  by_cases hlow : low e₂ <;> by_cases ha : cell c e₁ = some a <;>
    by_cases hb : cell c e₂ = some b <;> simp [hlow, ha, hb]


theorem lowExclusiveMass_row (w : C → ℝ) (v : E → ℝ)
    (cell : C → E → Option A) (low : E → Prop) [DecidablePred low]
    (hw : ∀ c, 0 ≤ w c) (hv : ∀ e, 0 ≤ v e) (a : A) :
    (∑ b, lowExclusiveMass w v cell low a b) ≤
      lowExclusiveProbability v low * independentCellMarginal w v cell a := by
  have hlow : ∀ e, 0 ≤ if low e then v e else 0 := by
    intro e
    split_ifs <;> [exact hv e; exact le_rfl]
  calc
    _ = ∑ c, (w c * optionCellMass v (cell c) a) *
        (∑ b, optionCellMass (fun e => if low e then v e else 0) (cell c) b) := by
      unfold lowExclusiveMass
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ c, (w c * optionCellMass v (cell c) a) * lowExclusiveProbability v low := by
      apply Finset.sum_le_sum
      intro c _
      exact mul_le_mul_of_nonneg_left (optionCellMass_sum_le _ (cell c) hlow)
        (mul_nonneg (hw c) (optionCellMass_nonneg v (cell c) hv a))
    _ = _ := by rw [← Finset.sum_mul]; exact mul_comm _ _

omit [Fintype A] in

theorem lowExclusiveMass_integrate_common (w : C → ℝ) (v : E → ℝ)
    (cell : C → E → Option A) (low : E → Prop) [DecidablePred low] (b : A) :
    (∑ c, w c * optionCellMass (fun e => if low e then v e else 0) (cell c) b) =
      ∑ e, if low e then v e * optionCellMass w (fun c => cell c e) b else 0 := by
  unfold optionCellMass
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hl : low e
  · simp only [hl, ↓reduceIte]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : cell c e = some b <;> simp [hc, mul_comm]
  · simp [hl]


theorem lowExclusiveMass_column (w : C → ℝ) (v : E → ℝ)
    (cell : C → E → Option A) (low : E → Prop) [DecidablePred low]
    (hw : ∀ c, 0 ≤ w c) (hv : ∀ e, 0 ≤ v e) (hv1 : ∑ e, v e = 1)
    {H : ℝ} (hcommon : ∀ e, low e → ∀ b, optionCellMass w (fun c => cell c e) b ≤ H)
    (b : A) : (∑ a, lowExclusiveMass w v cell low a b) ≤ lowExclusiveProbability v low * H := by
  have hlow : ∀ e, 0 ≤ if low e then v e else 0 := by
    intro e
    split_ifs <;> [exact hv e; exact le_rfl]
  calc
    _ = ∑ c, (w c * optionCellMass (fun e => if low e then v e else 0) (cell c) b) *
        (∑ a, optionCellMass v (cell c) a) := by
      unfold lowExclusiveMass
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ ≤ ∑ c, w c * optionCellMass (fun e => if low e then v e else 0) (cell c) b := by
      apply Finset.sum_le_sum
      intro c _
      have hsum := optionCellMass_sum_le v (cell c) hv
      rw [hv1] at hsum
      simpa using mul_le_mul_of_nonneg_left hsum
        (mul_nonneg (hw c) (optionCellMass_nonneg _ (cell c) hlow b))
    _ = ∑ e, if low e then v e * optionCellMass w (fun c => cell c e) b else 0 :=
      lowExclusiveMass_integrate_common w v cell low b
    _ ≤ ∑ e, if low e then v e * H else 0 := by
      apply Finset.sum_le_sum
      intro e _
      split_ifs with he
      · exact mul_le_mul_of_nonneg_left (hcommon e he b) (hv e)
      · exact le_rfl
    _ = _ := by simp only [lowExclusiveProbability, Finset.sum_mul, ite_mul, zero_mul]

noncomputable def lowExclusiveKernel (w : C → ℝ) (v : E → ℝ)
    (cell : C → E → Option A) (low : E → Prop) [DecidablePred low]
    (m : ℝ) (a b : A) : ℝ := lowExclusiveMass w v cell low a b / (m * m)

theorem lowExclusiveKernel_weighted_row (w : C → ℝ) (v : E → ℝ)
    (cell : C → E → Option A) (low : E → Prop) [DecidablePred low]
    (hw : ∀ c, 0 ≤ w c) (hv : ∀ e, 0 ≤ v e) {m : ℝ} (hm : 0 < m) (a : A) :
    (∑ b, m * |lowExclusiveKernel w v cell low m a b|) ≤
      lowExclusiveProbability v low * independentCellMarginal w v cell a / m := by
  have he (b : A) : m * |lowExclusiveKernel w v cell low m a b| =
      lowExclusiveMass w v cell low a b / m := by
    unfold lowExclusiveKernel
    rw [abs_of_nonneg (div_nonneg (lowExclusiveMass_nonneg w v cell low hw hv a b)
      (mul_pos hm hm).le)]
    field_simp
  simp_rw [he]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (lowExclusiveMass_row w v cell low hw hv a) hm.le

theorem lowExclusiveKernel_weighted_column (w : C → ℝ) (v : E → ℝ)
    (cell : C → E → Option A) (low : E → Prop) [DecidablePred low]
    (hw : ∀ c, 0 ≤ w c) (hv : ∀ e, 0 ≤ v e) (hv1 : ∑ e, v e = 1)
    {m H : ℝ} (hm : 0 < m)
    (hcommon : ∀ e, low e → ∀ b, optionCellMass w (fun c => cell c e) b ≤ H) (b : A) :
    (∑ a, m * |lowExclusiveKernel w v cell low m a b|) ≤ lowExclusiveProbability v low * H / m := by
  have he (a : A) : m * |lowExclusiveKernel w v cell low m a b| =
      lowExclusiveMass w v cell low a b / m := by
    unfold lowExclusiveKernel
    rw [abs_of_nonneg (div_nonneg (lowExclusiveMass_nonneg w v cell low hw hv a b)
      (mul_pos hm hm).le)]
    field_simp
  simp_rw [he]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (lowExclusiveMass_column w v cell low hw hv hv1 hcommon b) hm.le


theorem lowExclusiveKernel_square_bound (w : C → ℝ) (v : E → ℝ)
    (cell : C → E → Option A) (low : E → Prop) [DecidablePred low]
    (hw : ∀ c, 0 ≤ w c) (hv : ∀ e, 0 ≤ v e) (hv1 : ∑ e, v e = 1)
    {m H : ℝ} (hm : 0 < m) (hH : 0 ≤ H)
    (hmarginal : ∀ a, independentCellMarginal w v cell a ≤ H * m)
    (hcommon : ∀ e, low e → ∀ b, optionCellMass w (fun c => cell c e) b ≤ H * m)
    (f : A → ℝ) :
    (∑ a, m * finiteKernelAction (fun _ => m) (lowExclusiveKernel w v cell low m) f a ^ 2) ≤
      (lowExclusiveProbability v low * H) ^ 2 * ∑ a, m * f a ^ 2 := by
  have hσ := lowExclusiveProbability_nonneg v low hv
  have hrow (a : A) : (∑ b, m * |lowExclusiveKernel w v cell low m a b|) ≤
      lowExclusiveProbability v low * H := by
    refine (lowExclusiveKernel_weighted_row w v cell low hw hv hm a).trans ?_
    calc
      _ ≤ lowExclusiveProbability v low * (H * m) / m :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hmarginal a) hσ) hm.le
      _ = _ := by field_simp
  have hcol (b : A) : (∑ a, m * |lowExclusiveKernel w v cell low m a b|) ≤
      lowExclusiveProbability v low * H := by
    have h := lowExclusiveKernel_weighted_column w v cell low hw hv hv1 hm hcommon b
    refine h.trans_eq ?_
    field_simp
  exact finiteKernelAction_square_bound (fun _ => m) _ (fun _ => hm.le)
    (mul_nonneg hσ hH) hrow hcol f

end

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/KernelDenominatorSum.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter Finset
open scoped Topology

noncomputable def kernelDenominatorSum (j Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, (1/(q.totient : ℝ))*((j*q : ℕ)/(Nat.totient (j*q) : ℝ))

theorem kernelDenominatorSum_log_bound
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ j Q : ℕ,
      0 < j → 0 < Q → j*Q ≤ B^15 →
      kernelDenominatorSum j Q ≤ K^2*(Real.log B)^2*(1+15*Real.log B) := by
  obtain ⟨K,hK,hbound⟩ := totient_log_bound hMP
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 2] with B hboundB hB
  intro j Q hj hQ hscale
  have hlog : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ B))
  have hQscale : Q ≤ B^15 := (Nat.le_mul_of_pos_left Q hj).trans hscale
  have hterm (q : ℕ) (hq : q ∈ Icc 1 Q) :
      (1/(q.totient : ℝ))*((j*q : ℕ)/(Nat.totient (j*q) : ℝ)) ≤
        (K^2*(Real.log B)^2)*(1/(q : ℝ)) := by
    have hq0 : 0 < q := (mem_Icc.mp hq).1
    have hjq : 0 < j*q := Nat.mul_pos hj hq0
    have hqB : q ≤ B^15 := (mem_Icc.mp hq).2.trans hQscale
    have hjqB : j*q ≤ B^15 := (Nat.mul_le_mul_left j (mem_Icc.mp hq).2).trans hscale
    have hqφ : (0 : ℝ) < q.totient := by exact_mod_cast (Nat.totient_pos.mpr hq0)
    have hjqφ : (0 : ℝ) < (j*q).totient := by exact_mod_cast (Nat.totient_pos.mpr hjq)
    have hqreal : (0 : ℝ) < q := by exact_mod_cast hq0
    have hfirst : 1/(q.totient : ℝ) ≤ K*Real.log B/q := by
      apply (div_le_div_iff₀ hqφ hqreal).mpr
      simpa only [one_mul] using hboundB q hq0 hqB
    have hsecond : ((j*q : ℕ) : ℝ)/(Nat.totient (j*q) : ℝ) ≤ K*Real.log B :=
      (div_le_iff₀ hjqφ).mpr (hboundB (j*q) hjq hjqB)
    exact (mul_le_mul hfirst hsecond (by positivity) (div_nonneg (mul_nonneg hK.le hlog) (Nat.cast_nonneg q))).trans_eq (by ring)
  have hsum : (∑ q ∈ Icc 1 Q, 1/(q : ℝ)) ≤ 1+Real.log Q := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using
      harmonic_le_one_add_log Q
  have hlogQ : Real.log (Q : ℝ) ≤ 15*Real.log B := by
    have hh := Real.log_le_log (by exact_mod_cast hQ : (0 : ℝ) < Q)
      (show (Q : ℝ) ≤ (B : ℝ)^15 by exact_mod_cast hQscale)
    simpa only [Real.log_pow,Nat.cast_ofNat] using hh
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (K^2*(Real.log B)^2)*(1/(q : ℝ)) := sum_le_sum hterm
    _ = (K^2*(Real.log B)^2)*(∑ q ∈ Icc 1 Q, 1/(q : ℝ)) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsum.trans (by linarith)) (by positivity)

theorem kernelDenominatorSum_subpower
    (hMP : PublishedInputs.PrimeProductMertensInput) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ j Q : ℕ, 0 < j → 0 < Q → j*Q ≤ B^15 →
      kernelDenominatorSum j Q ≤ (B : ℝ)^ε := by
  obtain ⟨K,hK,hbound⟩ := kernelDenominatorSum_log_bound hMP
  have hlim := (((log_power_div_power_tendsto_zero 2 hε).add
    ((log_power_div_power_tendsto_zero 3 hε).const_mul 15)).const_mul (K^2)).comp
      tendsto_natCast_atTop_atTop
  simp only [mul_zero,add_zero] at hlim
  filter_upwards [hbound,hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop 0] with B hboundB hsmall hB
  intro j Q hj hQ hscale
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  refine (hboundB j Q hj hQ hscale).trans ?_
  apply (div_le_one (Real.rpow_pos_of_pos hB0 ε)).mp
  convert hsmall using 1
  simp only [Function.comp_def,Real.rpow_ofNat]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/LiftedResidueSum.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem sum_units_eq_coprime {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ u : (ZMod q)ˣ, f u) = ∑ r : ZMod q, if r.val.Coprime q then f r else 0 := by
  classical
  calc
    _ = ∑ r : {r : ZMod q // r.val.Coprime q}, f r.val := by
      apply Fintype.sum_equiv ZMod.unitsEquivCoprime
      intro u
      rfl
    _ = ∑ r ∈ univ.filter (fun r : ZMod q => r.val.Coprime q), f r :=
      (sum_subtype _ (by simp) f).symm
    _ = _ := by rw [sum_filter]

theorem sum_lifted_locations (j q : ℕ) [NeZero j] [NeZero q] [NeZero (j*q)]
    (G : ℝ → ℂ) :
    (∑ u : (ZMod q)ˣ, ∑ t : Fin j,
      G ((((u : ZMod q).val : ℝ)/q+t.val)/j)) =
      ∑ h : ZMod (j*q), if h.val.Coprime q then G ((h.val : ℝ)/(j*q : ℕ)) else 0 := by
  classical
  calc
    _ = ∑ t : Fin j, ∑ r : ZMod q,
        if r.val.Coprime q then G (((r.val : ℝ)/q+t.val)/j) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      exact sum_units_eq_coprime (q := q) (fun r => G (((r.val : ℝ)/q+t.val)/j))
    _ = ∑ p : Fin j × Fin q,
        if p.2.val.Coprime q then G (((p.2.val : ℝ)/q+p.1.val)/j) else 0 := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro t _
      symm
      apply Fintype.sum_equiv (ZMod.finEquiv q).toEquiv
      intro r
      change (if r.val.Coprime q then G (((r.val : ℝ)/q+t.val)/j) else 0) =
        if (ZMod.finEquiv q r).val.Coprime q then
          G ((((ZMod.finEquiv q r).val : ℝ)/q+t.val)/j) else 0
      rw [val_finEquiv]
    _ = _ := by
      apply Fintype.sum_equiv (arcLiftEquiv j q)
      rintro ⟨t,r⟩
      simp only [arcLiftEquiv_coprime,arcLiftEquiv_location]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/FiniteKernelBilinear.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def finiteKernelBilinear {A : Type*} [Fintype A]
    (μ : A → ℝ) (K : A → A → ℝ) (u v : A → ℝ) : ℝ :=
  ∑ a, μ a*u a*finiteKernelAction μ K v a

theorem finiteKernelBilinear_bound {A : Type*} [Fintype A]
    (μ : A → ℝ) (K : A → A → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ a, (∑ b, μ b*|K a b|) ≤ C)
    (hcol : ∀ b, (∑ a, μ a*|K a b|) ≤ C) (u v : A → ℝ) :
    |finiteKernelBilinear μ K u v| ≤
      C*Real.sqrt (∑ a, μ a*u a^2)*Real.sqrt (∑ a, μ a*v a^2) := by
  have hu : 0 ≤ ∑ a, μ a*u a^2 := sum_nonneg (fun a _ => mul_nonneg (hμ a) (sq_nonneg _))
  have hv : 0 ≤ ∑ a, μ a*v a^2 := sum_nonneg (fun a _ => mul_nonneg (hμ a) (sq_nonneg _))
  have hs : finiteKernelBilinear μ K u v ^ 2 ≤
      (∑ a, μ a*u a^2)*(∑ a, μ a*finiteKernelAction μ K v a^2) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro a _
      exact mul_nonneg (hμ a) (sq_nonneg _)
    · intro a _
      exact mul_nonneg (hμ a) (sq_nonneg _)
    · intro a _
      ring_nf
      exact le_rfl
  have haction := finiteKernelAction_square_bound μ K hμ hC hrow hcol v
  have hh := hs.trans (mul_le_mul_of_nonneg_left haction hu)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt hu,Real.sq_sqrt hv]
  exact hh.trans_eq (by ring)

theorem finiteKernelBilinear_bound_of_energies {A : Type*} [Fintype A]
    (μ : A → ℝ) (K : A → A → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ a, (∑ b, μ b*|K a b|) ≤ C)
    (hcol : ∀ b, (∑ a, μ a*|K a b|) ≤ C) (u v : A → ℝ)
    {U V : ℝ} (hu : (∑ a, μ a*u a^2) ≤ U) (hv : (∑ a, μ a*v a^2) ≤ V) :
    |finiteKernelBilinear μ K u v| ≤ C*Real.sqrt U*Real.sqrt V := by
  apply (finiteKernelBilinear_bound μ K hμ hC hrow hcol u v).trans
  gcongr

theorem finiteKernelBilinear_sub {A : Type*} [Fintype A]
    (μ : A → ℝ) (K : A → A → ℝ) (u v s t : A → ℝ) :
    finiteKernelBilinear μ K u v-finiteKernelBilinear μ K s t =
      finiteKernelBilinear μ K (fun a => u a-s a) v+
        finiteKernelBilinear μ K s (fun a => v a-t a) := by
  simp only [finiteKernelBilinear,finiteKernelAction,mul_sum,mul_sub,sub_mul,
    sum_sub_distrib]
  ring

theorem finiteKernelBilinear_stability {A : Type*} [Fintype A]
    (μ : A → ℝ) (K : A → A → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ a, (∑ b, μ b*|K a b|) ≤ C)
    (hcol : ∀ b, (∑ a, μ a*|K a b|) ≤ C) (u v s t : A → ℝ)
    {e₁ e₂ U V : ℝ}
    (he₁ : (∑ a, μ a*(u a-s a)^2) ≤ e₁)
    (he₂ : (∑ a, μ a*(v a-t a)^2) ≤ e₂)
    (hU : (∑ a, μ a*s a^2) ≤ U) (hV : (∑ a, μ a*v a^2) ≤ V) :
    |finiteKernelBilinear μ K u v-finiteKernelBilinear μ K s t| ≤
      C*(Real.sqrt e₁*Real.sqrt V+Real.sqrt U*Real.sqrt e₂) := by
  rw [finiteKernelBilinear_sub]
  exact (abs_add_le _ _).trans ((add_le_add
    (finiteKernelBilinear_bound_of_energies μ K hμ hC hrow hcol _ _ he₁ hV)
    (finiteKernelBilinear_bound_of_energies μ K hμ hC hrow hcol _ _ hU he₂)).trans_eq (by ring))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ProjectedResidueKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset
open scoped ComplexConjugate ArithmeticFunction.Moebius

theorem ramanujanSum_neg {q : ℕ} [NeZero q] (h : ZMod q) :
    ramanujanSum q (-h) = conj (ramanujanSum q h) := by
  unfold ramanujanSum
  rw [map_sum]
  apply sum_congr rfl
  intro r _
  rw [stdAddChar_conj,neg_mul]

theorem normalizedRamanujan_pair {q : ℕ} [NeZero q] (h : ZMod q) (A B : ℂ) :
    ((ramanujanSum q h/(q.totient : ℂ))*A)*
      ((ramanujanSum q (-h)/(q.totient : ℂ))*B) =
      ((‖ramanujanSum q h‖^2/(q.totient : ℝ)^2 : ℝ) : ℂ)*(A*B) := by
  rw [ramanujanSum_neg]
  have he : (ramanujanSum q h/(q.totient : ℂ))*
      (conj (ramanujanSum q h)/(q.totient : ℂ)) =
      ((‖ramanujanSum q h‖^2/(q.totient : ℝ)^2 : ℝ) : ℂ) := by
    rw [div_mul_div_comm,Complex.mul_conj']
    push_cast
    ring
  calc
    _ = ((ramanujanSum q h/(q.totient : ℂ))*
        (conj (ramanujanSum q h)/(q.totient : ℂ)))*(A*B) := by ring
    _ = _ := by rw [he]

theorem projected_residue_kernel {j q : ℕ} [NeZero j] [NeZero q] [NeZero (j*q)]
    (A B : ℂ) :
    ((μ q : ℂ)/(q.totient : ℂ))*
      (∑ h : ZMod (j*q), if h.val.Coprime q then
        ((ramanujanSum (j*q) h/((j*q).totient : ℂ))*A)*
          ((ramanujanSum (j*q) (-h)/((j*q).totient : ℂ))*B) else 0) =
      (((j : ℝ)/j.totient*singularSeriesCoefficient j q : ℝ) : ℂ)*(A*B) := by
  classical
  have he (h : ZMod (j*q)) :
      (if h.val.Coprime q then
        ((ramanujanSum (j*q) h/((j*q).totient : ℂ))*A)*
          ((ramanujanSum (j*q) (-h)/((j*q).totient : ℂ))*B) else 0) =
      ((if h.val.Coprime q then
        ‖ramanujanSum (j*q) h‖^2/((j*q).totient : ℝ)^2 else 0 : ℝ) : ℂ)*(A*B) := by
    split_ifs
    · exact normalizedRamanujan_pair h A B
    · simp
  simp_rw [he]
  rw [← sum_mul,← Complex.ofReal_sum]
  have hw := congrArg (fun x : ℝ => (x : ℂ))
    (weighted_ramanujan_residue_factor (j := j) (q := q))
  push_cast at hw
  rw [← mul_assoc]
  push_cast
  rw [hw]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/RootSiteLaw.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def rootHitSet {ι : Type*} [DecidableEq ι]
    (I : Finset ι) {p : ℕ} (root : ι → ZMod p) (r : ZMod p) : Finset ι :=
  I.filter (fun i => root i = r)

theorem rootHitSet_singleton {ι : Type*} [DecidableEq ι]
    (I : Finset ι) {p : ℕ} (root : ι → ZMod p) (hinj : Set.InjOn root I)
    {i : ι} (hi : i ∈ I) : rootHitSet I root (root i) = {i} := by
  classical
  ext j
  simp only [rootHitSet, mem_filter, mem_singleton]
  constructor
  · rintro ⟨hj,he⟩
    exact hinj hj hi he
  · rintro rfl
    exact ⟨hi,rfl⟩

theorem rootHitSet_test_identity {ι : Type*} [DecidableEq ι]
    (I : Finset ι) {p : ℕ} (root : ι → ZMod p) (hinj : Set.InjOn root I)
    (F : Finset ι → ℝ) (r : ZMod p) :
    F (rootHitSet I root r) = F ∅+
      ∑ i ∈ I, if root i = r then F {i}-F ∅ else 0 := by
  classical
  by_cases h : ∃ i ∈ I, root i = r
  · obtain ⟨i,hi,rfl⟩ := h
    rw [rootHitSet_singleton I root hinj hi]
    have he (j : ι) (hj : j ∈ I) :
        (if root j = root i then F {j}-F ∅ else 0) =
          if j = i then F {j}-F ∅ else 0 := by
      have hh : root j = root i ↔ j = i := ⟨hinj hj hi, fun h => congrArg root h⟩
      simp only [hh]
    rw [sum_congr rfl he]
    simp [hi]
  · have hh (i : ι) (hi : i ∈ I) : root i ≠ r := fun he => h ⟨i,hi,he⟩
    have hzero : rootHitSet I root r = ∅ := by
      apply filter_eq_empty_iff.mpr
      exact hh
    rw [hzero]
    have hs : (∑ i ∈ I, if root i = r then F {i}-F ∅ else 0) = 0 :=
      sum_eq_zero (fun i hi => ite_eq_right (hh i hi))
    rw [hs,add_zero]

theorem categorical_mass_test {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (q : ι → ℝ) (F : Finset ι → ℝ) :
    (∑ S ∈ I.powerset, categoricalSubsetMass I q S * F S) =
      (1-∑ i ∈ I, q i)*F ∅+∑ i ∈ I, q i*F {i} := by
  classical
  unfold categoricalSubsetMass
  simp only [add_mul, sum_add_distrib, sum_mul, ite_mul, zero_mul]
  congr 1
  · simp
  · rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    simp [mem_powerset, singleton_subset_iff, hi]

theorem root_site_uniform_mean {ι : Type*} [DecidableEq ι]
    (I : Finset ι) {p : ℕ} [NeZero p] (root : ι → ZMod p)
    (hinj : Set.InjOn root I) (F : Finset ι → ℝ) :
    (∑ r : ZMod p, F (rootHitSet I root r))/(p : ℝ) =
      ∑ S ∈ I.powerset, categoricalSubsetMass I (fun _ => 1/(p : ℝ)) S * F S := by
  classical
  simp_rw [rootHitSet_test_identity I root hinj F]
  rw [sum_add_distrib, sum_comm, categorical_mass_test]
  have he (i : ι) : (∑ r : ZMod p, if root i = r then F {i}-F ∅ else 0) =
      F {i}-F ∅ := by simp [eq_comm]
  simp_rw [he]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, sum_sub_distrib,
    ← mul_sum]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  field_simp
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/GraphResidueFactors.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
theorem sum_three_residueWeights {α : Type*} [Fintype α]
    (t u v : ℝ) (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ x : α, residueWeight t a x * residueWeight u b x * residueWeight v c x =
      (Fintype.card α : ℝ) - 3 + t + u + v := by
  have he (x : α) :
      residueWeight t a x * residueWeight u b x * residueWeight v c x =
        1 + (if x = a then t-1 else 0) + (if x = b then u-1 else 0) +
          (if x = c then v-1 else 0) := by
    by_cases ha : x = a
    · subst x
      simp [residueWeight, hab, hac]
    · by_cases hb : x = b
      · subst x
        simp [residueWeight, Ne.symm hab, hbc]
      · by_cases hc : x = c
        · subst x
          simp [residueWeight, Ne.symm hac, Ne.symm hbc]
        · simp [residueWeight, ha, hb, hc]
  simp_rw [he]
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    sum_ite_eq', mem_univ, ite_true]
  ring

theorem graph_three_root_mean {p : ℕ} [NeZero p] (a b c : ZMod p)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ x : ZMod p, residueWeight (1/2) a x * residueWeight (1/2) b x *
      residueWeight (1/2) c x) / (p : ℝ) = 1 - 3/(2*(p : ℝ)) := by
  rw [sum_three_residueWeights _ _ _ a b c hab hac hbc, ZMod.card]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  field_simp
  ring

theorem crt_product_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)]
    (hcop : Pairwise (fun i j => (m i).Coprime (m j)))
    (f : ∀ i, ZMod (m i) → ℝ) :
    (∑ n ∈ range (∏ i, m i), ∏ i, f i (n : ZMod (m i))) /
      (∏ i, (m i : ℝ)) = ∏ i, (∑ x : ZMod (m i), f i x) / (m i : ℝ) := by
  rw [crt_period_sum m (fun i => NeZero.pos (m i)) hcop f, prod_div_distrib]

theorem graph_roots_distinct {p : ℕ} [Fact p.Prime]
    (a b c j : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hj : j ≠ 0) (he : a = b+j*c) :
    (0 : ZMod p) ≠ -j ∧ (0 : ZMod p) ≠ b/c ∧ -j ≠ b/c := by
  refine ⟨by simpa using hj, Ne.symm (div_ne_zero hb hc), ?_⟩
  intro h
  have hmul : -j*c = b := (eq_div_iff hc).mp h
  apply ha
  rw [he, ← hmul]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/GraphResidueMean.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem coprime_residue_product_mean {d q : ℕ} [NeZero d] [NeZero q]
    (hdq : d.Coprime q) (f : ZMod d → ℝ) (g : ZMod q → ℝ) :
    (∑ x : ZMod (d*q), f (x.val : ZMod d) * g (x.val : ZMod q)) /
        ((d : ℝ)*q) =
      ((∑ x : ZMod d, f x)/d) * ((∑ x : ZMod q, g x)/q) := by
  let e := ZMod.chineseRemainder hdq
  have he (x : ZMod (d*q)) : e x = ((x.val : ZMod d), (x.val : ZMod q)) := by
    have h := map_natCast e x.val
    rw [ZMod.natCast_zmod_val] at h
    exact h
  have hs := e.toEquiv.sum_comp (fun y : ZMod d × ZMod q => f y.1 * g y.2)
  change (∑ x, f (e x).1 * g (e x).2) = _ at hs
  simp only [he, Fintype.sum_prod_type, ← mul_sum, ← sum_mul] at hs
  rw [hs]
  ring

theorem prime_residue_product_mean (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    [∀ p : P, NeZero p.val] [NeZero (∏ p ∈ P, p)]
    (f : ∀ p : P, ZMod p.val → ℝ) :
    (∑ x : ZMod (∏ p ∈ P, p), ∏ p : P, f p (x.val : ZMod p.val)) /
      (∏ p ∈ P, (p : ℝ)) = ∏ p : P, (∑ y : ZMod p.val, f p y)/(p.val : ℝ) := by
  classical
  let : ∀ p : P, NeZero p.val := fun p => ⟨(hP p p.property).ne_zero⟩
  let : NeZero (∏ p ∈ P, p) := ⟨prod_ne_zero_iff.mpr (fun p hp => (hP p hp).ne_zero)⟩
  have hpq : Pairwise (fun p q : P => p.val.Coprime q.val) := by
    intro p q hpq
    exact (Nat.coprime_primes (hP p p.property) (hP q q.property)).mpr
      (fun h => hpq (Subtype.ext h))
  have hr := residue_sum_eq_range
    (fun x : ZMod (∏ p ∈ P, p) => ((∏ p : P, f p (x.val : ZMod p.val) : ℝ) : ℂ))
  have hsum : (∑ x : ZMod (∏ p ∈ P, p), ∏ p : P, f p (x.val : ZMod p.val)) =
      ∑ n ∈ range (∏ p ∈ P, p), ∏ p : P, f p (n : ZMod p.val) := by
    have hn (n : ℕ) (hn : n ∈ range (∏ p ∈ P, p)) :
        (n : ZMod (∏ p ∈ P, p)).val = n :=
      ZMod.val_natCast_of_lt (mem_range.mp hn)
    have hr' : (∑ x : ZMod (∏ p ∈ P, p), ∏ p : P, f p (x.val : ZMod p.val)) =
      ∑ n ∈ range (∏ p ∈ P, p), ∏ p : P,
        f p ((n : ZMod (∏ p ∈ P, p)).val : ZMod p.val) := by exact_mod_cast hr
    rw [hr']
    exact sum_congr rfl (fun n hn' => by rw [hn n hn'])
  rw [hsum, ← P.prod_coe_sort (fun p : ℕ => p),
    ← P.prod_coe_sort (fun p : ℕ => (p : ℝ))]
  exact crt_product_mean (fun p : P => p.val) hpq f

open Classical in

theorem congruence_three_root_mean (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {d : ℕ} [NeZero d] [NeZero (∏ p ∈ P, p)] [∀ p : P, NeZero p.val]
    (hcop : d.Coprime (∏ p ∈ P, p)) (r : ZMod d)
    (a b c : ∀ p : P, ZMod p.val)
    (hab : ∀ p, a p ≠ b p) (hac : ∀ p, a p ≠ c p) (hbc : ∀ p, b p ≠ c p) :
    (∑ x : ZMod (d * ∏ p ∈ P, p),
      (if (x.val : ZMod d) = r then (1 : ℝ) else 0) *
      ∏ p : P, residueWeight (1/2) (a p) (x.val : ZMod p.val) *
        residueWeight (1/2) (b p) (x.val : ZMod p.val) *
        residueWeight (1/2) (c p) (x.val : ZMod p.val)) /
        ((d : ℝ) * ∏ p ∈ P, (p : ℝ)) =
      (1/(d : ℝ)) * ∏ p ∈ P, (1 - 3/(2*(p : ℝ))) := by
  let q := ∏ p ∈ P, p
  let : NeZero q := ⟨prod_ne_zero_iff.mpr (fun p hp => (hP p hp).ne_zero)⟩
  let : ∀ p : P, NeZero p.val := fun p => ⟨(hP p p.property).ne_zero⟩
  let f (p : P) (x : ZMod p.val) :=
    residueWeight (1/2) (a p) x * residueWeight (1/2) (b p) x *
      residueWeight (1/2) (c p) x
  have hred (x : ZMod (d*q)) (p : P) :
      (((x.val : ZMod q).val : ℕ) : ZMod p.val) = (x.val : ZMod p.val) := by
    have hd : p.val ∣ q := dvd_prod_of_mem id p.property
    rw [ZMod.val_natCast]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    exact Nat.mod_mod_of_dvd x.val hd
  have hprod (x : ZMod (d*q)) :
      (∏ p : P, f p (((x.val : ZMod q).val : ℕ) : ZMod p.val)) =
        ∏ p : P, f p (x.val : ZMod p.val) := by
    apply prod_congr rfl
    intro p _
    rw [hred]
  have h := coprime_residue_product_mean hcop
    (fun x : ZMod d => if x = r then (1 : ℝ) else 0)
    (fun x : ZMod q => ∏ p : P, f p (x.val : ZMod p.val))
  simp only [hprod, sum_ite_eq', mem_univ, ite_true] at h
  have hp := prime_residue_product_mean P hP f
  simp only [f, graph_three_root_mean _ _ _ (hab _) (hac _) (hbc _)] at hp
  simp only [f, q, Nat.cast_prod] at h
  rw [hp] at h
  rw [P.prod_coe_sort (fun p : ℕ => 1 - 3/(2*(p : ℝ)))] at h
  simpa only [f, q, Nat.cast_prod] using h

end JointDickman

end OAI

end
