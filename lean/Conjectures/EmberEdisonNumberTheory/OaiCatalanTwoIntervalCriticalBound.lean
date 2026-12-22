import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiCatalanTwoIntervalCriticalBound.OAI_NumberTheory_Catalan_Energy_BarrierGlobalMaxReduction

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierGlobalMaxReduction.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCatalanTwoIntervalCriticalBound : (∀ (f : ℝ → ℝ) (a c b M : ℝ) (S : Set ℝ),
      ContinuousOn f (Set.Ico a c) → ContinuousOn f (Set.Ioo c b) → f a ≤ M →
      Filter.Tendsto f (nhdsWithin c (Set.Iio c)) Filter.atBot →
      Filter.Tendsto f (nhdsWithin c (Set.Ioi c)) Filter.atBot →
      Filter.Tendsto f (nhdsWithin b (Set.Iio b)) Filter.atBot →
      (∀ x ∈ Set.Ioo a c ∪ Set.Ioo c b, deriv f x = 0 → x ∈ S) →
      (∀ x ∈ S, f x ≤ M) →
      ∀ x ∈ Set.Ico a c ∪ Set.Ioo c b, f x ≤ M) := by
  intro f a c b M S hL hR ha hcL hcR hb hcover hvalues
  exact OAI.InternalCatalan.GlobalMaxReduction.le_on_two_components_of_stationary_cover
    hL hR ha hcL hcR hb hcover hvalues
