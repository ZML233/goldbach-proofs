import Mathlib

theorem Conjectures.CenterManuscripts.ParityReflectionLimit : (by
  classical
  exact ∀ (g : ℂ → ℂ) (m : ℕ) (w : ℂ), ContinuousAt g 0 → g 0 ≠ 0 → (∀ᶠ t in nhdsWithin (0 : ℂ) ({0}ᶜ), (-1:ℂ)^m * g (-t) = w * g t) → w = (-1:ℂ)^m) := by
  intro g m w hg hg0 key
  have hneg : Filter.Tendsto (fun t : ℂ => -t) (nhdsWithin (0:ℂ) ({0}ᶜ)) (nhds 0) :=
    (continuous_neg.tendsto' (0:ℂ) 0 neg_zero).mono_left nhdsWithin_le_nhds
  have l1 : Filter.Tendsto (fun t : ℂ => (-1:ℂ) ^ m * g (-t)) (nhdsWithin (0:ℂ) ({0}ᶜ)) (nhds ((-1:ℂ) ^ m * g 0)) :=
    (hg.tendsto.comp hneg).const_mul _
  have l2 : Filter.Tendsto (fun t : ℂ => w * g t) (nhdsWithin (0:ℂ) ({0}ᶜ)) (nhds (w * g 0)) :=
    (hg.tendsto.mono_left nhdsWithin_le_nhds).const_mul _
  have l3 : Filter.Tendsto (fun t : ℂ => w * g t) (nhdsWithin (0:ℂ) ({0}ᶜ)) (nhds ((-1:ℂ) ^ m * g 0)) :=
    l1.congr' key
  have heq : w * g 0 = (-1:ℂ) ^ m * g 0 := tendsto_nhds_unique l2 l3
  exact mul_right_cancel₀ hg0 heq
