import Mathlib
import Conjectures.CenterManuscripts.ParityLocalFactorisation
import Conjectures.CenterManuscripts.ParityRankTransfer

/- Taoyu Zhu, Rank parity from the central order of an elliptic L-function,
revision f4e0f38061. The analytic order and its equality with the stated
natural number are inputs: the proof is local at the center of reflection. -/


theorem Conjectures.CenterManuscripts.ParityAnalyticCompletion : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (L g : ℂ → ℂ) (w : ℂ), AnalyticAt ℂ L 1 → AnalyticAt ℂ g 1 → g 1 ≠ 0 → analyticOrderAt L 1 = (Module.finrank ℤ E.toAffine.Point : ℕ) → (∀ᶠ z in nhds (1 : ℂ), g (2-z)*L (2-z) = w * (g z * L z)) → w = (-1 : ℂ) ^ Module.finrank ℤ E.toAffine.Point ∧ (w = 1 ↔ Even (Module.finrank ℤ E.toAffine.Point)) ∧ (w = -1 ↔ Odd (Module.finrank ℤ E.toAffine.Point))) := by
  intro E _ L g w hL hg hg1 hord hrefl
  let m := Module.finrank ℤ E.toAffine.Point
  obtain ⟨u, hu, hu1, hLu⟩ := hL.analyticOrderAt_eq_natCast.mp hord
  let F (z : ℂ) := g z * L z
  let v (t : ℂ) := g (1 + t) * u (1 + t)
  have shift : ContinuousAt (fun t : ℂ => 1 + t) 0 := by fun_prop
  have tr : Filter.Tendsto (fun t : ℂ => 1 + t) (nhdsWithin 0 ({0}ᶜ)) (nhds 1) :=
    (by simpa using shift.tendsto : Filter.Tendsto (fun t : ℂ => 1 + t) (nhds 0) (nhds 1)).mono_left
      nhdsWithin_le_nhds
  have vc : ContinuousAt v 0 := by
    exact ((show ContinuousAt g (1 + 0) by simpa using hg.continuousAt).comp shift).mul
      ((show ContinuousAt u (1 + 0) by simpa using hu.continuousAt).comp shift)
  have sign : w = (-1 : ℂ) ^ m := by
    apply Conjectures.CenterManuscripts.ParityLocalFactorisation F v m w vc
    · simpa [v] using mul_ne_zero hg1 hu1
    · filter_upwards [tr.eventually hLu] with t ht
      change L (1 + t) = ((1 + t) - 1)^m • u (1 + t) at ht
      simp only [add_sub_cancel_left, smul_eq_mul] at ht
      dsimp [F, v]; rw [ht]; ring
    · filter_upwards [tr.eventually hrefl] with t ht
      simpa only [F, show (2 : ℂ) - (1 + t) = 1 - t by ring] using ht
  exact ⟨sign, Conjectures.CenterManuscripts.ParityRankTransfer m m w rfl sign⟩
