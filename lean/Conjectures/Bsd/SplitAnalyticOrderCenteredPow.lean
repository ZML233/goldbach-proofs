import Mathlib

theorem Conjectures.Bsd.SplitAnalyticOrderCenteredPow : (by classical exact ∀ (z : ℂ) (n : ℕ), analyticOrderAt (fun x => (x - z) ^ n) z = (n : ℕ∞)) := by
  intro z n
  have hf : AnalyticAt ℂ (fun x => (x - z) ^ n) z :=
    (analyticAt_id.sub analyticAt_const).pow n
  rw [hf.analyticOrderAt_eq_natCast]
  refine ⟨fun _ => (1 : ℂ), analyticAt_const, one_ne_zero, ?_⟩
  exact Filter.Eventually.of_forall fun x => by simp
