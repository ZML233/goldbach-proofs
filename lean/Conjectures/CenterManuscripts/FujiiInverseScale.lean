import Mathlib

theorem Conjectures.CenterManuscripts.FujiiInverseScale : (by
  classical
  exact ∀ (F : ℝ → ℝ), (Filter.Tendsto (fun x => F (1/x)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot ↔ Filter.Tendsto F Filter.atTop Filter.atBot)) := by
  classical
  intro F
  constructor
  · intro h
    have hcomp := h.comp tendsto_inv_atTop_nhdsGT_zero
    refine hcomp.congr (fun x => ?_)
    simp [one_div, inv_inv]
  · intro h
    have hcomp := h.comp tendsto_inv_nhdsGT_zero
    refine hcomp.congr (fun x => ?_)
    simp [one_div]
