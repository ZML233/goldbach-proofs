import Mathlib

theorem Conjectures.Bsd.ClosureFmeasureEvalEq : (by classical exact ∀ {I : Type*} (ev : (I → ℝ) → ℝ) (hadd : ∀ f g : I → ℝ, ev (fun i => f i + g i) = ev f + ev g) (hmul : ∀ (a : ℝ) (f : I → ℝ), ev (fun i => a * f i) = a * ev f) (hfin : ∃ s : Finset I, ∀ f g : I → ℝ, (∀ i ∈ s, f i = g i) → ev f = ev g) (f : I → ℝ), ∃ s : Finset I, ev f = ∑ i ∈ s, ev (fun x => @ite ℝ (i = x) (Classical.decEq I i x) (1 : ℝ) 0) * f i) := by
  classical
  intro I ev ha hm hf f
  obtain ⟨s,hs⟩ := hf
  let e : (I → ℝ) →ₗ[ℝ] ℝ := ⟨⟨ev, ha⟩,hm⟩
  let v : I → I → ℝ := fun i x => if i = x then 1 else 0
  refine ⟨s, (hs f (∑ i ∈ s, f i • v i) ?_).trans ?_⟩
  · intro i hi
    simp [Finset.sum_apply, v, hi]
  · change e _ = ∑ i ∈ s, e (v i) * f i
    simp [map_sum, mul_comm]
