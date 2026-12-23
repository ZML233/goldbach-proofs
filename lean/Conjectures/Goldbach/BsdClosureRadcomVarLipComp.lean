import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomVarLipComp : (by classical exact ∀ {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z] {x : X} {f : X → Y} {p : Y → Z}, (∃ t ∈ nhds (f x), ∃ K : NNReal, LipschitzOnWith K p t) → (∃ s ∈ nhds x, ∃ K : NNReal, LipschitzOnWith K f s) → ∃ s ∈ nhds x, ∃ K : NNReal, LipschitzOnWith K (fun y => p (f y)) s) := by
  rintro X Y Z _ _ _ x f p ⟨t, ht, K, hp⟩ ⟨s, hs, L, hf⟩
  have hc : ContinuousAt f x := hf.continuousOn.continuousAt hs
  refine ⟨s ∩ f ⁻¹' t, Filter.inter_mem hs (hc.preimage_mem_nhds ht), K * L, ?_⟩
  exact hp.comp (hf.mono Set.inter_subset_left) (fun _ hy => hy.2)
