import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomVarLipContinuous : (by classical exact ∀ {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {x : X} {f : X → Y}, (∃ s ∈ nhds x, ∃ K : NNReal, LipschitzOnWith K f s) → ContinuousAt f x) := by
  rintro X Y _ _ x f ⟨s, hs, K, hf⟩
  exact hf.continuousOn.continuousAt hs
