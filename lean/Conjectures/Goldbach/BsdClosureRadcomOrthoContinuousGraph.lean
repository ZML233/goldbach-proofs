import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomOrthoContinuousGraph : (by classical exact ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] {f : X → Y}, IsClosed {p : X × Y | p.2 = f p.1} → Continuous f) := by
  intro X Y _ _ _ f h
  apply continuous_of_isClosed_graph
  convert h using 1
  ext x
  simp [Function.graph,eq_comm]
