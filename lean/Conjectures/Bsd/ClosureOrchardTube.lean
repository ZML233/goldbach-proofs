import Mathlib.Topology.Compactness.Compact

theorem Conjectures.Bsd.ClosureOrchardTube : (by classical exact ∀ {N Y : Type*} [TopologicalSpace Y] {l : Filter N} {p : N → Y → Prop} {s : Set Y}, IsCompact s → (∀ y ∈ s, ∀ᶠ z in l ×ˢ nhds y, p z.1 z.2) → ∀ᶠ n in l, ∀ y ∈ s, p n y) := by
  intro N Y _ l p s hK hP
  have hmem : {z : N × Y | p z.1 z.2} ∈ l ×ˢ nhdsSet s :=
    hK.mem_prod_nhdsSet_of_forall (fun y hy => hP y hy)
  rcases Filter.mem_prod_iff.mp hmem with ⟨t, ht, u, hu, htu⟩
  filter_upwards [ht] with n hn
  intro y hy
  have hu' : ∀ᶠ x in nhdsSet s, x ∈ u := hu
  exact htu (show (n, y) ∈ t ×ˢ u from ⟨hn, hu'.self_of_nhdsSet y hy⟩)
