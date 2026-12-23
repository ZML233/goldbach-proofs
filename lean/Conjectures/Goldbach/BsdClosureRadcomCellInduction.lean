import Mathlib

open MeasureTheory

theorem Conjectures.Goldbach.BsdClosureRadcomCellInduction : (by classical exact ∀ {α β : Type*} [MeasurableSpace α] [PseudoMetricSpace β] [MeasurableSpace β] [OpensMeasurableSpace β], ∀ {s : Set α}, MeasurableSet s → ∀ {f : α → β}, Measurable f → TotallyBounded (f '' s) → ∀ {ε : ℝ}, 0 < ε → ∀ (P : Set α → Prop), (∀ ⦃a b⦄, a ⊆ s → b ⊆ s → MeasurableSet a → MeasurableSet b → Disjoint a b → P a → P b → P (a ∪ b)) → (∀ ⦃a⦄, a ⊆ s → MeasurableSet a → (∀ ⦃x⦄, x ∈ a → ∀ ⦃y⦄, y ∈ a → dist (f x) (f y) < ε) → P a) → P s) := by
  intro α β _ _ _ _ s hs f hf htb ε hε P hunion hsmall
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp htb (ε/2) (half_pos hε)
  suffices aux : ∀ u : Set α, u ⊆ s → MeasurableSet u →
      (∀ x ∈ u, ∃ y ∈ t, dist (f x) y < ε/2) → P u by
    apply aux s Set.Subset.rfl hs
    intro x hx
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hcover (Set.mem_image_of_mem f hx))
    obtain ⟨hyt, hd⟩ := Set.mem_iUnion.mp hy
    exact ⟨y, hyt, hd⟩
  clear hcover
  induction t, ht using Set.Finite.induction_on with
  | empty =>
    intro u hu hmu h
    apply hsmall hu hmu
    intro x hx
    obtain ⟨y, hy, _⟩ := h x hx
    exact False.elim hy
  | @insert b t _ _ ih =>
    intro u hu hmu h
    let V := f ⁻¹' Metric.ball b (ε/2)
    have hmV : MeasurableSet V := hf Metric.isOpen_ball.measurableSet
    have h₁ : P (u ∩ V) := by
      apply hsmall (Set.inter_subset_left.trans hu) (hmu.inter hmV)
      intro x hx y hy
      have hx' : dist (f x) b < ε/2 := hx.2
      have hy' : dist (f y) b < ε/2 := hy.2
      linarith only [hx', hy', dist_triangle_right (f x) (f y) b]
    have h₂ : P (u \ V) := by
      apply ih _ (Set.sdiff_subset.trans hu) (hmu.diff hmV)
      intro x hx
      obtain ⟨y, hy, hd⟩ := h x hx.1
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact False.elim (hx.2 hd)
      · exact ⟨y, hy, hd⟩
    have hd : Disjoint (u ∩ V) (u \ V) := Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2
    have hp := hunion (Set.inter_subset_left.trans hu) (Set.sdiff_subset.trans hu)
      (hmu.inter hmV) (hmu.diff hmV) hd h₁ h₂
    rwa [show (u ∩ V) ∪ (u \ V) = u by tauto_set] at hp
