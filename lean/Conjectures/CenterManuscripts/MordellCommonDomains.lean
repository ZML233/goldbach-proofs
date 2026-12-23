import Mathlib

theorem Conjectures.CenterManuscripts.MordellCommonDomains : (by
  classical
  exact ∀ (X Y : Type) (U : Set X) (V : Set Y) (u : X → Y) (v : Y → X), (∀ x ∈ U, u x ∈ V → v (u x) = x) → (∀ y ∈ V, v y ∈ U → u (v y) = y) → Set.BijOn u (U ∩ u ⁻¹' V) (V ∩ v ⁻¹' U) ∧ Set.BijOn v (V ∩ v ⁻¹' U) (U ∩ u ⁻¹' V)) := by
  classical
  intro X Y U V u v hu hv
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨hxU, hxV⟩ := hx
      exact ⟨hxV, by simpa [hu x hxU hxV] using hxU⟩
    · intro x1 hx1 x2 hx2 heq
      obtain ⟨hx1U, hx1V⟩ := hx1
      obtain ⟨hx2U, hx2V⟩ := hx2
      calc x1 = v (u x1) := (hu x1 hx1U hx1V).symm
        _ = v (u x2) := by rw [heq]
        _ = x2 := hu x2 hx2U hx2V
    · intro y hy
      obtain ⟨hyV, hyU⟩ := hy
      refine ⟨v y, ⟨hyU, ?_⟩, by simpa [hv y hyV hyU]⟩
      show u (v y) ∈ V
      rw [hv y hyV hyU]
      exact hyV
  · refine ⟨?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨hyV, hyU⟩ := hy
      exact ⟨hyU, by simpa [hv y hyV hyU] using hyV⟩
    · intro y1 hy1 y2 hy2 heq
      obtain ⟨hy1V, hy1U⟩ := hy1
      obtain ⟨hy2V, hy2U⟩ := hy2
      calc y1 = u (v y1) := (hv y1 hy1V hy1U).symm
        _ = u (v y2) := by rw [heq]
        _ = y2 := hv y2 hy2V hy2U
    · intro x hx
      obtain ⟨hxU, hxV⟩ := hx
      refine ⟨u x, ⟨hxV, ?_⟩, by simpa [hu x hxU hxV]⟩
      show v (u x) ∈ U
      rw [hu x hxU hxV]
      exact hxU
