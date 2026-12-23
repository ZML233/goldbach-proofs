import Mathlib

theorem Conjectures.Goldbach.BsdClosureSeedPlaceApiB : (by classical exact ∀ {α : Type*} {P : α → Prop}, (∀ᶠ a in Filter.cofinite, P a) → ∃ s : Finset α, ∀ a, a ∉ s → P a) := by
  intro α P h
  rw [Filter.eventually_cofinite] at h
  refine ⟨h.toFinset, fun a ha => ?_⟩
  by_contra hP
  exact ha (h.mem_toFinset.2 hP)
