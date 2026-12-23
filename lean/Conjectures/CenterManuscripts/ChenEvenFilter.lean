import Mathlib

theorem Conjectures.CenterManuscripts.ChenEvenFilter : (by
  classical
  exact (Filter.atTop ⊓ Filter.principal {n : ℕ | Even n}).NeBot ∧ ∀ P : ℕ → Prop, ((∀ᶠ n in Filter.atTop ⊓ Filter.principal {n : ℕ | Even n}, P n) ↔ (∃ M : ℕ, ∀ n ≥ M, Even n → P n))) := by
  classical
  constructor
  · rw [Filter.neBot_iff]
    intro h
    have hf : ∀ᶠ n in Filter.atTop ⊓ Filter.principal {n : ℕ | Even n}, False := by
      rw [h]
      simp
    rw [Filter.eventually_inf_principal, Filter.eventually_atTop] at hf
    obtain ⟨m,hm⟩ := hf
    exact hm (m+m) (by omega) (show Even (m+m) from ⟨m,rfl⟩)
  · intro P
    rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
    rfl
