import Mathlib

theorem Conjectures.Goldbach.BsdClosureSeedVf : (by classical exact ∀ {S : Type*} [Fintype S] [DecidableEq S], Even (Nat.card S) → ∃ (b : S → Bool) (f : S → S), (∀ i, f (f i) = i) ∧ ∀ i, b (f i) = !b i) := by
  intro S _ _ h
  rw [Nat.card_eq_fintype_card] at h
  obtain ⟨k, hk⟩ := h
  let e : S ≃ Fin k ⊕ Fin k := (Fintype.equivFinOfCardEq hk).trans finSumFinEquiv.symm
  refine ⟨fun i => (e i).isLeft, fun i => e.symm (e i).swap, ?_, ?_⟩
  · intro i
    simp [Sum.swap_swap]
  · intro i
    simp only [Equiv.apply_symm_apply]
    cases e i <;> rfl
