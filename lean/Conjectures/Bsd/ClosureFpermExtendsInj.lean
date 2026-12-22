import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Equiv.Basic
theorem Conjectures.Bsd.ClosureFpermExtendsInj : (by classical exact ∀ (s : Finset ℕ) {f : ℕ → ℕ}, Function.Injective f → ∃ σ : Equiv.Perm ℕ, (∃ t : Finset ℕ, ∀ i ∉ t, σ i = i) ∧ ∀ i ∈ s, σ i = f i) := by
  classical
  intro s f hf
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, ⟨∅,fun _ _ => rfl⟩,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨σ, ⟨t,ht⟩,hs⟩ := ih
    refine ⟨σ.trans (Equiv.swap (σ i) (f i)), ⟨insert (σ i) (insert (f i) t), ?_⟩, ?_⟩
    · intro j hj
      simp only [Finset.mem_insert,not_or] at hj
      rw [Equiv.trans_apply, ht j hj.2.2, Equiv.swap_apply_of_ne_of_ne hj.1 hj.2.1]
    · intro j hj
      rw [Equiv.trans_apply]
      rcases Finset.mem_insert.mp hj with h|h
      · rw [h,Equiv.swap_apply_left]
      · have hn : j ≠ i := fun e => hi (e ▸ h)
        have h₁ : σ j ≠ σ i := σ.injective.ne hn
        have h₂ : σ j ≠ f i := by rw [hs j h]; exact hf.ne hn
        rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, hs j h]
