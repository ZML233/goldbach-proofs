import Mathlib

theorem Conjectures.Goldbach.BsdClosureGoodufSolve : (by classical exact ∀ {ι K α : Type*} (U : Ultrafilter ι), (∀ (P : Finset K → Set ι), Antitone P → (∀ s, P s ∈ U) → ∃ r : ι → Finset K, (∀ k, ∀ᶠ i in U, k ∈ r i) ∧ (∀ᶠ i in U, i ∈ P (r i))) → ∀ (R : K → ι → α → Prop), (∀ s : Finset K, ∀ᶠ i in U, ∃ a, ∀ k ∈ s, R k i a) → ∃ x : ι → α, ∀ k, ∀ᶠ i in U, R k i (x i)) := by
  classical
  intro ι K α U hgood R hR
  let P : Finset K → Set ι := fun s => {i | ∃ a : α, ∀ k ∈ s, R k i a}
  have hP_anti : Antitone P := by
    intro s t hst i ⟨a, ha⟩
    exact ⟨a, fun k hk => ha k (hst hk)⟩
  have hP_mem : ∀ s, P s ∈ U := fun s => hR s
  obtain ⟨r, hr1, hr2⟩ := hgood P hP_anti hP_mem
  haveI : Nonempty α := by
    obtain ⟨_, a, _⟩ := (hR ∅).exists
    exact ⟨a⟩
  let x : ι → α := fun i =>
    if h : ∃ a : α, ∀ k ∈ r i, R k i a then h.choose else Classical.arbitrary α
  refine ⟨x, fun k => ?_⟩
  filter_upwards [hr1 k, hr2] with i hk hi
  have h : ∃ a : α, ∀ k' ∈ r i, R k' i a := hi
  dsimp only [x]
  rw [dif_pos h]
  exact h.choose_spec k hk
