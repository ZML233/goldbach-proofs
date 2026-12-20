import Mathlib

theorem Conjectures.Goldbach.Hpz37aPairs : (by
  classical
  exact
    let A : Finset ℕ := {3,5,11,13,17,29,37,43,47}
    let Q : Finset ℕ := {29,37,41,47}
    let F : Finset (Finset ℕ) := {{40,52},{46,50},{54,76}}
    let ok := fun (G : Finset (Finset ℕ)) (S : Finset ℕ) =>
      ∀ T ∈ G, ∀ t ∈ T, ∃ x ∈ A, ∃ y ∈ S, x+y=t
    (∀ T ∈ F, ∃ S ⊆ Q, S.card = 2 ∧ ok (F.erase T) S) ∧
    (∀ S ⊆ Q, ok F S → 3 ≤ S.card) ∧ (∃ S ⊆ Q, S.card = 3 ∧ ok F S)) := by
  decide
