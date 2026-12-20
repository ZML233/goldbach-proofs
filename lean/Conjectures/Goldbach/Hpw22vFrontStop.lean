import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Card

theorem Conjectures.Goldbach.Hpw22vFrontStop : by
  classical
  exact
    ∀ (X : Finset ℕ) (F : Finset (Finset ℕ)), (∀ e ∈ F, e ⊆ X) →
      let ok := fun (G : Finset (Finset ℕ)) (S : Finset ℕ) => ∀ e ∈ G, ¬ e ⊆ S

      ∀ (Q : Finset (Finset ℕ)) (r : ℕ), (∀ M ∈ Q, M ⊆ X ∧ ok F M) →
      ((∀ G : Finset (Finset ℕ), (∀ e ∈ G, e ⊆ X ∧ e.Nonempty ∧ e.card ≤ r) →
        (∀ M ∈ Q, ok (F ∪ G) M) → ∀ T ⊆ X, (ok (F ∪ G) T ↔ ok F T)) ↔
       (∀ T ⊆ X, T.Nonempty → T.card ≤ r → ok F T → ∃ M ∈ Q, T ⊆ M))
:= by
  intro X F hF
  dsimp only
  intro Q r hQ
  constructor
  · intro H T hTX hT hn hok
    by_contra hno
    have hG : ∀ e ∈ ({T} : Finset (Finset ℕ)), e ⊆ X ∧ e.Nonempty ∧ e.card ≤ r := by
      intro e he
      rw [Finset.mem_singleton] at he
      subst e
      exact ⟨hTX,hT,hn⟩
    have hQ' : ∀ M ∈ Q, ∀ e ∈ F ∪ ({T} : Finset (Finset ℕ)), ¬e ⊆ M := by
      intro M hM e he
      rcases Finset.mem_union.mp he with he|he
      · exact (hQ M hM).2 e he
      · rw [Finset.mem_singleton] at he
        subst e
        exact fun hs => hno ⟨M,hM,hs⟩
    have hf := (H {T} hG hQ' T hTX).2 hok
    exact hf T (Finset.mem_union_right _ (Finset.mem_singleton_self _)) (Finset.Subset.refl _)
  · intro H G hG hQ' T hTX
    constructor
    · intro h e he
      exact h e (Finset.mem_union_left _ he)
    · intro h e he hs
      rcases Finset.mem_union.mp he with he|he
      · exact h e he hs
      · obtain ⟨heX,hn,hr⟩ := hG e he
        obtain ⟨M,hM,heM⟩ := H e heX hn hr (fun z hz hze => h z hz (hze.trans hs))
        exact hQ' M hM e (Finset.mem_union_right _ he) heM

