import Mathlib

theorem Conjectures.Goldbach.Hpz57aPrune : (by
  classical
  exact
    ∀ (n : ℕ) (F : Fin n → Finset (Fin n)),
      (∀ i, i ∉ F i) → (∀ i j, j ∈ F i ↔ i ∈ F j) →
      ∃ f : Fin n → Fin n, Function.Involutive f ∧
        (∀ i, f i ≠ i → f i ∈ F i) ∧
        (∑ i, (F i).card) ≤ (Finset.univ.filter (fun i => f i ≠ i)).card +
          2 * ∑ i, ((F i).card - 1)) := by
  classical
  intro n F hloop hsym
  -- Each nonisolated vertex selects one neighbor. Keep the mutual choices.
  let g (i : Fin n) := if h : (F i).Nonempty then h.choose else i
  have hg (i : Fin n) (h : (F i).Nonempty) : g i ∈ F i := by
    simpa only [g, dite_eq_left h] using h.choose_spec
  let f (i : Fin n) := if g (g i) = i then g i else i
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : g (g i) = i
    · have hi' : g (g (g i)) = g i := congrArg g hi
      rw [show f i = g i from ite_eq_left hi]
      exact (show f (g i) = g (g i) from ite_eq_left hi').trans hi
    · simp only [f, ite_eq_right hi]
  · intro i hi
    by_cases h : (F i).Nonempty
    · by_cases he : g (g i) = i
      · simpa only [f, ite_eq_left he] using hg i h
      · exact (hi (ite_eq_right he)).elim
    · exact (hi (by simp [f, g, h])).elim
  · -- A failed choice i → j injects into the spare slot (j,i).
    let D := Finset.univ.filter (fun i => g (g i) ≠ i)
    let R (j : Fin n) := (F j).erase (g j)
    have hD : D.card ≤ (Finset.univ.sigma R).card := by
      apply Finset.card_le_card_of_injOn (fun i => (⟨g i,i⟩ : (_j : Fin n) × Fin n))
      · intro i hi
        have hne := (Finset.mem_filter.mp hi).2
        have h : (F i).Nonempty := by
          by_contra hem
          exact hne (by simp [g, hem])
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr
          ⟨Ne.symm hne, (hsym i (g i)).mp (hg i h)⟩⟩
      · intro i _ j _ he
        exact congrArg (fun u : (_j : Fin n) × Fin n => u.2) he
    have hR (j : Fin n) : (R j).card = (F j).card - 1 := by
      by_cases h : (F j).Nonempty
      · exact Finset.card_erase_of_mem (hg j h)
      · simp [R, Finset.not_nonempty_iff_eq_empty.mp h]
    rw [Finset.card_sigma] at hD
    simp_rw [hR] at hD
    have bound : (∑ i, (F i).card) ≤ (Finset.univ.filter (fun i => f i ≠ i)).card +
        D.card + ∑ i, ((F i).card - 1) := by
      unfold D
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : (F i).Nonempty
      · have hgi : g i ≠ i := fun he => hloop i ((congrArg (fun u => u ∈ F i) he).mp (hg i h))
        by_cases h' : g (g i) = i
        · have hfi : f i ≠ i := by simpa only [f, ite_eq_left h'] using hgi
          rw [ite_eq_left hfi]
          omega
        · rw [ite_eq_left h']
          omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
        exact Nat.zero_le _
    omega
