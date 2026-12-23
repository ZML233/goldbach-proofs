import Mathlib.Tactic

theorem Conjectures.MatmulRank.Symmetry : (by
  exact
    let MM : (R : Type) → [CommRing R] → ℕ → ℕ → ℕ → ℕ → Prop :=
      fun R _ n m p r => ∃ (U : Fin r → Fin n → Fin m → R) (V : Fin r → Fin m → Fin p → R) (W : Fin r → Fin n → Fin p → R),
        ∀ (i i' : Fin n) (j j' : Fin m) (k k' : Fin p),
          ∑ q : Fin r, U q i j * V q j' k * W q i' k' = if i = i' ∧ j = j' ∧ k = k' then 1 else 0
    ∀ (R : Type) [CommRing R] (n m p r : ℕ), MM R n m p r → MM R m p n r ∧ MM R p m n r) := by
  classical
  dsimp only
  intro R _ n m p r h
  obtain ⟨U, V, W, hU⟩ := h
  constructor
  · refine ⟨fun q a b => V q a b, fun q b' c => W q c b', fun q a' c' => U q c' a', ?_⟩
    intro i i' j j' k k'
    dsimp only
    have h := hU k' k i' i j j'
    trans (if k' = k ∧ i' = i ∧ j = j' then (1 : R) else 0)
    · rw [← h]
      exact Finset.sum_congr rfl (fun q _ => by ring)
    · by_cases h1 : i = i' <;> by_cases h2 : j = j' <;> by_cases h3 : k = k' <;> simp_all [eq_comm, and_comm, and_left_comm]
  · refine ⟨fun q a b => V q b a, fun q b' c => U q c b', fun q a' c' => W q c' a', ?_⟩
    intro i i' j j' k k'
    dsimp only
    have h := hU k k' j' j i i'
    trans (if k = k' ∧ j' = j ∧ i = i' then (1 : R) else 0)
    · rw [← h]
      exact Finset.sum_congr rfl (fun q _ => by ring)
    · by_cases h1 : i = i' <;> by_cases h2 : j = j' <;> by_cases h3 : k = k' <;> simp_all [eq_comm, and_comm, and_left_comm]
