import Mathlib.Tactic

theorem Conjectures.MatmulRank.StrassenTwo : (by
  exact
    let MM : (R : Type) → [CommRing R] → ℕ → ℕ → ℕ → ℕ → Prop :=
      fun R _ n m p r => ∃ (U : Fin r → Fin n → Fin m → R) (V : Fin r → Fin m → Fin p → R) (W : Fin r → Fin n → Fin p → R),
        ∀ (i i' : Fin n) (j j' : Fin m) (k k' : Fin p),
          ∑ q : Fin r, U q i j * V q j' k * W q i' k' = if i = i' ∧ j = j' ∧ k = k' then 1 else 0
    MM ℤ 2 2 2 7) := by
  classical
  let U : Fin 7 → Fin 2 → Fin 2 → ℤ := ![![![1, 0], ![0, 1]], ![![0, 0], ![1, 1]], ![![1, 0], ![0, 0]], ![![0, 0], ![0, 1]], ![![1, 1], ![0, 0]], ![![-1, 0], ![1, 0]], ![![0, 1], ![0, -1]]]
  let V : Fin 7 → Fin 2 → Fin 2 → ℤ := ![![![1, 0], ![0, 1]], ![![1, 0], ![0, 0]], ![![0, 1], ![0, -1]], ![![-1, 0], ![1, 0]], ![![0, 0], ![0, 1]], ![![1, 1], ![0, 0]], ![![0, 0], ![1, 1]]]
  let W : Fin 7 → Fin 2 → Fin 2 → ℤ := ![![![1, 0], ![0, 1]], ![![0, 0], ![1, -1]], ![![0, 1], ![0, 1]], ![![1, 0], ![1, 0]], ![![-1, 1], ![0, 0]], ![![0, 0], ![0, 1]], ![![1, 0], ![0, 0]]]
  refine ⟨U, V, W, ?_⟩
  decide +kernel
