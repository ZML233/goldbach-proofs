import Mathlib
import Conjectures.SteinerFourFiveTwentyOne.PairCycleLift.Helpers

theorem Conjectures.SteinerFourFiveTwentyOne.PairCycleLift : (by
    classical
    exact
      ∀ L : Finset (Finset (Fin 21)), (∀ Q ∈ L, Q.card = 4) →
      ∀ e : Finset (Fin 21), e.card = 2 → ∀ n : ℕ,
        (∃ v : Fin (2 * n + 3) → Fin 21, Function.Injective v ∧
          (∀ i, v i ∉ e) ∧ (∀ i, e ∪ {v i, v (i + 1)} ∈ L)) →
        ∃ q : Fin (2 * n + 3) → Finset (Fin 21), Function.Injective q ∧
          (∀ i, q i ∈ L ∧ e ⊆ q i) ∧ (∀ i, (q i ∩ q (i + 1)).card = 3)) := by
  classical
  intro L _hL e he n ⟨v, hv_inj, hv_not, hv_mem⟩
  exact Conjectures.SteinerFourFiveTwentyOne.PairCycleLiftAux.pair_cycle_lift_aux
    L e he n v hv_inj hv_not hv_mem
