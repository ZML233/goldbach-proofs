import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin

theorem Conjectures.ArxivProblems.CoverFactorcounts : (∀ n : ℕ,
letI := Classical.propDecidable
∀ (m b : ℕ) (cell : Fin n → Fin m × Fin m) (I A F : Finset (Fin n)),
let c := fun (X : Finset (Fin n)) j => (X.filter (fun x => cell x = j)).card
F ⊆ A → (∀ j, c F j ≤ b) → (∀ j, min b (c I j) = min b (c A j)) →
∃ G ⊆ I, ∀ j, c G j = c F j) := by
  intro n m b cell I A F c hFA hb hc
  letI := Classical.propDecidable
  have sub (j : Fin m × Fin m) : ∃ T, T ⊆ I.filter (fun x => cell x = j) ∧ T.card = c F j := by
    apply Finset.exists_subset_card_eq
    have le : c F j ≤ c A j := Finset.card_le_card (Finset.filter_subset_filter _ hFA)
    change c F j ≤ c I j
    apply le_trans _ (min_le_right b (c I j))
    rw [hc j]
    exact le_min (hb j) le
  choose T hT hcard using sub
  refine ⟨Finset.univ.biUnion T, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp (hT j hj)).1
  intro j
  have e : (Finset.univ.biUnion T).filter (fun x => cell x = j) = T j := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx1, rfl⟩ := Finset.mem_filter.mp hx
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx1
      rw [(Finset.mem_filter.mp (hT i hi)).2]
      exact hi
    · intro hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩,
        (Finset.mem_filter.mp (hT j hx)).2⟩
  exact (congrArg Finset.card e).trans (hcard j)

