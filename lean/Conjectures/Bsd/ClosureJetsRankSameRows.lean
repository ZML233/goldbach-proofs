import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

theorem Conjectures.Bsd.ClosureJetsRankSameRows : (by classical exact ∀ {ι : Type*} {K : Type*} [Fintype ι] [Field K] (A B : Matrix ι ι K) (s : Finset ι), (∀ i ∉ s, ∀ j, A i j = B i j) → A.rank ≤ s.card + B.rank) := by
  classical
  intro ι K _ _ A B s h
  have hrs : (A - B).rank ≤ s.card := by
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro i hi
    funext j
    change A i j - B i j = 0
    exact sub_eq_zero.mpr (h i hi j)
  have hadd (M N : Matrix ι ι K) : (M + N).rank ≤ M.rank + N.rank := by
    unfold Matrix.rank
    rw [Matrix.mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le M.mulVecLin N.mulVecLin)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
  calc
    A.rank = (A-B+B).rank := by rw [sub_add_cancel]
    _ ≤ (A-B).rank + B.rank := hadd _ _
    _ ≤ _ := Nat.add_le_add_right hrs _
