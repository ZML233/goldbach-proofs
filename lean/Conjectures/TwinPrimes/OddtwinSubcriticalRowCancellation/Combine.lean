import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.Full
import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.Half
import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.Reflection
import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.Lower

namespace SubRow
open Hat SubRectSelected Finset
open scoped Classical

private lemma split_marks (a b d : ℝ) (hab : a ≤ b) (hbd : b ≤ d) (n : ℕ) :
    marks (Set.Icc a d) n =
      fun m => marks (Set.Ico a b) n m + marks (Set.Icc b d) n m := by
  funext m
  unfold marks raw
  rw [← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  rcases lt_or_ge (mass n m S) b with ht | ht
  · have hnot : mass n m S ∉ Set.Icc b d := fun h => ht.not_ge h.1
    have he : mass n m S ∈ Set.Icc a d ↔ mass n m S ∈ Set.Ico a b :=
      ⟨fun h => ⟨h.1, ht⟩, fun h => ⟨h.1, ht.le.trans hbd⟩⟩
    rw [ite_eq_right hnot, add_zero]
    exact congrArg (fun p : Prop => @ite ℝ p (Classical.propDecidable p)
      (center (mass n m S) * (-1:ℝ)^Sᶜ.card) 0) (propext he)
  · have hnot : mass n m S ∉ Set.Ico a b := fun h => ht.not_gt h.2
    have he : mass n m S ∈ Set.Icc a d ↔ mass n m S ∈ Set.Icc b d :=
      ⟨fun h => ⟨ht, h.2⟩, fun h => ⟨hab.trans ht, h.2⟩⟩
    rw [ite_eq_right hnot, zero_add]
    exact congrArg (fun p : Prop => @ite ℝ p (Classical.propDecidable p)
      (center (mass n m S) * (-1:ℝ)^Sᶜ.card) 0) (propext he)

private lemma middle_eq (F : Type) [Field F] [Fintype F] (i : ℕ) :
    row (F := F) i middle = fun κ n s h =>
      row i total κ n s h + (-1) * (row i low κ n s h + row i upper κ n s h) := by
  funext κ n s h
  unfold row total low middle upper
  rw [split_marks (6/25) (1/3) (1/2) (by norm_num) (by norm_num) n,
    SubCompress.grid_add κ n s h (boxRow i n) (marks (Set.Ico (6/25) (1/3)) n)
      (marks (Set.Icc (1/3) (1/2)) n),
    split_marks (1/3) (19/40) (1/2) (by norm_num) (by norm_num) n,
    SubCompress.grid_add κ n s h (boxRow i n) (marks (Set.Ico (1/3) (19/40)) n)
      (marks (Set.Icc (19/40) (1/2)) n)]
  ring

lemma cell (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (i : ℕ) (hi : 2400 ≤ i) (hi' : i ≤ 2698) :
    Hat.Vanish (F := F) (row i middle) := by
  have hu : Hat.Vanish (F := F) (row i upper) := by
    by_cases h : i ≤ 2649
    · exact SubRow.half F h2 i hi h
    · exact SubRow.reflection F h2 i (by omega) hi'
  rw [middle_eq F i]
  exact van_add (SubRow.full F h2 i hi hi')
    (van_mul (-1) (van_add (SubRow.lower F h2 i hi hi') hu))

end SubRow
