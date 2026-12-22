import Mathlib
import Conjectures.TriangleLogSaving.J05.Rank

/- The construction has 179 parent groups and 716 initial subrows.
   From 891 points onward each extra point adds exactly one subrow.
   The arithmetic check covers all twenty remainders of the extension.
   The three-point test and the use of balanced rows are inspired by
   the community solutions J01 and J04 and discussion 13012.
   The nested construction and rank certificates here are independent. -/

open JFive Finset

theorem Conjectures.TriangleLogSaving.J05 : (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let readSq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let recovers := fun (D : Finset ℕ) (cut : Finset ℕ → Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ V ∈ H, readSq D (cut V) w = readSq D (cut V) v) → ∀ x ∈ D, w x = v x
∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
  let D := Finset.range n
  ∃ H : Finset (Finset ℕ), H ⊆ D.powerset ∧ H.card = n+4 ∧
    ∀ U ∈ H, recovers D (fun V => V) (H.erase U)) := by
  intro good readSq recovers
  obtain ⟨n₀,h₀,rank⟩ := enough
  refine ⟨n₀,by omega,?_⟩
  intro n hn D
  have large : 951 ≤ n := h₀.trans hn
  refine ⟨design n,?_,?_,?_⟩
  · exact image_subset_iff.mpr fun i _ => mem_powerset.mpr (small n i)
  · rw [design, card_image_of_injOn (row_inj (by omega : 891 ≤ n)),card_range]
  · intro U hu w v hw hv he
    obtain ⟨e,hem,rfl⟩ := mem_image.mp hu
    apply recover_of_rank large (rank n hn) (e:=e) w v hw hv
    intro i hi ne
    have im := mem_range.mpr hi
    have rn : row n i ≠ row n e := fun eq => ne (row_inj (by omega) im hem eq)
    have hvv := he _ (mem_erase.mpr ⟨rn,mem_image_of_mem (row n) im⟩)
    change (∑ x ∈ range n, if x ∈ row n i then -w x else w x)^2 =
      (∑ x ∈ range n, if x ∈ row n i then -v x else v x)^2 at hvv
    rwa [signed_read,signed_read] at hvv
