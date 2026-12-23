import Conjectures.TriangleLogSaving.Jr09.FirstRecovery
import Conjectures.TriangleLogSaving.Jr09.SecondRecovery

/- SPDX-License-Identifier: Apache-2.0
   Adapted from the verified community proofs
   Conjectures.TriangleLogSaving.Jr06 (the C28 recovery argument) and
   Conjectures.TriangleLogSaving.Je01 (the integer and support lemmas).
   This construction uses 27 parents. It indexes both frames in the
   same order, with just one incidence removed in the second frame.
   The tables, inverse data, null vectors and pair hints are for Jr09. -/

namespace JR9
open Finset Replacement
open Puncture (I)

-- The exceptional child loses point 5. All the other rows are unchanged.
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma unchanged (i : ℕ) (hi : i ∈ I) (ne : i ≠ 99) :
    First.R i = Second.R i := by
  have h : ∀ j : Fin 175, j.val ≠ 99 → (First.rows j).toFinset = (Second.rows j).toFinset := by
    decide +kernel
  rw [← First.tab hi, ← Second.tab hi]
  exact h ⟨i,mem_range.mp hi⟩ ne

lemma replace_row :
    insert (Second.R 99) ((I.image First.R).erase (First.R 99)) = I.image Second.R := by
  have m : 99 ∈ I := by decide
  ext U
  constructor
  · intro h
    rcases mem_insert.mp h with rfl|h
    · exact mem_image_of_mem _ m
    obtain ⟨ne,h⟩ := mem_erase.mp h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    rw [unchanged i hi (fun e => ne (by rw [e]))]
    exact mem_image_of_mem _ hi
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    by_cases e : i = 99
    · subst i
      exact mem_insert_self ..
    rw [← unchanged i hi e]
    exact mem_insert_of_mem (mem_erase.mpr
      ⟨fun he => e (First.distinct hi m he),mem_image_of_mem _ hi⟩)

lemma even_rows : odds First.S (I.image First.R) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro U hu
  obtain ⟨h,odd⟩ := mem_filter.mp hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have e : ((First.rows i).toFinset ∩ First.S).card % 2 = 0 :=
    First.parity ⟨i,mem_range.mp hi⟩
  rw [First.tab hi] at e
  exact zero_ne_one (e.symm.trans (Nat.odd_iff.mp odd))

lemma new_odd : Odd (Second.R 99 ∩ First.S).card := by
  have e := Second.parity ⟨99,by decide⟩
  rw [Nat.odd_iff, ← Second.tab (by decide : 99 ∈ I)]
  change ((Second.rows 99).toFinset ∩ Second.S).card % 2 = 1
  exact e

/-- Separating the two signals is needed only when a common row is erased. -/
lemma new_separates : separates First.D ((I.image First.R).erase (First.R 99)) (Second.R 99) := by
  have hA : First.R 99 ∈ I.image First.R := mem_image_of_mem _ (by decide : 99 ∈ I)
  have fresh : Second.R 99 ∉ (I.image First.R).erase (First.R 99) := by
    intro h
    have h' : Second.R 99 ∈ odds First.S (I.image First.R) :=
      mem_filter.mpr ⟨mem_of_mem_erase h,new_odd⟩
    rw [even_rows] at h'
    exact notMem_empty _ h'
  apply (replace_iff First.frame_ok.2.2 hA fresh).mp
  rw [replace_row]
  exact Second.frame_ok.2.2

end JR9

theorem Conjectures.TriangleLogSaving.Jr09 : (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
let D := Finset.range 171
let rel : ℕ := 1947006162945369443858205634890126033527866820221024
let S := D.filter fun x => (rel / 2^x) % 2 = 1
let ok := fun H : Finset (Finset ℕ) =>
  H ⊆ D.powerset ∧ H.card = 175 ∧ robust D H
let oddRows := fun (H : Finset (Finset ℕ)) (X : Finset ℕ) =>
  (H.filter fun U => Odd (U ∩ X).card).card
∃ H K, ok H ∧ ok K ∧ (H ∩ K).card = 174 ∧
  oddRows H S = 0 ∧ oddRows K S = 1) := by
  apply (Replacement.criterion JR9.First.D JR9.First.S).mpr
  exact ⟨_, JR9.First.frame_ok, JR9.even_rows, _, Finset.mem_image_of_mem _ (by
    decide : 99 ∈ JR9.Puncture.I), _, JR9.Second.inside 99, JR9.new_odd, JR9.new_separates⟩
