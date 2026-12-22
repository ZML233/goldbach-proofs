import Conjectures.TriangleLogSaving.Jz11.Separation
import Conjectures.TriangleLogSaving.Jz11.Rank
import Conjectures.TriangleLogSaving.Jz11.Balance
import Conjectures.TriangleLogSaving.Jz11.Witness

/- The same family admits three distinct choices for the exceptional
cut. In each pair the positive signals even have equal totals. See
Switch29.alternatives and Switch29.different. -/

open Finset Switch29 in
theorem Conjectures.TriangleLogSaving.Jz11 : (open scoped Classical in
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let test3 := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card
let noFour := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ¬ ∃ W ∈ H.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
    ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ D, m x
let full := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ d : ℕ → ℝ, (∀ U ∈ H,
    (∑ x ∈ D, if x ∈ U then -d x else d x) = 0) → ∀ x ∈ D, d x = 0
let D := Finset.range 171
let rel : ℕ := 1947006162945369443858205634890126033527866820221024
let S := D.filter fun x => (rel / 2^x) % 2 = 1
let test4 := fun (H : Finset (Finset ℕ)) =>
  ∀ W ∈ D.powerset, W.card = 4 → ∀ E ∈ H,
    3 ≤ (W.filter fun x => ∃ U ∈ H.erase E,
      W ∩ U = {x} ∨ W \ U = {x}).card
let rank3 := fun H : Finset (Finset ℕ) =>
  ∀ F ∈ H.powersetCard 3, full D (H \ F)
∃ H : Finset (Finset ℕ), H ⊆ D.powerset ∧ H.card = 175 ∧
  (∀ U ∈ H, Even (U ∩ S).card) ∧ test3 D H ∧ test4 H ∧ noFour D H ∧ rank3 H ∧
  ∃ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x ∧ 0 < v x) ∧
    (H.filter fun U => sq D U w ≠ sq D U v).card = 1) := by
  classical
  intro sq test3' noFour full' D0 rel S0 test4' rank3'
  refine ⟨H,domain,size,fun _ => Switch29.even,test3,test4,no_four,rank3,?_⟩
  obtain ⟨w,v,h,_,diff⟩ := alternatives 0
  refine ⟨w,v,h,?_⟩
  change (H.filter fun U => reading U w ≠ reading U v).card = 1
  rw [diff,card_singleton]
