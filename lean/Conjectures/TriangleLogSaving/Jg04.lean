import Mathlib
import Conjectures.TriangleLogSaving.Jy01
import Conjectures.TriangleLogSaving.Jz01
import Conjectures.TriangleLogSaving.Jg04.Part0
import Conjectures.TriangleLogSaving.Jg04.Part1
import Conjectures.TriangleLogSaving.Jg04.Part2
import Conjectures.TriangleLogSaving.Jg04.Part3
import Conjectures.TriangleLogSaving.Jg04.Part4
import Conjectures.TriangleLogSaving.Jg04.Part5
import Conjectures.TriangleLogSaving.Jg04.Part6
import Conjectures.TriangleLogSaving.Jg04.Part7
import Conjectures.TriangleLogSaving.Jg04.Part8
import Conjectures.TriangleLogSaving.Jg04.Part9
import Conjectures.TriangleLogSaving.Jg04.Part10
import Conjectures.TriangleLogSaving.Jg04.Part11
import Conjectures.TriangleLogSaving.Jg04.Part12

-- The classification inputs are the support count Jy01 and the one-row shape
-- theorem Jz01. For each of the thirteen supports, a branching cover certificate
-- uses only two-hit triples and the five effective rows. The Q4 assumption can
-- therefore be dropped. The tests use kernel reduction throughout.
open Finset JgFour

theorem JgFour.bothChecked : ∀ p ∈ cAll, per p.1 p.2 := by
  intro p hp
  simp only [cAll,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound0
  · exact bound1
  · exact bound2
  · exact bound3
  · exact bound4
  · exact bound5
  · exact bound6
  · exact bound7
  · exact bound8
  · exact bound9
  · exact bound10
  · exact bound11
  · exact bound12

theorem Conjectures.TriangleLogSaving.Jg04 : (open scoped Classical in
let test3 := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card
let noFour := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ¬ ∃ W ∈ H.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
    ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ D, m x
let seeds : ℕ → Finset (ℕ × ℕ) := fun i =>
  if i = 0 then {(0,0),(29,1),(34,2)} else
  if i = 1 then {(29,1),(21,3),(2,4)} else
  if i = 2 then {(34,2),(21,4),(12,3)} else
  if i = 3 then {(0,4),(15,4),(2,3)} else {(0,4),(8,3),(23,3)}
let D := Finset.range 175 \ {105,109,115,129}
let row := fun r : ℕ => D.filter fun x =>
  ∃ e ∈ seeds (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)
let H := (Finset.range 175).image row
let bad := fun S : Finset ℕ => H.filter fun U => Odd (U ∩ S).card
let fixed := fun S : Finset ℕ => H \ bad S
let fits := fun (S : Finset ℕ) (K : Finset (Finset ℕ)) =>
  S ∈ D.powersetCard 80 ∧ (bad S).card = 7 ∧ K ⊆ D.powerset ∧
  fixed S ⊆ K ∧ (∀ U ∈ K, Even (U ∩ S).card)
let Q4 := fun K : Finset (Finset ℕ) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, ∀ w ∈ D, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
    2 ≤ (K.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (z ∈ U ↔ w ∈ U)).card
let van := fun (D : Finset ℕ) (F : Finset (Finset ℕ)) (d : ℕ → ℝ) =>
  ∀ U ∈ F, (∑ x ∈ D, if x ∈ U then -d x else d x) = 0
let eff := fun (D : Finset ℕ) (F K : Finset (Finset ℕ)) =>
  (K \ F).filter fun U => ∃ d : ℕ → ℝ, van D F d ∧ (∑ x ∈ D, if x ∈ U then -d x else d x) ≠ 0
∀ S K, fits S K → test3 D K → Q4 K → noFour D K →
  5 ≤ (eff D (fixed S) K).card → 13 ≤ (K \ fixed S).card) := by
  intro test3 noFour seeds D row H bad fixed fits Q4 van eff S K h test _ m g
  have eq : H = gOld := image_congr fun i a => uSeedsEq sites i (mem_range.mp a)
  unfold fits fixed bad at h
  unfold eff fixed bad at g
  unfold fixed bad
  rw [eq] at h g ⊢
  exact JgFour.complete bothChecked
    (cNum sites Conjectures.TriangleLogSaving.Jy01)
    (cCover sites Conjectures.TriangleLogSaving.Jz01)
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 test m g
