import Conjectures.TriangleLogSaving.Jz11.Frame

namespace Switch29
open Finset
open TLS02 (D)
open Puncture (I)

-- Each pair has the form k*m +/- d. The signed readings of d vanish
-- outside a four-element set, and those of m vanish on three of its
-- members. In particular each ambiguity survives knowledge of the total.

def exceptions : Fin 3 → ℕ := ![150,123,88]
def mid : Fin 3 → List ℤ := ![
  [7,7,7,7,7,7,7,966,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,1057,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,1057,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7],
  [12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,1968,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,1944,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,1968,12,12,12,12],
  [78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,156,78,78,78,78,78,78,78,78,156,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,12792,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78]]
def delta : Fin 3 → List ℤ := ![
  [0,0,0,6,0,1,1,4,0,0,0,1,-1,0,3,0,1,0,3,1,-1,0,3,0,-1,0,1,1,4,-5,0,0,0,1,-1,3,-1,1,3,3,0,-1,0,-1,0,-3,1,-1,0,0,1,0,-3,-1,-1,-1,-1,0,0,-4,0,-1,3,0,0,-1,1,-1,1,0,-1,-6,-1,0,1,1,-4,0,1,1,0,0,5,3,0,0,0,1,0,-5,0,0,-4,-1,1,0,0,-3,0,-1,-1,0,-1,0,0,0,-1,5,0,0,0,0,4,0,-3,0,0,1,1,0,-6,1,1,0,-4,1,0,0,0,0,0,1,-3,0,0,5,0,0,-4,0,0,-5,-5,-3,1,5,1,0,-1,0,0,0,0,-3,0,0,1,3,0,0,4,0,1,-2,-3,-3,-2,2,3,4,-1],
  [0,0,0,0,0,1,-3,0,-2,0,0,-5,6,0,-1,0,0,0,0,2,2,0,-9,0,-5,-4,0,-9,0,0,3,7,0,7,0,3,-6,-6,0,-6,0,-8,0,-7,0,-9,-3,0,0,0,-3,0,5,10,3,5,-2,0,0,0,0,0,7,0,0,-2,-2,3,5,0,-11,0,-1,0,6,-4,0,2,0,-1,0,0,3,7,0,0,0,1,0,4,0,4,0,-3,1,-3,-7,0,0,0,6,0,1,0,0,0,6,-5,0,0,0,0,0,0,-1,0,0,-3,4,0,0,-6,-7,0,0,1,2,0,0,0,0,8,0,0,0,9,0,4,0,-3,-7,-2,-1,-2,4,0,-6,0,-1,0,0,0,0,-4,0,0,1,1,0,0,0,0,0,2,-7,8,10,-4,9,5,3],
  [0,0,0,0,0,-12,-3,0,0,0,0,-33,26,14,-31,0,18,55,30,-8,24,0,-20,0,-34,-41,18,-62,0,-13,0,0,0,10,45,26,32,-12,-8,-27,-23,-77,0,-10,0,-39,-14,-39,0,0,-13,0,-13,-6,33,10,-25,0,0,0,0,-18,-30,0,0,-32,-47,-53,34,0,-51,0,-19,0,-32,-18,0,0,10,-3,0,0,13,39,-14,0,-55,66,0,36,0,41,0,-32,19,0,0,39,0,-13,12,23,3,0,0,0,12,28,0,0,0,0,0,0,-1,0,0,6,53,0,0,-12,-39,0,0,31,0,0,0,-14,0,77,-30,-55,0,57,0,41,0,0,0,24,-31,42,-14,-10,-12,0,-28,23,0,0,0,6,0,0,31,3,0,0,0,0,13,29,-39,47,52,-29,39,-10,14]]

def plus (j : Fin 3) (x : ℕ) : ℤ := (mid j).getD x 0 + (delta j).getD x 0
def minus (j : Fin 3) (x : ℕ) : ℤ := (mid j).getD x 0 - (delta j).getD x 0
def level (f : ℕ → ℤ) := ∑ x ∈ D, f x
def raw (f : ℕ → ℤ) (i : ℕ) := level f - 2 * ∑ x ∈ R i, f x

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16384 in
lemma witness : ∀ j : Fin 3, exceptions j ∈ I ∧
    (∀ x ∈ D, 0 < plus j x ∧ 0 < minus j x) ∧ level (plus j) = level (minus j) ∧
    ∀ i : Fin 175, ((raw (plus j) i)^2 ≠ (raw (minus j) i)^2 ↔ i.val = exceptions j) := by
  decide +kernel

lemma real_raw (f : ℕ → ℤ) {i} (hi : i ∈ I) :
    score (fun x => (f x : ℝ)) i ^ 2 = ((raw f i ^ 2 : ℤ) : ℝ) := by
  rw [readout hi]
  unfold raw level
  push_cast
  rfl

noncomputable def reading (U : Finset ℕ) (w : ℕ → ℝ) :=
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2

open scoped Classical in
theorem alternatives (j : Fin 3) :
    ∃ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x ∧ 0 < v x) ∧
      (∑ x ∈ D, w x) = (∑ x ∈ D, v x) ∧
      (H.filter fun U => reading U w ≠ reading U v) = {R (exceptions j)} := by
  classical
  obtain ⟨h,pos,lev,test⟩ := witness j
  refine ⟨fun x => plus j x,fun x => minus j x,?_,?_,?_⟩
  · intro x hx
    exact ⟨Int.cast_pos.mpr (pos x hx).1,Int.cast_pos.mpr (pos x hx).2⟩
  · unfold level at lev
    have q := congrArg (fun n : ℤ => (n:ℝ)) lev
    push_cast at q
    exact q
  have spec (i : ℕ) (hi : i ∈ I) :
      reading (R i) (fun x => plus j x) ≠ reading (R i) (fun x => minus j x) ↔
        i = exceptions j := by
    change score (fun x => plus j x) i ^ 2 ≠ score (fun x => minus j x) i ^ 2 ↔ _
    rw [real_raw _ hi,real_raw _ hi]
    simpa only [ne_eq,Int.cast_inj] using test ⟨i,mem_range.mp hi⟩
  ext U
  rw [mem_filter,mem_singleton]
  constructor
  · rintro ⟨hU,unequal⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hU
    exact congrArg R ((spec i hi).mp unequal)
  · rintro rfl
    exact ⟨mem_image_of_mem _ h,(spec _ h).mpr rfl⟩

lemma different : Function.Injective (fun j => R (exceptions j)) := by
  have e : ∀ i j : Fin 3, exceptions i = exceptions j → i = j := by decide
  exact fun i j he => e i j (distinct (witness i).1 (witness j).1 he)
end Switch29
