import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Ring

/- A pairing of two copies of the vertex set. The use of translation in
   characteristic five is inspired by Chris Heddon's strong-colouring proof.
   Here we work with values on the field, using a skew order kernel. -/

namespace FourBlocks
open Finset Function

abbrev R := ZMod 5
abbrev Form (V : Type) := (V → R) → (V → R) → R

def skew (a b : R) : R :=
  if a = 0 ∨ b = 0 ∨ a = b then 0 else if a.val < b.val then 1 else -1

lemma skew_flip : ∀ a b : R, skew b a = -skew a b := by decide +kernel

def step (a : R) : R := if a = 0 ∨ a = 4 then 1 else 0

lemma skew_diff : ∀ a b : R,
    skew (a+1) (b+1) = skew a b + (step a - step b) := by decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V]

def total (F : Form V) : R := ∑ x, ∑ y, F x y

def weight (x y : V → R) : R := ∏ i, skew (x i) (y i)

def test (F : Form V) : R := total fun x y => weight x y * F x y

def rot (x : V → R) : V → R := fun i => x i + 1

structure Good (F : Form V) : Prop where
  fixed : ∀ x y, F (rot x) (rot y) = F x y
  row : ∀ x y i, (∑ t : R, F (update x i t) y) = 0
  col : ∀ x y i, (∑ t : R, F x (update y i t)) = 0

lemma total_add (A B : Form V) :
    total (fun x y => A x y + B x y) = total A + total B := by
  simp only [total, sum_add_distrib]

lemma total_sub (A B : Form V) :
    total (fun x y => A x y - B x y) = total A - total B := by
  simp only [total, sum_sub_distrib]

lemma total_smul (a : R) (A : Form V) :
    total (fun x y => a * A x y) = a * total A := by
  simp only [total, mul_sum]

lemma test_add (A B : Form V) :
    test (fun x y => A x y + B x y) = test A + test B := by
  simp only [test, mul_add, total_add]

lemma test_smul (a : R) (A : Form V) :
    test (fun x y => a * A x y) = a * test A := by
  simp only [test, total, mul_sum, mul_left_comm a]

lemma test_sum {I : Type} [Fintype I] (F : I → Form V) :
    test (fun x y => ∑ i, F i x y) = ∑ i, test (F i) := by
  simp only [test, total, mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/- Sum a function by first summing a single coordinate. No division
   by the cardinality of the alphabet is possible in this field. -/
lemma split_sum (i : V) (f : (V → R) → R) :
    (∑ x, f x) = ∑ x, if x i = 0 then ∑ t, f (update x i t) else 0 := by
  let e : (V → R) × R → (V → R) × R := fun p => (update p.1 i p.2, p.1 i)
  have he : Involutive e := by
    rintro ⟨x,t⟩
    simp [e]
  have h := Equiv.sum_comp (he.toPerm e) (fun p => if p.2 = 0 then f p.1 else 0)
  change (∑ p : (V → R) × R, if p.1 i = 0 then f (update p.1 i p.2) else 0) = _ at h
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simpa only [sum_ite_irrel, sum_const_zero, Fintype.sum_ite_eq'] using h.symm

lemma sum_by_slot (i : V) (A B : (V → R) → R)
    (h : ∀ x, (∑ t, A (update x i t)) = ∑ t, B (update x i t)) :
    ∑ x, A x = ∑ x, B x := by
  rw [split_sum i A, split_sum i B]
  simp only [h]

lemma sum_zero_slot (i : V) (A : (V → R) → R)
    (h : ∀ x, (∑ t, A (update x i t)) = 0) : ∑ x, A x = 0 := by
  rw [split_sum i A]
  simp only [h, ite_self, sum_const_zero]

lemma total_row_zero (i : V) (A : Form V)
    (h : ∀ x y, (∑ t, A (update x i t) y) = 0) : total A = 0 := by
  unfold total
  rw [sum_comm]
  exact sum_eq_zero fun y _ => sum_zero_slot i (fun x => A x y) fun x => h x y

lemma total_col_zero (i : V) (A : Form V)
    (h : ∀ x y, (∑ t, A x (update y i t)) = 0) : total A = 0 := by
  exact sum_eq_zero fun x _ => sum_zero_slot i (A x) (h x)

end FourBlocks

namespace FourBlocks
open Finset Function
variable {V : Type} [Fintype V] [DecidableEq V]

def mixed (s : Finset V) (v : V) (a b : R) : R :=
  if v ∈ s then skew (a+1) (b+1) else skew a b

def mixedSum (s : Finset V) (F : Form V) : R :=
  total fun x y => (∏ v, mixed s v (x v) (y v)) * F x y

lemma rotate_one {F : Form V}
    (hr : ∀ x y i, (∑ t : R, F (update x i t) y) = 0)
    (hc : ∀ x y i, (∑ t : R, F x (update y i t)) = 0)
    (s : Finset V) (i : V) (hi : i ∉ s) :
    mixedSum (insert i s) F = mixedSum s F := by
  let P : Form V := fun x y => ∏ j ∈ univ.erase i, mixed s j (x j) (y j)
  have h₁ : total (fun x y => step (x i) * P x y * F x y) = 0 := by
    apply total_col_zero i
    intro x y
    have h (t : R) : P x (update y i t) = P x y := by
      apply prod_congr rfl
      intro j hj
      rw [update_of_ne (mem_erase.mp hj).1]
    simp only [h, ← mul_sum, hc, mul_zero]
  have h₂ : total (fun x y => step (y i) * P x y * F x y) = 0 := by
    apply total_row_zero i
    intro x y
    have h (t : R) : P (update x i t) y = P x y := by
      apply prod_congr rfl
      intro j hj
      rw [update_of_ne (mem_erase.mp hj).1]
    simp only [h, ← mul_sum, hr, mul_zero]
  have hprod (x y : V → R) :
      (∏ j, mixed (insert i s) j (x j) (y j)) * F x y =
      (∏ j, mixed s j (x j) (y j)) * F x y +
        (step (x i) * P x y * F x y - step (y i) * P x y * F x y) := by
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j =>
      mixed s j (x j) (y j)) (mem_univ i)]
    have h : (∏ j ∈ univ.erase i, mixed (insert i s) j (x j) (y j)) = P x y := by
      apply prod_congr rfl
      intro j hj
      simp only [mixed,mem_insert,(mem_erase.mp hj).1,false_or]
    rw [h, show mixed (insert i s) i (x i) (y i) = skew (x i+1) (y i+1) by simp [mixed],
      show mixed s i (x i) (y i) = skew (x i) (y i) by simp [mixed,hi], skew_diff]
    change (_ + _) * P x y * F x y = _ * P x y * F x y + _
    ring
  unfold mixedSum
  simp only [hprod, total_add, total_sub, h₁, h₂, sub_self, add_zero]

lemma rotated_test {A B : Form V}
    (hr : ∀ x y i, (∑ t : R, A (update x i t) y) = 0)
    (hc : ∀ x y i, (∑ t : R, A x (update y i t)) = 0)
    (h : ∀ x y, B (rot x) (rot y) = A x y) :
    test B = test A := by
  have hs (s : Finset V) : mixedSum s A = test A := by
    induction s using Finset.induction_on with
    | empty => simp [mixedSum,mixed,test,weight]
    | @insert a s ha ih => exact (rotate_one hr hc s a ha).trans ih
  refine Eq.trans ?_ (hs univ)
  let e : Equiv.Perm (V → R) := Equiv.addRight (fun _ => 1)
  unfold test total mixedSum
  refine (Fintype.sum_equiv e _ _ ?_).symm
  intro x
  apply Fintype.sum_equiv e
  intro y
  change _ = weight (rot x) (rot y) * B (rot x) (rot y)
  rw [h]
  simp [mixed, weight, rot]

end FourBlocks
