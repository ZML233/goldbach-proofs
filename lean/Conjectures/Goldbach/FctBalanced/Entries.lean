import Conjectures.Goldbach.FctBalanced.Differential
import Conjectures.Goldbach.FctBalanced.Rates

/-
SPDX-License-Identifier: Apache-2.0
Local input from a primitive square, cube and high power. The parameters
x, y, n are the valuations of the full powers.
-/
noncomputable section
namespace SquareProfile
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Real Finset

def toll (r : ℝ) : ℝ := if r = 0 then 0 else 1

structure Entry {p : ℕ} [Fact p.Prime] (Y : PadicAlgCl p) (x y n : ℝ) : Prop where
  square : JExact (1-Y) (x-n) (x-n-toll (x-n))
  cube : JExact Y (y-n) (y-n-toll (y-n))
  sx : x = 0 ∨ 2 ≤ x
  sy : y = 0 ∨ y = 3 ∨ y = 6 ∨ 9 ≤ y
  sn : n = 0 ∨ n = 11 ∨ 12 ≤ n
  pair : (x = 0 ∧ y = 0) ∨ (y = 0 ∧ n = 0) ∨ (x = 0 ∧ n = 0)

namespace Entry
variable {p : ℕ} [Fact p.Prime] {Y : PadicAlgCl p} {x y n : ℝ} (u : Entry Y x y n)
include u

lemma x0 : 0 ≤ x := by rcases u.sx with h|h <;> linarith
lemma y0 : 0 ≤ y := by rcases u.sy with h|h|h|h <;> linarith
lemma n0 : 0 ≤ n := by rcases u.sn with h|h|h <;> linarith

lemma at_x (h : 0 < x) : y = 0 ∧ n = 0 := by
  rcases u.pair with v|v|v <;> first | exact v | linarith [v.1]

lemma at_y (h : 0 < y) : x = 0 ∧ n = 0 := by
  rcases u.pair with v|v|v <;> first | exact v | linarith [v.1,v.2]

lemma at_n (h : 0 < n) : x = 0 ∧ y = 0 := by
  rcases u.pair with v|v|v <;> first | exact v | linarith [v.2]

lemma high (h : 0 < n) : 11 ≤ n := by rcases u.sn with h|h|h <;> linarith
lemma y3 (h : 0 < y) : 3 ≤ y := by rcases u.sy with h|h|h|h <;> linarith
lemma x2 (h : 0 < x) : 2 ≤ x := by rcases u.sx with h|h <;> linarith
lemma ratY : JExact Y (y-n) (y-n-1) := by
  apply u.cube.mono
  unfold toll
  split <;> linarith

lemma ratX : JExact (1-Y) (x-n) (x-n-1) := by
  apply u.square.mono
  unfold toll
  split <;> linarith

lemma square_root {z f : ℝ} {S : PadicAlgCl p}
    (hS : S^2 = 1-Y) (h2 : VExact p (2 : PadicAlgCl p) z)
    (he : f ≤ (x-n)/2-toll (x-n)-z) : JExact S ((x-n)/2) f := by
  have h := u.square
  rw [← hS] at h
  have hh := h.of_pow (show VExact p ((2:ℕ) : PadicAlgCl p) z by simpa using h2)
  norm_num at hh
  exact hh.mono he

lemma integral_root {S : PadicAlgCl p} (hS : S^2 = 1-Y)
    (h2 : VExact p (2 : PadicAlgCl p) 0) (hn : n = 0) :
    JExact S ((x-n)/2) 0 := by
  apply u.square_root hS h2
  unfold toll
  rcases u.sx with h|h
  · simp [h,hn]
  split <;> linarith

end Entry

section
variable {p : ℕ} [Fact p.Prime] {Y a e i : PadicAlgCl p} {x y n r h k b z : ℝ}

lemma val (h : a ≠ 0) : VExact p a (padVal a) := VExact.of_log h

lemma equation (u : Entry Y x y n) (v : Point Y a e)
    (ha : VExact p a h) (hA : VExact p (A a) k) (hB : VExact p (B a) b) :
    k+3*b = y-n+12*h := by
  have hh := hA.mul (hB.pow 3)
  rw [v.rel] at hh
  simpa using hh.unique (u.cube.val.mul (ha.pow 12))

lemma i_unit (hi : i^2 = -1) : VExact p i 0 := by
  have he : VExact p (i^2) 0 := by rw [hi]; exact VExact.one.neg
  simpa using he.of_pow (by decide)

lemma i_jet (hi : i^2 = -1) (h2 : VExact p (2 : PadicAlgCl p) z) :
    JExact i 0 (-z) := by
  have he : JExact (i^2) 0 (0-0) := by rw [hi,sub_zero]; exact JExact.one.neg
  simpa using he.of_pow (show VExact p ((2:ℕ) : PadicAlgCl p) z by simpa using h2)

lemma prod_val {a : Index → PadicAlgCl p} (s : Finset Index)
    (ha : ∀ j, a j ≠ 0) :
    VExact p (∏ j ∈ s, a j) (∑ j ∈ s, padVal (a j)) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty]; exact VExact.one
  | insert j s hj ih =>
    rw [prod_insert hj,sum_insert hj]
    exact (val (ha j)).mul ih

lemma prod_constant {a e : Index → PadicAlgCl p} (u : Entry Y x y n) (f : Family Y a e)
    (h2 : VExact p (2 : PadicAlgCl p) r) (h3 : VExact p (3 : PadicAlgCl p) z) :
    ∑ j, padVal (a j) = 4*r+9*z-y+n := by
  have hv := u.cube.val.mul (prod_val univ fun j => (f.pt j).nz)
  rw [f.constant] at hv
  have hq := hv.unique ((h2.pow 4).mul (h3.pow 9))
  push_cast at hq
  linarith

lemma prod_A {a e : Index → PadicAlgCl p} (u : Entry Y x y n) (f : Family Y a e)
    (h2 : VExact p (2 : PadicAlgCl p) r) :
    ∑ j, padVal (A (a j)) = 12*r := by
  have hv := prod_val univ fun j => ((f.pt j).ne u.cube.val.ne).1
  rw [f.prodA] at hv
  simpa using hv.unique (h2.pow 12)

end
end SquareProfile
end
