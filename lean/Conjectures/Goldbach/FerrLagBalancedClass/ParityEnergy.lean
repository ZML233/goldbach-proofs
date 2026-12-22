import Conjectures.Goldbach.FerrLagBalancedClass.ParityBudget
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

namespace LagBalanced
open Finset

/- x,y are the two parity amplitudes on the left, X,Y those on the right.
   For a nonzero class, take the parity used three times first. -/
noncomputable def mix (zero : Bool) (u v x y X Y : ℝ) :=
  if zero then
    (4*u^2*v*x*X + 4*v^2*u*y*Y + (u^3+v^3)*(x*Y+X*y))/12
  else
    (2*u*v^2*x*X + u^2*v*(x*Y+X*y))/4

noncomputable def budget (zero : Bool) (x y X Y : ℝ) :=
  if zero then (x^2+X^2+y^2+Y^2)/4 else (3*(x^2+X^2)+y^2+Y^2)/8

lemma budget_nn (zero : Bool) (x y X Y : ℝ) : 0 ≤ budget zero x y X Y := by
  unfold budget
  split <;> positivity

lemma mix_bound {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u^2+v^2 ≤ 2)
    (zero : Bool) (x y X Y : ℝ) :
    mix zero u v x y X Y ≤ budget zero x y X Y := by
  have h1 := mul_nonneg (mul_nonneg (sq_nonneg u) hv) (sq_nonneg (x-X))
  have h2 := mul_nonneg (mul_nonneg (sq_nonneg v) hu) (sq_nonneg (y-Y))
  have h3 := mul_nonneg (mul_nonneg (sq_nonneg v) hu) (sq_nonneg (x-X))
  unfold mix budget
  split
  · linarith only [zero_budget hu hv h x Y,zero_budget hu hv h X y,h1,h2]
  · linarith only [other_budget hu h x Y,other_budget hu h X y,h3]

lemma mix_scaled {u v s : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 < s) (h : u^2+v^2 ≤ 2*s^2)
    (zero : Bool) (x y X Y : ℝ) :
    mix zero u v x y X Y ≤ s^3 * budget zero x y X Y := by
  have he : (u/s)^2+(v/s)^2 ≤ 2 := by
    rw [div_pow,div_pow,← add_div]
    exact (div_le_iff₀ (by positivity)).mpr h
  have hm := mix_bound (div_nonneg hu hs.le) (div_nonneg hv hs.le) he zero x y X Y
  have ht : mix zero u v x y X Y = s^3 * mix zero (u/s) (v/s) x y X Y := by
    unfold mix
    split <;> field_simp
  rw [ht]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

variable {J : Type*} {S : Finset J} {x y X Y : J → ℝ}

lemma sum_budget {C : ℝ} (a : ∑ i ∈ S, x i ^2 ≤ C) (b : ∑ i ∈ S, y i ^2 ≤ C)
    (c : ∑ i ∈ S, X i ^2 ≤ C) (d : ∑ i ∈ S, Y i ^2 ≤ C) (z : Bool) :
    ∑ i ∈ S, budget z (x i) (y i) (X i) (Y i) ≤ C := by
  cases z <;> simp only [budget,↓reduceIte,Bool.false_eq_true,div_eq_mul_inv,← sum_mul,sum_add_distrib,← mul_sum] <;>
    linarith only [a,b,c,d]

noncomputable def exceptional (S : Finset J) (u v : J → ℝ) :=
  S.filter (fun j => 0.5221 < (u j ^2 + v j ^2)/2)

def small (S : Finset J) (u v x : J → ℝ) :=
  (∑ j ∈ S, x j^2) ≤ 2.502 ∧ (∑ j ∈ exceptional S u v, x j^2) ≤ 0.00001

theorem total_mix {u v : J → ℝ} (hu : ∀ j ∈ S, 0 ≤ u j ∧ u j ≤ 1)
    (hv : ∀ j ∈ S, 0 ≤ v j ∧ v j ≤ 1)
    (a : small S u v x) (b : small S u v y) (c : small S u v X) (d : small S u v Y)
    (z : Bool) :
    ∑ j ∈ S, mix z (u j) (v j) (x j) (y j) (X j) (Y j) ≤ 0.944 := by
  let B := fun j => budget z (x j) (y j) (X j) (Y j)
  have hl : ∑ i ∈ S, B i ≤ 2.502 := sum_budget a.1 b.1 c.1 d.1 z
  have hh : ∑ i ∈ exceptional S u v, B i ≤ 0.00001 := sum_budget a.2 b.2 c.2 d.2 z
  trans 0.72257^3 * (∑ i ∈ S, B i) + ∑ i ∈ exceptional S u v, B i
  · rw [mul_sum,exceptional,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨hu0,hu1⟩ := hu j hj
    obtain ⟨hv0,hv1⟩ := hv j hj
    have hB : 0 ≤ B j := budget_nn ..
    split
    · have h : u j^2 + v j^2 ≤ 2 := by nlinarith
      exact (mix_bound hu0 hv0 h z _ _ _ _).trans (le_add_of_nonneg_left (by positivity))
    · next h =>
        rw [add_zero]
        exact mix_scaled hu0 hv0 (by norm_num : (0:ℝ) < 0.72257) (by linarith) z _ _ _ _
  · linarith only [hl,hh]

end LagBalanced
