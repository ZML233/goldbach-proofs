import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz62sClip : (by
  classical
  exact
    ∀ (n : ℕ) (s : Fin n → Fin n) (x r : Fin n → ℝ) (Q t : ℝ),
      Function.Involutive s → (∀ i, 0 ≤ x i ∧ 0 ≤ r i) → 0 ≤ t → t < 2 →
      let D := ∑ i, (x i)^2
      let G := ∑ i, x i * x (s i)
      4 * (D - G - Q) ≤ (∑ i, r i * (x i - x (s i))^2) →
      (4 - 2*t) * (D - G) ≤ 4*Q +
        ∑ i, max 0 (r i + r (s i) - 2*t) * (x i)^2) := by
  classical
  intro n s x r Q t hs hx _ _ D G h
  let a := fun i => r i * (x i-x (s i))^2 - 2*t*(x i^2-x i*x (s i))
  let b := fun i => max 0 (r i+r (s i)-2*t) * x i^2
  have pair (i) : a i + a (s i) ≤ b i + b (s i) := by
    unfold a b
    rw [hs i,add_comm (r (s i)) (r i)]
    let z := r i+r (s i)-2*t
    have u := mul_le_mul_of_nonneg_right (le_max_right 0 z) (sq_nonneg (x i-x (s i)))
    have v := mul_nonneg (le_max_left 0 z) (mul_nonneg (hx i).1 (hx (s i)).1)
    unfold z at u v
    linarith
  have bnd := Finset.sum_le_sum (s := Finset.univ) (fun i _ => pair i)
  let e : Equiv.Perm (Fin n) := ⟨s,s,hs,hs⟩
  have shift (f : Fin n → ℝ) : (∑ i, f (s i)) = ∑ i, f i := Equiv.sum_comp e f
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,shift a,shift b] at bnd
  unfold a at bnd
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_sub_distrib] at bnd
  unfold D G at *
  unfold b at bnd
  linarith
