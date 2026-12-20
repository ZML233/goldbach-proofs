import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz52sTensor : (by
  classical
  exact
    ∀ (n m : ℕ) (w x y : Fin n → Fin m → ℝ),
      (∀ i j, 0 ≤ w i j ∧ |x i j| = 1 ∧ |y i j| = 1) →
      let W := fun a : Fin n → Fin m => ∏ i, w i (a i)
      let X := fun a : Fin n → Fin m => ∏ i, x i (a i)
      let Y := fun a : Fin n → Fin m => ∏ i, y i (a i)
      let F := fun u v : ℝ => 4 * (∑ a, if X a = u ∧ Y a = v then W a else 0) - ∑ a, W a
      F 1 1 ^ 2 + F 1 (-1) ^ 2 + F (-1) 1 ^ 2 + F (-1) (-1) ^ 2 =
        4 * ((∏ i, ∑ j, w i j * x i j)^2 + (∏ i, ∑ j, w i j * y i j)^2 +
          (∏ i, ∑ j, w i j * x i j * y i j)^2)) := by
  classical
  intro n m w x y h W X Y F
  have sign (f : Fin n → ℝ) (hf : ∀ i, |f i| = 1) (s : Finset (Fin n)) :
      (∏ i ∈ s, f i) = 1 ∨ (∏ i ∈ s, f i) = -1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      have u := hf i
      have e : f i = 1 ∨ f i = -1 := by
        rcases le_total 0 (f i) with a|a
        · rw [abs_of_nonneg a] at u
          exact Or.inl u
        · rw [abs_of_nonpos a] at u
          exact Or.inr (by linarith)
      rcases e with e|e <;> rcases ih with b|b <;> simp [e,b]
  let A := ∑ a, W a * X a
  let B := ∑ a, W a * Y a
  let D := ∑ a, W a * X a * Y a
  have form (u v : ℝ) (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
      F u v = u*A + v*B + u*v*D := by
    unfold F A B D
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have ex : X a = 1 ∨ X a = -1 := sign _ (fun i => (h i (a i)).2.1) _
    have ey : Y a = 1 ∨ Y a = -1 := sign _ (fun i => (h i (a i)).2.2) _
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
      rcases ex with e|e <;> rcases ey with f|f <;> norm_num [e,f] <;> ring
  have ea : (∏ i, ∑ j, w i j * x i j) = A := by
    rw [Fintype.prod_sum]
    simp only [Finset.prod_mul_distrib,A,W,X]
  have eb : (∏ i, ∑ j, w i j * y i j) = B := by
    rw [Fintype.prod_sum]
    simp only [Finset.prod_mul_distrib,B,W,Y]
  have ed : (∏ i, ∑ j, w i j * x i j * y i j) = D := by
    rw [Fintype.prod_sum]
    simp only [Finset.prod_mul_distrib,D,W,X,Y]
  rw [ea, eb, ed, form 1 1 (.inl rfl) (.inl rfl), form 1 (-1) (.inl rfl) (.inr rfl),
    form (-1) 1 (.inr rfl) (.inl rfl), form (-1) (-1) (.inr rfl) (.inr rfl)]
  ring
