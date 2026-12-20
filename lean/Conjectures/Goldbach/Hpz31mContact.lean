import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

open Finset
open scoped BigOperators

theorem Conjectures.Goldbach.Hpz31mContact : (by
  classical
  exact
    ∀ (S : Finset ℕ) (w v : ℕ → ℚ) (l k a : ℕ), l ≤ k → k+1 < a →
      (∀ x ∈ S, l ≤ x ∧ 0 ≤ w x ∧ 0 ≤ v x) →
      (∀ x ∈ S, v x ≠ 0 → x = l ∨ x = k+1 ∨ x = a ∨ x = a+1) →
      (∀ j : ℕ, j ≤ 3 → (∑ x ∈ S, v x * (x : ℚ)^j) = ∑ x ∈ S, w x * (x : ℚ)^j) →
      (∑ x ∈ S.filter (fun x => x ≤ k), v x) ≤ ∑ x ∈ S.filter (fun x => x ≤ k), w x) := by
  classical
  intro S w v l k a hl hk hs hv hm
  let p (x : ℕ) : ℚ := ((k : ℚ)+1-x) * ((a : ℚ)-x) * ((a : ℚ)+1-x)
  have hl' : (l : ℚ) ≤ k := by exact_mod_cast hl
  have hk' : (k : ℚ)+1 < a := by exact_mod_cast hk
  have cp : 0 < p l := by
    dsimp [p]
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have bound (x : ℕ) (hx : l ≤ x) (h : x ≤ k) : p x ≤ p l := by
    have hx' : (l : ℚ) ≤ x := by exact_mod_cast hx
    have h' : (x : ℚ) ≤ k := by exact_mod_cast h
    dsimp [p]
    apply mul_le_mul
    · apply mul_le_mul <;> linarith
    · linarith
    · linarith
    · exact mul_nonneg (by linarith) (by linarith)
  have neg (x : ℕ) (h : ¬ x ≤ k) : p x ≤ 0 := by
    have h' : (k : ℚ)+1 ≤ x := by exact_mod_cast (show k+1 ≤ x by omega)
    dsimp [p]
    rw [mul_assoc]
    apply mul_nonpos_of_nonpos_of_nonneg (by linarith)
    by_cases hxa : x ≤ a
    · have e : (x : ℚ) ≤ a := by exact_mod_cast hxa
      exact mul_nonneg (by linarith) (by linarith)
    · have e : (a : ℚ)+1 ≤ x := by exact_mod_cast (show a+1 ≤ x by omega)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  let b : ℚ := (k : ℚ)+1
  let d : ℚ := (a : ℚ)+1
  have expn (u : ℕ → ℚ) : (∑ x ∈ S, u x * p x) =
      (b*a*d) * (∑ x ∈ S, u x * (x : ℚ)^0)
      - (b*a + b*d + a*d) * (∑ x ∈ S, u x * (x : ℚ)^1)
      + (b+a+d) * (∑ x ∈ S, u x * (x : ℚ)^2)
      - (∑ x ∈ S, u x * (x : ℚ)^3) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    dsimp [p, b, d]
    ring
  have ident : (∑ x ∈ S, v x * p x) = ∑ x ∈ S, w x * p x := by
    rw [expn v, expn w, hm 0 (by decide), hm 1 (by decide), hm 2 (by decide), hm 3 (by decide)]
  have eqv (x : ℕ) (hx : x ∈ S) :
      v x * p x = (if x ≤ k then p l * v x else 0) := by
    by_cases h0 : v x = 0
    · simp [h0]
    rcases hv x hx h0 with h|h|h|h
    · subst x; simp [hl, mul_comm]
    · subst x; simp [p]
    · subst x; simp [p, show ¬a ≤ k by omega]
    · subst x; simp [p, show ¬a+1 ≤ k by omega]
  have lew (x : ℕ) (hx : x ∈ S) :
      w x * p x ≤ (if x ≤ k then p l * w x else 0) := by
    by_cases h : x ≤ k
    · rw [ite_eq_left h, mul_comm (p l)]
      exact mul_le_mul_of_nonneg_left (bound x (hs x hx).1 h) (hs x hx).2.1
    · rw [ite_eq_right h]
      exact mul_nonpos_of_nonneg_of_nonpos (hs x hx).2.1 (neg x h)
  have res : p l * (∑ x ∈ S.filter (fun x => x ≤ k), v x) ≤
      p l * (∑ x ∈ S.filter (fun x => x ≤ k), w x) := by
    simp only [Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]
    rw [← (Finset.sum_congr rfl eqv), ident]
    exact Finset.sum_le_sum lew
  by_contra! h
  exact (not_lt_of_ge res) (mul_lt_mul_of_pos_left h cp)