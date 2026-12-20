import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

theorem Conjectures.Goldbach.Hpz40mLocate : (by
  classical
  exact
    ∀ (T I : Finset ℕ) (r : ℕ → ℕ) (w : ℕ → ℚ) (f : ℕ → ℕ → ℚ),
      let d := fun i => ∑ t ∈ T, w t * (f i t)^2
      (∀ t ∈ T, 0 ≤ w t ∧ (r t = 0 → 1 ≤ w t)) →
      (∀ i ∈ I, 0 < d i) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → (∑ t ∈ T, w t * f i t * f j t) = 0) →
      ∀ x ∈ T, r x = 0 → (∑ i ∈ I, (f i x)^2 / d i) ≤ 1) := by
  classical
  intro T I r w f
  let d := fun i => ∑ t ∈ T, w t * (f i t)^2
  dsimp only
  intro hw hd ho x hx hr
  let c (i : ℕ) := f i x / d i
  let P (t : ℕ) := ∑ i ∈ I, c i * f i t
  have hp (i : ℕ) (hi : i ∈ I) : ∑ t ∈ T, w t * f i t * P t = f i x := by
    calc
      _ = ∑ t ∈ T, ∑ j ∈ I, c j * (w t * f i t * f j t) := by
        refine sum_congr rfl fun t _ => ?_
        dsimp only [P]
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      _ = ∑ j ∈ I, c j * ∑ t ∈ T, w t * f i t * f j t := by
        rw [sum_comm]
        simp only [mul_sum]
      _ = c i * d i := by
        rw [sum_eq_single_of_mem i hi]
        · simp only [d,sq,mul_assoc]
        · intro j hj hji
          rw [ho i hi j hj (Ne.symm hji),mul_zero]
      _ = _ := div_mul_cancel₀ _ (hd i hi).ne'
  have he : ∑ t ∈ T, w t * (P t)^2 = P x := by
    calc
      _ = ∑ t ∈ T, ∑ i ∈ I, c i * (w t * f i t * P t) := by
        refine sum_congr rfl fun t _ => ?_
        calc
          _ = (∑ i ∈ I, c i * f i t) * (w t * P t) := by
            change w t * (P t)^2 = P t * (w t * P t)
            ring
          _ = _ := by
            rw [sum_mul]
            exact sum_congr rfl fun i _ => by ring
      _ = P x := by
        rw [sum_comm]
        refine sum_congr rfl fun i hi => ?_
        rw [← mul_sum,hp i hi]
  have hsq : (P x)^2 ≤ P x := by
    calc
      _ ≤ w x * (P x)^2 := le_mul_of_one_le_left (sq_nonneg _) ((hw x hx).2 hr)
      _ ≤ ∑ t ∈ T, w t * (P t)^2 := single_le_sum (f := fun t => w t * (P t)^2)
        (fun t ht => mul_nonneg (hw t ht).1 (sq_nonneg _)) hx
      _ = P x := he
  calc
    _ = P x := by
      refine sum_congr rfl fun i _ => ?_
      change (f i x)^2 / d i = (f i x / d i) * f i x
      ring
    _ ≤ 1 := by
      by_contra! h
      exact (not_lt_of_ge hsq) (by nlinarith [mul_pos (sub_pos.mpr h) (show 0 < P x by linarith)])
