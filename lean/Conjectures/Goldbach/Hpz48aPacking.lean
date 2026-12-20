import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Hpz48aPacking : (by
  classical
  exact
    ∀ (X : Type) (S : Finset ℕ) (A : ℕ → Set X) (v c p : ℕ → ℚ)
        (w : ℕ → ℕ → ℚ) (f : X → ℚ),
      (∀ i ∈ S, 0 ≤ c i ∧ ∀ x ∈ A i, |f x - v i| ≤ c i) →
      (∀ i ∈ S, ∀ j ∈ S, 0 ≤ w i j ∧ (0 < w i j → (A i ∩ A j).Nonempty)) →
      (∀ i ∈ S, (∑ j ∈ S, (w i j + w j i)) ≤ p i) →
      (∑ i ∈ S, ∑ j ∈ S, w i j * |v i - v j|) ≤ ∑ i ∈ S, p i * c i) := by
  classical
  intro X S A v c p w f hc hw hp
  have h1 :
      (∑ i ∈ S, ∑ j ∈ S, w i j * |v i - v j|) ≤
        ∑ i ∈ S, ∑ j ∈ S, w i j * (c i + c j) := by
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    have hw0 : 0 ≤ w i j := (hw i hi j hj).1
    rcases lt_or_eq_of_le hw0 with hwpos | hweq
    · obtain ⟨x, hxAi, hxAj⟩ := (hw i hi j hj).2 hwpos
      have hi_b := abs_le.mp ((hc i hi).2 x hxAi)
      have hj_b := abs_le.mp ((hc j hj).2 x hxAj)
      have htri : |v i - v j| ≤ c i + c j := abs_le.mpr ⟨by linarith, by linarith⟩
      exact mul_le_mul_of_nonneg_left htri hw0
    · rw [← hweq, zero_mul, zero_mul]
  have h2 :
      (∑ i ∈ S, ∑ j ∈ S, w i j * (c i + c j)) =
        ∑ i ∈ S, (∑ j ∈ S, (w i j + w j i)) * c i := by
    have hsplit :
        (∑ i ∈ S, ∑ j ∈ S, w i j * (c i + c j)) =
          (∑ i ∈ S, ∑ j ∈ S, w i j * c i) + (∑ i ∈ S, ∑ j ∈ S, w i j * c j) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit]
    have hswap :
        (∑ i ∈ S, ∑ j ∈ S, w i j * c j) = ∑ i ∈ S, ∑ j ∈ S, w j i * c i := by
      rw [Finset.sum_comm]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_mul]
  have h3 :
      (∑ i ∈ S, (∑ j ∈ S, (w i j + w j i)) * c i) ≤ ∑ i ∈ S, p i * c i := by
    refine Finset.sum_le_sum fun i hi => ?_
    exact mul_le_mul_of_nonneg_right (hp i hi) (hc i hi).1
  exact le_trans h1 (h2 ▸ h3)
