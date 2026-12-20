import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz54mContrast : (by
  classical
  exact
    ∀ (S : Finset ℕ) (z : ℂ),
      let I := fun u : ℂ => ‖1 + ∑ i ∈ S, u^(2*i+1)‖^2
      let F := ∑ p ∈ S ×ˢ S, (z^2)^(p.1+p.2+1)
      (((((I z - I (-z))/2)^2 - I z - I (-z) + 2 : ℝ)) : ℂ) = F + star F) := by
  classical
  intro S z I F
  let u := ∑ i ∈ S, z^(2*i+1)
  have neg : (∑ i ∈ S, (-z)^(2*i+1)) = -u := by
    unfold u
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_add, pow_mul, neg_sq, pow_one, pow_add, pow_mul, pow_one, mul_neg]
  have square : F = u^2 := by
    rw [sq u]
    unfold F u
    rw [sum_product, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    dsimp only
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have norm (v : ℂ) : ((‖v‖^2 : ℝ) : ℂ) = v * star v := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    rfl
  have plus : (I z : ℂ) = (1+u)*star (1+u) := norm _
  have minus : (I (-z) : ℂ) = (1 + -u)*star (1 + -u) := by
    unfold I
    rw [neg, norm]
  rw [square]
  push_cast
  rw [plus, minus, star_pow, star_add, star_one, star_add, star_one, star_neg]
  ring
