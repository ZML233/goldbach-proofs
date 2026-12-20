import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz50mLags : (by
  classical
  exact
    ∀ (S : Finset ℤ) (b : ℤ → ℝ) (e : ℤ → ℂ) (C : ℝ),
      (∑ i ∈ S, b i ^ 2) = 1 → (∀ i ∈ S, b i ^ 2 ≤ C) →
      let D := (S ×ˢ S).image (fun p => p.1 - p.2)
      (∑ i ∈ S, ∑ j ∈ S, ‖((b i * b j : ℝ) : ℂ) * e (i-j)‖^2) ≤
        C * ∑ d ∈ D, ‖e d‖^2) := by
  classical
  intro S b e C hb hc D
  have row (i : ℤ) (hi : i ∈ S) :
      (∑ j ∈ S, ‖((b i * b j : ℝ) : ℂ) * e (i-j)‖^2) ≤
      b i ^ 2 * (C * ∑ d ∈ D, ‖e d‖^2) := by
    have hs : S.image (fun j => i-j) ⊆ D := by
      intro d hd
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
      exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩
    have h := sum_le_sum_of_subset_of_nonneg (f:=fun d => ‖e d‖^2) hs (fun _ _ _ => sq_nonneg _)
    rw [sum_image (by intro a _ b _ h;dsimp at h;omega)] at h
    have hl := mul_le_mul_of_nonneg_left h ((sq_nonneg _).trans (hc i hi))
    apply le_trans _ (mul_le_mul_of_nonneg_left hl (sq_nonneg (b i)))
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hc j hj) (sq_nonneg _)) (sq_nonneg _)
  have h := sum_le_sum row
  rwa [← sum_mul,hb,one_mul] at h
