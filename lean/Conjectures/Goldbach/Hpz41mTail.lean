import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz41mTail : (by
  classical
  exact
    ∀ (N : Finset ℕ) (g : ℕ → ℚ) (b : ℚ),
      let H := N.filter (fun t => b < g t)
      2 * (max 0 (∑ t ∈ N, (g t - b)))^2 +
        (∑ s ∈ H, ∑ t ∈ H, (g s - g t)^2) ≤
        2 * (H.card : ℚ) * (∑ t ∈ N, (max 0 (g t - b))^2)) := by
  classical
  intro N g b H
  let f := fun t => g t - b
  have hp : ∀ t ∈ H, 0 ≤ f t := fun t ht => sub_nonneg.mpr (mem_filter.mp ht).2.le
  have he : (∑ t ∈ H, f t) = ∑ t ∈ N, max 0 (g t - b) := by
    unfold H
    rw [sum_filter]
    apply sum_congr rfl
    intro t _
    unfold f
    split
    · exact (max_eq_right (by linarith)).symm
    exact (max_eq_left (by linarith)).symm
  have hl : max 0 (∑ t ∈ N, (g t - b)) ≤ ∑ t ∈ H, f t := by
    apply max_le (sum_nonneg hp)
    rw [he]
    exact sum_le_sum (fun _ _ => le_max_right _ _)
  have hq : (∑ t ∈ H, f t^2) ≤ ∑ t ∈ N, (max 0 (g t-b))^2 := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun t => b < g t) N)
      (fun _ _ _ => sq_nonneg _))
    exact sum_le_sum (fun i hi => by rw [max_eq_right (hp i hi)])
  have ht : (∑ s ∈ H, ∑ t ∈ H, (g s-g t)^2) =
      2*(H.card:ℚ)*(∑ t ∈ H, f t^2)-2*(∑ t ∈ H, f t)^2 := by
    calc
      _ = ∑ s ∈ H, ∑ t ∈ H, (f s^2 - 2*f s*f t + f t^2) :=
        sum_congr rfl (fun s _ => sum_congr rfl (fun t _ => by unfold f;ring))
      _ = _ := by
        simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul]
        ring
  rw [ht]
  have hh := pow_le_pow_left₀ (le_max_left _ _) hl 2
  linarith only [hh,mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℚ) H.card)]
