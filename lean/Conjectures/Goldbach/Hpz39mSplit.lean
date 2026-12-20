import Mathlib

theorem Conjectures.Goldbach.Hpz39mSplit : (by
  classical
  exact
    ∀ (T : Finset ℕ) (r g : ℕ → ℕ) (a b : ℚ),
      let x := fun t => (r t : ℚ)
      let e := fun t => 1 - a*x t - b*(x t)^2
      let S := fun i => T.filter (fun t => g t = i)
      ((T.filter (fun t => r t = 0)).card : ℚ) +
        (∑ i ∈ T.image g, (∑ t ∈ S i, e t*x t)^2 / (∑ t ∈ S i, (x t)^2)) ≤
        ∑ t ∈ T, (e t)^2) := by
  classical
  intro T r g a b x e S
  let y := fun t => if r t = 0 then (0:ℚ) else e t
  have prod (t : ℕ) : e t * x t = y t * x t := by
    by_cases h : r t = 0
    · simp [y,x,h]
    · simp [y,h]
  have bound (i : ℕ) :
      (∑ t ∈ S i, e t*x t)^2 / (∑ t ∈ S i, (x t)^2) ≤ ∑ t ∈ S i, (y t)^2 := by
    have hn := Finset.sum_nonneg (s:=S i) (fun t _ => sq_nonneg (x t))
    rcases hn.eq_or_lt with h|h
    · rw [← h,div_zero]
      exact Finset.sum_nonneg fun t _ => sq_nonneg _
    · rw [div_le_iff₀ h]
      simp_rw [prod]
      exact Finset.sum_mul_sq_le_sq_mul_sq (S i) y x
  have total : (∑ i ∈ T.image g, ∑ t ∈ S i, (y t)^2) = ∑ t ∈ T, (y t)^2 :=
    Finset.sum_fiberwise_of_maps_to (g:=g) (fun i hi => Finset.mem_image_of_mem _ hi) _
  apply le_trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => bound i))
  rw [total]
  have hc : ((T.filter fun t => r t = 0).card : ℚ) =
      ∑ t ∈ T, if r t = 0 then (1:ℚ) else 0 := by rw [← Finset.sum_filter];simp
  rw [hc, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  by_cases h : r t = 0
  · simp [y,e,x,h]
  · simp [y,h]
