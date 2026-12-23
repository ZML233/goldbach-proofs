import Conjectures.Goldbach.ZpManyPositive.Hyper

namespace ZpMass

open Finset Filter

noncomputable section

theorem global_bound : ∀ᶠ X : ℕ in atTop, ∀ L : ℝ,
    Real.log ((3*X/2:ℕ):ℝ) * L ≤ (21/20:ℝ) / (32 * X) *
      (hyper (3*X/2) * Chebyshev.theta ((3*X/2:ℕ):ℝ)) →
    L ≤ (9/100:ℝ) * X := by
  have ht : ∀ᶠ n : ℕ in atTop, Chebyshev.theta n ≤ (21/20 : ℝ) * n := by
    have h := Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 21/20)),
      eventually_gt_atTop 0] with n hn hn0
    exact ((div_lt_iff₀ (by exact_mod_cast hn0 : (0 : ℝ) < n)).mp hn).le
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hyper_bound.and ht)
  filter_upwards [eventually_ge_atTop (max K 2)] with X hX
  intro L hL
  let Y := 3 * X / 2
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hy : (1 : ℝ) < Y := by exact_mod_cast (show 1 < Y by omega)
  have hxy : (Y : ℝ) ≤ 3 * (X : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (show Y * 2 ≤ 3 * X by omega)
  have hlog := Real.log_pos hy
  obtain ⟨hh, hθ⟩ := hK Y (by omega)
  have hh' : hyper Y ≤ (21/20 : ℝ) * (3 * (X:ℝ) / 2) * Real.log (Y:ℝ) := by
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hxy (by norm_num)) hlog.le)
  have hθ' : Chebyshev.theta Y ≤ (21/20 : ℝ) * (3 * (X:ℝ) / 2) :=
    hθ.trans (mul_le_mul_of_nonneg_left hxy (by norm_num))
  apply le_of_mul_le_mul_left _ hlog
  calc
    _ ≤ (21/20:ℝ) / (32 * X) * (hyper Y * Chebyshev.theta (Y:ℝ)) := hL
    _ ≤ (21/20:ℝ) / (32 * X) *
        ((21/20 * (3 * (X:ℝ) / 2) * Real.log (Y:ℝ)) * (21/20 * (3 * (X:ℝ) / 2))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hh' hθ' (Chebyshev.theta_nonneg _) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith only [mul_nonneg (sq_nonneg (X:ℝ)) hlog.le]

end

end ZpMass
