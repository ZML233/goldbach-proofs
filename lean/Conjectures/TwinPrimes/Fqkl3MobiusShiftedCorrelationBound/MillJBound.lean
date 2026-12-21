import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillRadius
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.DworkGamma

/- Scalar estimate for the quotient step in PrimeGap186Kloosterman2Correlation.JRadius
   after changing the path. Based on gfhdhytghd and the Dwork constants in
   Google DeepMind formal-papers, Apache-2.0. -/
open Dwork
noncomputable section
namespace Kl3Mill
theorem mill_inv_bound (p : ℕ) [Fact p.Prime] {r s : ℕ} (hr : 1 ≤ r) (hs : s ≤ r) :
    ∃ c : ℝ, 1 ≤ c ∧ ‖dworkGamma p‖^2 * (millB p r).1^r ≤ c ∧
      ‖dworkGamma p‖^2 * (millB p r).1^s ≤ c ∧
      ‖dworkGamma p‖⁻¹ * (c*c) < (millE p).1 := by
  have hp := p_gt p
  have hp0 := zero_lt_one.trans hp
  have hl := lam_pos p
  have hg : ‖dworkGamma p‖ = (p:ℝ) ^ (-lam p) := by
    rw [norm_dworkGamma,lam,neg_div]
  have h : ‖dworkGamma p‖^2 * (millB p r).1^r = (p:ℝ)^(lam p/10) := by
    rw [hg,millB_val,← Real.rpow_natCast,← Real.rpow_mul hp0.le,
      ← Real.rpow_natCast,← Real.rpow_mul hp0.le,← Real.rpow_add hp0,delta_mul p hr,bigX]
    congr 1
    push_cast
    ring
  refine ⟨_, Real.one_le_rpow hp.le (by positivity : 0 ≤ lam p / 10), h.le, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (millB_gt p r).le hs)
      (sq_nonneg _)).trans h.le
  rw [hg,← Real.rpow_neg hp0.le,neg_neg,← Real.rpow_add hp0,← Real.rpow_add hp0,
    millE_val,tau]
  exact Real.rpow_lt_rpow_of_exponent_lt hp (by linarith)
end Kl3Mill
end
