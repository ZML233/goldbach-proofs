import Conjectures.Erdos.P114.M0091
import Conjectures.Erdos.P114.M0630
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
noncomputable section
open Polynomial
namespace EHP
theorem length_model_toReal_eq_betaGapValue (n : ℕ) (hn : 2≤n) :
    (length (model n)).toReal = betaGapValue (n:ℝ)⁻¹ := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hx := inv_pos.mpr hnR
  have hg := (Real.Gamma_pos_of_pos hx).le
  rw [length_model_gamma n hn, ENNReal.toReal_ofReal
    (mul_nonneg Real.two_pi_pos.le (div_nonneg hg (sq_nonneg _))),
    show ((n:ℝ)+1)/(2*n) = (1+(n:ℝ)⁻¹)/2 by field_simp]
  rfl
theorem mobiusUniversalBound_lt_model_add_gap (n : ℕ) (hn : 2≤n) :
    mobiusUniversalBound n < (length (model n)).toReal + 2*Real.pi - 8*Real.log 2 := by
  have hnR : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hpos : 0<(n:ℝ) := by linarith
  have h := betaGapValue_pair_gt (n:ℝ)⁻¹ (inv_pos.mpr hpos) ((inv_lt_one₀ hpos).mpr hnR)
  have hU : mobiusUniversalBound n = 2*Real.pi-betaGapValue (-(n:ℝ)⁻¹) := by
    simp only [mobiusUniversalBound,betaGapValue, sub_eq_add_neg]
  rw [hU,length_model_toReal_eq_betaGapValue n hn]
  linarith only [h]
theorem mobius_gap_lt_rational : 2*Real.pi - 8*Real.log 2 < (739/1000:ℝ) := by
  linarith only [Real.pi_lt_d4,Real.log_two_gt_d9]
theorem universal_length_comparison (n : ℕ) (hn : 2≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    (length p).toReal ≤ mobiusUniversalBound n ∧
      mobiusUniversalBound n < (length (model n)).toReal + 2*Real.pi-8*Real.log 2 := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (length_le_mobiusUniversalBound n hn p hp hd)
  rw [ENNReal.toReal_ofReal (mobiusUniversalBound_nonneg n hn)] at h
  exact ⟨h,mobiusUniversalBound_lt_model_add_gap n hn⟩
end EHP
