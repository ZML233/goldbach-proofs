import Conjectures.Erdos.P114.M0112
import Conjectures.Erdos.P114.M0639
import Mathlib.Analysis.Real.Pi.Bounds
import Conjectures.Erdos.P114.M0713
import Conjectures.Erdos.P114.M0705
import Conjectures.Erdos.P114.M4329
import Conjectures.Erdos.P114.M4539
import Conjectures.Erdos.P114.M4459
section
noncomputable section
open Polynomial
open scoped BigOperators
namespace EHP
set_option maxHeartbeats 1200000 in
private theorem ten_beta_lower :
    (724959/200000 : ℝ) ≤ realBetaIntegral (9/20) (9/20) := by
  have hp : (2*(1/2 : ℝ)^(9/20 : ℝ))^20 = 2048 := by
    rw [mul_pow, ←Real.rpow_natCast ((1/2 : ℝ)^(9/20 : ℝ)) 20,
      ←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num [Real.rpow_natCast]
  have hfac : (1830107/1250000 : ℝ) ≤ 2*(1/2 : ℝ)^(9/20 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=20) (by decide) (by positivity)
    rw [hp]
    norm_num
  have hpart : (4951617/2000000 : ℝ) ≤ betaHalfPartial (9/20) 20 := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hh := (mul_le_mul hfac hpart (by norm_num) (by positivity)).trans
    (realBetaIntegral_diagonal_bounds (9/20) (by norm_num) (by norm_num) 20).1
  linarith only [hh]
set_option maxHeartbeats 1200000 in
private theorem ten_beta_upper :
    realBetaIntegral (11/20) (11/20) ≤ (1372713/500000 : ℝ) := by
  have hp : (2*(1/2 : ℝ)^(11/20 : ℝ))^20 = 512 := by
    rw [mul_pow, ←Real.rpow_natCast ((1/2 : ℝ)^(11/20 : ℝ)) 20,
      ←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num [Real.rpow_natCast]
  have hfac : 2*(1/2 : ℝ)^(11/20 : ℝ) ≤ (13660403/10000000 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=20) (by decide) (by norm_num)
    rw [hp]
    norm_num
  have hpart : betaHalfPartial (11/20) 20 + 2*(1/2 : ℝ)^20/(11/20) ≤
      (2512211/1250000 : ℝ) := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hnon : 0 ≤ betaHalfPartial (11/20) 20 + 2*(1/2 : ℝ)^20/(11/20) := add_nonneg (Finset.sum_nonneg (fun k _ =>
      betaHalfTerm_nonneg (11/20) (by norm_num) (by norm_num) k)) (by positivity)
  have hh := (realBetaIntegral_diagonal_bounds (11/20) (by norm_num) (by norm_num) 20).2.trans
    (mul_le_mul hfac hpart hnon (by norm_num))
  linarith only [hh]
theorem ten_universal_energy :
    mobiusUniversalBound 10/(2*Real.pi)-1 ≤ 2759/1000 := by
  rw [mobius_energy_eq_beta 10 (by decide)]
  norm_num only [Nat.cast_ofNat, show (1-(10:ℝ)⁻¹)/2 = 9/20 by norm_num]
  exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0:ℝ)<724959/200000)
    ten_beta_lower).trans (by norm_num)
theorem ten_universal_gap :
    mobiusUniversalBound 10 < (length (model 10)).toReal + 7311/10000 := by
  have ha := realBetaIntegral_pos (11/20) (11/20) (by norm_num) (by norm_num)
  rw [mobiusUniversalBound_beta 10 (by decide),length_model_beta_diagonal 10 (by decide)]
  norm_num only [Nat.cast_ofNat,show (1-(10:ℝ)⁻¹)/2 = 9/20 by norm_num,
    show (1+(10:ℝ)⁻¹)/2 = 11/20 by norm_num]
  rw [ENNReal.toReal_ofReal (by positivity)]
  have hb := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*Real.pi*10)
    (by norm_num : (0:ℝ)<724959/200000) ten_beta_lower
  have hc := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*Real.pi*10) ha ten_beta_upper
  linarith only [hb,hc,Real.pi_lt_d6]
end EHP
end
end
section
noncomputable section
open Polynomial
namespace EHP
open Certificates
theorem ten_comparison_of_collinear_bound (hline : CollinearLineBound 10 (841/1000))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 10) :
    length p ≤ length (model 10) ∧ (length p = length (model 10) ↔ IsExtremalForm 10 p) := by
  let w := FiniteCircle.row10
  have hs := (Rat.cast_le (K:=ℝ)).mpr FiniteCircle.checked10.2
  push_cast at hs
  apply comparison_and_equality_of_selected_arc_row 10 (by decide) 3 w FiniteCircle.checked10.1
    (729/500) (2759/1000) (841/1000) (by norm_num) (by norm_num) (by norm_num)
    ten_universal_energy hs _ _ _ _ hline p hp hd
  · rw [circleCoefficient_cast]
    norm_num [selectedCircleWeight, Finset.sum_range_succ, selectedSourceCoefficient,
      pochhammerCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ]
  · change (729/500 : ℝ)*((841/1458 : ℚ):ℝ) ≤ 841/1000
    norm_num
  · change mobiusUniversalBound 10 < (length (model 10)).toReal+
      (729/500 : ℝ)*((2437/4860 : ℚ):ℝ)
    convert ten_universal_gap using 1; norm_num
  · change ShortArcCutoff 10 ((1/4401 : ℚ):ℝ) (841/1000)
    push_cast
    obtain ⟨h₁,h₂⟩ := ten_short_arc_cutoff
    exact ⟨h₁, fun τ ht hu hd => ⟨(h₂ τ ht hu hd).1, (h₂ τ ht hu hd).2.trans (by norm_num)⟩⟩
end EHP
end
end
section
noncomputable section
open Polynomial
namespace EHP
open Certificates
theorem collinear_line_bound_ten : CollinearLineBound 10 (841/1000) := by
  simpa only [Rat.cast_div,Rat.cast_ofNat] using
    collinear_line_of_conditional_descent (841/1000) (by norm_num) ConditionalDescent.row10
      10 ConditionalDescent.checked10.1 ConditionalDescent.steps10 ConditionalDescent.checked10.2
theorem degree_ten_comparison_and_equality (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=10) :
    length p≤length (model 10) ∧ (length p=length (model 10) ↔ IsExtremalForm 10 p) :=
  ten_comparison_of_collinear_bound collinear_line_bound_ten p hp hd
theorem comparison_and_equality_of_degree_ge_10 (n : ℕ) (hn : 10≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p≤length (model n) ∧ (length p=length (model n) ↔ IsExtremalForm n p) := by
  rcases eq_or_lt_of_le hn with h|h
  · rw [←h]
    exact degree_ten_comparison_and_equality p hp (hd.trans h.symm)
  exact comparison_and_equality_of_degree_ge_11 n (by omega) p hp hd
end EHP
end
end
