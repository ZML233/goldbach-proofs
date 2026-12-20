import Conjectures.Erdos.P114.M0112
import Conjectures.Erdos.P114.M0639
import Mathlib.Analysis.Real.Pi.Bounds
noncomputable section
open Polynomial
open scoped BigOperators
namespace EHP
private theorem small_beta_factor_power (P Q : ℕ) (hQ : 0<Q) :
    (2*(1/2:ℝ)^((P:ℝ)/Q))^Q=(2:ℝ)^Q*(1/2:ℝ)^P := by
  rw [mul_pow,←Real.rpow_natCast ((1/2:ℝ)^((P:ℝ)/Q)) Q,
    ←Real.rpow_mul (by norm_num : (0:ℝ)≤1/2),div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hQ.ne'),
    Real.rpow_natCast]
private theorem small_beta_lower (P Q N : ℕ) (hQ : 0<Q) (c t l : ℝ)
    (hs : 0<(P:ℝ)/Q) (hs' : (P:ℝ)/Q<1) (ht : 0≤t)
    (hc : c^Q≤(2:ℝ)^Q*(1/2:ℝ)^P)
    (hpart : t≤betaHalfPartial ((P:ℝ)/Q) N) (hnum : l≤c*t) :
    l≤realBetaIntegral ((P:ℝ)/Q) ((P:ℝ)/Q) := by
  have hfac : c≤2*(1/2:ℝ)^((P:ℝ)/Q) := by
    apply le_of_pow_le_pow_left₀ (n:=Q) hQ.ne' (by positivity)
    rw [small_beta_factor_power P Q hQ]
    exact hc
  exact (hnum.trans (mul_le_mul hfac hpart ht (by positivity))).trans
    (realBetaIntegral_diagonal_bounds _ hs hs' N).1
private theorem small_beta_upper (P Q N : ℕ) (hQ : 0<Q) (c t u : ℝ)
    (hs : 0<(P:ℝ)/Q) (hs' : (P:ℝ)/Q<1) (hc₀ : 0≤c)
    (hc : (2:ℝ)^Q*(1/2:ℝ)^P≤c^Q)
    (hpart : betaHalfPartial ((P:ℝ)/Q) N+2*(1/2:ℝ)^N/((P:ℝ)/Q)≤t)
    (hnum : c*t≤u) : realBetaIntegral ((P:ℝ)/Q) ((P:ℝ)/Q)≤u := by
  have hfac : 2*(1/2:ℝ)^((P:ℝ)/Q)≤c := by
    apply le_of_pow_le_pow_left₀ (n:=Q) hQ.ne' hc₀
    rw [small_beta_factor_power P Q hQ]
    exact hc
  have hn : 0≤betaHalfPartial ((P:ℝ)/Q) N+2*(1/2:ℝ)^N/((P:ℝ)/Q) := add_nonneg (Finset.sum_nonneg (fun k _ => betaHalfTerm_nonneg _ hs hs' k)) (by positivity)
  exact ((realBetaIntegral_diagonal_bounds _ hs hs' N).2.trans
    (mul_le_mul hfac hpart hn hc₀)).trans hnum
private theorem small_circle_beta_comparison (n : ℕ) (hn : 2≤n) (a b l u T gap : ℝ)
    (ha : 0<a) (hl : 0<l) (hb : (1-(n:ℝ)⁻¹)/2=b) (ha' : (1+(n:ℝ)⁻¹)/2=a)
    (hlo : l≤realBetaIntegral b b) (hup : realBetaIntegral a a≤u)
    (hT : (n:ℝ)/l≤T) (hgap : 0<1+(n:ℝ)/l-(n:ℝ)/u)
    (hnum : 2*(3141593/1000000:ℝ)*(1+(n:ℝ)/l-(n:ℝ)/u)≤gap) :
    mobiusUniversalBound n/(2*Real.pi)-1≤T ∧
      mobiusUniversalBound n<(length (model n)).toReal+gap := by
  constructor
  · rw [mobius_energy_eq_beta n hn,hb]
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hl hlo).trans hT
  · have hn₀ : 0≤2*Real.pi*n := by positivity
    have h₁ := div_le_div_of_nonneg_left hn₀ hl hlo
    have h₂ := div_le_div_of_nonneg_left hn₀ (realBetaIntegral_pos _ _ ha ha) hup
    have hπ := mul_lt_mul_of_pos_right Real.pi_lt_d6 hgap
    rw [mobiusUniversalBound_beta n hn,length_model_beta_diagonal n hn,hb,ha',
      ENNReal.toReal_ofReal (div_nonneg hn₀ (realBetaIntegral_pos _ _ ha ha).le)]
    calc
      _ ≤ 2*Real.pi+2*Real.pi*n/l := add_le_add le_rfl h₁
      _ = 2*Real.pi*n/u+2*(Real.pi*(1+(n:ℝ)/l-(n:ℝ)/u)) := by ring
      _ < 2*Real.pi*n/u+gap := by
        apply add_lt_add_of_le_of_lt le_rfl
        exact (mul_lt_mul_of_pos_left hπ (by norm_num : (0:ℝ)<2)).trans_le
          (by rw [show (3.141593:ℝ)=3141593/1000000 by norm_num,←mul_assoc]; exact hnum)
      _ ≤ _ := add_le_add h₂ le_rfl
set_option maxHeartbeats 1600000 in
theorem quintic_universal_bounds :
    mobiusUniversalBound 5/(2*Real.pi)-1≤148/125 ∧
      mobiusUniversalBound 5<(length (model 5)).toReal+7102/10000 := by
  have hlo := small_beta_lower 4 10 20 (by decide)
    (15157164/10000000) (27882317/10000000) (42261684/10000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [betaHalfPartial,Finset.sum_range_succ,betaHalfTerm,pochhammerCoefficient,
      ascPochhammer_succ_eval,Nat.factorial_succ]) (by norm_num)
  have hup := small_beta_upper 6 10 20 (by decide)
    (13195081/10000000) (18304919/10000000) (24153490/10000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [betaHalfPartial,Finset.sum_range_succ,betaHalfTerm,pochhammerCoefficient,
      ascPochhammer_succ_eval,Nat.factorial_succ]) (by norm_num)
  exact small_circle_beta_comparison 5 (by decide) _ _ _ _ _ _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlo hup
    (by norm_num) (by norm_num) (by norm_num)
set_option maxHeartbeats 1600000 in
theorem sextic_universal_bounds :
    mobiusUniversalBound 6/(2*Real.pi)-1≤14963/10000 ∧
      mobiusUniversalBound 6<(length (model 6)).toReal+7188/10000 := by
  have hlo := small_beta_lower 5 12 20 (by decide)
    (14983069/10000000) (26763910/10000000) (40100550/10000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [betaHalfPartial,Finset.sum_range_succ,betaHalfTerm,pochhammerCoefficient,
      ascPochhammer_succ_eval,Nat.factorial_succ]) (by norm_num)
  have hup := small_beta_upper 7 12 20 (by decide)
    (13348400/10000000) (18871428/10000000) (25190338/10000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [betaHalfPartial,Finset.sum_range_succ,betaHalfTerm,pochhammerCoefficient,
      ascPochhammer_succ_eval,Nat.factorial_succ]) (by norm_num)
  exact small_circle_beta_comparison 6 (by decide) _ _ _ _ _ _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlo hup
    (by norm_num) (by norm_num) (by norm_num)
set_option maxHeartbeats 1600000 in
theorem septic_universal_bounds :
    mobiusUniversalBound 7/(2*Real.pi)-1≤18109/10000 ∧
      mobiusUniversalBound 7<(length (model 7)).toReal+724/1000 := by
  have hlo := small_beta_lower 6 14 20 (by decide)
    (14859941/10000000) (26014480/10000000) (38657362/10000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [betaHalfPartial,Finset.sum_range_succ,betaHalfTerm,pochhammerCoefficient,
      ascPochhammer_succ_eval,Nat.factorial_succ]) (by norm_num)
  have hup := small_beta_upper 8 14 20 (by decide)
    (13459003/10000000) (19294427/10000000) (25968377/10000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [betaHalfPartial,Finset.sum_range_succ,betaHalfTerm,pochhammerCoefficient,
      ascPochhammer_succ_eval,Nat.factorial_succ]) (by norm_num)
  exact small_circle_beta_comparison 7 (by decide) _ _ _ _ _ _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlo hup
    (by norm_num) (by norm_num) (by norm_num)
end EHP
