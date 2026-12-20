import Conjectures.Erdos.P114.M0648
import Conjectures.Erdos.P114.M0710
noncomputable section
open Polynomial
namespace EHP
private theorem quintic_curved_start (τ : ℝ) (hτ : 0<τ) (ht : τ≤1/330) :
    25/9≤curvedRayStart τ 3 ∧ curvedRayStart τ 3≤3 := by
  have hp : 0<Real.sqrt (1+(τ*3)^2) := by positivity
  have hs := pow_le_pow_left₀ hτ.le ht 2
  have hd : Real.sqrt (1+(τ*3)^2)≤27/25 := by
    nlinarith only [Real.sq_sqrt (show 0≤1+(τ*3)^2 by positivity),hs,Real.sqrt_nonneg (1+(τ*3)^2)]
  exact ⟨(le_div_iff₀ hp).mpr (by linarith only [hd]),
    (curvedRayStart_bounds τ 3 hτ (by norm_num) (by linarith)).2.1⟩
theorem quintic_core_error_bound (τ t : ℝ) (hτ : 0≤τ) (htt : τ≤t) (ht : t≤1/100) :
    seriesPerturbationFactor (τ*3)*(mobiusUniversalBound 5*(3/2:ℝ)^(1/5:ℝ)/(1-1/5))+
      (1+1/5:ℝ)*τ^2*(3:ℝ)^(2+(1/5:ℝ))/(2+1/5)≤
      ((100/33)*t+((100/33)*t)^2)*20+(6/11)*(t^2*27) := by
  have ht₀ := hτ.trans htt
  have ht2 := pow_le_pow_left₀ hτ htt 2
  have hrad₂ := pow_le_pow_left₀ hτ (htt.trans ht) 2
  have hrad : 0≤1-(τ*3)^2 := by nlinarith only [hrad₂]
  have hd : 99/100≤Real.sqrt (1-(τ*3)^2) := by
    nlinarith only [Real.sq_sqrt hrad,Real.sqrt_nonneg (1-(τ*3)^2),hrad₂]
  have he : τ*3/Real.sqrt (1-(τ*3)^2)≤(100/33)*t := by
    apply (div_le_iff₀ (by linarith only [hd])).mpr
    nlinarith only [htt,mul_le_mul_of_nonneg_left hd ht₀]
  have hef : seriesPerturbationFactor (τ*3)≤(100/33)*t+((100/33)*t)^2 := by
    unfold seriesPerturbationFactor
    exact add_le_add he (pow_le_pow_left₀ (by positivity) he 2)
  have hU : mobiusUniversalBound 5≤14 := by
    have h := (div_le_iff₀ Real.two_pi_pos).mp
      (show mobiusUniversalBound 5/(2*Real.pi)≤1+148/125 by linarith only [quintic_universal_bounds.1])
    linarith only [h,Real.pi_lt_d4]
  have hs : (3/2:ℝ)^(1/5:ℝ)≤11/10 := by
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 5,←Real.rpow_mul (by norm_num : (0:ℝ)≤3/2)]
    norm_num
  have hM : mobiusUniversalBound 5*(3/2:ℝ)^(1/5:ℝ)/(1-1/5)≤20 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<1-1/5)).mpr
    linarith only [mul_le_mul hU hs (Real.rpow_nonneg (by norm_num : (0:ℝ)≤3/2) _) (by norm_num)]
  have hM0 : 0≤mobiusUniversalBound 5*(3/2:ℝ)^(1/5:ℝ)/(1-1/5) :=
    div_nonneg (mul_nonneg (mobiusUniversalBound_nonneg 5 (by decide)) (by positivity)) (by norm_num)
  have hp : (3:ℝ)^(2+(1/5:ℝ))≤27 := by
    calc
      _ ≤ (3:ℝ)^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := by norm_num
  have htail := mul_le_mul ht2 hp (Real.rpow_nonneg (by norm_num : (0:ℝ)≤3) _) (sq_nonneg t)
  calc
    _ = seriesPerturbationFactor (τ*3)*(mobiusUniversalBound 5*(3/2:ℝ)^(1/5:ℝ)/(1-1/5))+
        (6/11)*(τ^2*(3:ℝ)^(2+(1/5:ℝ))) := by ring
    _ ≤ ((100/33)*t+((100/33)*t)^2)*20+(6/11)*(t^2*27) := add_le_add (mul_le_mul hef hM hM0 (by positivity))
        (mul_le_mul_of_nonneg_left htail (by norm_num))
private theorem quintic_bounded_error (τ : ℝ) (hτ : 0≤τ) (ht : τ≤1/330) :
    seriesPerturbationFactor (τ*3)*(mobiusUniversalBound 5*(3/2:ℝ)^(1/5:ℝ)/(1-1/5))+
      (1+1/5:ℝ)*τ^2*(3:ℝ)^(2+(1/5:ℝ))/(2+1/5)≤1/5 := by
  exact (quintic_core_error_bound τ (1/330) hτ ht (by norm_num)).trans (by norm_num)
theorem quintic_straight_error_bound (τ E : ℝ) (hτ : 0≤τ) (ht : τ≤1/100)
    (hE : 0≤E) (hE' : E≤148/125) :
    (4*(Real.sqrt E*(3:ℝ)^(1/5:ℝ)*(1/2)^2/
        ((2-1/5)*Real.sqrt (1-(1/2:ℝ)^4)))+
      2*(2*E*(3/2:ℝ)^(4*(1/5:ℝ))*(3:ℝ)^(-3*(1/5:ℝ))/
        (3*(1/5)*(1-(1/2:ℝ)^4))))*τ/(1/3-τ)≤7*τ/(1/3-τ) := by
  have hroot : Real.sqrt E≤11/10 := by nlinarith only [hE',Real.sq_sqrt hE]
  have hr : 24/25≤Real.sqrt (1-(1/2:ℝ)^4) := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤1-(1/2:ℝ)^4),Real.sqrt_nonneg (1-(1/2:ℝ)^4)]
  have hden : (216/125:ℝ)≤(2-1/5)*Real.sqrt (1-(1/2:ℝ)^4) := by linarith only [hr]
  have h3 : (3:ℝ)^(1/5:ℝ)≤5/4 := by
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 5,←Real.rpow_mul (by norm_num : (0:ℝ)≤3)]
    norm_num
  have hA : Real.sqrt E*(3:ℝ)^(1/5:ℝ)*(1/2)^2/
      ((2-1/5)*Real.sqrt (1-(1/2:ℝ)^4))≤1/5 := by
    apply (div_le_iff₀ (by linarith only [hden])).mpr
    linarith only [mul_le_mul hroot h3 (by positivity) (by norm_num),hden]
  have h4 : (3/2:ℝ)^(4*(1/5:ℝ))≤7/5 := by
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 5,←Real.rpow_mul (by norm_num : (0:ℝ)≤3/2)]
    norm_num [Real.rpow_natCast]
  have hneg : (3:ℝ)^(-3*(1/5:ℝ))≤13/25 := by
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 5,←Real.rpow_mul (by norm_num : (0:ℝ)≤3)]
    norm_num [Real.rpow_neg,Real.rpow_natCast]
  have hB : 2*E*(3/2:ℝ)^(4*(1/5:ℝ))*(3:ℝ)^(-3*(1/5:ℝ))/
      (3*(1/5)*(1-(1/2:ℝ)^4))≤31/10 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<3*(1/5)*(1-(1/2:ℝ)^4))).mpr
    have hh := mul_le_mul (mul_le_mul hE' h4 (by positivity) (by norm_num)) hneg
      (by positivity) (by positivity)
    linarith only [hh]
  apply div_le_div_of_nonneg_right _ (by linarith only [ht])
  apply mul_le_mul_of_nonneg_right _ hτ
  linarith only [hA,hB]
private theorem quintic_straight_error (τ E : ℝ) (hτ : 0≤τ) (ht : τ≤1/330)
    (hE : 0≤E) (hE' : E≤148/125) :
    (4*(Real.sqrt E*(3:ℝ)^(1/5:ℝ)*(1/2)^2/
        ((2-1/5)*Real.sqrt (1-(1/2:ℝ)^4)))+
      2*(2*E*(3/2:ℝ)^(4*(1/5:ℝ))*(3:ℝ)^(-3*(1/5:ℝ))/
        (3*(1/5)*(1-(1/2:ℝ)^4))))*τ/(1/3-τ)≤1/10 := by
  apply (quintic_straight_error_bound τ E hτ (by linarith only [ht]) hE hE').trans
  apply (div_le_iff₀ (by linarith only [ht] : 0<1/3-τ)).mpr
  linarith only [ht]
private theorem quintic_curved_error (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=5)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖≤1) (τ : ℝ) (hτ : 0<τ) (ht : τ≤1/330) :
    curvedTailRelativeChange p τ 3≤3/4 := by
  obtain ⟨hs,hs'⟩ := quintic_curved_start τ hτ ht
  have hE : mobiusUniversalBound 5/(2*Real.pi)-1≤(11/10:ℝ)^2 :=
    quintic_universal_bounds.1.trans (by norm_num)
  have hb : realBetaIntegral (1/10) (1/2)≤12 := by
    linarith only [short_arc_beta_bound (1/10) (by norm_num),Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have ht' : τ^(4/5:ℝ)≤1/100 := by
    apply (Real.rpow_le_rpow hτ.le ht (by norm_num : (0:ℝ)≤4/5)).trans
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 5,←Real.rpow_mul (by norm_num : (0:ℝ)≤1/330)]
    norm_num [Real.rpow_natCast]
  have hs'' : (curvedRayStart τ 3)^(6/5:ℝ)≤15/4 := by
    apply (Real.rpow_le_rpow (by linarith only [hs]) hs' (by norm_num : (0:ℝ)≤6/5)).trans
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 5,←Real.rpow_mul (by norm_num : (0:ℝ)≤3)]
    norm_num [Real.rpow_natCast]
  have hm := small_degree_curved_tail_of_energy 5 (by decide) (by decide) p hp hd hu τ (11/10)
    hτ (by linarith only [ht]) hs (by norm_num) hE
  norm_num only [Nat.cast_ofNat,show (5:ℝ)⁻¹/2=1/10 by norm_num,
    show 1-(5:ℝ)⁻¹=4/5 by norm_num,show 1+(5:ℝ)⁻¹=6/5 by norm_num] at hm
  have h1 := mul_le_mul hb ht' (Real.rpow_nonneg hτ.le _) (by norm_num)
  have h2 := mul_le_mul ht hs'' (Real.rpow_nonneg (by linarith only [hs]) _) (by norm_num)
  linarith only [hm,h1,h2]
theorem quintic_short_arc_from_line (hline : CollinearLineBound 5 (17/16))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=5) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<Metric.diam (criticalValues p)) (hs : Metric.diam (criticalValues p)/2≤3/500) :
    length p<length (model 5) := by
  apply short_arc_strict_of_chord_family 5 (by decide) (3/500) (by norm_num) _ p hp hd hc hu hpos hs
  intro τ hτ ht hch
  have hsq := pow_le_pow_left₀ hτ.le ht 2
  have hch' := (div_le_iff₀ (by positivity : 0<1+τ^2)).mp hch
  have ht' : τ≤1/330 := by linarith only [hsq,hch']
  refine short_arc_family_of_three_bounds 5 (by decide) τ (17/16) (1/5) (1/10) (3/4) hτ
    (by linarith) (by linarith only [(quintic_curved_start τ hτ ht').1]) hline
    (by norm_num) ?_ ?_ (fun q hq hdeg hunit => quintic_curved_error q hq hdeg hunit τ hτ ht')
  · convert quintic_bounded_error τ hτ.le ht' using 1; norm_num
  · dsimp only
    convert quintic_straight_error τ _ hτ.le ht' (mobius_energy_bounds 5 (by decide)).1
      quintic_universal_bounds.1 using 1; norm_num
end EHP
