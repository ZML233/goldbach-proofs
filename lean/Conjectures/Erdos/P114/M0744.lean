import Conjectures.Erdos.P114.M0399
import Conjectures.Erdos.P114.M0735
import Conjectures.Erdos.P114.M0221
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Conjectures.Erdos.P114.M0726
section
noncomputable section
open Polynomial Complex Set
open scoped ENNReal NNReal
namespace EHP
theorem inverseSpeed_affine_target (p : ℂ[X]) (a b w : ℂ) (ha : a≠0) :
    inverseSpeed (C a*p+C b) w=
      (ENNReal.ofReal ‖a‖)⁻¹*inverseSpeed p ((w-b)/a) := by
  classical
  have htest (z : ℂ) : (C a*p+C b).eval z=w ↔ p.eval z=(w-b)/a := by
    simp only [eval_add,eval_mul,eval_C]
    rw [eq_div_iff ha]
    constructor <;> intro h <;> linear_combination h
  have hder (z : ℂ) : (‖(C a*p+C b).derivative.eval z‖₊:ℝ≥0∞)=
      ENNReal.ofReal ‖a‖*(‖p.derivative.eval z‖₊:ℝ≥0∞) := by
    simp only [derivative_add,derivative_C_mul,derivative_C,add_zero,eval_mul,
      eval_C,nnNorm_mul,ENNReal.coe_mul]
    rw [ENNReal.coe_nnreal_eq,coe_nnNorm]
  simp only [inverseSpeed_eq_indicator_sum]
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro z
  by_cases hz : p.eval z=(w-b)/a
  · simp only [htest,hz,ite_true]
    rw [hder,ENNReal.mul_inv (Or.inr ENNReal.coe_ne_top) (Or.inl ENNReal.ofReal_ne_top)]
  · simp only [htest,hz,ite_false,mul_zero]
theorem inverseSpeed_affine_target_unit (p : ℂ[X]) (a b w : ℂ) (ha : ‖a‖=1) :
    inverseSpeed (C a*p+C b) w=inverseSpeed p ((w-b)/a) := by
  rw [inverseSpeed_affine_target p a b w (norm_pos_iff.mp (by rw [ha]; norm_num)),ha]
  norm_num
end EHP
end
end
section
noncomputable section
open Polynomial Complex Real MeasureTheory Set
open scoped ENNReal NNReal
namespace EHP
theorem cubic_model_integrand_identity (D : ℝ) (hD : 0<D) :
    2/D*(2/Real.sqrt D)^(-(2/3:ℝ))=
      (2:ℝ)^(1/3:ℝ)*D^(-(2/3:ℝ)) := by
  have hs := Real.sqrt_pos.mpr hD
  rw [Real.div_rpow (by norm_num) hs.le,Real.sqrt_eq_rpow,←Real.rpow_mul hD.le]
  norm_num
  have h2 : (2:ℝ)*2^(-(2/3:ℝ))=2^(1/3:ℝ) := by
    calc (2:ℝ)*2^(-(2/3:ℝ))=2^(1:ℝ)*2^(-(2/3:ℝ)) := by rw [Real.rpow_one]
         _=2^((1:ℝ)-(2/3:ℝ)) := (Real.rpow_add (by norm_num) _ _).symm
         _=_ := by norm_num
  have hpow : D⁻¹*(D^(-(1/3:ℝ)))⁻¹=D^(-(2/3:ℝ)) := by
    rw [←Real.rpow_neg hD.le,neg_neg,←Real.rpow_neg_one,←Real.rpow_add hD]
    norm_num
  calc
    2/D*(2^(-(2/3:ℝ))/D^(-(1/3:ℝ)))=
        (2*2^(-(2/3:ℝ)))*(D⁻¹*(D^(-(1/3:ℝ)))⁻¹) := by ring
    _=_ := by rw [h2,hpow]
theorem cubic_model_kernel_integrable :
    Integrable (fun t : ℝ => (1+t^2)^(-(2/3:ℝ))) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E:=ℝ) (μ:=volume) (r:=4/3)
    (by norm_num)
  convert h using 1
  funext t
  norm_num [Real.norm_eq_abs,sq_abs]
theorem cubic_model_length_real_integral :
    length (model 3)=ENNReal.ofReal ((2:ℝ)^(1/3:ℝ)*
      ∫ t : ℝ, (1+t^2)^(-(2/3:ℝ))) := by
  let P : ℂ[X] := C I*X^3+C (-I)
  have hP : P=C I*model 3 := by
    dsimp only [P,model]
    simp only [map_neg]
    ring
  have hlen : length P=length (model 3) := by
    rw [hP,length_mul_unit (model 3) Complex.norm_I]
  have hd : P.natDegree=3 := by
    dsimp only [P]
    rw [natDegree_add_C,natDegree_C_mul I_ne_zero,natDegree_X_pow]
  have he := length_eq_real_circle_parameter_integral P (by rw [hd]; norm_num)
    I Complex.norm_I (by simp)
  rw [hlen] at he
  have hint (t : ℝ) :
      ENNReal.ofReal (‖I^2-1‖/‖1-I*(t:ℂ)‖^2)*
        inverseSpeed P (unitCircleRealParameter I t)=
      ENNReal.ofReal ((2:ℝ)^(1/3:ℝ)*(1+t^2)^(-(2/3:ℝ))) := by
    have hden := unitCircleRealParameter_real_no_pole I (by simp) t
    have ht : (unitCircleRealParameter I t- -I)/I=2/(1-I*(t:ℂ)) := by
      unfold unitCircleRealParameter
      field_simp
      ring_nf
      simp
    have hn : ‖1-I*(t:ℂ)‖^2=1+t^2 := by
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply,pow_two]
    have hnorm : ‖1-I*(t:ℂ)‖=Real.sqrt (1+t^2) := by
      rw [←hn,Real.sqrt_sq (norm_nonneg _)]
    dsimp only [P]
    rw [inverseSpeed_affine_target_unit (X^3) I (-I) _ Complex.norm_I,ht,
      inverseSpeed_X_pow 3 (by norm_num) _ (div_ne_zero (by norm_num) hden),
      norm_div,Complex.norm_ofNat,hnorm]
    norm_num only [Complex.I_sq,show (-1:ℂ)-1= -2 by ring,norm_neg,Complex.norm_ofNat,
      Nat.cast_ofNat,show (3:ℝ)⁻¹-1= -(2/3:ℝ) by norm_num]
    rw [Real.sq_sqrt (by positivity : 0≤1+t^2),←ENNReal.ofReal_mul (by positivity : 0≤2/(1+t^2)),
      cubic_model_integrand_identity _ (by positivity)]
  rw [he]
  simp_rw [hint]
  rw [←ofReal_integral_eq_lintegral_ofReal
    (cubic_model_kernel_integrable.const_mul _) (Filter.Eventually.of_forall (fun _ => by positivity)),
    integral_const_mul]
theorem cubic_model_length_positive_integral :
    length (model 3)=ENNReal.ofReal ((2:ℝ)^(4/3:ℝ)*
      ∫ t in Ioi (0:ℝ), (1+t^2)^(-(2/3:ℝ))) := by
  have he : (∫ t : ℝ, (1+t^2)^(-(2/3:ℝ)))=
      2*∫ t in Ioi (0:ℝ), (1+t^2)^(-(2/3:ℝ)) := by
    calc
      (∫ t : ℝ, (1+t^2)^(-(2/3:ℝ)))=
          ∫ t : ℝ, (1+|t|^2)^(-(2/3:ℝ)) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun t => by
          dsimp only
          congr 2
          exact (show |t| ^ 2 = t ^ 2 from by simp).symm)
      _=_ := integral_comp_abs (f:=fun t : ℝ => (1+t^2)^(-(2/3:ℝ)))
  rw [cubic_model_length_real_integral,he]
  congr 1
  rw [←mul_assoc,show (2:ℝ)^(1/3:ℝ)*2=2^(4/3:ℝ) by
    calc (2:ℝ)^(1/3:ℝ)*2=2^(1/3:ℝ)*2^(1:ℝ) := by rw [Real.rpow_one]
         _=2^((1/3:ℝ)+1) := (Real.rpow_add (by norm_num) _ _).symm
         _=_ := by norm_num]
end EHP
end
end
section
noncomputable section
open Real MeasureTheory Set
namespace EHP
theorem cubic_kernel_bernoulli (s : ℝ) (hs : 0≤s) :
    1-(2/3)*s≤(1+s)^(-(2/3:ℝ)) := by
  have hp : 0<1+s := by positivity
  have hb := rpow_one_add_le_one_add_mul_self (by linarith : -1≤s)
    (by norm_num : (0:ℝ)≤2/3) (by norm_num : (2/3:ℝ)≤1)
  rw [Real.rpow_neg hp.le]
  have hq : 0<(1+s)^(2/3:ℝ) := Real.rpow_pos_of_pos hp _
  have ha : (1+(2/3)*s)⁻¹≤((1+s)^(2/3:ℝ))⁻¹ :=
    (inv_le_inv₀ (by positivity) hq).mpr hb
  have hsmall : 1-(2/3)*s≤(1+(2/3)*s)⁻¹ := by
    rw [←one_div,le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg s]
  exact hsmall.trans ha
theorem cubic_kernel_tail_pointwise (t : ℝ) (ht : 0<t) :
    t^(-(4/3:ℝ))-(2/3)*t^(-(10/3:ℝ))≤(1+t^2)^(-(2/3:ℝ)) := by
  have h := mul_le_mul_of_nonneg_left (cubic_kernel_bernoulli (t⁻¹^2) (by positivity))
    (Real.rpow_nonneg ht.le (-(4/3:ℝ)))
  have he : (1+t^2)^(-(2/3:ℝ))=
      t^(-(4/3:ℝ))*(1+t⁻¹^2)^(-(2/3:ℝ)) := by
    rw [show 1+t^2=t^2*(1+t⁻¹^2) by field_simp; ring,
      Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast_mul ht.le]
    norm_num
  have hpow : t^(-(4/3:ℝ))*t⁻¹^2=t^(-(10/3:ℝ)) := by
    rw [←Real.rpow_neg_one,←Real.rpow_mul_natCast ht.le,←Real.rpow_add ht]
    norm_num
  rw [he]
  convert h using 1
  linear_combination (2/3)*hpow
theorem cubic_kernel_tail_lower_bound (R : ℝ) (hR : 0<R) :
    3*R^(-(1/3:ℝ))-(2/7)*R^(-(7/3:ℝ))≤
      ∫ t in Ioi R, (1+t^2)^(-(2/3:ℝ)) := by
  have h4 := integrableOn_Ioi_rpow_of_lt (by norm_num : -(4/3:ℝ)< -1) hR
  have h10 := integrableOn_Ioi_rpow_of_lt (by norm_num : -(10/3:ℝ)< -1) hR
  have hmono := setIntegral_mono_on (h4.sub (h10.const_mul (2/3)))
    cubic_model_kernel_integrable.integrableOn measurableSet_Ioi
    (fun t ht => cubic_kernel_tail_pointwise t (hR.trans ht))
  simp only [Pi.sub_apply] at hmono
  rw [integral_sub h4 (h10.const_mul (2/3)),integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : -(4/3:ℝ)< -1) hR,
    integral_Ioi_rpow_of_lt (by norm_num : -(10/3:ℝ)< -1) hR] at hmono
  norm_num at hmono
  linarith
end EHP
end
end
section
noncomputable section
open Real MeasureTheory Set
namespace EHP
theorem cubic_shifted_kernel_scaling (τ : ℝ) (hτ : 0<τ) :
    (∫ t in (0:ℝ)..1, (τ^2+t^2)^(-(2/3:ℝ)))=
      τ^(-(1/3:ℝ))*(∫ t in (0:ℝ)..τ⁻¹, (1+t^2)^(-(2/3:ℝ))) := by
  have he (t : ℝ) : (τ^2+t^2)^(-(2/3:ℝ))=
      τ^(-(4/3:ℝ))*(1+(t/τ)^2)^(-(2/3:ℝ)) := by
    rw [show τ^2+t^2=τ^2*(1+(t/τ)^2) by field_simp,
      Real.mul_rpow (sq_nonneg _) (by positivity),←Real.rpow_natCast_mul hτ.le]
    norm_num
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun t : ℝ => (1+t^2)^(-(2/3:ℝ))) hτ.ne']
  simp only [zero_div,one_div,smul_eq_mul]
  rw [←mul_assoc,show τ^(-(4/3:ℝ))*τ=τ^(-(1/3:ℝ)) by
    calc τ^(-(4/3:ℝ))*τ=τ^(-(4/3:ℝ))*τ^(1:ℝ) := by rw [Real.rpow_one]
         _=τ^(-(4/3:ℝ)+1) := (Real.rpow_add hτ _ _).symm
         _=_ := by norm_num]
  norm_num
theorem cubic_shifted_kernel_bound (τ : ℝ) (hτ : 0<τ) :
    (∫ t in (0:ℝ)..1, (τ^2+t^2)^(-(2/3:ℝ)))≤
      τ^(-(1/3:ℝ))*((∫ t in Ioi (0:ℝ), (1+t^2)^(-(2/3:ℝ)))-
        3*τ^(1/3:ℝ)+(2/7)*τ^(7/3:ℝ)) := by
  rw [cubic_shifted_kernel_scaling τ hτ]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hτ.le _)
  have hi := intervalIntegral.integral_interval_add_Ioi
    (a:=(0:ℝ)) (b:=τ⁻¹) cubic_model_kernel_integrable.integrableOn
    cubic_model_kernel_integrable.integrableOn
  have ht := cubic_kernel_tail_lower_bound τ⁻¹ (inv_pos.mpr hτ)
  have hpow (a : ℝ) : (τ⁻¹)^(-a)=τ^a := by
    rw [Real.inv_rpow hτ.le,←Real.rpow_neg hτ.le,neg_neg]
  rw [hpow,hpow] at ht
  linarith
theorem cubic_comparison_near_one_bound (τ : ℝ) (hτ : 0<τ) (hτ1 : τ≤1) :
    (∫ t in (0:ℝ)..(Real.pi/2),
      cubicComparisonIntegrand (((1-τ^2)/(1+τ^2))*Real.cos t))≤
      3*(1+τ^2)*τ^(-(1/3:ℝ))*
        ((∫ t in Ioi (0:ℝ), (1+t^2)^(-(2/3:ℝ)))-
          3*τ^(1/3:ℝ)+(2/7)*τ^(7/3:ℝ))+(1+τ^2) := by
  have hL : 0<1+τ^2 := by positivity
  have hc : 0≤(1-τ^2)/(1+τ^2) := by
    apply div_nonneg _ hL.le
    nlinarith
  have hc1 : (1-τ^2)/(1+τ^2)<1 := by
    rw [div_lt_one hL]
    nlinarith [sq_pos_of_pos hτ]
  have hA (t : ℝ) : 0<τ^2+t^2 := by nlinarith [sq_pos_of_pos hτ,sq_nonneg t]
  have hB (t : ℝ) : 0<1+τ^2*t^2 := by positivity
  have hAc : Continuous (fun t : ℝ => (τ^2+t^2)^(-(2/3:ℝ))) :=
    (by fun_prop : Continuous (fun t : ℝ => τ^2+t^2)).rpow_const
      (fun t => Or.inl (hA t).ne')
  have hBc : Continuous (fun t : ℝ => (1+τ^2*t^2)^(-(1/3:ℝ))) :=
    (by fun_prop : Continuous (fun t : ℝ => 1+τ^2*t^2)).rpow_const
      (fun t => Or.inl (hB t).ne')
  have hBic : Continuous (fun t : ℝ => 1/(1+τ^2*t^2)) :=
    continuous_const.div (by fun_prop : Continuous (fun t : ℝ => 1+τ^2*t^2)) (fun t => (hB t).ne')
  rw [cubic_comparison_integral_half_angle _ hc hc1]
  simp_rw [cubic_half_angle_integrand τ _ hτ]
  have hb : (∫ t in (0:ℝ)..1,
      (1+τ^2)*(3*(τ^2+t^2)^(-(2/3:ℝ))*(1+τ^2*t^2)^(-(1/3:ℝ))+
        1/(1+τ^2*t^2)))≤
      ∫ t in (0:ℝ)..1, (1+τ^2)*(3*(τ^2+t^2)^(-(2/3:ℝ))+1) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (((((hAc.const_mul 3).mul hBc).add hBic).const_mul _).intervalIntegrable _ _)
      ((((hAc.const_mul 3).add continuous_const).const_mul _).intervalIntegrable _ _)
    intro t _
    dsimp only [Pi.add_apply,Pi.mul_apply]
    have hbase : 1≤1+τ^2*t^2 := le_add_of_nonneg_right (by positivity)
    have hpower := Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num : -(1/3:ℝ)≤0)
    have hinv : 1/(1+τ^2*t^2)≤1 := (div_le_one (hB t)).mpr hbase
    apply mul_le_mul_of_nonneg_left _ hL.le
    have hpos : 0≤3*(τ^2+t^2)^(-(2/3:ℝ)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hpower hpos]
  have hval : (∫ t in (0:ℝ)..1, (1+τ^2)*(3*(τ^2+t^2)^(-(2/3:ℝ))+1))=
      (1+τ^2)*(3*(∫ t in (0:ℝ)..1, (τ^2+t^2)^(-(2/3:ℝ)))+1) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hAc.const_mul 3).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
    norm_num
  rw [hval] at hb
  have hbound := mul_le_mul_of_nonneg_left (cubic_shifted_kernel_bound τ hτ)
    (show 0≤3*(1+τ^2) by positivity)
  nlinarith
end EHP
end
end
section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal
namespace EHP
theorem cubic_two_integrals_strict (τ s : ℝ) (hτ : 0<τ) (hτ1 : τ<1)
    (hs : 0≤s) (hs3 : s^3=2*τ*(1-τ^2)/(1+τ^2)^2)
    (hb : 2*τ/(1+τ^2)≤5/7) :
    (2*s/3)*
      ((∫ t in (0:ℝ)..(Real.pi/2),
          cubicComparisonIntegrand (((1-τ^2)/(1+τ^2))*Real.cos t))+
       (∫ t in (0:ℝ)..(Real.pi/2),
          cubicComparisonIntegrand ((2*τ/(1+τ^2))*Real.cos t)))<
      (length (model 3)).toReal := by
  let I := ∫ t in Ioi (0:ℝ), (1+t^2)^(-(2/3:ℝ))
  have hI : 0≤I := integral_nonneg (fun _ => by positivity)
  have hL : 0<1+τ^2 := by positivity
  have hm : 0<1-τ^2 := by nlinarith
  have hspos : 0<s := by
    have hp : 0<s^3 := hs3 ▸ div_pos (mul_pos (by positivity) hm) (sq_pos_of_pos hL)
    exact lt_of_le_of_ne hs (by intro he; simpa [←he] using hp.ne')
  have hnear := cubic_comparison_near_one_bound τ hτ hτ1.le
  have hsmall := cubic_comparison_integral_lt_eight (2*τ/(1+τ^2)) (by positivity) hb
  have hcancel1 : τ^(-(1/3:ℝ))*τ^(1/3:ℝ)=1 := by
    rw [←Real.rpow_add hτ]
    norm_num
  have hcancel7 : τ^(-(1/3:ℝ))*τ^(7/3:ℝ)=τ^2 := by
    rw [←Real.rpow_add hτ]
    norm_num
  have hrewrite :
      3*(1+τ^2)*τ^(-(1/3:ℝ))*(I-3*τ^(1/3:ℝ)+(2/7)*τ^(7/3:ℝ))+
        (1+τ^2)+8=
      3*(1+τ^2)*τ^(-(1/3:ℝ))*I-(50/7)*τ^2+(6/7)*τ^4 := by
    linear_combination -9*(1+τ^2)*hcancel1+(6/7)*(1+τ^2)*hcancel7
  have hneg : -(50/7)*τ^2+(6/7)*τ^4<0 := by
    have hsqr : τ^2<1 := by nlinarith
    nlinarith [sq_pos_of_pos hτ,mul_lt_mul_of_pos_left hsqr (sq_pos_of_pos hτ)]
  have hsum :
      (∫ t in (0:ℝ)..(Real.pi/2),
          cubicComparisonIntegrand (((1-τ^2)/(1+τ^2))*Real.cos t))+
       (∫ t in (0:ℝ)..(Real.pi/2),
          cubicComparisonIntegrand ((2*τ/(1+τ^2))*Real.cos t))<
      3*(1+τ^2)*τ^(-(1/3:ℝ))*I := by
    change _≤3*(1+τ^2)*τ^(-(1/3:ℝ))*(I-3*τ^(1/3:ℝ)+(2/7)*τ^(7/3:ℝ))+(1+τ^2) at hnear
    linarith
  have hcube : (τ^(-(1/3:ℝ)))^3=τ⁻¹ := by
    rw [←Real.rpow_mul_natCast hτ.le]
    norm_num [Real.rpow_neg_one]
  have hAPow : (2*s*(1+τ^2)*τ^(-(1/3:ℝ)))^3=16*(1-τ^4) := by
    simp only [mul_pow,hs3,hcube]
    field_simp
    ring
  have hBPow : ((2:ℝ)^(4/3:ℝ))^3=16 := by
    rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    norm_num
  have hAB : 2*s*(1+τ^2)*τ^(-(1/3:ℝ))≤(2:ℝ)^(4/3:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (by norm_num : (3:ℕ)≠0)).mp
    rw [hAPow,hBPow]
    nlinarith [pow_nonneg hτ.le 4]
  rw [cubic_model_length_positive_integral,ENNReal.toReal_ofReal (by positivity)]
  change _<(2:ℝ)^(4/3:ℝ)*I
  calc
    _<(2*s/3)*(3*(1+τ^2)*τ^(-(1/3:ℝ))*I) :=
      mul_lt_mul_of_pos_left hsum (by positivity)
    _=(2*s*(1+τ^2)*τ^(-(1/3:ℝ)))*I := by ring
    _≤(2:ℝ)^(4/3:ℝ)*I := mul_le_mul_of_nonneg_right hAB hI
end EHP
end
end
section
noncomputable section
open Real
namespace EHP
theorem cubic_real_parameters (C S : ℝ) (hC : 0≤C) (hS : 0<S)
    (hCS : C^2+S^2=1) :
    ∃ a b τ : ℝ,
      0<b ∧ b≤a ∧ 0<a ∧ a^2+b^2=1 ∧
      C=a^2-b^2 ∧ S=2*a*b ∧
      0<τ ∧ τ<1 ∧ a=(1-τ^2)/(1+τ^2) ∧
      b=2*τ/(1+τ^2) ∧ b≤5/7 := by
  have hC1 : C<1 := by nlinarith [sq_pos_of_pos hS]
  let a := Real.sqrt ((1+C)/2)
  let b := Real.sqrt ((1-C)/2)
  have ha : 0<a := Real.sqrt_pos.mpr (by positivity)
  have hb : 0<b := Real.sqrt_pos.mpr (by linarith)
  have ha2 : a^2=(1+C)/2 := Real.sq_sqrt (by positivity)
  have hb2 : b^2=(1-C)/2 := Real.sq_sqrt (by linarith)
  have hba : b≤a := by nlinarith
  have hab : a^2+b^2=1 := by linarith
  have hdiff : C=a^2-b^2 := by linarith
  have hprod : S=2*a*b := by
    apply (sq_eq_sq₀ hS.le (by positivity)).mp
    nlinarith [sq_nonneg (a^2-b^2),sq_nonneg (a^2+b^2),hCS]
  have hb1 : b<1 := by nlinarith [sq_pos_of_pos ha]
  let τ := b/(1+a)
  have hden : 0<1+a := by positivity
  have hτ : 0<τ := div_pos hb hden
  have hτ1 : τ<1 := by
    dsimp only [τ]
    rw [div_lt_one hden]
    linarith
  have hτden : 0<1+τ^2 := by positivity
  have haτ : a=(1-τ^2)/(1+τ^2) := by
    apply (eq_div_iff hτden.ne').mpr
    dsimp only [τ]
    field_simp
    linear_combination (a+1)*hab
  have hbτ : b=2*τ/(1+τ^2) := by
    apply (eq_div_iff hτden.ne').mpr
    dsimp only [τ]
    field_simp
    linear_combination hab
  have hbmax : b≤5/7 := by nlinarith
  exact ⟨a,b,τ,hb,hba,ha,hab,hdiff,hprod,hτ,hτ1,haτ,hbτ,hbmax⟩
end EHP
end
end
