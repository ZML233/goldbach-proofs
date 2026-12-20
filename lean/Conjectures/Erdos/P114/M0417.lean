import Conjectures.Erdos.P114.M0400
import Conjectures.Erdos.P114.M0053
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import Conjectures.Erdos.P114.M0409
import Mathlib.MeasureTheory.Function.LocallyIntegrable
section
noncomputable section
open Polynomial Complex Metric Set Filter
open scoped Topology
namespace EHP
theorem weightedExteriorFunction_add_constant (B:ℂ[X]) (hd:0<B.natDegree)
    (c:ℂ) (g H:ℂ→ℂ) :
    weightedExteriorFunction (B+C c) g H =
      fun t=>weightedExteriorFunction B g H t+c*t^B.natDegree*H t := by
  have hl : (B+C c).leadingCoeff=B.leadingCoeff :=
    leadingCoeff_add_of_degree_lt' (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hd))
  funext t
  by_cases ht : t=0
  · subst t
    simp only [weightedExteriorFunction,homogenizedPolynomial_eval,scaleRoots_zero,
      natDegree_add_C,hl,eval_smul,eval_pow,eval_X,smul_eq_mul,zero_pow hd.ne',
      mul_zero,zero_mul,add_zero]
  · simp only [weightedExteriorFunction,homogenizedPolynomial_eval_nonzero _ _ _ ht,
      natDegree_add_C,eval_add,eval_C]
    ring
theorem weightedExteriorFunction_add_constant_coefficient (B:ℂ[X])
    (hd:0<B.natDegree) (c:ℂ) (g H:ℂ→ℂ)
    (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1)) (hH0:H 0=1) :
    iteratedDeriv B.natDegree (weightedExteriorFunction (B+C c) g H) 0 /
      (B.natDegree.factorial:ℂ)=
    iteratedDeriv B.natDegree (weightedExteriorFunction B g H) 0 /
      (B.natDegree.factorial:ℂ)+c := by
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  have hWa := weightedExteriorFunction_analytic B g H hga hHa 0 h0
  have hTa : AnalyticAt ℂ (fun t:ℂ=>c*t^B.natDegree) 0 :=
    analyticAt_const.mul (analyticAt_id.pow _)
  have hTHa : AnalyticAt ℂ (fun t:ℂ=>c*t^B.natDegree*H t) 0 := by
    simpa only [Pi.mul_apply] using! hTa.mul (hHa 0 h0)
  have he := congrArg (fun f:ℂ→ℂ=>analyticTaylorSeries f)
    (weightedExteriorFunction_add_constant B hd c g H)
  rw [analyticTaylorSeries_add (weightedExteriorFunction B g H)
      (fun t=>c*t^B.natDegree*H t) hWa hTHa,
    analyticTaylorSeries_mul (fun t=>c*t^B.natDegree) H hTa (hHa 0 h0),
    analyticTaylorSeries_mul (fun _=>c) (fun t:ℂ=>t^B.natDegree)
      analyticAt_const (analyticAt_id.pow B.natDegree),
    analyticTaylorSeries_const,analyticTaylorSeries_pow (fun t:ℂ=>t) analyticAt_id B.natDegree,
    analyticTaylorSeries_id] at he
  have hc := congrArg (PowerSeries.coeff B.natDegree) he
  rw [map_add,mul_assoc,PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul'] at hc
  simpa only [le_refl,ite_true,Nat.sub_self,analyticTaylorSeries_coeff_zero,hH0,
    mul_one,analyticTaylorSeries_coeff,iteratedDeriv_zero,Nat.factorial_zero,
    Nat.cast_one,div_one,hH0,mul_one] using hc
end EHP
end
end
section
noncomputable section
open Complex MeasureTheory
open scoped ENNReal
namespace EHP
theorem complex_norm_add_square (z c:ℂ) :
    ‖z+c‖^2=‖z‖^2+‖c‖^2+2*(z*star c).re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,add_re,add_im,
    mul_re,Complex.star_def,conj_re,conj_im]
  ring
theorem mean_zero_energy_add_constant {X:Type*} [MeasurableSpace X]
    (μ:Measure X) [IsFiniteMeasure μ] (f:X→ℂ)
    (hf:Integrable f μ) (hfsq:Integrable (fun x=>‖f x‖^2) μ)
    (hmean:(∫ x,f x ∂μ)=0) (c:ℂ) :
    (∫ x,‖f x+c‖^2 ∂μ)=(∫ x,‖f x‖^2 ∂μ)+‖c‖^2*μ.real Set.univ := by
  have hcross : (∫ x,2*(f x*star c).re ∂μ)=0 := by
    rw [integral_const_mul]
    have he : (∫ x,(f x*star c).re ∂μ)=(∫ x,f x*star c ∂μ).re :=
      Complex.reCLM.integral_comp_comm (hf.mul_const (star c))
    rw [he,integral_mul_const,hmean,zero_mul,zero_re,mul_zero]
  simp_rw [complex_norm_add_square]
  have hsum : Integrable (fun x=>‖f x‖^2+‖c‖^2) μ :=
    hfsq.add (integrable_const _)
  have hci : Integrable (fun x=>2*(f x*star c).re) μ :=
    (Complex.reCLM.integrable_comp (hf.mul_const (star c))).const_mul 2
  rw [integral_add hsum hci,integral_add hfsq (integrable_const (‖c‖^2)),
    hcross,integral_const,add_zero]
  simp only [smul_eq_mul,mul_comm]
theorem constant_shift_energy_bound (A E W m:ℝ) (k:ℂ)
    (hA:0<A) (hE:0<E) (hm:m≤A*(1+E))
    (hbound:∀ c:ℂ, A*‖k+c‖^2≤W+‖c‖^2*m) :
    A*(1+1/E)*‖k‖^2≤W := by
  have h := hbound (k/(E:ℂ))
  have hupper : ‖k/(E:ℂ)‖^2*m≤‖k/(E:ℂ)‖^2*(A*(1+E)) :=
    mul_le_mul_of_nonneg_left hm (sq_nonneg _)
  have hkn : ‖k/(E:ℂ)‖^2=‖k‖^2/E^2 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hE,div_pow]
  have hadd : ‖k+k/(E:ℂ)‖^2=(1+1/E)^2*‖k‖^2 := by
    have he : k+k/(E:ℂ)=((1+1/E:ℝ):ℂ)*k := by push_cast; ring
    rw [he,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [hkn,hadd] at h
  rw [hkn] at hupper
  have hh : A*(1+1/E)^2*‖k‖^2≤W+(‖k‖^2/E^2)*(A*(1+E)) := by nlinarith
  have hid : A*(1+1/E)^2*‖k‖^2-(‖k‖^2/E^2)*(A*(1+E))=
      A*(1+1/E)*‖k‖^2 := by field_simp; ring
  linarith
end EHP
end
end
section
noncomputable section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal BigOperators
namespace EHP
theorem weighted_exterior_two_coefficients
    (p B:ℂ[X]) (hp:p.Monic) (hn:0<p.natDegree) (hd:0<B.natDegree)
    (hcv:∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖≤1)
    (g H:ℂ→ℂ) (hg0:g 0=1) (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg:∀ t∈ball (0:ℂ) 1,bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0:H 0=1) (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t) :
    2*Real.pi*(‖B.leadingCoeff‖^2+
      ‖iteratedDeriv B.natDegree (weightedExteriorFunction B g H) 0 /
        (B.natDegree.factorial:ℂ)‖^2) ≤
    (∫⁻ z in lemniscate p, ENNReal.ofReal (‖B.eval z‖^2) ∂(μH[1]:Measure ℂ)).toReal := by
  have hsum := weighted_exterior_parseval p B hp hn hcv g hg0 hga hg H hHa hH
  have hh := sum_le_tsum (f:=fun k:ℕ=>ENNReal.ofReal
    (2*Real.pi*‖iteratedDeriv k (weightedExteriorFunction B g H) 0 /
      (k.factorial:ℂ)‖^2)) ({0,B.natDegree}:Finset ℕ)
  simp only [Finset.sum_insert (show (0:ℕ)∉({B.natDegree}:Finset ℕ) by simp; omega),
    Finset.sum_singleton,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one,
    weightedExteriorFunction_zero B g H hg0 hH0] at hh
  rw [←hsum] at hh
  have hr := ENNReal.toReal_mono (polynomial_weighted_length_lt_top p B hn).ne hh
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)] at hr
  nlinarith
theorem stationary_exterior_coefficient_energy
    (p B:ℂ[X]) (hp:p.Monic) (hn:0<p.natDegree) (hd:0<B.natDegree)
    (hcv:∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖≤1)
    (g H:ℂ→ℂ) (hg0:g 0=1) (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg:∀ t∈ball (0:ℂ) 1,bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0:H 0=1) (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t)
    (hmean:(∫ z in lemniscate p, B.eval z ∂(μH[1]:Measure ℂ))=0)
    (E:ℝ) (hE:0<E) (hupper:(length p).toReal≤2*Real.pi*(1+E)) :
    2*Real.pi*(1+1/E)*
      ‖iteratedDeriv B.natDegree (weightedExteriorFunction B g H) 0 /
        (B.natDegree.factorial:ℂ)‖^2 ≤
    (∫⁻ z in lemniscate p, ENNReal.ofReal (‖B.eval z‖^2) ∂(μH[1]:Measure ℂ)).toReal -
      2*Real.pi*‖B.leadingCoeff‖^2 := by
  let μ := (μH[1]:Measure ℂ).restrict (lemniscate p)
  have hfinite : (μH[1]:Measure ℂ) (lemniscate p)≠∞ := (length_lt_top p hn).ne
  let : IsFiniteMeasure μ := ⟨by simpa [μ,length] using length_lt_top p hn⟩
  have hK := isCompact_lemniscate p hn
  have hi : Integrable B.eval μ :=
    B.continuous.continuousOn.integrableOn_of_subset_isCompact hK hK.measurableSet
      (Subset.refl _) hfinite
  have hisq : Integrable (fun z=>‖B.eval z‖^2) μ :=
    (B.continuous.norm.pow 2).continuousOn.integrableOn_of_subset_isCompact
      hK hK.measurableSet (Subset.refl _) hfinite
  have hreal (A:ℂ[X]) : (∫ z,‖A.eval z‖^2 ∂μ)=
      (∫⁻ z in lemniscate p,ENNReal.ofReal (‖A.eval z‖^2) ∂(μH[1]:Measure ℂ)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun z=>sq_nonneg _))
      (A.continuous.norm.pow 2).measurable.aestronglyMeasurable
  apply constant_shift_energy_bound (2*Real.pi) E _ (length p).toReal _
    (by positivity) hE hupper
  intro c
  have hb := weighted_exterior_two_coefficients p (B+C c) hp hn
    (by simpa only [natDegree_add_C] using hd) hcv g H hg0 hga hg hH0 hHa hH
  have hl : (B+C c).leadingCoeff=B.leadingCoeff :=
    leadingCoeff_add_of_degree_lt' (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hd))
  rw [natDegree_add_C,hl,weightedExteriorFunction_add_constant_coefficient B hd c g H
    hga hHa hH0,←hreal (B+C c)] at hb
  have he := mean_zero_energy_add_constant μ B.eval hi hisq hmean c
  have hmass : μ.real univ=(length p).toReal := by simp [μ,Measure.real,length]
  simp only [eval_add,eval_C] at hb
  rw [he,hreal B,hmass] at hb
  nlinarith
end EHP
end
end
