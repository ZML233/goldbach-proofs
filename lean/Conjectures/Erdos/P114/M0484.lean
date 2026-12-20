import Conjectures.Erdos.P114.M0035
import Conjectures.Erdos.P114.M0034
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Conjectures.Erdos.P114.M0331
import Conjectures.Erdos.P114.M0167
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic
import Conjectures.Erdos.P114.M0349
import Conjectures.Erdos.P114.M0398
import Conjectures.Erdos.P114.M0417
import Conjectures.Erdos.P114.M0467
section
noncomputable section
open Complex Metric Set Filter MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem spatial_derivative_integral_hasDerivAt
    (f g : ℂ → ℂ → ℂ) (U V K : Set ℂ) (μ : Measure ℂ)
    (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKV : K⊆V)
    (hμ : μ K≠⊤)
    (hf : ∀ β∈U, AnalyticOnNhd ℂ (f β) V)
    (hg : ∀ β∈U, AnalyticOnNhd ℂ (g β) V)
    (hder : ∀ β∈U, ∀ z∈V, HasDerivAt (fun t=>f t z) (g β z) β)
    (hbound : ∀ β∈U, ∃ s∈𝓝 β, ∃ B:ℝ, ∀ t∈s, ∀ z∈V, ‖g t z‖≤B)
    (β : ℂ) (hβ : β∈U) :
    HasDerivAt (fun t=>∫ z in K, deriv (f t) z ∂μ)
      (∫ z in K, deriv (g β) z ∂μ) β := by
  obtain ⟨W,L,ρ,hρ,hW,hKW,hL,hLV,hbuffer⟩ :=
    exists_buffered_neighborhood K V hK hV hKV
  obtain ⟨s,hs,B,hB⟩ := hbound β hβ
  have hfc (t:ℂ) (ht:t∈U) : ContinuousOn (deriv (f t)) K :=
    ((hf t ht).deriv.continuousOn).mono hKV
  have hgc (t:ℂ) (ht:t∈U) : ContinuousOn (deriv (g t)) K :=
    ((hg t ht).deriv.continuousOn).mono hKV
  have hfi (t:ℂ) (ht:t∈U) : IntegrableOn (deriv (f t)) K μ :=
    (hfc t ht).integrableOn_of_subset_isCompact hK hK.measurableSet (Subset.refl _) hμ
  have hgi (t:ℂ) (ht:t∈U) : IntegrableOn (deriv (g t)) K μ :=
    (hgc t ht).integrableOn_of_subset_isCompact hK hK.measurableSet (Subset.refl _) hμ
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ.restrict K) (F:=fun t z=>deriv (f t) z)
    (F':=fun t z=>deriv (g t) z) (bound:=fun _=>B/ρ)
    (s:=s∩U) (inter_mem hs (hU.mem_nhds hβ)) ?_ (hfi β hβ)
    (hgi β hβ).aestronglyMeasurable ?_ (integrableOn_const hμ) ?_).2
  · filter_upwards [hU.mem_nhds hβ] with t ht
    exact (hfi t ht).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    intro t ht
    exact analytic_derivative_bound_on_buffer (g t) V (hg t ht.2) B ρ hρ
      (hB t ht.1) z
      ((closedBall_subset_closedBall (by linarith)).trans ((hbuffer z (hKW hz)).trans hLV))
  · filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    intro t ht
    exact parameter_derivative_of_spatial_derivative f g U V hU hV hf hg hder hbound
      t z ht.2 (hKV hz)
end EHP
end
end
section
noncomputable section
open Polynomial Complex Metric Set Filter MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem source_jacobian_integral_hasDerivAt_zero
    (n : ℕ) (hn : 2≤n) (F : ℂ→ℂ[X]) (R:ℝ) (hR:0<R) (hR1:R<1)
    (Φ:ℂ→ℂ→ℂ)
    (hF : ∀ β∈ball (0:ℂ) R, (F β).Monic ∧ (F β).natDegree=n)
    (hder : ∀ j β, β∈ball (0:ℂ) R → HasDerivAt (fun t=>(F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R*‖(F 0).eval z‖<1 → Φ 0 z=z)
    (hΦ : ∀ z, R*‖(F 0).eval z‖<1 → ∀ β∈ball (0:ℂ) R,
      HasDerivAt (fun t=>Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R*‖(F 0).eval z‖<1 → ∀ β∈ball (0:ℂ) R,
      (F β).eval (Φ β z)=mobius β ((F 0).eval z))
    (han : ∀ β∈ball (0:ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R*‖(F 0).eval z‖<1}) :
    HasDerivAt (fun β=>∫ z in lemniscate (F 0), deriv (Φ β) z ∂(μH[1]:Measure ℂ))
      (∫ z in lemniscate (F 0), (deformationQuotient (F 0)).derivative.eval z
        ∂(μH[1]:Measure ℂ)) 0 := by
  let U := ball (0:ℂ) R
  let V := {z:ℂ | R*‖(F 0).eval z‖<1}
  let g := fun β z => (deformationQuotient (F β)).eval (Φ β z)
  have h0 : (0:ℂ)∈U := mem_ball_self hR
  have hV : IsOpen V := isOpen_lt
    (continuous_const.mul (F 0).continuous.norm) continuous_const
  have hn0 : 0<(F 0).natDegree := by rw [(hF 0 h0).2]; omega
  have hK := isCompact_lemniscate (F 0) hn0
  have hKV : lemniscate (F 0)⊆V := by
    intro z hz
    change R*‖(F 0).eval z‖<1
    rw [show ‖(F 0).eval z‖=1 from hz,mul_one]
    exact hR1
  have hg (β:ℂ) (hβ:β∈U) : AnalyticOnNhd ℂ (g β) V :=
    (AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) (deformationQuotient (F β))).comp
      (han β hβ) (mapsTo_univ _ _)
  have hcoeff : ContinuousOn (fun β=>Polynomial.toFn n (F β)) U := by
    intro β hβ
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro j
    exact (hder j β hβ).continuousAt
  have hb (β:ℂ) (hβ:β∈U) :
      ∃ s∈𝓝 β, ∃ B:ℝ, ∀ t∈s, ∀ z∈V, ‖g t z‖≤B := by
    obtain ⟨r,hβr,hrR⟩ := exists_between (show ‖β‖<R by simpa [U] using hβ)
    obtain ⟨B,hB⟩ := source_velocity_uniform_bound n (by omega) F R r hrR Φ
      hF hcoeff hcomp
    refine ⟨ball (0:ℂ) r,isOpen_ball.mem_nhds (by simpa using hβr),B,?_⟩
    exact fun t ht z hz=>hB t (ball_subset_closedBall ht) z hz
  have hi := spatial_derivative_integral_hasDerivAt Φ g U V (lemniscate (F 0))
    (μH[1]:Measure ℂ) isOpen_ball hV hK hKV (length_lt_top (F 0) hn0).ne
    han hg (fun β hβ z hz=>hΦ z hz β hβ) hb 0 h0
  have he : (∫ z in lemniscate (F 0), deriv (g 0) z ∂(μH[1]:Measure ℂ)) =
      ∫ z in lemniscate (F 0), (deformationQuotient (F 0)).derivative.eval z
        ∂(μH[1]:Measure ℂ) := by
    apply setIntegral_congr_fun hK.measurableSet
    intro z hz
    have heq : g 0 =ᶠ[𝓝 z] (deformationQuotient (F 0)).eval := by
      filter_upwards [hV.mem_nhds (hKV hz)] with w hw
      dsimp only [g]
      rw [hΦ0 w hw]
    exact heq.deriv_eq.trans ((deformationQuotient (F 0)).hasDerivAt z).deriv
  rw [he] at hi
  exact hi
end EHP
end
end
section
noncomputable section
open Complex Metric Set Filter
open scoped Topology
namespace EHP
theorem derivative_zero_of_normalized_re_max (f : ℂ → ℂ) (d : ℂ)
    (x R : ℝ) (hR : 0<R) (hd : HasDerivAt f d 0)
    (hmax : ∀ β:ℂ, ‖β‖<R →
      (1-‖β‖^2)^x*(f β).re≤(f 0).re) : d=0 := by
  have hscale : HasDerivAt (fun t:ℝ=>(1-t^2)^x) 0 0 := by
    have hh := ((hasDerivAt_pow 2 (0:ℝ)).const_sub 1).rpow_const
      (p:=x) (Or.inl (by norm_num))
    simpa using hh
  have hdir (a:ℂ) (ha:‖a‖=1) : (d*a).re=0 := by
    have hd' : HasDerivAt (fun z:ℂ=>f (a*z)) (d*a) 0 := by
      have hdf : HasDerivAt f d (a*(0:ℂ)) := by simpa using hd
      simpa using! hdf.comp 0 ((hasDerivAt_id (0:ℂ)).const_mul a)
    have hdreal : HasDerivAt (fun t:ℝ=>(f (a*(t:ℂ))).re) (d*a).re 0 := by
      exact hd'.real_of_complex
    have H : HasDerivAt (fun t:ℝ=>(1-t^2)^x*(f (a*(t:ℂ))).re) (d*a).re 0 := by
      simpa using! hscale.mul hdreal
    have hm : IsLocalMax (fun t:ℝ=>(1-t^2)^x*(f (a*(t:ℂ))).re) 0 := by
      filter_upwards [ball_mem_nhds (0:ℝ) hR] with t ht
      have hn : ‖a*(t:ℂ)‖=|t| := by
        rw [norm_mul,ha,one_mul,Complex.norm_real,Real.norm_eq_abs]
      have hlt : ‖a*(t:ℂ)‖<R := by
        rw [hn]
        simpa only [mem_ball,Real.dist_eq,sub_zero] using ht
      have hh := hmax (a*(t:ℂ)) hlt
      simpa only [hn,sq_abs,ofReal_zero,mul_zero,zero_pow (by norm_num : (2:ℕ)≠0),
        sub_zero,Real.one_rpow,one_mul] using hh
    exact hm.hasDerivAt_eq_zero H
  apply Complex.ext
  · simpa using hdir 1 norm_one
  · have hh := hdir I norm_I
    simpa using hh
end EHP
end
end
section
noncomputable section
open Polynomial Complex Metric Set Filter MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem maximizer_first_moment_zero (n:ℕ) (hn:2≤n) (p:ℂ[X]) (hp:p.Monic)
    (hd:p.natDegree=n) (hc:IsCentered p)
    (hm:∀ q:ℂ[X], q.Monic → q.natDegree=n → length q≤length p) :
    (∫ z in lemniscate p, (deformationQuotient p).derivative.eval z
      ∂(μH[1]:Measure ℂ))=0 := by
  have hn0 : 0<p.natDegree := by omega
  have hunit := critical_values_on_unit_circle_of_maximal n hn p hp hd hm
  have hcv (ζ:ℂ) (hζ:IsCriticalPoint p ζ) : ‖p.eval ζ‖=1 := hunit _ ⟨ζ,hζ,rfl⟩
  obtain ⟨F,Φ,hF0,hF,hder,hΦ0,hΦ,hcomp,han,hinj,hne,himage,hlen⟩ :=
    exists_mobius_deformation n hn p hp hd hc (fun ζ hζ=>(hcv ζ hζ).le)
      (1/2) (by norm_num) (by norm_num)
  have hsub : ball (0:ℂ) (1/2:ℝ)⊆ball 0 1 := ball_subset_ball (by norm_num)
  have hF' (β:ℂ) (hβ:β∈ball (0:ℂ) (1/2:ℝ)) :
      (F β).Monic ∧ (F β).natDegree=n := ⟨(hF β (hsub hβ)).1,(hF β (hsub hβ)).2.1⟩
  let f : ℂ→ℂ := fun β=>∫ z in lemniscate p, deriv (Φ β) z ∂(μH[1]:Measure ℂ)
  have hdf : HasDerivAt f
      (∫ z in lemniscate p, (deformationQuotient p).derivative.eval z
        ∂(μH[1]:Measure ℂ)) 0 := by
    have hh := source_jacobian_integral_hasDerivAt_zero n hn F (1/2)
      (by norm_num) (by norm_num) Φ hF' (fun j β hβ=>hder j β (hsub hβ))
      (by simpa only [hF0] using hΦ0) (by simpa only [hF0] using hΦ)
      (by simpa only [hF0] using hcomp) (by simpa only [hF0] using han)
    simpa only [hF0] using hh
  have hV : IsOpen {z:ℂ | (1/2:ℝ)*‖p.eval z‖<1} :=
    isOpen_lt (continuous_const.mul p.continuous.norm) continuous_const
  have hdom (z:ℂ) (hz:z∈lemniscate p) : (1/2:ℝ)*‖p.eval z‖<1 := by
    rw [show ‖p.eval z‖=1 from hz]
    norm_num
  have hJ0 (z:ℂ) (hz:z∈lemniscate p) : deriv (Φ 0) z=1 := by
    have he : Φ 0 =ᶠ[𝓝 z] id := by
      filter_upwards [hV.mem_nhds (hdom z hz)] with w hw
      exact hΦ0 w hw
    exact he.deriv_eq.trans (hasDerivAt_id z).deriv
  have hf0 : f 0=((length p).toReal:ℂ) := by
    dsimp only [f]
    rw [setIntegral_congr_fun (isClosed_lemniscate p).measurableSet hJ0]
    simp [length,Measure.real]
  apply derivative_zero_of_normalized_re_max f _ ((n:ℝ)⁻¹) (1/2)
    (by norm_num) hdf
  intro β hβ
  have hβR : β∈ball (0:ℂ) (1/2:ℝ) := by simpa using hβ
  have hβ1 : ‖β‖<1 := hβ.trans (by norm_num)
  let a := circleNormalizationScale n β
  have ha : 0<a := (circleNormalizationScale_spec n (by omega) β hβ1).1
  let q := circleNormalizedPolynomial (F β) β a
  have hq : q.Monic ∧ q.natDegree=n := by
    refine ⟨circleNormalizedPolynomial_monic (F β) (hF' β hβR).1
      (by rw [(hF' β hβR).2]; omega) β a ha.ne',?_⟩
    exact (circleNormalizedPolynomial_natDegree (F β) β a ha.ne').trans (hF' β hβR).2
  have hlenq : length q=ENNReal.ofReal a*
      ∫⁻ z in lemniscate p, (‖deriv (Φ β) z‖₊:ℝ≥0∞) ∂(μH[1]:Measure ℂ) := by
    rw [circleNormalizedPolynomial_length (F β) β hβ1 a ha
      (by rw [(hF' β hβR).2]; exact (circleNormalizationScale_spec n (by omega) β hβ1).2),
      hlen β hβR]
  have hmax := ENNReal.toReal_mono (length_lt_top p hn0).ne (hm q hq.1 hq.2)
  rw [hlenq,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha.le] at hmax
  have hint : (∫ z in lemniscate p, ‖deriv (Φ β) z‖ ∂(μH[1]:Measure ℂ))=
      (∫⁻ z in lemniscate p, (‖deriv (Φ β) z‖₊:ℝ≥0∞) ∂(μH[1]:Measure ℂ)).toReal := by
    simpa only [eNorm_eq_nnNorm] using integral_norm_eq_lintegral_eNorm
      ((measurable_deriv (Φ β)).aestronglyMeasurable :
        AEStronglyMeasurable (deriv (Φ β)) ((μH[1]:Measure ℂ).restrict (lemniscate p)))
  rw [←hint] at hmax
  have hre : (f β).re≤∫ z in lemniscate p, ‖deriv (Φ β) z‖ ∂(μH[1]:Measure ℂ) :=
    (Complex.re_le_norm _).trans (norm_integral_le_integral_norm _)
  have hh := (mul_le_mul_of_nonneg_left hre ha.le).trans hmax
  rw [hf0,ofReal_re]
  exact hh
end EHP
end
end
section
noncomputable section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem maximizer_first_sqrt_moment_zero (n:ℕ) (hn:2≤n) (p:ℂ[X]) (hp:p.Monic)
    (hd:p.natDegree=n) (hc:IsCentered p)
    (hm:∀ q:ℂ[X], q.Monic → q.natDegree=n → length q≤length p) :
    (∫ z in lemniscate p,
      (C (1/2:ℂ)*(deformationQuotient p).derivative).eval z ∂(μH[1]:Measure ℂ))=0 := by
  simp only [eval_mul,eval_C]
  rw [integral_const_mul,maximizer_first_moment_zero n hn p hp hd hc hm,mul_zero]
theorem maximizer_first_exterior_coefficient_energy
    (p:ℂ[X]) (hp:p.Monic) (hn:2≤p.natDegree) (hc:IsCentered p)
    (hm:∀ q:ℂ[X],q.Monic → q.natDegree=p.natDegree → length q≤length p)
    (g H:ℂ→ℂ) (hg0:g 0=1) (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg:∀ t∈ball (0:ℂ) 1,bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0:H 0=1) (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t)
    (E:ℝ) (hE:0<E) (hupper:(length p).toReal≤2*Real.pi*(1+E)) :
    2*Real.pi*(1+1/E)*((1-(p.natDegree:ℝ)⁻¹)/2)^2*
      ‖iteratedDeriv p.natDegree H 0/(p.natDegree.factorial:ℂ)‖^2 ≤
      sourceCoefficientExcess p p.natDegree (fun _=>deformationQuotient p) 1 := by
  let B:ℂ[X] := C (1/2:ℂ)*(deformationQuotient p).derivative
  have hn0 : 0<p.natDegree := by omega
  have hunit := critical_values_on_unit_circle_of_maximal p.natDegree hn p hp rfl hm
  have hcv (ζ:ℂ) (hζ:IsCriticalPoint p ζ) : ‖p.eval ζ‖≤1 :=
    (hunit _ ⟨ζ,hζ,rfl⟩).le
  have hB : B.natDegree=p.natDegree := by
    dsimp only [B]
    rw [natDegree_C_mul (by norm_num : (1/2:ℂ)≠0),natDegree_derivative,
      deformationQuotient_natDegree p hn0,Nat.add_sub_cancel]
  have he := stationary_exterior_coefficient_energy p B hp hn0 (by rw [hB]; exact hn0)
    hcv g H hg0 hga hg hH0 hHa hH
    (maximizer_first_sqrt_moment_zero p.natDegree hn p hp rfl hc hm) E hE hupper
  rw [hB] at he
  dsimp only [B] at he
  rw [exterior_first_weight_coefficient p hn g H hga hg hH0 hHa hH,
    deformation_first_coefficient_leadingCoeff p hp hn0] at he
  have hb : (1-(p.natDegree:ℂ)⁻¹)/2=(((1-(p.natDegree:ℝ)⁻¹)/2:ℝ):ℂ) := by
    push_cast; rfl
  have ha : ((p.natDegree:ℂ)+1)/(2*p.natDegree)=
      ((((p.natDegree:ℝ)+1)/(2*p.natDegree):ℝ):ℂ) := by push_cast; rfl
  rw [hb,ha,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  rw [sourceCoefficientExcess_one_eq]
  nlinarith
end EHP
end
end
