import Conjectures.Erdos.P114.M0435
import Conjectures.Erdos.P114.M0434
import Conjectures.Erdos.P114.M0208
import Conjectures.Erdos.P114.M0053
import Conjectures.Erdos.P114.M0215
import Conjectures.Erdos.P114.M0433
import Conjectures.Erdos.P114.M0063
import Conjectures.Erdos.P114.M0484
import Conjectures.Erdos.P114.M0685
import Conjectures.Erdos.P114.M0415
import Conjectures.Erdos.P114.M0630
section
noncomputable section
open Polynomial Complex Filter Metric Set
open scoped Topology
namespace EHP
theorem weightedExteriorAtDegree_derivative (B:ℂ[X]) (m:ℕ) (hB:B.natDegree≤m)
    (g H:ℂ→ℂ) (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (t:ℂ) (ht:t∈ball (0:ℂ) 1) (ht0:t≠0) :
    t*deriv (weightedExteriorAtDegree B m g H) t=
      (m:ℂ)*weightedExteriorAtDegree B m g H t -
      t^m*B.derivative.eval (g t/t)*exteriorJacobian g t*H t/t +
      t^(m+1)*B.eval (g t/t)*deriv H t := by
  have he : weightedExteriorAtDegree B m g H =ᶠ[𝓝 t]
      (fun s=>s^m*B.eval (g s/s)*H s) := by
    filter_upwards [eventually_ne_nhds ht0] with s hs
    exact weightedExteriorAtDegree_nonzero B m hB g H s hs
  have hf : HasDerivAt (fun s:ℂ=>g s/s) ((deriv g t*t-g t)/t^2) t := by
    simpa only [Pi.div_apply,id_eq,mul_one] using!
      (hga t ht).differentiableAt.hasDerivAt.div (hasDerivAt_id t) ht0
  have hd := (((hasDerivAt_id t).pow m).mul
    ((B.hasDerivAt (g t/t)).comp (h:=fun s:ℂ=>g s/s) t hf)).mul
      (hHa t ht).differentiableAt.hasDerivAt
  have hder := (hd.congr_of_eventuallyEq he).deriv
  rw [hder,weightedExteriorAtDegree_nonzero B m hB g H t ht0]
  simp only [Function.comp_def,Pi.mul_apply,Pi.pow_apply,id_eq,mul_one,exteriorJacobian]
  have hp : (m:ℂ)*t^(m-1)*t=(m:ℂ)*t^m := by
    by_cases hm:m=0
    · subst m; simp
    · rw [mul_assoc,←pow_succ, Nat.sub_add_cancel (by omega : 1≤m)]
  rw [pow_succ]
  field_simp [ht0]
  linear_combination t*B.eval (g t/t)*H t*hp
end EHP
end
end
section
noncomputable section
open Polynomial Complex Filter Metric Set
open scoped Topology
namespace EHP
theorem exterior_transport_identity (p B:ℂ[X]) (hn:2≤p.natDegree)
    (m:ℕ) (hB:B.natDegree≤m) (g H:ℂ→ℂ)
    (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t)
    (t:ℂ) (ht:t∈ball (0:ℂ) 1) (ht0:t≠0) (hHt:H t≠0) :
    weightedExteriorAtDegree (sourceSqrtTransport (deformationQuotient p) B)
      (p.natDegree+m) g H t =
    bivariateEval (homogenizedPolynomial (deformationQuotient p)) t (g t)/H t^2 *
      ((m:ℂ)*weightedExteriorAtDegree B m g H t-
        t*deriv (weightedExteriorAtDegree B m g H) t+
        t*weightedExteriorAtDegree B m g H t*deriv H t/H t) +
    weightedExteriorFunction (C (1/2:ℂ)*(deformationQuotient p).derivative) g H t *
      weightedExteriorAtDegree B m g H t/H t := by
  have hd := weightedExteriorAtDegree_derivative B m hB g H hga hHa t ht ht0
  have hD : (m:ℂ)*weightedExteriorAtDegree B m g H t-
      t*deriv (weightedExteriorAtDegree B m g H) t+
      t*weightedExteriorAtDegree B m g H t*deriv H t/H t =
      t^m*B.derivative.eval (g t/t)*H t^3/t := by
    rw [hd,←hH t ht,weightedExteriorAtDegree_nonzero B m hB g H t ht0,pow_succ]
    field_simp [ht0,hHt]
    ring
  rw [hD,weightedExteriorAtDegree_nonzero _ _
    (sourceSqrtTransport_natDegree _ _ p.natDegree m
      (deformationQuotient_natDegree p (by omega)).le hB) g H t ht0,
    homogenizedPolynomial_eval_nonzero _ t (g t) ht0,
    deformationQuotient_natDegree p (by omega),
    weightedExteriorFunction,homogenizedPolynomial_eval_nonzero _ t (g t) ht0,
    natDegree_C_mul (by norm_num : (1/2:ℂ)≠0),natDegree_derivative,
    deformationQuotient_natDegree p (by omega),Nat.add_sub_cancel,
    weightedExteriorAtDegree_nonzero B m hB g H t ht0]
  simp only [sourceSqrtTransport,eval_add,eval_mul,eval_C,pow_add,pow_one]
  field_simp [ht0,hHt]
theorem exterior_transport_remainder (p B:ℂ[X]) (hn:2≤p.natDegree)
    (m:ℕ) (hB:B.natDegree≤m) (g H:ℂ→ℂ)
    (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg:∀ t∈ball (0:ℂ) 1,bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0:H 0=1) (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t) :
    ∃ K:ℂ→ℂ,AnalyticAt ℂ K 0 ∧
      weightedExteriorAtDegree (sourceSqrtTransport (deformationQuotient p) B)
        (p.natDegree+m) g H =ᶠ[𝓝 (0:ℂ)]
      (fun t=>((m:ℂ)/p.natDegree+((p.natDegree:ℂ)+1)/(2*p.natDegree))*
        weightedExteriorAtDegree B m g H t-
        t*deriv (weightedExteriorAtDegree B m g H) t/p.natDegree+
        t^(p.natDegree+2)*K t) := by
  let W := weightedExteriorAtDegree B m g H
  let n := p.natDegree
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  have hHne : H 0≠0 := by simp [hH0]
  have hWa := weightedExteriorAtDegree_analytic B m g H hga hHa 0 h0
  obtain ⟨V,hVa,hV⟩ := exterior_quotient_remainder p hn g hga hg
  obtain ⟨K₁,hK₁a,hK₁⟩ := exterior_first_weight_remainder p hn g H hga hg hH0 hHa hH
  let D : ℂ→ℂ := fun t=>(m:ℂ)*W t-t*deriv W t+t*W t*deriv H t/H t
  have hDa : AnalyticAt ℂ D 0 := by
    simpa only [D,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.div_apply,id_eq] using!
      ((analyticAt_const.mul hWa).sub (analyticAt_id.mul hWa.deriv)).add
        (((analyticAt_id.mul hWa).mul (hHa 0 h0).deriv).div (hHa 0 h0) hHne)
  let K : ℂ→ℂ := fun t=>K₁ t*W t/H t-V t/H t^2*D t
  have hKa : AnalyticAt ℂ K 0 := by
    simpa only [K,Pi.sub_apply,Pi.mul_apply,Pi.div_apply,Pi.pow_apply] using!
      ((hK₁a.mul hWa).div (hHa 0 h0) hHne).sub
        ((hVa.div ((hHa 0 h0).pow 2) (pow_ne_zero _ hHne)).mul hDa)
  refine ⟨K,hKa,?_⟩
  have hright : AnalyticAt ℂ (fun t=>
      ((m:ℂ)/n+((n:ℂ)+1)/(2*n))*W t-t*deriv W t/n+t^(n+2)*K t) 0 := by
    simpa only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.div_apply,Pi.pow_apply,id_eq] using!
      ((analyticAt_const.mul hWa).sub ((analyticAt_id.mul hWa.deriv).div_const)).add
        ((analyticAt_id.pow (n+2)).mul hKa)
  apply continuousAt_eventuallyEq_of_punctured _ _
    (weightedExteriorAtDegree_analytic _ _ g H hga hHa 0 h0).continuousAt hright.continuousAt
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (isOpen_ball.mem_nhds h0),
    hV.filter_mono nhdsWithin_le_nhds,hK₁.filter_mono nhdsWithin_le_nhds,
    ((hHa 0 h0).continuousAt.eventually_ne hHne).filter_mono nhdsWithin_le_nhds]
    with t ht0 ht hVt hK₁t hHt
  have htne : t≠0 := by simpa using ht0
  rw [exterior_transport_identity p B hn m hB g H hga hHa hH t ht htne hHt,
    hVt,hK₁t,←hH t ht]
  change (H t^2/(n:ℂ)-t^(n+2)*V t)/H t^2*D t+
    ((((n:ℂ)+1)/(2*n))*H t-t*deriv H t/n+t^(n+2)*K₁ t)*W t/H t = _
  dsimp only [K,D]
  have hnc : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr (by dsimp [n]; omega)
  field_simp [hnc,hHt]
  ring
end EHP
end
end
section
noncomputable section
open Polynomial Complex Filter Metric Set
open scoped Topology
namespace EHP
theorem weightedExteriorAtDegree_raise_coefficient (B:ℂ[X]) (m n:ℕ)
    (hB:B.natDegree≤m) (g H:ℂ→ℂ) (hg0:g 0=1) (hH0:H 0=1)
    (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1)) :
    iteratedDeriv n (weightedExteriorAtDegree B (n+m) g H) 0/(n.factorial:ℂ)=
      B.coeff m := by
  rw [←analyticTaylorSeries_coeff,weightedExteriorAtDegree_raise B m n hB g H,
    analyticTaylorSeries_mul (fun t:ℂ=>t^n) (weightedExteriorAtDegree B m g H)
      (analyticAt_id.pow n)
      (weightedExteriorAtDegree_analytic B m g H hga hHa 0 (mem_ball_self zero_lt_one)),
    analyticTaylorSeries_pow (fun t:ℂ=>t) analyticAt_id n,analyticTaylorSeries_id,
    PowerSeries.coeff_X_pow_mul']
  simp only [le_refl,ite_true,Nat.sub_self,analyticTaylorSeries_coeff_zero,
    weightedExteriorAtDegree_zero B m g H hg0 hH0]
theorem exterior_transport_coefficient (p B:ℂ[X]) (hn:2≤p.natDegree)
    (m:ℕ) (hB:B.natDegree≤m) (g H:ℂ→ℂ)
    (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg:∀ t∈ball (0:ℂ) 1,bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0:H 0=1) (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t) :
    iteratedDeriv p.natDegree
      (weightedExteriorAtDegree (sourceSqrtTransport (deformationQuotient p) B)
        (p.natDegree+m) g H) 0/(p.natDegree.factorial:ℂ)=
      ((m:ℂ)/p.natDegree+((p.natDegree:ℂ)+1)/(2*p.natDegree)-1)*
      (iteratedDeriv p.natDegree (weightedExteriorAtDegree B m g H) 0/
        (p.natDegree.factorial:ℂ)) := by
  obtain ⟨K,hKa,he⟩ := exterior_transport_remainder p B hn m hB g H hga hg hH0 hHa hH
  let W := weightedExteriorAtDegree B m g H
  let n := p.natDegree
  have hWa := weightedExteriorAtDegree_analytic B m g H hga hHa 0 (mem_ball_self zero_lt_one)
  have hmain : AnalyticAt ℂ (fun t=>
      ((m:ℂ)/n+((n:ℂ)+1)/(2*n))*W t-t*deriv W t/n) 0 := by
    simpa only [Pi.sub_apply,Pi.mul_apply,Pi.div_apply,id_eq] using!
      (analyticAt_const.mul hWa).sub ((analyticAt_id.mul hWa.deriv).div_const)
  have hc := coefficient_of_analytic_power_remainder n (n+2) (by omega)
    _ _ K hmain hKa he
  have hleft : AnalyticAt ℂ (fun t=>((m:ℂ)/n+((n:ℂ)+1)/(2*n))*W t) 0 :=
    analyticAt_const.mul hWa
  rw [hc,iteratedDeriv_fun_sub hleft.contDiffAt
    (show AnalyticAt ℂ (fun t=>t*deriv W t/n) 0 from
      (analyticAt_id.mul hWa.deriv).div_const).contDiffAt,
    iteratedDeriv_const_mul_field,iteratedDeriv_div_const,
    iteratedDeriv_id_mul_deriv_zero n W hWa]
  have hn0 : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr (by dsimp [n]; omega)
  change _=(((m:ℂ)/n+((n:ℂ)+1)/(2*n)-1)*
    (iteratedDeriv n W 0/(n.factorial:ℂ)))
  field_simp [hn0]
  ring
end EHP
end
end
section
noncomputable section
open Polynomial Complex Filter Metric Set
open scoped Topology
namespace EHP
theorem sourceSqrtJet_exterior_selected_coefficient
    (p:ℂ[X]) (hn:2≤p.natDegree) (Q:ℂ→ℂ[X]) (hQ0:Q 0=deformationQuotient p)
    (U:Set ℂ) (hU:IsOpen U) (h0:0∈U)
    (hdeg:∀ t∈U,(Q t).natDegree≤p.natDegree+1)
    (hlead:∀ t∈U,(Q t).coeff (p.natDegree+1)=(p.natDegree:ℂ)⁻¹)
    (g H:ℂ→ℂ) (hg0:g 0=1)
    (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg:∀ t∈ball (0:ℂ) 1,bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0:H 0=1) (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t) (k:ℕ) :
    iteratedDeriv p.natDegree
      (weightedExteriorAtDegree (sourceSqrtJet p.natDegree Q k 0) (p.natDegree*k) g H) 0 /
        (p.natDegree.factorial:ℂ)=
      (ascPochhammer ℂ k).eval (-((1-(p.natDegree:ℂ)⁻¹)/2))*
        (iteratedDeriv p.natDegree H 0/(p.natDegree.factorial:ℂ)) := by
  have hn0 : 0<p.natDegree := by omega
  have hz : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  induction k with
  | zero =>
    have he : weightedExteriorAtDegree (1:ℂ[X]) 0 g H=H := by
      funext t
      simp [weightedExteriorAtDegree]
    simp only [sourceSqrtJet,Nat.mul_zero,he,ascPochhammer_zero,eval_one,one_mul]
  | succ k ih =>
    let n := p.natDegree
    let B := sourceSqrtJet n Q k 0
    let D := polynomialFamilyDeriv (n*k) (sourceSqrtJet n Q k) 0
    have hB : B.natDegree≤n*k := sourceSqrtJet_natDegree n Q U hdeg k 0 h0
    have hD : D.natDegree≤n*k := polynomialFamilyDeriv_natDegree (n*k) _ 0
    have hDzero : D.coeff (n*k)=0 := by
      rw [polynomialFamilyDeriv_coeff]
      simp only [le_refl,ite_true]
      have he : (fun t=>(sourceSqrtJet n Q k t).coeff (n*k)) =ᶠ[𝓝 (0:ℂ)]
          (fun _=>(ascPochhammer ℂ k).eval (((n:ℂ)+1)/(2*n))) := by
        filter_upwards [hU.mem_nhds h0] with t ht
        exact sourceSqrtJet_top_coeff n hn0 Q U hdeg hlead k t ht
      exact he.deriv_eq.trans (deriv_const _ _)
    have hshift := weightedExteriorAtDegree_raise_coefficient D (n*k) n hD g H hg0 hH0 hga hHa
    rw [hDzero] at hshift
    have ht := exterior_transport_coefficient p B hn (n*k) hB g H hga hg hH0 hHa hH
    change _=(_ * (iteratedDeriv n (weightedExteriorAtDegree B (n*k) g H) 0 /
      (n.factorial:ℂ))) at ht
    change iteratedDeriv n
      (weightedExteriorAtDegree (D+sourceSqrtTransport (Q 0) B) (n*(k+1)) g H) 0 /
        (n.factorial:ℂ)=_
    rw [hQ0,show n*(k+1)=n+n*k by ring,weightedExteriorAtDegree_add,
      iteratedDeriv_fun_add
        (weightedExteriorAtDegree_analytic D (n+n*k) g H hga hHa 0 hz).contDiffAt
        (weightedExteriorAtDegree_analytic _ (n+n*k) g H hga hHa 0 hz).contDiffAt, add_div,hshift,zero_add,ht,ih,ascPochhammer_succ_eval]
    have hfactor : ((n*k:ℕ):ℂ)/n+((n:ℂ)+1)/(2*n)-1=
        -((1-(n:ℂ)⁻¹)/2)+k := by
      have hnc : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn0.ne'
      push_cast
      field_simp [hnc]
      ring
    rw [hfactor]
    ring
theorem sourceSqrtCoefficient_exterior_selected_coefficient
    (p:ℂ[X]) (hn:2≤p.natDegree) (Q:ℂ→ℂ[X]) (hQ0:Q 0=deformationQuotient p)
    (U:Set ℂ) (hU:IsOpen U) (h0:0∈U)
    (hdeg:∀ t∈U,(Q t).natDegree≤p.natDegree+1)
    (hlead:∀ t∈U,(Q t).coeff (p.natDegree+1)=(p.natDegree:ℂ)⁻¹)
    (g H:ℂ→ℂ) (hg0:g 0=1)
    (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg:∀ t∈ball (0:ℂ) 1,bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0:H 0=1) (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t) (k:ℕ) :
    iteratedDeriv p.natDegree
      (weightedExteriorFunction (sourceSqrtCoefficient p.natDegree Q k) g H) 0 /
        (p.natDegree.factorial:ℂ)=
      ((ascPochhammer ℂ k).eval (-((1-(p.natDegree:ℂ)⁻¹)/2))/(k.factorial:ℂ))*
        (iteratedDeriv p.natDegree H 0/(p.natDegree.factorial:ℂ)) := by
  rw [←weightedExteriorAtDegree_eq,sourceSqrtCoefficient_natDegree p.natDegree
    (by omega) Q U h0 hdeg hlead k,sourceSqrtCoefficient,weightedExteriorAtDegree_C_mul,
    iteratedDeriv_const_mul_field]
  have he := sourceSqrtJet_exterior_selected_coefficient p hn Q hQ0 U hU h0 hdeg hlead
    g H hg0 hga hg hH0 hHa hH k
  rw [mul_div_assoc,he]
  ring
end EHP
end
end
section
noncomputable section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal BigOperators
namespace EHP
theorem weighted_exterior_finset_coefficients
    (p B:ℂ[X]) (hp:p.Monic) (hn:0<p.natDegree)
    (hcv:∀ ζ,IsCriticalPoint p ζ → ‖p.eval ζ‖≤1)
    (g H:ℂ→ℂ) (hg0:g 0=1) (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg:∀ t∈ball (0:ℂ) 1,bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t) (s:Finset ℕ) :
    (∑ j∈s,2*Real.pi*‖iteratedDeriv j (weightedExteriorFunction B g H) 0 /
        (j.factorial:ℂ)‖^2) ≤
    (∫⁻ z in lemniscate p, ENNReal.ofReal (‖B.eval z‖^2) ∂(μH[1]:Measure ℂ)).toReal := by
  have hs := weighted_exterior_parseval p B hp hn hcv g hg0 hga hg H hHa hH
  have hh := sum_le_tsum (f:=fun j:ℕ=>ENNReal.ofReal
    (2*Real.pi*‖iteratedDeriv j (weightedExteriorFunction B g H) 0/(j.factorial:ℂ)‖^2)) s
  rw [←hs,←ENNReal.ofReal_sum_of_nonneg (fun j hj=>by positivity)] at hh
  have hr := ENNReal.toReal_mono (polynomial_weighted_length_lt_top p B hn).ne hh
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun j hj=>by positivity))] at hr
def selectedSourceCoefficient (n k:ℕ) : ℝ :=
  pochhammerCoefficient (-((1-(n:ℝ)⁻¹)/2)) k
theorem selectedSourceCoefficient_ofReal (n k:ℕ) :
    ((ascPochhammer ℂ k).eval (-((1-(n:ℂ)⁻¹)/2)))/(k.factorial:ℂ)=
      (selectedSourceCoefficient n k:ℂ) := by
  have he : -((1-(n:ℂ)⁻¹)/2)=((-((1-(n:ℝ)⁻¹)/2):ℝ):ℂ) := by push_cast; rfl
  rw [he,ascPochhammer_complex_ofReal]
  simp only [selectedSourceCoefficient,pochhammerCoefficient,ofReal_div,ofReal_natCast]
theorem sourceCoefficientExcess_selected_bound
    (p:ℂ[X]) (hp:p.Monic) (hn:2≤p.natDegree)
    (hcv:∀ ζ,IsCriticalPoint p ζ → ‖p.eval ζ‖≤1)
    (Q:ℂ→ℂ[X]) (hQ0:Q 0=deformationQuotient p)
    (U:Set ℂ) (hU:IsOpen U) (h0:0∈U)
    (hdeg:∀ t∈U,(Q t).natDegree≤p.natDegree+1)
    (hlead:∀ t∈U,(Q t).coeff (p.natDegree+1)=(p.natDegree:ℂ)⁻¹)
    (g H:ℂ→ℂ) (hg0:g 0=1)
    (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg:∀ t∈ball (0:ℂ) 1,bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0:H 0=1) (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t) (k:ℕ) (_hk:1≤k) :
    2*Real.pi*selectedSourceCoefficient p.natDegree k^2*
      ‖iteratedDeriv p.natDegree H 0/(p.natDegree.factorial:ℂ)‖^2 ≤
      sourceCoefficientExcess p p.natDegree Q k := by
  have hn0 : 0<p.natDegree := by omega
  let B := sourceSqrtCoefficient p.natDegree Q k
  have hs := weighted_exterior_finset_coefficients p B hp hn0 hcv g H hg0 hga hg hHa hH
    ({0,p.natDegree}:Finset ℕ)
  simp only [Finset.sum_insert (show (0:ℕ)∉({p.natDegree}:Finset ℕ) by simp; omega),
    Finset.sum_singleton,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one,
    weightedExteriorFunction_zero B g H hg0 hH0] at hs
  dsimp only [B] at hs
  rw [sourceSqrtCoefficient_leadingCoeff p.natDegree hn0 Q U h0 hdeg hlead k,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,
    sourceSqrtCoefficient_exterior_selected_coefficient p hn Q hQ0 U hU h0 hdeg hlead
      g H hg0 hga hg hH0 hHa hH k,selectedSourceCoefficient_ofReal,
    norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hs
  rw [sourceCoefficientExcess]
  nlinarith
theorem sourceCoefficientExcess_selected_sum_bound
    (p:ℂ[X]) (hp:p.Monic) (hn:2≤p.natDegree)
    (hcv:∀ ζ,IsCriticalPoint p ζ → ‖p.eval ζ‖≤1)
    (Q:ℂ→ℂ[X]) (hQ0:Q 0=deformationQuotient p)
    (U:Set ℂ) (hU:IsOpen U) (h0:0∈U)
    (hdeg:∀ t∈U,(Q t).natDegree≤p.natDegree+1)
    (hlead:∀ t∈U,(Q t).coeff (p.natDegree+1)=(p.natDegree:ℂ)⁻¹)
    (g H:ℂ→ℂ) (hg0:g 0=1)
    (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg:∀ t∈ball (0:ℂ) 1,bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0:H 0=1) (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t) :
    (∑' k:ℕ,ENNReal.ofReal (2*Real.pi*selectedSourceCoefficient p.natDegree (k+1)^2*
      ‖iteratedDeriv p.natDegree H 0/(p.natDegree.factorial:ℂ)‖^2)) ≤
    ∑' k:ℕ,ENNReal.ofReal (sourceCoefficientExcess p p.natDegree Q (k+1)) := by
  apply tsum_le_tsum
  intro k
  exact ENNReal.ofReal_le_ofReal (sourceCoefficientExcess_selected_bound p hp hn hcv Q hQ0
    U hU h0 hdeg hlead g H hg0 hga hg hH0 hHa hH (k+1) (by omega))
end EHP
end
end
section
noncomputable section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal BigOperators
namespace EHP
theorem sourceCoefficientExcess_second_bound
    (p:ℂ[X]) (hp:p.Monic) (hn:2≤p.natDegree)
    (hcv:∀ ζ,IsCriticalPoint p ζ → ‖p.eval ζ‖≤1)
    (Q:ℂ→ℂ[X]) (hQ0:Q 0=deformationQuotient p)
    (U:Set ℂ) (hU:IsOpen U) (h0:0∈U)
    (hdeg:∀ t∈U,(Q t).natDegree≤p.natDegree+1)
    (hlead:∀ t∈U,(Q t).coeff (p.natDegree+1)=(p.natDegree:ℂ)⁻¹)
    (g H:ℂ→ℂ) (hg0:g 0=1)
    (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg:∀ t∈ball (0:ℂ) 1,bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0:H 0=1) (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t) :
    2*Real.pi*selectedSourceCoefficient p.natDegree 2^2*
      ‖iteratedDeriv p.natDegree H 0/(p.natDegree.factorial:ℂ)‖^2 +
    2*Real.pi*‖iteratedDeriv (2*p.natDegree)
      (weightedExteriorFunction (sourceSqrtCoefficient p.natDegree Q 2) g H) 0 /
        ((2*p.natDegree).factorial:ℂ)‖^2 ≤
      sourceCoefficientExcess p p.natDegree Q 2 := by
  have hn0 : 0<p.natDegree := by omega
  let B := sourceSqrtCoefficient p.natDegree Q 2
  have hs := weighted_exterior_finset_coefficients p B hp hn0 hcv g H hg0 hga hg hHa hH
    ({0,p.natDegree,2*p.natDegree}:Finset ℕ)
  have h₀ : (0:ℕ)∉({p.natDegree,2*p.natDegree}:Finset ℕ) := by simp; omega
  have h₁ : p.natDegree∉({2*p.natDegree}:Finset ℕ) := by simp; omega
  simp only [Finset.sum_insert h₀,Finset.sum_insert h₁,Finset.sum_singleton,
    iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one,
    weightedExteriorFunction_zero B g H hg0 hH0] at hs
  dsimp only [B] at hs
  rw [sourceSqrtCoefficient_leadingCoeff p.natDegree hn0 Q U h0 hdeg hlead 2,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,
    sourceSqrtCoefficient_exterior_selected_coefficient p hn Q hQ0 U hU h0 hdeg hlead
      g H hg0 hga hg hH0 hHa hH 2,selectedSourceCoefficient_ofReal,
    norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hs
  rw [sourceCoefficientExcess]
  nlinarith
end EHP
end
end
section
noncomputable section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal BigOperators
namespace EHP
theorem ennreal_series_with_two_improvements (a e:ℕ→ℝ≥0∞) (v w:ℝ≥0∞)
    (h:∀ k,a k≤e k) (hv:a 0+v≤e 0) (hw:a 1+w≤e 1) :
    (∑' k,a k)+v+w≤∑' k,e k := by
  have hh : ∀ k,a k+(if k=0 then v else 0)+(if k=1 then w else 0)≤e k := by
    intro k
    by_cases hk0:k=0
    · subst k; simpa using hv
    by_cases hk1:k=1
    · subst k; simpa using hw
    simpa [hk0,hk1] using h k
  have hs := tsum_le_tsum hh
  simpa only [tsum_add,tsum_ite_eq] using hs
theorem stationary_selected_sum_bound
    (p:ℂ[X]) (hp:p.Monic) (hn:2≤p.natDegree) (hc:IsCentered p)
    (hm:∀ q:ℂ[X],q.Monic → q.natDegree=p.natDegree → length q≤length p)
    (Q:ℂ→ℂ[X]) (hQ0:Q 0=deformationQuotient p)
    (U:Set ℂ) (hU:IsOpen U) (h0:0∈U)
    (hdeg:∀ t∈U,(Q t).natDegree≤p.natDegree+1)
    (hlead:∀ t∈U,(Q t).coeff (p.natDegree+1)=(p.natDegree:ℂ)⁻¹)
    (g H:ℂ→ℂ) (hg0:g 0=1)
    (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg:∀ t∈ball (0:ℂ) 1,bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0:H 0=1) (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t)
    (E:ℝ) (hE:0<E) (hupper:(length p).toReal≤2*Real.pi*(1+E)) :
    (∑' k:ℕ,ENNReal.ofReal (2*Real.pi*selectedSourceCoefficient p.natDegree (k+1)^2*
      ‖iteratedDeriv p.natDegree H 0/(p.natDegree.factorial:ℂ)‖^2)) +
    ENNReal.ofReal (2*Real.pi/E*((1-(p.natDegree:ℝ)⁻¹)/2)^2*
      ‖iteratedDeriv p.natDegree H 0/(p.natDegree.factorial:ℂ)‖^2) +
    ENNReal.ofReal (2*Real.pi*‖iteratedDeriv (2*p.natDegree)
      (weightedExteriorFunction (sourceSqrtCoefficient p.natDegree Q 2) g H) 0 /
        ((2*p.natDegree).factorial:ℂ)‖^2) ≤
    ∑' k:ℕ,ENNReal.ofReal (sourceCoefficientExcess p p.natDegree Q (k+1)) := by
  have hunit := critical_values_on_unit_circle_of_maximal p.natDegree hn p hp rfl hm
  have hcv (ζ:ℂ) (hζ:IsCriticalPoint p ζ) : ‖p.eval ζ‖≤1 :=
    (hunit _ ⟨ζ,hζ,rfl⟩).le
  apply ennreal_series_with_two_improvements
  · intro k
    exact ENNReal.ofReal_le_ofReal (sourceCoefficientExcess_selected_bound p hp hn hcv Q hQ0
      U hU h0 hdeg hlead g H hg0 hga hg hH0 hHa hH (k+1) (by omega))
  · have hs := maximizer_first_exterior_coefficient_energy p hp hn hc hm
      g H hg0 hga hg hH0 hHa hH E hE hupper
    have he : sourceCoefficientExcess p p.natDegree Q 1=
        sourceCoefficientExcess p p.natDegree (fun _=>deformationQuotient p) 1 :=
      sourceCoefficientExcess_one_congr p p.natDegree Q _ hQ0
    have hcoeff : selectedSourceCoefficient p.natDegree 1^2=((1-(p.natDegree:ℝ)⁻¹)/2)^2 := by
      simp [selectedSourceCoefficient,pochhammerCoefficient]
    simp only [Nat.zero_add,hcoeff,he]
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = 2*Real.pi*(1+1/E)*((1-(p.natDegree:ℝ)⁻¹)/2)^2*
          ‖iteratedDeriv p.natDegree H 0/(p.natDegree.factorial:ℂ)‖^2 := by ring
      _ ≤ _ := hs
  · have hs := sourceCoefficientExcess_second_bound p hp hn hcv Q hQ0 U hU h0 hdeg hlead
      g H hg0 hga hg hH0 hHa hH
    simp only [Nat.reduceAdd]
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hs
end EHP
end
end
section
noncomputable section
open Polynomial Complex Metric Set MeasureTheory
open scoped ENNReal BigOperators Topology
namespace EHP
def selectedCircleWeight (n J : ℕ) (T : ℝ) : ℝ :=
  (∑ k ∈ Finset.range J, selectedSourceCoefficient n (k+1)^2) +
    ((1-(n:ℝ)⁻¹)/2)^2/T
theorem selectedCircleWeight_nonneg (n J : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ selectedCircleWeight n J T := add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (div_nonneg (sq_nonneg _) hT)
theorem collinear_selected_circle_mass_with_second (n : ℕ) (hn : 2 ≤ n) (J : ℕ)
    (L : ℝ) (hL : 0 ≤ L) (hline : CollinearLineBound n L)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ length p)
    (hpos : 0 < diam (criticalValues p)) (m : ℝ) (hm₀ : 0≤m)
    (hpair : PairMeanLowerAt n (diam (criticalValues p)) m)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t ∈ ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t ∈ ball (0:ℂ) 1, H t^2 = exteriorJacobian g t)
    (T : ℝ) (hT : 0 < T) (hlen : (length p).toReal ≤ 2*Real.pi*(1+T))
    (v : ℝ) (hv : 0≤v)
    (hsecond : ∀ F : ℂ → ℂ[X], F 0=p →
      (∀ t∈ball (0:ℂ) 1, (F t).Monic ∧ (F t).natDegree=n ∧ IsCentered (F t)) →
      (∀ j t, t∈ball (0:ℂ) 1 → HasDerivAt (fun u => (F u).coeff j)
        ((deformationRemainder (F t)).coeff j) t) →
      v ≤ ‖iteratedDeriv (2*n) (weightedExteriorFunction
        (sourceSqrtCoefficient n (fun t => deformationQuotient (F t)) 2) g H) 0 /
          ((2*n).factorial:ℂ)‖) :
    (length p).toReal + (2*Real.pi*selectedCircleWeight n J T*
      ‖iteratedDeriv n H 0/(n.factorial:ℂ)‖^2 + 2*Real.pi*v^2) +
      L*(diam (criticalValues p)/2)^(n:ℝ)⁻¹*m ≤
        mobiusUniversalBound n := by
  subst n
  let n := p.natDegree
  have hnp : 0 < p.natDegree := by omega
  have hunit := critical_values_on_unit_circle_of_maximal p.natDegree hn p hp rfl hm
  have hcv (ζ : ℂ) (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖ = 1 := hunit _ ⟨ζ,hζ,rfl⟩
  obtain ⟨F,hF0,hF,hder⟩ := exists_global_mobius_polynomial_flow n hn p hp rfl hc
    (fun ζ hζ => (hcv ζ hζ).le)
  have hcvF : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1 := by
    simpa only [hF0] using hcv
  let U := ball (0:ℂ) 1
  let Q := fun t => deformationQuotient (F t)
  have hbase (t : ℂ) (ht : t ∈ U) : (F t).Monic ∧ (F t).natDegree = n :=
    ⟨(hF t ht).1,(hF t ht).2.1⟩
  have hstat := stationary_selected_sum_bound p hp hn hc hm Q (by simp [Q,hF0])
    U isOpen_ball (mem_ball_self zero_lt_one)
    (fun t ht => (deformationQuotient_family_degree n hnp F U hbase t ht).le)
    (deformationQuotient_family_top_coeff n hnp F U hbase) g H hg0 hga hg hH0 hHa hH T hT hlen
  let s := ‖iteratedDeriv n H 0/(n.factorial:ℂ)‖^2
  let a := fun k : ℕ => 2*Real.pi*selectedSourceCoefficient n (k+1)^2*s
  have hs : 0 ≤ s := sq_nonneg _
  have ha (k : ℕ) : 0 ≤ a k := by dsimp [a]; positivity
  have htrunc := sum_le_tsum (f:=fun k : ℕ => ENNReal.ofReal (a k)) (Finset.range J)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => ha k)] at htrunc
  have hident : 2*Real.pi*selectedCircleWeight n J T*s =
      (∑ k ∈ Finset.range J, a k) + 2*Real.pi/T*((1-(n:ℝ)⁻¹)/2)^2*s := by
    simp only [selectedCircleWeight,a,← Finset.sum_mul,← Finset.mul_sum]
    ring
  have hcpos := selectedCircleWeight_nonneg n J hT.le
  have hsecond' := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hv (hsecond F hF0 hF hder) 2) Real.two_pi_pos.le
  have hcoeff : ENNReal.ofReal (2*Real.pi*selectedCircleWeight n J T*s + 2*Real.pi*v^2) ≤
      ∑' k : ℕ, ENNReal.ofReal (sourceCoefficientExcess p n Q (k+1)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),hident, ENNReal.ofReal_add (Finset.sum_nonneg (fun k _ => ha k)) (by positivity)]
    exact (add_le_add (add_le_add htrunc le_rfl) (ENNReal.ofReal_le_ofReal hsecond')).trans hstat
  have hposF : 0 < diam (criticalValues (F 0)) := by simpa only [hF0] using hpos
  have hmean := mean_collinear_boundary_deficit_of_pair_bound n hn L hL hline F hF hder hcvF hposF m (by simpa only [hF0] using hpair)
  dsimp only at hmean
  rw [hF0] at hmean
  have hmass := mobius_boundary_mass_bound n hn F hF hder hcvF
  rw [hF0] at hmass
  have total := ((add_le_add (add_le_add (le_refl (length p)) hcoeff) hmean).trans hmass)
  have hfin := (length_lt_top p hnp).ne
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top total
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hL (Real.rpow_nonneg (half_pos hpos).le _))
      hm₀),
    ENNReal.toReal_ofReal (mobiusUniversalBound_nonneg n hn)] at hr
  exact hr
theorem collinear_selected_circle_mass_of_pair_bound (n : ℕ) (hn : 2 ≤ n) (J : ℕ)
    (L : ℝ) (hL : 0 ≤ L) (hline : CollinearLineBound n L)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ length p)
    (hpos : 0 < diam (criticalValues p)) (m : ℝ) (hm₀ : 0≤m)
    (hpair : PairMeanLowerAt n (diam (criticalValues p)) m)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t ∈ ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t ∈ ball (0:ℂ) 1, H t^2 = exteriorJacobian g t)
    (T : ℝ) (hT : 0 < T) (hlen : (length p).toReal ≤ 2*Real.pi*(1+T)) :
    (length p).toReal + 2*Real.pi*selectedCircleWeight n J T*
      ‖iteratedDeriv n H 0/(n.factorial:ℂ)‖^2 +
      L*(diam (criticalValues p)/2)^(n:ℝ)⁻¹*m ≤
        mobiusUniversalBound n := by
  have h := collinear_selected_circle_mass_with_second n hn J L hL hline p hp hd hc hm hpos m
    hm₀ hpair g H hg0 hga hg hH0 hHa hH T hT hlen 0 le_rfl
    (fun _ _ _ _ => norm_nonneg _)
  simpa only [zero_pow (by decide : 2≠0),mul_zero,add_zero] using h
theorem collinear_selected_circle_mass_with_chord (n : ℕ) (hn : 2 ≤ n) (J : ℕ)
    (L : ℝ) (hL : 0 ≤ L) (hline : CollinearLineBound n L)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ length p)
    (hpos : 0 < diam (criticalValues p))
    (g H : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t ∈ ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t ∈ ball (0:ℂ) 1, H t^2 = exteriorJacobian g t)
    (T : ℝ) (hT : 0 < T) (hlen : (length p).toReal ≤ 2*Real.pi*(1+T)) :
    (length p).toReal + 2*Real.pi*selectedCircleWeight n J T*
      ‖iteratedDeriv n H 0/(n.factorial:ℂ)‖^2 +
      L*(diam (criticalValues p)/2)^(n:ℝ)⁻¹*chordMeanFactor n (diam (criticalValues p)/2) ≤
        mobiusUniversalBound n := by
  have hu := critical_values_on_unit_circle_of_maximal n hn p hp hd hm
  have hfac := one_le_chordMeanFactor n (half_pos hpos).le
    (half_diam_unit_criticalValues_le_one p (fun ζ hζ => hu _ ⟨ζ,hζ,rfl⟩))
  exact collinear_selected_circle_mass_of_pair_bound n hn J L hL hline p hp hd hc hm hpos _
    (zero_le_one.trans hfac) (pairMeanLowerAt_first n _) g H hg0 hga hg hH0 hHa hH T hT hlen
theorem collinear_selected_circle_mass (n : ℕ) (hn : 2 ≤ n) (J : ℕ)
    (L : ℝ) (hL : 0 ≤ L) (hline : CollinearLineBound n L)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ length p)
    (hpos : 0 < diam (criticalValues p))
    (g H : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t ∈ ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t ∈ ball (0:ℂ) 1, H t^2 = exteriorJacobian g t)
    (T : ℝ) (hT : 0 < T) (hlen : (length p).toReal ≤ 2*Real.pi*(1+T)) :
    (length p).toReal + 2*Real.pi*selectedCircleWeight n J T*
      ‖iteratedDeriv n H 0/(n.factorial:ℂ)‖^2 +
      L*(diam (criticalValues p)/2)^(n:ℝ)⁻¹ ≤ mobiusUniversalBound n := by
  have hu := critical_values_on_unit_circle_of_maximal n hn p hp hd hm
  have hfac := one_le_chordMeanFactor n (half_pos hpos).le
    (half_diam_unit_criticalValues_le_one p (fun ζ hζ => hu _ ⟨ζ,hζ,rfl⟩))
  have hdrop := le_mul_of_one_le_right
    (mul_nonneg hL (Real.rpow_nonneg (half_pos hpos).le (n:ℝ)⁻¹)) hfac
  exact (add_le_add le_rfl hdrop).trans
    (collinear_selected_circle_mass_with_chord n hn J L hL hline p hp hd hc hm hpos
      g H hg0 hga hg hH0 hHa hH T hT hlen)
end EHP
end
end
