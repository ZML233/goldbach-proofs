import Conjectures.Erdos.P114.M0589
import Conjectures.Erdos.P114.M0130
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.Prod
import Conjectures.Erdos.P114.M0608
import Conjectures.Erdos.P114.M0058
section
noncomputable section
open Polynomial Complex Real MeasureTheory Set Metric
open scoped Topology ComplexConjugate
namespace EHP
theorem polynomialExteriorMode_continuous (p : ℂ[X]) (k q : ℕ) :
    ContinuousOn (polynomialExteriorMode p k q)
      {z : ℂ | p.eval z≠0 ∧ p.derivative.eval z≠0} := by
  let S := {z : ℂ | p.eval z≠0 ∧ p.derivative.eval z≠0}
  let V := fun z : ℂ => p.derivative.eval z/p.eval z
  let f := fun z : ℂ => (‖V z‖ : ℂ)*((V z/conj (V z))^k/(p.eval z/conj (p.eval z)))^q
  have hf : ContinuousOn f S := by
    intro z hz
    have hv0 : V z≠0 := div_ne_zero hz.2 hz.1
    have hvc0 : conj (V z)≠0 := (map_ne_zero (starRingEnd ℂ)).mpr hv0
    have hpc0 : conj (p.eval z)≠0 := (map_ne_zero (starRingEnd ℂ)).mpr hz.1
    have hv : ContinuousAt V z := p.derivative.continuous.continuousAt.div p.continuous.continuousAt hz.1
    have hvc : ContinuousAt (fun z => conj (V z)) z := Complex.continuous_conj.continuousAt.comp hv
    have hpc : ContinuousAt (fun z => conj (p.eval z)) z := Complex.continuous_conj.continuousAt.comp p.continuous.continuousAt
    have hp : ContinuousAt p.eval z := p.continuous.continuousAt
    have hden : p.eval z / conj (p.eval z) ≠ 0 := div_ne_zero hz.1 hpc0
    have hratio := ((hv.div hvc hvc0).pow k).div (hp.div hpc hpc0) hden
    have hprod := (Complex.continuous_ofReal.continuousAt.comp hv.norm).mul (hratio.pow q)
    exact hprod.continuousWithinAt
  apply hf.congr
  intro z hz
  unfold polynomialExteriorMode
  rw [exp_phase_difference _ _ (div_ne_zero hz.2 hz.1) hz.1 k q]
theorem polynomial_exterior_nonzero (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (z : ℂ) (hz : 1 < ‖z‖) : p.eval z≠0 ∧ p.derivative.eval z≠0 := by
  have hz0 : z≠0 := norm_ne_zero_iff.mp (by linarith : ‖z‖≠0)
  have ht : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  have hB := rootProduct_ne_zero ξ hunit z⁻¹ ht
  have hA := rootResolvent_ne_zero hn ξ hunit z⁻¹ ht
  have hm : (p.natDegree:ℂ)≠0 := by exact_mod_cast hn.ne'
  have hP : p.eval z≠0 := by
    rw [rootProduct_polynomial_identity p hp ξ hξ z hz0]
    exact mul_ne_zero (pow_ne_zero _ hz0) hB
  refine ⟨hP,?_⟩
  have hV : p.derivative.eval z/p.eval z≠0 := by
    rw [rootResolvent_logDerivative p hp hn ξ hξ hunit z hz]
    exact div_ne_zero (mul_ne_zero hm hA) hz0
  intro he
  exact hV (by rw [he,zero_div])
theorem polynomialExteriorMode_average_continuous (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (k q : ℕ) : ContinuousOn (circleAverage (polynomialExteriorMode p k q) 0) (Ioi 1) := by
  apply ContinuousOn.circleAverage
  · apply (polynomialExteriorMode_continuous p k q).mono
    intro z hz
    exact polynomial_exterior_nonzero p hp hn ξ hξ hunit z (by
      change 1 < ‖z-0‖ at hz
      simpa only [sub_zero] using! hz)
  · intro r hr
    exact le_trans zero_le_one hr.le
end EHP
end
end
section
noncomputable section
open Real MeasureTheory Set Filter
namespace EHP
theorem sampled_cosine_coefficient_nonneg (k q : ℕ) (hk : 0 < k) :
    0 ≤ 4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)) := by
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hq0 : 0 ≤ (q:ℝ) := by positivity
  have hk2 : 1 ≤ (k:ℝ)^2 := by nlinarith
  have hq2 : 1 ≤ ((q:ℝ)+1)^2 := by nlinarith
  have hd : 0 < 4*(k:ℝ)^2*((q:ℝ)+1)^2-1 := by nlinarith
  positivity
theorem exterior_mode_weight_le (n q : ℕ) (hn : 0 < n) :
    (95/117:ℝ)^(n*(q+1))/(2*(n*(q+1):ℕ)-1) ≤
      (95/117:ℝ)^n/(2*(n:ℝ)-1) := by
  have hN : n ≤ n*(q+1) := by rw [Nat.mul_succ]; omega
  have hnR : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hNR : (n:ℝ) ≤ (n*(q+1):ℕ) := by exact_mod_cast hN
  exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one (by norm_num) (by norm_num) hN)
    (by linarith) (by linarith)
theorem exterior_mode_weighted_series_bound (k n : ℕ) (hk : 0 < k) (hn : 0 < n)
    (m : ℝ) (hm : 0 ≤ m) :
    Summable (fun q : ℕ => (4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)))*
      (8*Real.pi*m*(95/117:ℝ)^(n*(q+1))/(2*(n*(q+1):ℕ)-1))) ∧
    (∑' q : ℕ, (4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)))*
      (8*Real.pi*m*(95/117:ℝ)^(n*(q+1))/(2*(n*(q+1):ℕ)-1))) ≤
      8*Real.pi*m*(2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/
        ((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))))*(95/117:ℝ)^n/(2*(n:ℝ)-1) := by
  let a := fun q : ℕ => 4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1))
  let f := fun q : ℕ => a q*(8*Real.pi*m*(95/117:ℝ)^(n*(q+1))/(2*(n*(q+1):ℕ)-1))
  let C := 8*Real.pi*m*(95/117:ℝ)^n/(2*(n:ℝ)-1)
  have ha : ∀ q, 0 ≤ a q := fun q => sampled_cosine_coefficient_nonneg k q hk
  have has := sampledSine_cosine_coefficient_sum k hk
  have hsum := has.summable.mul_right C
  have hf0 : ∀ q, 0 ≤ f q := by
    intro q
    have hN : 1 ≤ (n*(q+1):ℕ) := Nat.mul_pos hn (by omega)
    have hNR : 1 ≤ ((n*(q+1):ℕ):ℝ) := by exact_mod_cast hN
    have hd : 0 < 2*((n*(q+1):ℕ):ℝ)-1 := by linarith
    dsimp [f]
    exact mul_nonneg (ha q) (by positivity)
  have hbound : ∀ q, f q ≤ a q*C := by
    intro q
    apply mul_le_mul_of_nonneg_left _ (ha q)
    have he := mul_le_mul_of_nonneg_left (exterior_mode_weight_le n q hn)
      (by positivity : 0 ≤ 8*Real.pi*m)
    dsimp [C]
    simpa only [mul_div_assoc] using he
  have hf := Summable.of_nonneg_of_le hf0 hbound hsum
  refine ⟨hf,?_⟩
  calc
    _ ≤ ∑' q, a q*C := hf.tsum_le_tsum hbound hsum
    _ = _ := by rw [tsum_mul_right,has.tsum_eq]; dsimp [C]; ring
end EHP
end
end
section
noncomputable section
open Real MeasureTheory Set Filter
namespace EHP
theorem weighted_sampled_fourier_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (k : ℕ) (hk : 0 < k) (w θ : α → ℝ)
    (hw : Integrable w μ) (hθ : Measurable θ) :
    HasSum (fun q : ℕ => ∫ z, w z*(4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)))*
      Real.cos (2*((q:ℝ)+1)*θ z) ∂μ)
      (∫ z, w z*(2/Real.pi-sampledSine k (θ z)) ∂μ) := by
  let a := fun q : ℕ => 4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1))
  have ha : ∀ q, 0 ≤ a q := fun q => sampled_cosine_coefficient_nonneg k q hk
  have has := sampledSine_cosine_coefficient_sum k hk
  apply hasSum_integral_of_dominated_convergence (fun q z => |w z| * a q)
  · intro q
    exact (hw.aestronglyMeasurable.mul_const (a q)).mul
      ((Real.continuous_cos.measurable.comp (hθ.const_mul (2*((q:ℝ)+1)))).aestronglyMeasurable)
  · intro q
    exact Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (ha q)]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (ha q)) (Real.abs_cos_le_one _))
  · exact Eventually.of_forall (fun z => has.summable.mul_left |w z|)
  · simpa only [tsum_mul_left,a,has.tsum_eq] using hw.abs.mul_const
      (2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))))
  · exact Eventually.of_forall (fun z => by
      simpa only [mul_assoc] using (sampledSine_cosine_series k hk (θ z)).mul_left (w z))
theorem weighted_sampled_fourier_circle (k : ℕ) (hk : 0 < k) (w θ : ℂ → ℝ)
    (c : ℂ) (r : ℝ) (hw : CircleIntegrable w c r) (hθ : Measurable θ) :
    HasSum (fun q : ℕ => circleAverage (fun z =>
      w z*(4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)))*
        Real.cos (2*((q:ℝ)+1)*θ z)) c r)
      (circleAverage (fun z => w z*(2/Real.pi-sampledSine k (θ z))) c r) := by
  have hi : Integrable (fun t : ℝ => w (circleMap c r t))
      (volume.restrict (Ioc 0 (2*Real.pi))) := hw.1
  have ht : Measurable (fun t : ℝ => θ (circleMap c r t)) :=
    hθ.comp (continuous_circleMap c r).measurable
  have h := (weighted_sampled_fourier_integral (volume.restrict (Ioc 0 (2*Real.pi)))
    k hk (fun t => w (circleMap c r t)) (fun t => θ (circleMap c r t)) hi ht).mul_left
      ((2*Real.pi)⁻¹)
  simpa only [circleAverage,smul_eq_mul,intervalIntegral.integral_of_le Real.two_pi_pos.le] using h
end EHP
end
end
section
noncomputable section
open Polynomial Complex Real MeasureTheory Set Metric Filter
open scoped Topology ComplexConjugate
namespace EHP
theorem shifted_exponential_real (a ψ t : ℝ) (q : ℕ) :
    (Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*
      ((a:ℂ)*Complex.exp (2*(q:ℂ)*(t:ℂ)*Complex.I))).re =
        a*Real.cos (2*(q:ℝ)*(ψ+t)) := by
  rw [show Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*
    ((a:ℂ)*Complex.exp (2*(q:ℂ)*(t:ℂ)*Complex.I))=
    (a:ℂ)*(Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*
      Complex.exp (2*(q:ℂ)*(t:ℂ)*Complex.I)) by ring,
    ← Complex.exp_add,Complex.re_ofReal_mul,Complex.exp_re]
  norm_num [Complex.mul_re,Complex.mul_im]
  ring_nf
  simp
theorem polynomialExteriorMode_shifted_real (p : ℂ[X]) (k q : ℕ) (ψ : ℝ) (z : ℂ) :
    (Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*polynomialExteriorMode p k q z).re =
      ‖p.derivative.eval z/p.eval z‖ * Real.cos (2*(q:ℝ)*
        (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)) := by
  rw [polynomialExteriorMode,shifted_exponential_real]
  congr 2
  ring
theorem polynomialExteriorMode_cosine_average (p : ℂ[X]) (k q : ℕ) (ψ r : ℝ)
    (hi : CircleIntegrable (polynomialExteriorMode p k q) 0 r) :
    circleAverage (fun z => ‖p.derivative.eval z/p.eval z‖ * Real.cos (2*(q:ℝ)*
      (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))) 0 r =
    (Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*
      circleAverage (polynomialExteriorMode p k q) 0 r).re := by
  simp_rw [← polynomialExteriorMode_shifted_real p k q ψ]
  have hc : CircleIntegrable (fun z => Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*
      polynomialExteriorMode p k q z) 0 r := by
    simpa only [Pi.smul_apply,smul_eq_mul] using!
      (hi.const_smul (a := Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)))
  have he := Complex.reCLM.circleAverage_comp_comm hc
  have hs := circleAverage_fun_smul (a := Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I))
    (f := polynomialExteriorMode p k q) (c := 0) (R := r)
  simp only [Function.comp_def,Complex.reCLM_apply] at he
  rw [he]
  simpa only [smul_eq_mul] using congrArg Complex.re hs
theorem polynomial_sampled_circle_fourier (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (k : ℕ) (hk : 0 < k) (ψ r : ℝ) (hr : 1 < r) :
    HasSum (fun q : ℕ => (4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)))*
      (Complex.exp (2*(q+1:ℕ)*(ψ:ℂ)*Complex.I)*
        circleAverage (polynomialExteriorMode p k (q+1)) 0 r).re)
      (circleAverage (fun z => ‖p.derivative.eval z/p.eval z‖ *
        (2/Real.pi-sampledSine k (ψ-(p.eval z).arg+
          (k:ℝ)*(p.derivative.eval z/p.eval z).arg))) 0 r) := by
  have hnone (z : ℂ) (hz : z ∈ sphere 0 r) : p.eval z≠0 ∧ p.derivative.eval z≠0 :=
    polynomial_exterior_nonzero p hp hn ξ hξ hunit z
      (by rw [mem_sphere_zero_iff_norm.mp hz]; exact hr)
  have hv : ContinuousOn (fun z => ‖p.derivative.eval z/p.eval z‖) (sphere 0 r) := by
    intro z hz
    exact ((p.derivative.continuous.continuousAt.div p.continuous.continuousAt
      (hnone z hz).1).norm).continuousWithinAt
  have hw : CircleIntegrable (fun z => ‖p.derivative.eval z/p.eval z‖) 0 r :=
    ContinuousOn.circleIntegrable (by linarith) hv
  have hθ : Measurable (fun z : ℂ => ψ-(p.eval z).arg+
      (k:ℝ)*(p.derivative.eval z/p.eval z).arg) := by fun_prop
  have h := weighted_sampled_fourier_circle k hk _ _ 0 r hw hθ
  convert h using 1
  funext q
  have hi : CircleIntegrable (polynomialExteriorMode p k (q+1)) 0 r :=
    ContinuousOn.circleIntegrable (by linarith) ((polynomialExteriorMode_continuous p k (q+1)).mono hnone)
  rw [← polynomialExteriorMode_cosine_average p k (q+1) ψ r hi]
  have hs := circleAverage_fun_smul
    (a := 4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)))
    (f := fun z => ‖p.derivative.eval z/p.eval z‖ * Real.cos (2*(q+1:ℕ)*
      (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))) (c := 0) (R := r)
  simp only [smul_eq_mul] at hs
  rw [← hs]
  congr 1
  funext z
  push_cast
  ring
end EHP
end
end
section
noncomputable section
open Polynomial Complex Real MeasureTheory Set Metric Filter
namespace EHP
theorem abs_re_phase_mul_le (q : ℕ) (ψ : ℝ) (z : ℂ) :
    |(Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*z).re| ≤ ‖z‖ := by
  have he : ‖Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
  simpa only [norm_mul,he,one_mul] using
    Complex.abs_re_le_norm (Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*z)
theorem sampled_exterior_average_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (k : ℕ) (hk : 0 < k) (ψ r : ℝ) (hr : 2 ≤ r) :
    |circleAverage (fun z => ‖p.derivative.eval z/p.eval z‖ *
      (2/Real.pi-sampledSine k (ψ-(p.eval z).arg+
        (k:ℝ)*(p.derivative.eval z/p.eval z).arg))) 0 r| ≤
      (2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/
        ((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))))*
      (4*(p.natDegree:ℝ)/r)*((95/117:ℝ)*(2/r)^2)^(p.natDegree+k) := by
  let a := fun q : ℕ => 4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1))
  let b := (95/117:ℝ)*(2/r)^2
  let C := (4*(p.natDegree:ℝ)/r)*b^(p.natDegree+k)
  have hr0 : 0 < r := by linarith
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hb1 : b ≤ 1 := by
    have hdiv : 0 ≤ 2/r ∧ 2/r ≤ 1 :=
      ⟨by positivity,(div_le_one hr0).mpr hr⟩
    dsimp [b]
    nlinarith [sq_nonneg (2/r)]
  have hmode (q : ℕ) :
      ‖circleAverage (polynomialExteriorMode p k (q+1)) 0 r‖ ≤ C := by
    apply (polynomialExteriorMode_decay p hp hn ξ hξ hunit k (q+1) r hr).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_of_le_one hb0 hb1 (by rw [Nat.mul_succ]; omega)
  have ha : ∀ q, 0 ≤ a q := fun q => sampled_cosine_coefficient_nonneg k q hk
  have hs := polynomial_sampled_circle_fourier p hp hn ξ hξ hunit k hk ψ r (by linarith)
  have hc := (sampledSine_cosine_coefficient_sum k hk).mul_right C
  have hb := hs.norm_le_of_bounded hc (fun q => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (ha q)]
    exact mul_le_mul_of_nonneg_left
      ((abs_re_phase_mul_le (q+1) ψ _).trans (hmode q)) (ha q))
  simpa only [Real.norm_eq_abs,C,b,mul_assoc] using hb
theorem measurable_sampled_circle_average (p : ℂ[X]) (k : ℕ) (ψ : ℝ) :
    Measurable (fun r : ℝ => circleAverage (fun z =>
      ‖p.derivative.eval z/p.eval z‖ *
      (2/Real.pi-sampledSine k (ψ-(p.eval z).arg+
        (k:ℝ)*(p.derivative.eval z/p.eval z).arg))) 0 r) := by
  have hsample : Measurable (sampledSine k) := (continuous_sampledSine k).measurable
  have hθ : Measurable (fun z : ℂ => ψ-(p.eval z).arg+
      (k:ℝ)*(p.derivative.eval z/p.eval z).arg) := by fun_prop
  have hf : Measurable (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖ *
      (2/Real.pi-sampledSine k (ψ-(p.eval z).arg+
        (k:ℝ)*(p.derivative.eval z/p.eval z).arg))) := by
    exact (p.derivative.continuous.measurable.div p.continuous.measurable).norm.mul
      (measurable_const.sub (hsample.comp hθ))
  simp only [circleAverage,intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hmap : Measurable (fun x : ℝ × ℝ => circleMap (0:ℂ) x.1 x.2) := by
    unfold circleMap
    fun_prop
  have hunc : StronglyMeasurable (Function.uncurry (fun r θ : ℝ =>
      ‖p.derivative.eval (circleMap 0 r θ)/p.eval (circleMap 0 r θ)‖ *
      (2/Real.pi-sampledSine k (ψ-(p.eval (circleMap 0 r θ)).arg+
        (k:ℝ)*(p.derivative.eval (circleMap 0 r θ)/p.eval (circleMap 0 r θ)).arg)))) :=
    (hf.comp hmap).stronglyMeasurable
  exact (hunc.integral_prod_right (ν := volume.restrict (Ioc 0 (2*Real.pi)))).measurable.const_smul
    ((2*Real.pi)⁻¹ : ℝ)
end EHP
end
end
section
noncomputable section
open Polynomial Complex Real MeasureTheory Set Metric Filter
namespace EHP
theorem sampledSine_lower_error_nonneg (k : ℕ) (hk : 0 < k) :
    0 ≤ 2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/
      ((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))) := by
  rw [← (sampledSine_cosine_coefficient_sum k hk).tsum_eq]
  exact tsum_nonneg (fun q => sampled_cosine_coefficient_nonneg k q hk)
theorem sampled_exterior_radial_error (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (k : ℕ) (hk : 0 < k) (ψ : ℝ) :
    IntegrableOn (fun r : ℝ => Real.pi*r*|circleAverage (fun z =>
      ‖p.derivative.eval z/p.eval z‖ *
      (2/Real.pi-sampledSine k (ψ-(p.eval z).arg+
        (k:ℝ)*(p.derivative.eval z/p.eval z).arg))) 0 r|) (Ioi 2) ∧
    (∫ r : ℝ in Ioi 2, Real.pi*r*|circleAverage (fun z =>
      ‖p.derivative.eval z/p.eval z‖ *
      (2/Real.pi-sampledSine k (ψ-(p.eval z).arg+
        (k:ℝ)*(p.derivative.eval z/p.eval z).arg))) 0 r|) ≤
      8*Real.pi*(p.natDegree:ℝ)*
        (2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/
          ((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))))*
        (95/117:ℝ)^(p.natDegree+k)/(2*((p.natDegree+k:ℕ):ℝ)-1) := by
  let E := fun r : ℝ => circleAverage (fun z => ‖p.derivative.eval z/p.eval z‖ *
    (2/Real.pi-sampledSine k (ψ-(p.eval z).arg+
      (k:ℝ)*(p.derivative.eval z/p.eval z).arg))) 0 r
  let β := 2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/
    ((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))
  have hβ : 0 ≤ β := sampledSine_lower_error_nonneg k hk
  have hmaj := exteriorModeMajorant_integral (p.natDegree:ℝ) (p.natDegree+k) (by omega)
  have hmeas : AEStronglyMeasurable (fun r : ℝ => Real.pi*r*|E r|)
      (volume.restrict (Ioi 2)) :=
    by simpa only [Real.norm_eq_abs,Pi.mul_apply,E] using!
      ((measurable_const.mul measurable_id).mul
        (measurable_sampled_circle_average p k ψ).norm).aestronglyMeasurable
  have hbound : ∀ᵐ r : ℝ ∂volume.restrict (Ioi 2), Real.pi*r*|E r| ≤
      β*exteriorModeMajorant (p.natDegree:ℝ) (p.natDegree+k) r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change 2 < r at hr
    have hr0 : 0 < r := by linarith
    have hb := mul_le_mul_of_nonneg_left
      (sampled_exterior_average_bound p hp hn ξ hξ hunit k hk ψ r hr.le)
      (by positivity : 0 ≤ Real.pi*r)
    apply hb.trans_eq
    dsimp only [β,exteriorModeMajorant]
    field_simp
  have hi : IntegrableOn (fun r : ℝ => Real.pi*r*|E r|) (Ioi 2) := by
    apply (hmaj.1.const_mul β).mono' hmeas
    filter_upwards [hbound,ae_restrict_mem measurableSet_Ioi] with r hb hr
    change 2 < r at hr
    have hr0 : 0 ≤ r := by linarith
    simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ Real.pi*r*|E r|)] using hb
  refine ⟨hi,?_⟩
  have hb := integral_mono_ae hi (hmaj.1.const_mul β) hbound
  rw [integral_const_mul,hmaj.2] at hb
  convert hb using 1; dsimp only [β]; ring
end EHP
end
end
section
noncomputable section
open Polynomial Complex Real MeasureTheory Set Metric Filter
namespace EHP
theorem sampled_exterior_annulus_error (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (k : ℕ) (hk : 0 < k) (ψ T : ℝ) (hT : 2 ≤ T) :
    |(1/2:ℝ)*(∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo 2 T,
      ‖p.derivative.eval z/p.eval z‖ *
        (2/Real.pi-sampledSine k (ψ-(p.eval z).arg+
          (k:ℝ)*(p.derivative.eval z/p.eval z).arg)))| ≤
      8*Real.pi*(p.natDegree:ℝ)*
        (2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/
          ((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))))*
        (95/117:ℝ)^(p.natDegree+k)/(2*((p.natDegree+k:ℕ):ℝ)-1) := by
  let f := fun z : ℂ => ‖p.derivative.eval z/p.eval z‖ *
    (2/Real.pi-sampledSine k (ψ-(p.eval z).arg+
      (k:ℝ)*(p.derivative.eval z/p.eval z).arg))
  let E := fun r : ℝ => circleAverage f 0 r
  have hm : Measurable f := by
    dsimp only [f]
    apply Measurable.mul (by fun_prop)
    exact measurable_const.sub ((continuous_sampledSine k).measurable.comp (by fun_prop))
  have hsub : (fun z : ℂ => ‖z‖) ⁻¹' Ioo 2 T ⊆ closedBall 0 T := by
    intro z hz
    exact mem_closedBall_zero_iff.mpr hz.2.le
  have hi : IntegrableOn f ((fun z : ℂ => ‖z‖) ⁻¹' Ioo 2 T) := by
    have h := ((sampled_interior_integrable p hp.ne_zero k hk ψ T (by linarith)).neg).mono_set hsub
    convert h using 1
    funext z
    simp only [f,Pi.neg_apply]
    ring
  have hpint := integral_annulus_circleAverage f hm 2 T (by norm_num) hi
  have heq : (1/2:ℝ)*(∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo 2 T, f z)=
      ∫ r in Ioo 2 T, Real.pi*r*E r := by
    rw [hpint,← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun r => by dsimp [E]; ring)
  have hrad := sampled_exterior_radial_error p hp hn ξ hξ hunit k hk ψ
  change |(1/2:ℝ)*(∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo 2 T, f z)| ≤ _
  rw [heq]
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi (2:ℝ))] (fun r => Real.pi*r*|E r|) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change 2 < r at hr
    have hr0 : 0 ≤ r := by linarith
    positivity
  calc
    _ ≤ ∫ r in Ioo 2 T, ‖Real.pi*r*E r‖ := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm
        (fun r : ℝ => Real.pi*r*E r) (μ := volume.restrict (Ioo 2 T)))
    _ = ∫ r in Ioo 2 T, Real.pi*r*|E r| := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      dsimp only
      have hr0 : 0 ≤ r := by linarith [hr.1]
      simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg Real.pi_pos.le,abs_of_nonneg hr0]
    _ ≤ ∫ r in Ioi (2:ℝ), Real.pi*r*|E r| :=
      setIntegral_mono_set hrad.1 hnon (Eventually.of_forall (fun r hr => hr.1))
    _ ≤ _ := hrad.2
end EHP
end
end
