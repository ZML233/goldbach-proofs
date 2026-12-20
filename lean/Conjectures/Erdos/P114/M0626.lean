import Conjectures.Erdos.P114.M0623
noncomputable section
open Polynomial Complex Real MeasureTheory Set Metric Filter
namespace EHP
def sampledBias (p : ℂ[X]) (k : ℕ) (ψ : ℝ) (z : ℂ) : ℝ :=
  ‖p.derivative.eval z/p.eval z‖*(2/Real.pi-sampledSine k
    (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))
def sampledLowerError (k : ℕ) : ℝ :=
  2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))
theorem sampledBias_average_of_modes (p : ℂ[X]) (hp : p.Monic) (hn : 0<p.natDegree)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (hunit : ∀ j, ‖ξ j‖≤1) (k : ℕ) (hk : 0<k) (ψ r C : ℝ) (hr : 1<r)
    (hmodes : ∀ q : ℕ, ‖circleAverage (polynomialExteriorMode p k (q+1)) 0 r‖≤C) :
    |circleAverage (sampledBias p k ψ) 0 r|≤sampledLowerError k*C := by
  have hs := polynomial_sampled_circle_fourier p hp hn ξ hξ hunit k hk ψ r hr
  have hc := (sampledSine_cosine_coefficient_sum k hk).mul_right C
  have hb := hs.norm_le_of_bounded hc (fun q => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sampled_cosine_coefficient_nonneg k q hk)]
    exact mul_le_mul_of_nonneg_left ((abs_re_phase_mul_le (q+1) ψ _).trans (hmodes q))
      (sampled_cosine_coefficient_nonneg k q hk))
  unfold sampledBias sampledLowerError
  simpa only [Real.norm_eq_abs] using hb
theorem exterior_power_integral_at (T : ℝ) (hT : 0<T) (n : ℕ) (hn : 0<n) :
    IntegrableOn (fun r : ℝ => (T/r)^(2*n)) (Ioi T) ∧
      (∫ r : ℝ in Ioi T, (T/r)^(2*n))=T/(2*(n:ℝ)-1) := by
  have he : radialLinearKernel T 1 (n-1)=(fun r : ℝ => (T/r)^(2*n)) := by
    ext r
    simp only [radialLinearKernel,sub_self,Real.rpow_zero,one_mul,show n-1+1=n by omega]
  have h := radialLinearKernel_integral T 1 T (n-1) hT (by norm_num)
  rw [he] at h
  refine ⟨h.1,?_⟩
  rw [h.2]
  simp [linearTailWeight,show n-1+1=n by omega,div_self hT.ne',div_eq_mul_inv]
theorem sampledBias_annulus_of_modes (p : ℂ[X]) (hp : p.Monic) (hn : 0<p.natDegree)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (hunit : ∀ j, ‖ξ j‖≤1) (k : ℕ) (hk : 0<k) (ψ T C S : ℝ)
    (hT : 1<T) (hC : 0≤C) (hS : T≤S)
    (hmodes : ∀ r : ℝ, T≤r → ∀ q : ℕ,
      ‖circleAverage (polynomialExteriorMode p k (q+1)) 0 r‖ ≤
      (p.natDegree:ℝ)/r*(C*(T/r)^(2*(p.natDegree+k)))) :
    |(1/2:ℝ)*(∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo T S, sampledBias p k ψ z)| ≤
      Real.pi*(p.natDegree:ℝ)*sampledLowerError k*C*T/(2*((p.natDegree+k:ℕ):ℝ)-1) := by
  let f := sampledBias p k ψ
  let E := fun r : ℝ => circleAverage f 0 r
  let D := Real.pi*(p.natDegree:ℝ)*sampledLowerError k*C
  let N := p.natDegree+k
  have hβ : 0≤sampledLowerError k := sampledSine_lower_error_nonneg k hk
  have hD : 0≤D := by dsimp only [D]; positivity
  have hT₀ : 0<T := by linarith
  have hS₀ := hT₀.trans_le hS
  have hpow := exterior_power_integral_at T hT₀ N (by dsimp [N]; omega)
  have hiM : IntegrableOn (fun r : ℝ => D*(T/r)^(2*N)) (Ioi T) := hpow.1.const_mul D
  have hnM : 0≤ᵐ[volume.restrict (Ioi T)] (fun r : ℝ => D*(T/r)^(2*N)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr₀ := hT₀.trans (show T<r from hr)
    positivity
  have hm : Measurable f := by
    dsimp only [f,sampledBias]
    apply Measurable.mul (by fun_prop)
    exact measurable_const.sub ((continuous_sampledSine k).measurable.comp (by fun_prop))
  have hi : IntegrableOn f ((fun z : ℂ => ‖z‖) ⁻¹' Ioo T S) := by
    have h := ((sampled_interior_integrable p hp.ne_zero k hk ψ S hS₀).neg).mono_set
      (show (fun z : ℂ => ‖z‖) ⁻¹' Ioo T S ⊆ closedBall 0 S from
        fun z hz => mem_closedBall_zero_iff.mpr hz.2.le)
    convert h using 1
    funext z
    simp only [f,sampledBias,Pi.neg_apply]; ring
  have hpolar : (1/2:ℝ)*(∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo T S, f z)=
      ∫ r in Ioo T S, Real.pi*r*E r := by
    rw [integral_annulus_circleAverage f hm T S hT₀.le hi,←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun r => by dsimp [E]; ring)
  have hsub : Ioo T S ⊆ Ioi T := fun _ h => h.1
  have hmeas : AEStronglyMeasurable (fun r : ℝ => Real.pi*r*E r) (volume.restrict (Ioo T S)) := by
    exact ((measurable_const.mul measurable_id).mul (measurable_sampled_circle_average p k ψ)).aestronglyMeasurable
  have hbound : ∀ᵐ r : ℝ ∂volume.restrict (Ioo T S), ‖Real.pi*r*E r‖ ≤ D*(T/r)^(2*N) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hTr : T<r := hr.1
    have hr₀ := hT₀.trans hTr
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (mul_pos Real.pi_pos hr₀)]
    have hh := sampledBias_average_of_modes p hp hn ξ hξ hunit k hk ψ r _
      (hT.trans hTr) (hmodes r hTr.le)
    apply (mul_le_mul_of_nonneg_left hh (mul_pos Real.pi_pos hr₀).le).trans_eq
    dsimp only [D,N]
    field_simp
  have hmaj := hiM.mono_set hsub
  have hlocal := hmaj.mono' hmeas hbound
  rw [show sampledBias p k ψ=f by rfl,hpolar]
  calc
    _ ≤ ∫ r in Ioo T S, ‖Real.pi*r*E r‖ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun r : ℝ => Real.pi*r*E r) (μ:=volume.restrict (Ioo T S))
    _ ≤ ∫ r in Ioo T S, D*(T/r)^(2*N) := integral_mono_ae hlocal.norm hmaj hbound
    _ ≤ ∫ r in Ioi T, D*(T/r)^(2*N) :=
      setIntegral_mono_set hiM hnM (Eventually.of_forall (fun _ h => hsub h))
    _ = _ := by rw [integral_const_mul,hpow.2]; dsimp only [D,N]; ring
end EHP
