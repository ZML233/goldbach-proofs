import Mathlib
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
/- For a fixed real argument t, tilt by exp(t X). The transform
of X+sY then becomes a one-variable moment generating function in t s.
Each exponential has a finite second moment
and the identity principle continues the Gaussian formula to every s. -/
namespace GaussianDirection
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}

lemma formula (hx : HasGaussianLaw X P) (hm : ∫ ω, X ω ∂P = 0) (t : ℝ) :
    mgf X P t = Real.exp (variance X P * t^2 / 2) := by
  have h : HasLaw X (gaussianReal (∫ ω, X ω ∂P) (variance X P).toNNReal) P :=
    ⟨hx.aemeasurable,hx.map_eq_gaussianReal⟩
  rw [mgf_gaussianReal h,hm,Real.coe_toNNReal _ (variance_nonneg _ _),zero_mul,zero_add]

lemma exp_two (hx : HasGaussianLaw X P) (hm : ∫ ω, X ω ∂P = 0) (t : ℝ) :
    MemLp (fun ω => Real.exp (t * X ω)) 2 P := by
  haveI := hx.isProbabilityMeasure
  rw [memLp_two_iff_integrable_sq (by apply AEMeasurable.aestronglyMeasurable; fun_prop)]
  have hi : Integrable (fun ω => Real.exp ((2*t)*X ω)) P :=
    mgf_pos_iff.mp (by rw [formula hx hm]; positivity)
  convert hi using 1
  ext ω
  rw [sq,←Real.exp_add]
  congr 1
  ring

lemma analytic (hx : HasGaussianLaw X P) (hm : ∫ ω, X ω ∂P = 0)
    (hy : HasGaussianLaw Y P) (hn : ∫ ω, Y ω ∂P = 0) (t : ℝ) :
    AnalyticOnNhd ℝ (fun s : ℝ => mgf (X + s • Y) P t) univ := by
  let D ω := ENNReal.ofReal (Real.exp (t * X ω))
  let μ := P.withDensity D
  have hd : AEMeasurable D P := by unfold D; fun_prop
  have hf : ∀ᵐ ω ∂P, D ω < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hD ω : (D ω).toReal = Real.exp (t*X ω) := ENNReal.toReal_ofReal (by positivity)
  have hs : integrableExpSet Y μ = univ := by
    refine eq_univ_of_forall fun s => ?_
    change Integrable (fun ω => Real.exp (s*Y ω)) (P.withDensity D)
    rw [integrable_withDensity_iff_integrable_smul₀' hd hf]
    simp only [hD,smul_eq_mul]
    exact (exp_two hx hm t).integrable_mul (exp_two hy hn s)
  have h (s : ℝ) : mgf (X + s • Y) P t = mgf Y μ (t*s) := by
    unfold mgf μ
    rw [integral_withDensity_eq_integral_toReal_smul₀ hd hf]
    simp only [hD,smul_eq_mul,Pi.add_apply,Pi.smul_apply,mul_add,Real.exp_add,mul_assoc]
  simp_rw [h]
  intro s _
  exact (analyticAt_mgf (by simp [hs] : t*s ∈ interior (integrableExpSet Y μ))).comp
    (f := fun u : ℝ => t*u) (by fun_prop)

lemma of_formula [IsProbabilityMeasure P] (h : AEMeasurable X P)
    (he : ∀ t : ℝ, mgf X P t = Real.exp (variance X P * t^2 / 2)) :
    HasGaussianLaw X P := by
  let ν := gaussianReal 0 (variance X P).toNNReal
  have eq : mgf id ν = mgf X P := by
    funext t
    unfold ν
    rw [he,mgf_id_gaussianReal]
    simp [Real.coe_toNNReal _ (variance_nonneg X P)]
  have hs : integrableExpSet id ν = univ := by
    exact eq_univ_of_forall fun t => integrable_exp_mul_gaussianReal t
  have heq : complexMGF id ν = complexMGF X P :=
    funext fun z => eqOn_complexMGF_of_mgf eq (by simp [hs] : z.re ∈ interior (integrableExpSet id ν))
  have hh := Measure.ext_of_complexMGF_eq aemeasurable_id h heq
  rw [Measure.map_id] at hh
  exact ⟨h,by rw [← hh]; unfold ν; infer_instance⟩

lemma propagate (hx : HasGaussianLaw X P) (hm : ∫ ω, X ω ∂P = 0)
    (hy : HasGaussianLaw Y P) (hn : ∫ ω, Y ω ∂P = 0)
    (hp : ∀ s : ℝ, 0 ≤ s → HasGaussianLaw (X + s • Y) P ∧
      (∫ ω, (X+s • Y) ω ∂P) = 0) (s : ℝ) :
    HasGaussianLaw (X + s • Y) P := by
  haveI := hx.isProbabilityMeasure
  apply of_formula (by fun_prop)
  intro t
  have hi : AnalyticOnNhd ℝ
      (fun u : ℝ => Real.exp (variance (X+u • Y) P * t^2 / 2)) univ := by
    have eq (u : ℝ) : variance (X+u • Y) P =
        variance X P + 2*(u*covariance X Y P) + u^2*variance Y P := by
      rw [variance_add hx.memLp_two (hy.memLp_two.const_smul u),covariance_smul_right,variance_smul]
    simp_rw [eq]
    intro x _
    fun_prop
  apply (analytic hx hm hy hn t).eqOn_of_preconnected_of_eventuallyEq hi
    isPreconnected_univ (mem_univ 1) _ (mem_univ s)
  filter_upwards [lt_mem_nhds zero_lt_one] with w hw
  exact formula (hp _ (le_of_lt hw)).1 (hp _ (le_of_lt hw)).2 t

end GaussianDirection
end
open MeasureTheory ProbabilityTheory

theorem Conjectures.Bsd.ClosureCenteredSubOfAdd : (by classical exact ∀ {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {X Y : Ω → ℝ}, (ProbabilityTheory.HasGaussianLaw X P ∧ MeasureTheory.integral P X = 0) → (ProbabilityTheory.HasGaussianLaw Y P ∧ MeasureTheory.integral P Y = 0) → (∀ s : ℝ, 0 ≤ s → (ProbabilityTheory.HasGaussianLaw (X + s • Y) P ∧ MeasureTheory.integral P (X + s • Y) = 0)) → ProbabilityTheory.HasGaussianLaw (X - Y) P ∧ MeasureTheory.integral P (X - Y) = 0) := by
  intro Ω _ P X Y hx hy h
  constructor
  · simpa [sub_eq_add_neg] using
      GaussianDirection.propagate hx.1 hx.2 hy.1 hy.2 h (-1)
  · rw [integral_sub' hx.1.integrable hy.1.integrable,hx.2,hy.2,sub_zero]
