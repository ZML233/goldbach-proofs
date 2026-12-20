import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Constructions.Cylinders

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/GaussianCoordinateGroups.lean
section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ProbabilityTheory
namespace Green17.SymmetricChaos

 
abbrev HasGaussianCoordinateLaws (ν : ProbabilityMeasure (ℕ → ℝ)) (K : ℕ → ℕ → ℝ) :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (f : J → ℕ),
    (ν.map (fun x => toLp 2 (fun j => x (f j))) : Measure (EuclideanSpace ℝ J)) =
      multivariateGaussian 0 (Matrix.of (fun a b => K (f a) (f b)))

variable (ν : ProbabilityMeasure (ℕ → ℝ)) (K : ℕ → ℕ → ℝ)
    (hν : HasGaussianCoordinateLaws ν K)

include hν

theorem gaussianCoordinateLaws_isGaussianProcess {T : Type} (f : T → ℕ) :
    IsGaussianProcess (fun j (x : ℕ → ℝ) => x (f j)) (ν : Measure (ℕ → ℝ)) := by
  classical
  constructor
  intro s
  let g (x : ℕ → ℝ) : EuclideanSpace ℝ s := toLp 2 (fun j => x (f j.val))
  have hg : Continuous g := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)
  have hmap : (ν : Measure (ℕ → ℝ)).map g =
      multivariateGaussian 0 (Matrix.of (fun a b : s => K (f a.val) (f b.val))) :=
    hν s (fun j => f j.val)
  refine ⟨(Measurable.of_eval fun j => measurable_pi_apply (f j.val)).aemeasurable,?_⟩
  change IsGaussian ((ν : Measure (ℕ → ℝ)).map ((EuclideanSpace.equiv s ℝ) ∘ g))
  rw [← Measure.map_map (by fun_prop) hg.measurable,hmap]
  infer_instance

theorem gaussianCoordinateLaws_covariance
    (hps : ∀ (f : Bool → ℕ), (Matrix.of (fun a b => K (f a) (f b))).PosSemidef)
    (a b : ℕ) :
    cov[fun x : ℕ → ℝ => x a, fun x : ℕ → ℝ => x b; (ν : Measure (ℕ → ℝ))] = K a b := by
  let f : Bool → ℕ := fun u => if u then b else a
  let g (x : ℕ → ℝ) : EuclideanSpace ℝ Bool := toLp 2 (fun j => x (f j))
  have hg : Continuous g := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)
  have hmap : (ν : Measure (ℕ → ℝ)).map g =
      multivariateGaussian 0 (Matrix.of (fun a b => K (f a) (f b))) := hν Bool f
  have hval := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ Bool)) (hps f) false true
  rw [← hmap, covariance_map] at hval
  · exact hval
  · exact (EuclideanSpace.proj false).continuous.aemeasurable.aestronglyMeasurable
  · exact (EuclideanSpace.proj true).continuous.aemeasurable.aestronglyMeasurable
  · exact hg.measurable.aemeasurable

 
theorem gaussianCoordinateLaws_indep_groups {T : Type} {S : T → Type}
    (hps : ∀ (f : Bool → ℕ), (Matrix.of (fun a b => K (f a) (f b))).PosSemidef)
    (f : ∀ t, S t → ℕ)
    (hz : ∀ t t', t ≠ t' → ∀ (a : S t) (b : S t'), K (f t a) (f t' b) = 0) :
    iIndepFun (fun t (x : ℕ → ℝ) j => x (f t j)) (ν : Measure (ℕ → ℝ)) := by
  let g (j : Σ t, S t) := f j.1 j.2
  have h := gaussianCoordinateLaws_isGaussianProcess ν K hν g
  refine h.iIndepFun_of_covariance_eq_zero (fun _ _ => (measurable_pi_apply _).aemeasurable)
    (fun t t' ht a b => ?_)
  rw [gaussianCoordinateLaws_covariance ν K hν hps]
  exact hz t t' ht a b

end Green17.SymmetricChaos
end

-- Green17/CoordinateLinearRelation.lean
section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators ProbabilityTheory RealInnerProductSpace
namespace Green17.SymmetricChaos

variable {J : Type} [Fintype J] [DecidableEq J]

theorem multivariateGaussian_zero_linear_relation (S : Matrix J J ℝ) (hS : S.PosSemidef)
    (t : EuclideanSpace ℝ J) (hz : t.ofLp ⬝ᵥ (S *ᵥ t.ofLp) = 0) :
    ∀ᵐ z ∂multivariateGaussian 0 S, inner ℝ t z = 0 := by
  let P := multivariateGaussian (0 : EuclideanSpace ℝ J) S
  let L : EuclideanSpace ℝ J →L[ℝ] ℝ := innerSL ℝ t
  have hLp : MemLp L 2 P := L.comp_memLp' (IsGaussian.memLp_two_id (μ := P))
  have hvar : Var[L; P] = 0 := by
    change Var[fun u => inner ℝ t u; P] = 0
    rw [← covarianceBilin_self IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian hS]
    exact hz
  have hm : ∫ z, L z ∂P = 0 := by
    rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
      integral_id_multivariateGaussian, map_zero]
  have ha := ae_eq_integral_of_variance_eq_zero hLp hvar
  change (∀ᵐ z ∂P, L z = ∫ z, L z ∂P) at ha
  rw [hm] at ha
  simpa only [L,innerSL_apply_apply] using ha

 
theorem gaussianCoordinateLaws_linear_relation
    (ν : ProbabilityMeasure (ℕ → ℝ)) (K : ℕ → ℕ → ℝ) (hν : HasGaussianCoordinateLaws ν K)
    (f : J → ℕ) (t : J → ℝ)
    (hS : (Matrix.of fun a b => K (f a) (f b)).PosSemidef)
    (hz : t ⬝ᵥ ((Matrix.of fun a b => K (f a) (f b)) *ᵥ t) = 0) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∑ j, t j * x (f j) = 0 := by
  let g (x : ℕ → ℝ) : EuclideanSpace ℝ J := toLp 2 (fun j => x (f j))
  have hg : Continuous g := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => continuous_apply _)
  have h := multivariateGaussian_zero_linear_relation _ hS (toLp 2 t) hz
  have hmap : (ν : Measure (ℕ → ℝ)).map g =
      multivariateGaussian 0 (Matrix.of fun a b => K (f a) (f b)) := hν J f
  rw [← hmap] at h
  have h' := ae_of_ae_map hg.measurable.aemeasurable h
  filter_upwards [h'] with x hx
  simpa [PiLp.inner_apply,Real.inner_apply,g,mul_comm] using hx

end Green17.SymmetricChaos
end

-- Green17/GaussianCoordinateRelabel.lean
section
open MeasureTheory ProbabilityTheory WithLp
namespace Green17.SymmetricChaos

def coordinateRelabel (f : ℕ → ℕ) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun n => x (f n)

theorem measurable_coordinateRelabel (f : ℕ → ℕ) : Measurable (coordinateRelabel f) :=
  Measurable.of_eval (fun n => measurable_pi_apply (f n))

theorem gaussianCoordinateLaws_relabel (ν : ProbabilityMeasure (ℕ → ℝ)) (K : ℕ → ℕ → ℝ)
    (hν : HasGaussianCoordinateLaws ν K) (f : ℕ → ℕ) :
    HasGaussianCoordinateLaws (ν.map (coordinateRelabel f)) (fun a b => K (f a) (f b)) := by
  intro J _ _ g
  let G (x : ℕ → ℝ) : EuclideanSpace ℝ J := toLp 2 (fun j => x (g j))
  have hG : Measurable G := (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun j => measurable_pi_apply (g j))
  change ((ν : Measure (ℕ → ℝ)).map (coordinateRelabel f)).map G = _
  rw [Measure.map_map hG (measurable_coordinateRelabel f)]
  exact hν J (f ∘ g)

theorem gaussianCoordinateLaws_unique (ν μ : ProbabilityMeasure (ℕ → ℝ)) (K : ℕ → ℕ → ℝ)
    (hν : HasGaussianCoordinateLaws ν K) (hμ : HasGaussianCoordinateLaws μ K) : ν = μ := by
  classical
  apply Subtype.ext
  change (ν : Measure (ℕ → ℝ)) = (μ : Measure (ℕ → ℝ))
  letI : IsProbabilityMeasure (ν : Measure (ℕ → ℝ)) := ν.property
  letI : IsProbabilityMeasure (μ : Measure (ℕ → ℝ)) := μ.property
  refine ext_of_generate_finite (measurableCylinders (fun _ : ℕ => ℝ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ (by simp)
  intro s hs
  obtain ⟨J,A,hA,rfl⟩ := (mem_measurableCylinders s).mp hs
  let g (x : ℕ → ℝ) : EuclideanSpace ℝ J := toLp 2 (fun j => x j.val)
  have hg : Measurable g := (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun j => measurable_pi_apply j.val)
  let e := MeasurableEquiv.toLp 2 (J → ℝ)
  have hpre : cylinder J A = g ⁻¹' (e.symm ⁻¹' A) := by ext x; rfl
  have heq : (ν : Measure (ℕ → ℝ)).map g = (μ : Measure (ℕ → ℝ)).map g :=
    (hν J Subtype.val).trans (hμ J Subtype.val).symm
  rw [hpre,← Measure.map_apply hg (e.symm.measurable hA),heq,
    Measure.map_apply hg (e.symm.measurable hA)]

 
theorem gaussianCoordinateLaws_relabel_same (ν : ProbabilityMeasure (ℕ → ℝ))
    (K : ℕ → ℕ → ℝ) (hν : HasGaussianCoordinateLaws ν K) (f g : ℕ → ℕ)
    (h : ∀ a b, K (f a) (f b) = K (g a) (g b)) :
    ν.map (coordinateRelabel f) = ν.map (coordinateRelabel g) := by
  have hK : (fun a b => K (f a) (f b)) = fun a b => K (g a) (g b) := funext fun a => funext (h a)
  apply gaussianCoordinateLaws_unique _ _ _ (gaussianCoordinateLaws_relabel ν K hν f)
  rw [hK]
  exact gaussianCoordinateLaws_relabel ν K hν g

end Green17.SymmetricChaos
end

-- Green17/GaussianCoordinateL2.lean
section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped InnerProductSpace RealInnerProductSpace ProbabilityTheory
namespace Green17.SymmetricChaos

variable (ν : ProbabilityMeasure (ℕ → ℝ)) (K : ℕ → ℕ → ℝ) (hν : HasGaussianCoordinateLaws ν K)

include hν in
theorem gaussianCoordinate_memLp (n : ℕ) :
    MemLp (fun x : ℕ → ℝ => x n) 2 (ν : Measure (ℕ → ℝ)) := by
  let f (x : ℕ → ℝ) : EuclideanSpace ℝ Unit := toLp 2 (fun _ => x n)
  have hf : Measurable f := (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun _ => measurable_pi_apply n)
  let M : Matrix Unit Unit ℝ := Matrix.of fun _ _ => K n n
  let L := EuclideanSpace.proj (𝕜 := ℝ) ()
  have h : MemLp L 2 (multivariateGaussian (0 : EuclideanSpace ℝ Unit) M) :=
    L.comp_memLp' IsGaussian.memLp_two_id
  rw [← hν Unit (fun _ => n)] at h
  exact h.comp_of_map hf.aemeasurable

include hν in
theorem gaussianCoordinate_mean_zero (n : ℕ) :
    (∫ x : ℕ → ℝ, x n ∂(ν : Measure (ℕ → ℝ))) = 0 := by
  let f (x : ℕ → ℝ) : EuclideanSpace ℝ Unit := toLp 2 (fun _ => x n)
  have hf : Measurable f := (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun _ => measurable_pi_apply n)
  let L := EuclideanSpace.proj (𝕜 := ℝ) ()
  change (∫ x, L (f x) ∂(ν : Measure (ℕ → ℝ))) = _
  have hm : (ν : Measure (ℕ → ℝ)).map f =
      multivariateGaussian (0 : EuclideanSpace ℝ Unit) (Matrix.of fun _ _ => K n n) :=
    hν Unit (fun _ => n)
  rw [← integral_map hf.aemeasurable L.continuous.measurable.aestronglyMeasurable,
    hm, ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_multivariateGaussian,map_zero]

noncomputable def gaussianCoordinateL2 (n : ℕ) :
    (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ :=
  (gaussianCoordinate_memLp ν K hν n).toLp _

theorem gaussianCoordinateL2_ae (n : ℕ) :
    (gaussianCoordinateL2 ν K hν n : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))]
      fun x => x n :=
  (gaussianCoordinate_memLp ν K hν n).coeFn_toLp

theorem gaussianCoordinateL2_inner
    (hps : ∀ f : Bool → ℕ, (Matrix.of (fun a b => K (f a) (f b))).PosSemidef)
    (a b : ℕ) :
    ⟪gaussianCoordinateL2 ν K hν a, gaussianCoordinateL2 ν K hν b⟫_ℝ = K a b := by
  rw [L2.inner_def]
  have H := gaussianCoordinateLaws_covariance ν K hν hps a b
  rw [covariance_eq_sub (gaussianCoordinate_memLp ν K hν a) (gaussianCoordinate_memLp ν K hν b),
    gaussianCoordinate_mean_zero ν K hν a,gaussianCoordinate_mean_zero ν K hν b,
    zero_mul,sub_zero] at H
  rw [← H]
  apply integral_congr_ae
  filter_upwards [gaussianCoordinateL2_ae ν K hν a,gaussianCoordinateL2_ae ν K hν b] with x ha hb
  rw [ha,hb,Real.inner_apply]
  simp [Pi.mul_apply,mul_comm]

end Green17.SymmetricChaos
end
