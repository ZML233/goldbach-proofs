import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Analysis.Fourier.BoundedContinuousFunctionChar
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Conjectures.BenGreen.BinaryStepCount.Pack008
import Conjectures.BenGreen.BinaryStepCount.Pack031
import Conjectures.BenGreen.BinaryStepCount.Pack035

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/WickPolynomialAlgebra.lean
section
open MvPolynomial
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {J : Type*}

noncomputable def covarianceWickPoly (K : J → J → ℝ) : List J → MvPolynomial J ℝ
  | [] => 1
  | a::L => X a * covarianceWickPoly K L -
      ∑ j : Fin L.length, C (K a (L.get j)) * covarianceWickPoly K (L.eraseIdx j.val)
termination_by L => L.length
decreasing_by
  all_goals simp only [List.length_cons, List.length_eraseIdx]
  all_goals first | omega | (split <;> omega)

theorem eval_covarianceWickPoly (K : J → J → ℝ) (x : J → ℝ) (L : List J) :
    eval x (covarianceWickPoly K L) = covarianceWick K x L := by
  match L with
  | [] => simp [covarianceWickPoly]
  | a::L =>
    rw [covarianceWickPoly, covarianceWick_cons]
    simp only [map_sub,map_mul,eval_X,map_sum,eval_C]
    congr 1
    · rw [eval_covarianceWickPoly]
    · exact Finset.sum_congr rfl (fun j _ => by rw [eval_covarianceWickPoly])
termination_by L.length
decreasing_by
  all_goals simp only [List.length_cons, List.length_eraseIdx]
  all_goals first | omega | (split <;> omega)

noncomputable def wickLinearPoly (K : J → J → ℝ) : WickLinearCombination J → MvPolynomial J ℝ
  | [] => 0
  | (c,L)::T => C c * covarianceWickPoly K L + wickLinearPoly K T

theorem eval_wickLinearPoly (K : J → J → ℝ) (x : J → ℝ) (T : WickLinearCombination J) :
    eval x (wickLinearPoly K T) = wickLinearEval K x T := by
  induction T with
  | nil => simp [wickLinearPoly,wickLinearEval]
  | cons t T ih =>
    rcases t with ⟨c,L⟩
    change eval x (C c * covarianceWickPoly K L + wickLinearPoly K T) =
      c * covarianceWick K x L + wickLinearEval K x T
    rw [map_add,map_mul,eval_C,eval_covarianceWickPoly,ih]

theorem monomial_exists_word (u : J →₀ ℕ) (c : ℝ) :
    ∃ L : List J, ∀ x : J → ℝ, eval x (monomial u c) = c * (L.map x).prod := by
  have h (v : J →₀ ℕ) (a : ℝ) := induction_on_monomial
    (motive := fun p => ∃ b : ℝ, ∃ L : List J, ∀ x : J → ℝ, eval x p = b * (L.map x).prod)
    (fun b => ⟨b,[],fun x => by simp⟩)
    (fun p j ⟨b,L,hL⟩ => ⟨b,j::L,fun x => by
      rw [map_mul,eval_X,hL,List.map_cons,List.prod_cons]; ring⟩) v a
  obtain ⟨b,L,hL⟩ := h u c
  have hb : c=b := by simpa [eval_monomial,Finsupp.prod] using hL (fun _ => 1)
  exact ⟨L,fun x => hb ▸ hL x⟩

end Green17.SymmetricChaos
end

-- Green17/PhaseGaussianTail.lean
section
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped BigOperators Topology MatrixOrder
namespace Green17

theorem expMoment_taylor_tail {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (g : X → ℝ) (hg : Integrable (fun x => Real.exp (2*|g x|)) μ)
    (hgpow : ∀ k : ℕ, Integrable (fun x => (g x)^k) μ) :
    ∀ ε : ℝ, 0 < ε →
      ∃ n : ℕ, Even (n+1) ∧ (∫ x, (g x)^(n+1) ∂μ)/(n.factorial:ℝ) < ε := by
  intro ε hε
  let M := ∫ x, Real.exp (2*|g x|) ∂μ
  have hp : Tendsto (fun m : ℕ => (1/2:ℝ)^(m+1)*M) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ)<1)
    simpa only [pow_succ, mul_zero, zero_mul] using ((h.mul_const (1/2:ℝ)).mul_const M)
  obtain ⟨m,hm⟩ := ((tendsto_order.mp hp).2 ε hε).exists
  let p := 2*(m+1)
  let n := p-1
  have hpn : n+1=p := by dsimp [n,p]; omega
  have even : Even (n+1) := by rw [hpn]; exact ⟨m+1,two_mul _⟩
  have hs (m : ℕ) : 2*(m+1) ≤ 2^(m+1) := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ]; omega
  have hs' : (p:ℝ) ≤ (2:ℝ)^(m+1) := by exact_mod_cast hs m
  have hcoef : (p:ℝ)*(1/2:ℝ)^p ≤ (1/2:ℝ)^(m+1) := by
    refine (mul_le_mul_of_nonneg_right hs' (by positivity)).trans_eq ?_
    dsimp [p]
    rw [pow_mul, ← mul_pow]
    norm_num
  have hpoint (x : X) : (g x)^(n+1)/(n.factorial:ℝ) ≤
      (1/2:ℝ)^(m+1) * Real.exp (2*|g x|) := by
    have h := Real.pow_div_factorial_le_exp (x := 2*|g x|) (by positivity) p
    rw [mul_pow] at h
    have hfact : (p.factorial:ℝ) = (p:ℝ)*(n.factorial:ℝ) := by
      rw [← hpn, Nat.factorial_succ]
      norm_num
    have he : (g x)^(n+1)/(n.factorial:ℝ) =
        ((p:ℝ)*(1/2:ℝ)^p) * ((2:ℝ)^p * |g x|^p / (p.factorial:ℝ)) := by
      rw [← even.pow_abs, hpn, hfact]
      have hpos : (p:ℝ) ≠ 0 := by dsimp [p]; positivity
      field_simp
      rw [← mul_pow, ← mul_pow]
      congr 1
      ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
      (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le)
  refine ⟨n,even,?_⟩
  rw [← integral_div]
  have hh := integral_mono_ae ((hgpow (n+1)).div_const (n.factorial:ℝ))
    (hg.const_mul ((1/2:ℝ)^(m+1))) (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul] at hh
  exact hh.trans_lt hm

namespace SymmetricChaos
open HermiteProduct

set_option maxHeartbeats 500000 in
theorem gaussianLinear_exp_abs_integrable {J : Type*} [Fintype J] (v : J → ℝ) :
    Integrable (fun x : J → ℝ => Real.exp (2*|∑ j, v j*x j|)) (std J) := by
  have h (a : ℝ) : Integrable (fun x : J → ℝ => Real.exp (a*∑ j, v j*x j)) (std J) := by
    simp only [Finset.mul_sum, Real.exp_sum, ← mul_assoc]
    have hprod := Integrable.fintype_prod (ι := J) (E := ℝ) (𝕜 := ℝ)
      (μ := fun _ : J => gaussianReal 0 1)
      (f := fun (j : J) (x : ℝ) => Real.exp ((a * v j) * x))
      (fun j => integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (a * v j))
    unfold std
    exact hprod
  have hp := h 2
  have hn := h (-2)
  refine (hp.add hn).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · apply Measurable.aestronglyMeasurable
    fun_prop
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
    by_cases hx : 0 ≤ ∑ j, v j*x j
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_neg (lt_of_not_ge hx), mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le

end SymmetricChaos

end Green17
end

-- Green17/PrimitivePolynomialMoments.lean
section
open MeasureTheory Filter MvPolynomial Matrix
open scoped BigOperators Topology MatrixOrder
namespace Green17.SymmetricChaos
open HermiteProduct

variable {I J : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
variable [Fintype J] [DecidableEq J]

 
theorem primitive_polynomial_mean_limit
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (P : MvPolynomial J ℝ) :
    let q (i : I) (x : ιs i → ℝ) (j : J) := chaos ((B j).val i).val.ofLp x
    let S := Matrix.of (primitiveListCovariance ιs U D B)
    let z (x : J → ℝ) (j : J) := ∑ k, CFC.sqrt S j k * x k
    (∀ i, Integrable (fun x => eval (q i x) P) (std (ιs i))) ∧
    Integrable (fun x => eval (z x) P) (std J) ∧
    Tendsto (fun i => ∫ x, eval (q i x) P ∂std (ιs i)) (U : Filter I)
      (𝓝 (∫ x, eval (z x) P ∂std J)) := by
  dsimp only
  let q (i : I) (x : ιs i → ℝ) (j : J) := chaos ((B j).val i).val.ofLp x
  let S := Matrix.of (primitiveListCovariance ιs U D B)
  let z (x : J → ℝ) (j : J) := ∑ k, CFC.sqrt S j k * x k
  change (∀ i, Integrable (fun x => eval (q i x) P) (std (ιs i))) ∧
    Integrable (fun x => eval (z x) P) (std J) ∧
    Tendsto (fun i => ∫ x, eval (q i x) P ∂std (ιs i)) (U : Filter I)
      (𝓝 (∫ x, eval (z x) P ∂std J))
  induction P using MvPolynomial.induction_on' with
  | monomial v c =>
    obtain ⟨L,hL⟩ := monomial_exists_word v c
    simp_rw [hL]
    refine ⟨fun i => (primitive_monomial_integrable ιs U D hD B hB L i).const_mul c,
      (linear_gaussian_monomial_integrable (CFC.sqrt S) L).const_mul c, ?_⟩
    simp_rw [integral_const_mul]
    exact (primitive_moments_gaussian_reference ιs U D hD B hB L).const_mul c
  | add P Q hP hQ =>
    simp only [map_add]
    refine ⟨fun i => (hP.1 i).add (hQ.1 i), hP.2.1.add hQ.2.1, ?_⟩
    have hi (i : I) := integral_add (hP.1 i) (hQ.1 i)
    simp_rw [hi, integral_add hP.2.1 hQ.2.1]
    exact hP.2.2.add hQ.2.2

end Green17.SymmetricChaos
end

-- Green17/PrimitiveGaussianPhaseLimit.lean
section
open MeasureTheory ProbabilityTheory Filter WithLp Matrix
open scoped BigOperators Topology InnerProductSpace MatrixOrder
namespace Green17.SymmetricChaos
open HermiteProduct

variable {I J : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
variable [Fintype J] [DecidableEq J]

 
theorem primitive_gaussian_phase_limit
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (c : J → ℝ) :
    let S := Matrix.of (primitiveListCovariance ιs U D B)
    Tendsto (fun i => ∫ x : ιs i → ℝ, smoothPhase 1 (∑ j, c j * chaos ((B j).val i).val.ofLp x)
        ∂std (ιs i)) (U : Filter I)
      (𝓝 (∫ x : J → ℝ, smoothPhase 1 (∑ j, c j * ∑ k, CFC.sqrt S j k*x k) ∂std J)) := by
  dsimp only
  letI : ∀ i, IsProbabilityMeasure (std (ιs i)) :=
    fun i => inferInstanceAs (IsProbabilityMeasure (Measure.pi
      (fun _ : ιs i => gaussianReal 0 1)))
  letI : IsProbabilityMeasure (std J) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : J => gaussianReal 0 1)))
  let S := Matrix.of (primitiveListCovariance ιs U D B)
  let f (i : I) (x : ιs i → ℝ) := ∑ j, c j * chaos ((B j).val i).val.ofLp x
  let g (x : J → ℝ) := ∑ j, c j * ∑ k, CFC.sqrt S j k*x k
  change Tendsto (fun i => ∫ x, smoothPhase 1 (f i x) ∂std (ιs i))
    (U : Filter I) (𝓝 (∫ x, smoothPhase 1 (g x) ∂std J))
  have hf (i : I) (p : ℕ) : Integrable (fun x => (f i x)^p) (std (ιs i)) :=
    finiteLinearPower_integrable c _ p
      (fun u => primitive_monomial_integrable ιs U D hD B hB (List.ofFn u) i)
  have hg (p : ℕ) : Integrable (fun x => (g x)^p) (std J) :=
    finiteLinearPower_integrable c _ p
      (fun u => linear_gaussian_monomial_integrable (CFC.sqrt S) (List.ofFn u))
  have hge : Integrable (fun x => Real.exp (2*|g x|)) (std J) := by
    let v (k : J) := ∑ j, c j*CFC.sqrt S j k
    have he (x : J → ℝ) : g x = ∑ k, v k*x k := by
      dsimp [g,v]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    simpa only [← he] using gaussianLinear_exp_abs_integrable v
  apply tendsto_phase_integral_of_moments (fun i => ιs i → ℝ) (fun i => std (ιs i)) f g hf hg
  · exact fun p => primitive_projection_moment_limit ιs U D hD B hB c p
  · exact expMoment_taylor_tail g hge hg

end Green17.SymmetricChaos
end

-- Green17/PrimitiveVectorLaw.lean
section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped BigOperators Topology RealInnerProductSpace MatrixOrder
namespace Green17.SymmetricChaos
open HermiteProduct

variable {I J : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
variable [Fintype J] [DecidableEq J]

noncomputable def primitiveVector (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) (x : ιs i → ℝ) : EuclideanSpace ℝ J :=
  toLp 2 (fun j => chaos ((B j).val i).val.ofLp x)

theorem continuous_primitiveVector (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j))) (i : I) :
    Continuous (primitiveVector ιs D B i) := by
  unfold primitiveVector
  exact (PiLp.continuous_toLp 2 (fun _ : J => ℝ)).comp (continuous_pi fun j => continuous_chaos _)

noncomputable def primitiveVectorLaw (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) : Measure (EuclideanSpace ℝ J) :=
  (std (ιs i)).map (primitiveVector ιs D B i)

instance primitiveVectorLaw_isProbabilityMeasure (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j))) (i : I) :
    IsProbabilityMeasure (primitiveVectorLaw ιs D B i) := by
  letI : IsProbabilityMeasure (std (ιs i)) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : ιs i => gaussianReal 0 1)))
  exact (Measure.isProbabilityMeasure_map_iff (continuous_primitiveVector ιs D B i).measurable.aemeasurable).2 inferInstance

theorem primitiveVectorLaw_charFun (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) (t : EuclideanSpace ℝ J) :
    charFun (primitiveVectorLaw ιs D B i) t =
      ∫ x : ιs i → ℝ, smoothPhase 1 (∑ j, t.ofLp j * chaos ((B j).val i).val.ofLp x) ∂std (ιs i) := by
  rw [charFun_apply, primitiveVectorLaw,
    integral_map (continuous_primitiveVector ιs D B i).measurable.aemeasurable (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with x
  simp [primitiveVector, smoothPhase, PiLp.inner_apply, mul_comm]

theorem referenceGaussian_charFun (S : Matrix J J ℝ) (t : EuclideanSpace ℝ J) :
    charFun (multivariateGaussian 0 S) t =
      ∫ x : J → ℝ, smoothPhase 1 (∑ j, t.ofLp j * ∑ k, CFC.sqrt S j k*x k) ∂std J := by
  rw [charFun_apply, multivariateGaussian]
  let M := CFC.sqrt S
  have hf : (fun x : EuclideanSpace ℝ J => 0 + Matrix.toEuclideanCLM (𝕜 := ℝ) M x) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M : EuclideanSpace ℝ J → EuclideanSpace ℝ J) := by
    funext x
    exact zero_add _
  change (∫ y, Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I)
    ∂(stdGaussian (EuclideanSpace ℝ J)).map (fun x => 0 + Matrix.toEuclideanCLM (𝕜 := ℝ) M x)) = _
  rw [hf, ← map_pi_eq_stdGaussian]
  rw [integral_map (Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous.measurable.aemeasurable
      (by fun_prop)]
  rw [integral_map (by fun_prop) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with x
  simp [Matrix.mulVec,dotProduct,PiLp.inner_apply,smoothPhase,M,mul_comm]

 
theorem primitiveVectorLaw_charFun_tendsto
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (t : EuclideanSpace ℝ J) :
    Tendsto (fun i => charFun (primitiveVectorLaw ιs D B i) t) (U : Filter I)
      (𝓝 (charFun (multivariateGaussian 0 (Matrix.of (primitiveListCovariance ιs U D B))) t)) := by
  simp_rw [primitiveVectorLaw_charFun, referenceGaussian_charFun]
  exact primitive_gaussian_phase_limit ιs U D hD B hB t.ofLp

end Green17.SymmetricChaos
end

-- Green17/PrimitiveWeakLimit.lean
section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp BoundedContinuousFunction Real
open scoped BigOperators Topology RealInnerProductSpace ENNReal
namespace Green17.SymmetricChaos
open HermiteProduct

variable {I J : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
variable [Fintype J] [DecidableEq J]

set_option maxHeartbeats 1600000 in
theorem primitiveVectorLaw_secondMoment_bound (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : I,
      Integrable (fun z : EuclideanSpace ℝ J => ‖z‖ ^ 2) (primitiveVectorLaw ιs D B i) ∧
      (∫ z : EuclideanSpace ℝ J, ‖z‖ ^ 2 ∂primitiveVectorLaw ιs D B i) ≤ C := by
  classical
  choose R hR using fun j => (B j).property
  let C j := ((D j).factorial : ℝ) * max (R j) 0 ^ 2
  refine ⟨∑ j, C j, Finset.sum_nonneg (fun j _ => by dsimp [C]; positivity), fun i => ?_⟩
  let v := primitiveVector ιs D B i
  have hv := continuous_primitiveVector ιs D B i
  have hfun : (fun x => ‖v x‖ ^ 2) = fun x : ιs i → ℝ =>
      ∑ j, chaos ((B j).val i).val.ofLp x * chaos ((B j).val i).val.ofLp x := by
    funext x
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    change chaos ((B j).val i).val.ofLp x ^ 2 = _
    ring
  have hi j := integrable_chaos_mul ((B j).val i).val.ofLp ((B j).val i).val.ofLp
  have hm : AEMeasurable v (std (ιs i)) := hv.measurable.aemeasurable
  change Integrable _ ((std (ιs i)).map v) ∧ (∫ z, ‖z‖ ^ 2 ∂(std (ιs i)).map v) ≤ _
  constructor
  · apply (integrable_map_measure (by fun_prop) hm).2
    change Integrable (fun x => ‖v x‖ ^ 2) _
    rw [hfun]
    exact integrable_finsetSum _ (fun j _ => hi j)
  · rw [integral_map hm (by fun_prop), hfun, integral_finsetSum _ (fun j _ => hi j)]
    refine Finset.sum_le_sum fun j _ => (integral_chaos_sq_le _).trans ?_
    have hnorm : wordNorm ((B j).val i).val.ofLp = ‖(B j).val i‖ := by
      change _ = ‖((B j).val i).val‖
      simpa using wordNorm_eq_toLp_norm ((B j).val i).val.ofLp
    rw [hnorm]
    dsimp [C]
    gcongr
    exact (hR j i).trans (le_max_left _ _)

set_option maxHeartbeats 1600000 in
theorem isTightMeasureSet_of_uniformSecondMoment
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : I → Measure E) [∀ i, IsFiniteMeasure (μ i)]
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i, Integrable (fun z => ‖z‖ ^ 2) (μ i) ∧ (∫ z, ‖z‖ ^ 2 ∂μ i) ≤ C) :
    IsTightMeasureSet (Set.range μ) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  by_cases he : ε = ⊤
  · exact ⟨∅, isCompact_empty, by simp [he]⟩
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' he
  let R := 1 + C / ε.toReal
  have hR : 0 < R := by dsimp [R]; positivity
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [div_nonneg hC hεr.le]
  have hRε : C ≤ R ^ 2 * ε.toReal := by
    have hq : C / ε.toReal ≤ R := by dsimp [R]; linarith
    have hm := (div_le_iff₀ hεr).mp hq
    exact hm.trans (mul_le_mul_of_nonneg_right (by nlinarith) hεr.le)
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, ?_⟩
  rintro _ ⟨i,rfl⟩
  have hs : (Metric.closedBall (0:E) R)ᶜ ⊆ {z : E | R ^ 2 ≤ ‖z‖ ^ 2} := by
    intro z hz
    have hz' : R < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    exact (pow_le_pow_left₀ hR.le hz'.le 2)
  refine (measure_mono hs).trans ?_
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) he]
  have hm := (mul_meas_ge_le_integral_of_nonneg (μ := μ i)
    (Eventually.of_forall fun z => sq_nonneg ‖z‖) (h i).1 (R ^ 2)).trans (h i).2
  change R ^ 2 * ((μ i) {z : E | R ^ 2 ≤ ‖z‖ ^ 2}).toReal ≤ C at hm
  exact le_of_mul_le_mul_left (hm.trans hRε) (sq_pos_of_pos hR)

set_option maxHeartbeats 1600000 in
noncomputable def primitiveVectorProbability (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) : ProbabilityMeasure (EuclideanSpace ℝ J) :=
  ⟨primitiveVectorLaw ιs D B i, inferInstance⟩

set_option maxHeartbeats 1600000 in
theorem euclideanWeak_of_tight_of_charFun {F : Filter I}
    {μ : I → ProbabilityMeasure (EuclideanSpace ℝ J)}
    {ν : ProbabilityMeasure (EuclideanSpace ℝ J)}
    (ht : IsTightMeasureSet (Set.range fun i => (μ i : Measure (EuclideanSpace ℝ J))))
    (hc : ∀ t : EuclideanSpace ℝ J,
      Tendsto (fun i => charFun (μ i : Measure (EuclideanSpace ℝ J)) t) F
        (𝓝 (charFun (ν : Measure (EuclideanSpace ℝ J)) t))) :
    Tendsto μ F (𝓝 ν) := by
  refine ProbabilityMeasure.tendsto_of_tight_of_separatesPoints (𝕜 := ℂ) ht
    (A := charPoly continuous_probChar (L := innerₗ (EuclideanSpace ℝ J)) continuous_inner) ?_ ?_
  · refine separatesPoints_charPoly continuous_probChar probChar_ne_one _ ?_
    exact fun v hv => DFunLike.ne_iff.mpr ⟨v, inner_self_ne_zero.mpr hv⟩
  · exact fun _ => ProbabilityMeasure.tendsto_charPoly_of_tendsto_charFun hc

 
set_option maxHeartbeats 1600000 in
theorem primitiveVectorProbability_tendsto
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ) :
    Tendsto (primitiveVectorProbability ιs D B) (U : Filter I)
      (𝓝 (⟨multivariateGaussian 0 (Matrix.of (primitiveListCovariance ιs U D B)), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ J))) := by
  obtain ⟨C,hC,h⟩ := primitiveVectorLaw_secondMoment_bound ιs D B
  have ht := isTightMeasureSet_of_uniformSecondMoment (primitiveVectorLaw ιs D B) C hC h
  refine euclideanWeak_of_tight_of_charFun (μ := primitiveVectorProbability ιs D B) ?_ ?_
  · exact ht
  · intro t
    exact primitiveVectorLaw_charFun_tendsto ιs U D hD B hB t

 
set_option maxHeartbeats 1600000 in
theorem primitiveVector_phase_tendsto
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (P : EuclideanSpace ℝ J → ℝ) (hP : Continuous P) (t : ℝ) :
    Tendsto (fun i => ∫ x : ιs i → ℝ, smoothPhase t (P (primitiveVector ιs D B i x)) ∂std (ιs i))
      (U : Filter I)
      (𝓝 (∫ z, smoothPhase t (P z) ∂multivariateGaussian 0 (Matrix.of (primitiveListCovariance ιs U D B)))) := by
  have hc : Continuous (fun z => smoothPhase t (P z)) := by unfold smoothPhase; fun_prop
  let g : EuclideanSpace ℝ J →ᵇ ℂ := BoundedContinuousFunction.mkOfBound
    ⟨_,hc⟩ 2 (fun x y => by
      rw [dist_eq_norm]
      refine (norm_sub_le _ _).trans ?_
      change ‖smoothPhase t (P x)‖ + ‖smoothPhase t (P y)‖ ≤ 2
      norm_num [smoothPhase_norm])
  have hw := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (primitiveVectorProbability_tendsto ιs U D hD B hB) g
  change Tendsto (fun i => ∫ z, smoothPhase t (P z) ∂primitiveVectorLaw ιs D B i)
    (U : Filter I) _ at hw
  have he (i : I) : (∫ z, smoothPhase t (P z) ∂primitiveVectorLaw ιs D B i) =
      ∫ x : ιs i → ℝ, smoothPhase t (P (primitiveVector ιs D B i x)) ∂std (ιs i) := by
    rw [primitiveVectorLaw, integral_map
      (continuous_primitiveVector ιs D B i).measurable.aemeasurable hc.aestronglyMeasurable]
  simpa only [he, g, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk,
    ProbabilityMeasure.coe_mk] using hw

end Green17.SymmetricChaos
end

-- Green17/CountableGaussianTightness.lean
section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace Green17.SymmetricChaos

 
theorem tight_countable_real_of_tight_coords {I : Type*} (μ : I → Measure (ℕ → ℝ))
    (h : ∀ j : ℕ, IsTightMeasureSet (Set.range fun i => (μ i).map fun x => x j)) :
    IsTightMeasureSet (Set.range μ) := by
  classical
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  let w (j : ℕ) : ℝ≥0∞ := 2 ^ (-1 - (j : ℤ))
  have hw (j : ℕ) : 0 < ε * w j := by
    apply ENNReal.mul_pos hε.ne'
    change (2 : ℝ≥0∞) ^ (-1 - (j : ℤ)) ≠ 0
    rw [show -1 - (j : ℤ) = -((j + 1 : ℕ) : ℤ) by omega, ENNReal.zpow_neg, zpow_natCast]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.top_ne_ofNat.symm)
  choose K hK hc using fun j =>
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (h j) (ε * w j) (hw j)
  refine ⟨Set.pi Set.univ K, (by convert isCompact_pi_infinite hK using 1; ext x; simp [Set.mem_pi]), ?_⟩
  rintro _ ⟨i,rfl⟩
  have he : (Set.pi Set.univ K)ᶜ = ⋃ j : ℕ, (fun x : ℕ → ℝ => x j) ⁻¹' (K j)ᶜ := by
    ext x
    simp [Set.mem_pi]
  rw [he]
  refine (measure_iUnion_le _).trans ?_
  calc
    _ ≤ ∑' j, ε * w j := by
      apply ENNReal.tsum_le_tsum
      intro j
      rw [← Measure.map_apply (measurable_pi_apply j) (hK j).isClosed.measurableSet.compl]
      exact hc j _ ⟨i,rfl⟩
    _ = ε := by rw [ENNReal.tsum_mul_left]; simp [w, ENNReal.tsum_two_zpow_neg_add_one]

 
theorem exists_countable_real_probability_limit {I : Type*} (U : Ultrafilter I)
    (μ : I → ProbabilityMeasure (ℕ → ℝ))
    (h : ∀ j : ℕ, IsTightMeasureSet
      (Set.range fun i => (μ i : Measure (ℕ → ℝ)).map fun x => x j)) :
    ∃ ν : ProbabilityMeasure (ℕ → ℝ), Tendsto μ (U : Filter I) (𝓝 ν) := by
  have ht := tight_countable_real_of_tight_coords (fun i => (μ i : Measure (ℕ → ℝ))) h
  have he : {((m : ProbabilityMeasure (ℕ → ℝ)) : Measure (ℕ → ℝ)) | m ∈ Set.range μ} =
      Set.range (fun i => (μ i : Measure (ℕ → ℝ))) := by
    ext m
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨μ i,⟨i,rfl⟩,rfl⟩
  have hc : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet (by rw [he]; exact ht)
  obtain ⟨ν,_,hν⟩ := hc.ultrafilter_le_nhds (U.map μ)
    (.trans (by simp) (monotone_principal subset_closure))
  exact ⟨ν,hν⟩

end Green17.SymmetricChaos
end

-- Green17/FiniteWickPhase.lean
section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct

variable {I J : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
variable [Fintype J] [DecidableEq J]

theorem primitiveWick_phase_tendsto (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (L : List J) (t : ℝ) :
    Tendsto (fun i => ∫ x, smoothPhase t
      ((canonicalListWickL2 D (fun j => ((B j).val i).val.ofLp) L) x) ∂std (ιs i))
      (U : Filter I) (𝓝 (∫ z : EuclideanSpace ℝ J, smoothPhase t
        (covarianceWick (primitiveListCovariance ιs U D B) z.ofLp L)
        ∂multivariateGaussian 0 (Matrix.of (primitiveListCovariance ιs U D B)))) := by
  let P : EuclideanSpace ℝ J → ℝ := fun z =>
    covarianceWick (primitiveListCovariance ιs U D B) z.ofLp L
  have hP : Continuous P := continuous_covarianceWick_comp _ _ (fun j => by fun_prop) _
  have hmain := primitiveVector_phase_tendsto ιs U D hD B hB P hP t
  obtain ⟨F,_,hae,hclose⟩ := primitiveWickPolynomial_approx ιs U D hD B hB L
  let W (i : I) := canonicalListWickL2 D (fun j => ((B j).val i).val.ofLp) L
  let A (i : I) := ∫ x, smoothPhase t (W i x) ∂std (ιs i)
  let C (i : I) := ∫ x : ιs i → ℝ, smoothPhase t (P (primitiveVector ιs D B i x)) ∂std (ιs i)
  have hsmall : Tendsto (fun i => C i - A i) (U : Filter I) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have hb : Tendsto (fun i => ‖t‖ * ‖F i - W i‖) (U : Filter I) (𝓝 0) := by
      simpa using hclose.const_mul ‖t‖
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hb
    refine .of_forall fun i => ?_
    letI : IsProbabilityMeasure (std (ιs i)) := inferInstanceAs
      (IsProbabilityMeasure (Measure.pi (fun _ : ιs i => gaussianReal 0 1)))
    have he : (∫ x, smoothPhase t (F i x) ∂std (ιs i)) = C i := by
      apply integral_congr_ae
      filter_upwards [hae i] with x hx
      exact congrArg (smoothPhase t) hx
    change ‖C i - A i‖ ≤ _
    rw [← he]
    exact norm_integral_smoothPhase_sub_le t (F i) (W i)
  have h := hmain.sub hsmall
  change Tendsto (fun i => C i - (C i - A i)) _ _ at h
  simpa [A, W] using h

end Green17.SymmetricChaos
end

-- Green17/CountablePrimitiveModel.lean
section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct

variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

noncomputable def countablePrimitiveProbability
    (D : ℕ → ℕ) (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) : ProbabilityMeasure (ℕ → ℝ) := by
  letI : IsProbabilityMeasure (std (ιs i)) := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi (fun _ : ιs i => gaussianReal 0 1)))
  let p : ProbabilityMeasure (ιs i → ℝ) := ⟨std (ιs i),inferInstance⟩
  exact p.map (fun x j => chaos ((B j).val i).val.ofLp x)

theorem countablePrimitiveProbability_coord_tight
    (D : ℕ → ℕ) (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (j : ℕ) :
    IsTightMeasureSet (Set.range fun i =>
      (countablePrimitiveProbability ιs D B i : Measure (ℕ → ℝ)).map fun x => x j) := by
  let μ (i : I) := (std (ιs i)).map (chaos ((B j).val i).val.ofLp)
  have he (i : I) : (countablePrimitiveProbability ιs D B i : Measure (ℕ → ℝ)).map
      (fun x => x j) = μ i := by
    change ((std (ιs i)).map (fun x k => chaos ((B k).val i).val.ofLp x)).map _ = _
    rw [Measure.map_map (measurable_pi_apply _) (Measurable.of_eval (fun k => (continuous_chaos _).measurable))]
    rfl
  simp_rw [he]
  letI (i : I) : IsProbabilityMeasure (μ i) :=
    letI : IsProbabilityMeasure (std (ιs i)) := inferInstanceAs
      (IsProbabilityMeasure (Measure.pi (fun _ : ιs i => gaussianReal 0 1)))
    (Measure.isProbabilityMeasure_map_iff (continuous_chaos _).measurable.aemeasurable).2 inferInstance
  obtain ⟨R,hR⟩ := (B j).property
  refine isTightMeasureSet_of_uniformSecondMoment μ ((D j).factorial * max R 0 ^ 2) (by positivity) fun i => ?_
  let Y := chaos ((B j).val i).val.ofLp
  have hm := (continuous_chaos ((B j).val i).val.ofLp).measurable.aemeasurable (μ := std (ιs i))
  change Integrable (fun z : ℝ => ‖z‖^2) ((std (ιs i)).map Y) ∧ _
  constructor
  · apply (integrable_map_measure (by fun_prop) hm).2
    simpa [Function.comp_def,Real.norm_eq_abs,sq_abs,pow_two] using
      integrable_chaos_mul ((B j).val i).val.ofLp ((B j).val i).val.ofLp
  · change (∫ z : ℝ, ‖z‖^2 ∂(std (ιs i)).map Y) ≤ _
    rw [integral_map hm (by fun_prop)]
    simp only [Real.norm_eq_abs,sq_abs]
    simp only [pow_two]
    refine (integral_chaos_sq_le _).trans ?_
    rw [wordNorm_eq_toLp_norm]
    have hb : ‖toLp 2 ((B j).val i).val.ofLp‖ ≤ max R 0 := (hR i).trans (le_max_left _ _)
    gcongr
    simpa only [pow_two] using pow_le_pow_left₀ (norm_nonneg _) hb 2

 
theorem exists_countable_primitive_model (U : Ultrafilter I)
    (D : ℕ → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ) :
    ∃ ν : ProbabilityMeasure (ℕ → ℝ),
      Tendsto (countablePrimitiveProbability ιs D B) (U : Filter I) (𝓝 ν) ∧
      ∀ (J : Type) [Fintype J] [DecidableEq J] (f : J → ℕ),
        (ν.map (fun x => toLp 2 (fun j => x (f j))) : Measure (EuclideanSpace ℝ J)) =
        multivariateGaussian 0 (Matrix.of (primitiveListCovariance ιs U (D ∘ f) (fun j => B (f j)))) := by
  obtain ⟨ν,hν⟩ := exists_countable_real_probability_limit U
    (countablePrimitiveProbability ιs D B) (countablePrimitiveProbability_coord_tight ιs D B)
  refine ⟨ν,hν,?_⟩
  intro J _ _ f
  let g : (ℕ → ℝ) → EuclideanSpace ℝ J := fun x => toLp 2 (fun j => x (f j))
  have hg : Continuous g := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => continuous_apply _)
  have hgν := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν hg
  have he (i : I) : (countablePrimitiveProbability ιs D B i).map g =
      primitiveVectorProbability ιs (D ∘ f) (fun j => B (f j)) i := by
    apply Subtype.ext
    change ((std (ιs i)).map (fun x k => chaos ((B k).val i).val.ofLp x)).map g = _
    rw [Measure.map_map hg.measurable (Measurable.of_eval (fun k => (continuous_chaos _).measurable))]
    rfl
  simp_rw [he] at hgν
  exact congrArg (fun m : ProbabilityMeasure (EuclideanSpace ℝ J) => m.toMeasure)
    (tendsto_nhds_unique hgν
      (primitiveVectorProbability_tendsto ιs U (D ∘ f) (fun j => hD (f j)) _ (fun j => hB (f j))))

end Green17.SymmetricChaos
end

-- Green17/FiniteWickLinear.lean
section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct

variable {I J : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

noncomputable def canonicalWickLinear (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j))) (i : I) :
    WickLinearCombination J → (ιs i → ℝ) →₂[std (ιs i)] ℝ
  | [] => 0
  | (c,L)::T => c • canonicalListWickL2 D (fun j => ((B j).val i).val.ofLp) L +
      canonicalWickLinear D B i T

theorem primitiveWickLinear_approx (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (T : WickLinearCombination J) :
    ∃ F : (i : I) → (ιs i → ℝ) →₂[std (ιs i)] ℝ,
      UniformlyGraded ιs F ∧
      (∀ i, (F i : (ιs i → ℝ) → ℝ) =ᵐ[std (ιs i)] fun x =>
        wickLinearEval (primitiveListCovariance ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) T) ∧
      Tendsto (fun i => ‖F i - canonicalWickLinear ιs D B i T‖) (U : Filter I) (𝓝 0) := by
  induction T with
  | nil =>
    refine ⟨fun _ => 0, UniformlyGraded.zero ιs, fun i => ?_, ?_⟩
    · filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := std (ιs i))] with x hx
      simpa only [wickLinearEval,List.map_nil,List.sum_nil,Pi.zero_apply] using hx
    · simp only [canonicalWickLinear,sub_self,norm_zero]
      exact tendsto_const_nhds
  | cons t T ih =>
    obtain ⟨c,L⟩ := t
    obtain ⟨F,hF,hfa,hfd⟩ := primitiveWickPolynomial_approx ιs U D hD B hB L
    obtain ⟨G,hG,hga,hgd⟩ := ih
    let V : (i : I) → (ιs i → ℝ) →₂[std (ιs i)] ℝ := fun i => c • F i + G i
    refine ⟨V, UniformlyGraded.add ιs (UniformlyGraded.smul ιs (fun _ => c) hF) hG, fun i => ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add (c • F i) (G i), Lp.coeFn_smul c (F i),hfa i,hga i]
        with x ha hs hf hg
      change V i x = c * covarianceWick (primitiveListCovariance ιs U D B)
        (fun j => chaos ((B j).val i).val.ofLp x) L +
        wickLinearEval (primitiveListCovariance ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) T
      change V i x = _ at ha
      rw [ha]
      change (c • F i) x + G i x = _
      rw [hs]
      change c * F i x + G i x = _
      rw [hf,hg]
    · have hS : Tendsto (fun i => ‖c‖ * ‖F i - canonicalListWickL2 D (fun j => ((B j).val i).val.ofLp) L‖ +
          ‖G i - canonicalWickLinear ιs D B i T‖) (U : Filter I) (𝓝 0) := by
        simpa using (hfd.const_mul ‖c‖).add hgd
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hS
      refine Eventually.of_forall fun i => ?_
      unfold V
      rw [canonicalWickLinear, add_sub_add_comm, ← smul_sub]
      exact (norm_add_le _ _).trans (by rw [norm_smul])

variable [Fintype J] [DecidableEq J]

theorem primitiveWickLinear_phase_tendsto (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (L : WickLinearCombination J) (t : ℝ) :
    Tendsto (fun i => ∫ x, smoothPhase t
      ((canonicalWickLinear ιs D B i L) x) ∂std (ιs i))
      (U : Filter I) (𝓝 (∫ z : EuclideanSpace ℝ J, smoothPhase t
        (wickLinearEval (primitiveListCovariance ιs U D B) z.ofLp L)
        ∂multivariateGaussian 0 (Matrix.of (primitiveListCovariance ιs U D B)))) := by
  let P : EuclideanSpace ℝ J → ℝ := fun z =>
    wickLinearEval (primitiveListCovariance ιs U D B) z.ofLp L
  have hP : Continuous P := continuous_wickLinearEval_comp _ _ (fun j => by fun_prop) _
  have hmain := primitiveVector_phase_tendsto ιs U D hD B hB P hP t
  obtain ⟨F,_,hae,hclose⟩ := primitiveWickLinear_approx ιs U D hD B hB L
  let W (i : I) := canonicalWickLinear ιs D B i L
  let A (i : I) := ∫ x, smoothPhase t (W i x) ∂std (ιs i)
  let C (i : I) := ∫ x : ιs i → ℝ, smoothPhase t (P (primitiveVector ιs D B i x)) ∂std (ιs i)
  have hsmall : Tendsto (fun i => C i - A i) (U : Filter I) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have hb : Tendsto (fun i => ‖t‖ * ‖F i - W i‖) (U : Filter I) (𝓝 0) := by
      simpa using hclose.const_mul ‖t‖
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hb
    refine .of_forall fun i => ?_
    letI : IsProbabilityMeasure (std (ιs i)) := inferInstanceAs
      (IsProbabilityMeasure (Measure.pi (fun _ : ιs i => gaussianReal 0 1)))
    have he : (∫ x, smoothPhase t (F i x) ∂std (ιs i)) = C i := by
      apply integral_congr_ae
      filter_upwards [hae i] with x hx
      exact congrArg (smoothPhase t) hx
    change ‖C i - A i‖ ≤ _
    rw [← he]
    exact norm_integral_smoothPhase_sub_le t (F i) (W i)
  have h := hmain.sub hsmall
  change Tendsto (fun i => C i - (C i - A i)) _ _ at h
  simpa [A, W] using h

end Green17.SymmetricChaos
end

-- Green17/FiniteWickIsometry.lean
section
open MeasureTheory Filter MvPolynomial Matrix WithLp
open scoped BigOperators Topology MatrixOrder InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct

theorem lp2_norm_sq_eq_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (f : Ω →₂[μ] ℝ) : ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial, pow_two]

variable {I J : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
variable [Fintype J] [DecidableEq J]

 
theorem canonicalWickLinear_norm_limit (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (T : WickLinearCombination J) :
    let K := primitiveListCovariance ιs U D B
    let S := Matrix.of K
    Tendsto (fun i => ‖canonicalWickLinear ιs D B i T‖) (U : Filter I)
      (𝓝 (Real.sqrt (∫ x : J → ℝ, (wickLinearEval K (fun j => ∑ k, CFC.sqrt S j k*x k) T)^2
        ∂std J))) := by
  dsimp only
  let K := primitiveListCovariance ιs U D B
  let S := Matrix.of K
  let z (x : J → ℝ) (j : J) := ∑ k, CFC.sqrt S j k * x k
  let L := Real.sqrt (∫ x : J → ℝ, (wickLinearEval K (z x) T)^2 ∂std J)
  change Tendsto _ _ (𝓝 L)
  obtain ⟨F,_,hae,hδ⟩ := primitiveWickLinear_approx ιs U D hD B hB T
  let W (i : I) := canonicalWickLinear ιs D B i T
  have hp := (primitive_polynomial_mean_limit ιs U D hD B hB ((wickLinearPoly K T)^2)).2.2
  simp only [map_pow,eval_wickLinearPoly] at hp
  have he (i : I) : (∫ x : ιs i → ℝ,
        (wickLinearEval K (fun j => chaos ((B j).val i).val.ofLp x) T)^2 ∂std (ιs i)) = ‖F i‖^2 := by
    rw [lp2_norm_sq_eq_integral_sq]
    apply integral_congr_ae
    filter_upwards [hae i] with x hx
    rw [hx]
  simp_rw [he] at hp
  have hf : Tendsto (fun i => ‖F i‖) (U : Filter I) (𝓝 L) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hp
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h
  have hsmall : Tendsto (fun i => ‖F i‖ - ‖W i‖) (U : Filter I) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hδ
    exact Eventually.of_forall fun i => abs_norm_sub_norm_le (F i) (W i)
  simpa [W] using hf.sub hsmall

end Green17.SymmetricChaos
end

-- Green17/LpVectorWeakLaw.lean
section
open Filter MeasureTheory ProbabilityTheory WithLp
open scoped Topology BigOperators RealInnerProductSpace
namespace Green17.SymmetricChaos
open Green17

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (x : J → Ω →₂[μ] ℝ)

noncomputable def lpVectorRead (ω : Ω) : EuclideanSpace ℝ J :=
  toLp 2 (fun j => x j ω)

theorem aemeasurable_lpVectorRead : AEMeasurable (lpVectorRead μ x) μ :=
  ((PiLp.continuous_toLp 2 _).measurable).comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun j => (Lp.memLp (x j)).aestronglyMeasurable.aemeasurable)

noncomputable def lpVectorLaw : ProbabilityMeasure (EuclideanSpace ℝ J) :=
  ⟨μ.map (lpVectorRead μ x),
    (Measure.isProbabilityMeasure_map_iff (aemeasurable_lpVectorRead μ x)).mpr inferInstance⟩

theorem lpVectorLaw_second :
    Integrable (fun z => ‖z‖^2) (lpVectorLaw μ x : Measure (EuclideanSpace ℝ J)) ∧
    (∫ z, ‖z‖ ^ 2 ∂(lpVectorLaw μ x : Measure (EuclideanSpace ℝ J))) = ∑ j, ‖x j‖^2 := by
  have hfun : (fun ω => ‖lpVectorRead μ x ω‖ ^ 2) = fun ω => ∑ j, (x j ω)^2 := by
    funext ω
    rw [PiLp.norm_sq_eq_of_L2]
    simp [lpVectorRead, Real.norm_eq_abs, sq_abs]
  have hi j := (memLp_two_iff_integrable_sq (Lp.memLp (x j)).aestronglyMeasurable).mp (Lp.memLp (x j))
  change Integrable _ (μ.map (lpVectorRead μ x)) ∧
      (∫ z, ‖z‖ ^ 2 ∂μ.map (lpVectorRead μ x)) = _
  constructor
  · apply (integrable_map_measure (by fun_prop) (aemeasurable_lpVectorRead μ x)).2
    change Integrable (fun ω => ‖lpVectorRead μ x ω‖^2) μ
    rw [hfun]
    exact integrable_finsetSum _ (fun j _ => hi j)
  · rw [integral_map (aemeasurable_lpVectorRead μ x) (by fun_prop),hfun,
      integral_finsetSum _ (fun j _ => hi j)]
    exact Finset.sum_congr rfl (fun j _ => (lp2_norm_sq_eq_integral_sq (x j)).symm)

theorem lpVectorLaw_charFun (t : EuclideanSpace ℝ J) :
    charFun (lpVectorLaw μ x : Measure (EuclideanSpace ℝ J)) t =
      ∫ ω, smoothPhase 1 ((∑ j, (t j) • x j) ω) ∂μ := by
  change charFun (μ.map (lpVectorRead μ x)) t = _
  rw [charFun_apply,integral_map (aemeasurable_lpVectorRead μ x) (by fun_prop)]
  apply integral_congr_ae
  have he := (Lp.coeFn_finsetSum Finset.univ (fun j => (t j) • x j)).trans
    (eventuallyEq_sum (fun j _ => Lp.coeFn_smul (t j) (x j)))
  filter_upwards [he] with ω hw
  rw [hw]
  simp only [lpVectorRead,PiLp.inner_apply,Real.inner_apply,smoothPhase,Complex.ofReal_one,one_mul]
  congr 2
  apply congrArg Complex.ofReal
  simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul,mul_comm]

 
theorem lpVectorLaw_tendsto {I Ω₀ : Type*} [MeasurableSpace Ω₀]
    {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)] (U : Filter I)
    (ν : ∀ i, ProbabilityMeasure (Ω i)) (ν₀ : ProbabilityMeasure Ω₀)
    (f : ∀ i, J → Ω i →₂[(ν i : Measure (Ω i))] ℝ)
    (g : J → Ω₀ →₂[(ν₀ : Measure Ω₀)] ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hBudget : ∀ i, (∑ j, ‖f i j‖^2) ≤ B)
    (hP : ∀ c : J → ℝ, Tendsto
      (fun i => ∫ x, smoothPhase 1 ((∑ j, c j • f i j) x) ∂(ν i : Measure (Ω i))) U
        (𝓝 (∫ x, smoothPhase 1 ((∑ j, c j • g j) x) ∂(ν₀ : Measure Ω₀)))) :
    Tendsto (fun i => lpVectorLaw (ν i : Measure (Ω i)) (f i)) U
      (𝓝 (lpVectorLaw (ν₀ : Measure Ω₀) g)) := by
  apply euclideanWeak_of_tight_of_charFun
  · apply isTightMeasureSet_of_uniformSecondMoment _ B hB
    intro i
    obtain ⟨hi,he⟩ := lpVectorLaw_second (ν i : Measure (Ω i)) (f i)
    exact ⟨hi,he.trans_le (hBudget i)⟩
  · intro t
    simp_rw [lpVectorLaw_charFun]
    exact hP (fun j => t j)

end Green17.SymmetricChaos
end

-- Green17/FiniteRawWeakMixing.lean
section
open MeasureTheory Filter
open scoped Topology BigOperators BoundedContinuousFunction
namespace Green17.PhaseHaar

 
theorem finiteRaw_product_test_tendsto
    {I A E : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (U : Filter I) (μ : Measure A) [IsProbabilityMeasure μ]
    (ν : I → ProbabilityMeasure E) (ξ₀ : ProbabilityMeasure E)
    (hν : Tendsto ν U (𝓝 ξ₀)) (f : A → E →ᵇ ℂ) :
    Tendsto (fun i => ∫ z : A × E, f z.1 z.2 ∂μ.prod (ν i : Measure E))
      U (𝓝 (∫ z : A × E, f z.1 z.2 ∂μ.prod (ξ₀ : Measure E))) := by
  let e (z : A × E) := f z.1 z.2
  have he : Measurable e := measurable_from_prod_countable_right fun a => (f a).continuous.measurable
  have hB (z : A × E) : ‖e z‖ ≤ ∑ a, ‖f a‖ :=
    ((f z.1).norm_coe_le_norm z.2).trans
      (Finset.single_le_sum (f := fun a => ‖f a‖) (fun a _ => norm_nonneg _) (Finset.mem_univ z.1))
  have heval (ξ : ProbabilityMeasure E) :
      (∫ z : A × E, f z.1 z.2 ∂μ.prod (ξ : Measure E)) =
        ∑ a, μ.real {a} • (∫ x, f a x ∂(ξ : Measure E)) := by
    have hi : Integrable e (μ.prod (ξ : Measure E)) :=
      (integrable_const (∑ a, ‖f a‖)).mono' he.aestronglyMeasurable (.of_forall hB)
    rw [integral_prod e hi]
    exact integral_fintype (Integrable.of_finite)
  simp_rw [heval]
  apply tendsto_finsetSum
  intro a _
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hν (f a)
  exact h.const_smul (μ.real {a})

end Green17.PhaseHaar
end

-- Green17/CountableSliceWeak.lean
section
open MeasureTheory Filter
open scoped BigOperators Topology BoundedContinuousFunction
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {I Ω₀ J A : Type*} [MeasurableSpace Ω₀] [Fintype J] [DecidableEq J]
variable {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
variable (U : Filter I) (ν : ∀ i, ProbabilityMeasure (Ω i)) (ν₀ : ProbabilityMeasure Ω₀)
variable (f : ∀ i, ℕ → Ω i →₂[(ν i : Measure (Ω i))] ℝ)
variable (g : ℕ → Ω₀ →₂[(ν₀ : Measure Ω₀)] ℝ)

theorem countableSlice_vector_tendsto (e : J ↪ ℕ) (R : ℕ → ℝ) (hR : ∀ i j, ‖f i j‖ ≤ R j)
    (h : ∀ (s : Finset ℕ) (c : ℕ → ℝ), Tendsto
      (fun i => ∫ x, smoothPhase 1 ((∑ j ∈ s, c j • f i j) x) ∂(ν i : Measure (Ω i))) U
      (𝓝 (∫ x, smoothPhase 1 ((∑ j ∈ s, c j • g j) x) ∂(ν₀ : Measure Ω₀)))) :
    Tendsto (fun i => lpVectorLaw (ν i : Measure (Ω i)) (fun j => f i (e j))) U
      (𝓝 (lpVectorLaw (ν₀ : Measure Ω₀) (fun j => g (e j)))) := by
  classical
  refine lpVectorLaw_tendsto U ν ν₀ _ _ (∑ j : J, (R (e j))^2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun i => ?_) ?_
  · exact Finset.sum_le_sum fun j _ => by
      exact pow_le_pow_left₀ (norm_nonneg _) (hR i (e j)) 2
  · intro c
    let v : ℕ → ℝ := Function.extend e c 0
    have hv : ∀ j, v (e j) = c j := fun j => e.injective.extend_apply _ _ _
    have H := h (Finset.univ.map e) v
    simp only [Finset.sum_map,hv] at H
    exact H

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

 
theorem countableSlice_finiteRaw_tendsto (e : J ↪ ℕ) (R : ℕ → ℝ) (hR : ∀ i j, ‖f i j‖ ≤ R j)
    (h : ∀ (s : Finset ℕ) (c : ℕ → ℝ), Tendsto
      (fun i => ∫ x, smoothPhase 1 ((∑ j ∈ s, c j • f i j) x) ∂(ν i : Measure (Ω i))) U
      (𝓝 (∫ x, smoothPhase 1 ((∑ j ∈ s, c j • g j) x) ∂(ν₀ : Measure Ω₀))))
    (μ : Measure A) [IsProbabilityMeasure μ] (φ : A → EuclideanSpace ℝ J →ᵇ ℂ) :
    Tendsto (fun i => ∫ z : A × EuclideanSpace ℝ J, φ z.1 z.2
      ∂μ.prod (lpVectorLaw (ν i : Measure (Ω i)) (fun j => f i (e j)) : Measure _)) U
      (𝓝 (∫ z : A × EuclideanSpace ℝ J, φ z.1 z.2
        ∂μ.prod (lpVectorLaw (ν₀ : Measure Ω₀) (fun j => g (e j)) : Measure _))) :=
  finiteRaw_product_test_tendsto _ μ _ _ (countableSlice_vector_tendsto U ν ν₀ f g e R hR h) φ

 
theorem countableSlice_finiteRaw_integral_tendsto (e : J ↪ ℕ) (R : ℕ → ℝ)
    (hR : ∀ i j, ‖f i j‖ ≤ R j)
    (h : ∀ (s : Finset ℕ) (c : ℕ → ℝ), Tendsto
      (fun i => ∫ x, smoothPhase 1 ((∑ j ∈ s, c j • f i j) x) ∂(ν i : Measure (Ω i))) U
      (𝓝 (∫ x, smoothPhase 1 ((∑ j ∈ s, c j • g j) x) ∂(ν₀ : Measure Ω₀))))
    (μ : Measure A) [IsProbabilityMeasure μ] (φ : A → EuclideanSpace ℝ J →ᵇ ℂ) :
    Tendsto (fun i => ∫ a, ∫ x, φ a (lpVectorRead (ν i : Measure (Ω i))
      (fun j => f i (e j)) x) ∂(ν i : Measure (Ω i)) ∂μ) U
      (𝓝 (∫ a, ∫ x, φ a (lpVectorRead (ν₀ : Measure Ω₀)
        (fun j => g (e j)) x) ∂(ν₀ : Measure Ω₀) ∂μ)) := by
  have hv := countableSlice_vector_tendsto U ν ν₀ f g e R hR h
  simp_rw [integral_fintype (Integrable.of_finite : Integrable (fun a : A => ∫ x,
    φ a (lpVectorRead (ν₀ : Measure Ω₀) (fun j => g (e j)) x) ∂(ν₀ : Measure Ω₀)) μ)]
  have he (i : I) := integral_fintype (Integrable.of_finite :
      Integrable (fun a : A => ∫ x, φ a (lpVectorRead (ν i : Measure (Ω i))
        (fun j => f i (e j)) x) ∂(ν i : Measure (Ω i))) μ)
  simp_rw [he]
  apply tendsto_finsetSum
  intro a _
  apply Tendsto.const_smul
  have H := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hv (φ a)
  have hmap (i : I) :
      (∫ x, φ a x ∂(lpVectorLaw (ν i : Measure (Ω i)) (fun j => f i (e j)) : Measure _)) =
      (∫ x, φ a (lpVectorRead (ν i : Measure (Ω i)) (fun j => f i (e j)) x) ∂(ν i : Measure (Ω i))) :=
    integral_map (aemeasurable_lpVectorRead _ _) (φ a).continuous.measurable.aestronglyMeasurable
  have hmap₀ :
      (∫ x, φ a x ∂(lpVectorLaw (ν₀ : Measure Ω₀) (fun j => g (e j)) : Measure _)) =
      (∫ x, φ a (lpVectorRead (ν₀ : Measure Ω₀) (fun j => g (e j)) x) ∂(ν₀ : Measure Ω₀)) :=
    integral_map (aemeasurable_lpVectorRead _ _) (φ a).continuous.measurable.aestronglyMeasurable
  simpa only [hmap,hmap₀] using H

end Green17.PhaseHaar
end
