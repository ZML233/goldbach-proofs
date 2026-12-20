import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.Prod
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part022
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part027
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part028

noncomputable section WrapFile0393
noncomputable section
namespace OAI.Analysis.PDE.Green

open Matrix MeasureTheory Measure OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_realFlux {E I : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype I] (d : I → E) (K : I → I → E → ℝ)
    {v : E → ℝ} (hv : HasCompactSupport v) (i : I) :
    HasCompactSupport (realFlux d K v i) := by
  apply (hv.fderiv ℝ).mono'
  intro x hx
  by_contra hn
  have hz : fderiv ℝ v x = 0 := image_eq_zero_of_notMem_tsupport hn
  apply hx
  simp only [realFlux, hz, r_zero_apply, mul_zero, Finset.sum_const_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem real_operator_green_zero_boundary {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype I]
    {μ : Measure E} [IsAddHaarMeasure μ] {S : Set E}
    (hS : IsOpen S) (hnull : μ (frontier S) = 0)
    (d : I → E) (K : I → I → E → ℝ) {u v : E → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (hsu : HasCompactSupport u) (hsv : HasCompactSupport v)
    (hz : ∀ x ∈ frontier S, u x = 0)
    (hdiv : ∀ x j, ∑ i, fderiv ℝ (K i j) x (d i) = 0) :
    (∫ x in S, u x * (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x (d i) (d j)) ∂μ) =
      -(∫ x in S, ∑ i, ∑ j, K i j x * fderiv ℝ u x (d i) * fderiv ℝ v x (d j) ∂μ) := by
  have h := integral_divergence_by_parts_zero_boundary hS hnull hu hsu hz d
    (realFlux d K v) (contDiff_realFlux d K hK hv) (hasCompactSupport_realFlux d K hsv)
  simp_rw [realFlux_divergence d K hK hv hdiv] at h
  convert h using 3
  simp only [realFlux, Finset.mul_sum]
  funext x
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternion_current_green_zero_boundary {n s : ℕ}
    (e : Fin s → Quaternion ℝ) {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)}
    (hS : IsOpen S) (hnull : volume (frontier S) = 0)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A)
    (hdiv : ∀ x b, OAI.Analysis.Calculus.Quaternion.strongDivergence e
      (fun p ↦ fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0)
    {u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (hsu : HasCompactSupport u) (hsv : HasCompactSupport v)
    (hz : ∀ x ∈ frontier S, u x = 0) :
    (∫ x in S, u x * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
      -(∫ x in S, ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient v x q) := by
  have hK (p q : Fin n × Fin s) :
      ContDiff ℝ 1 (fun x ↦ OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) :=
    (realCoefficientCLM e p q).contDiff.comp hA
  have hd (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (q : Fin n × Fin s) :
      ∑ p, fderiv ℝ (fun y ↦ OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) = 0 := by
    simp_rw [fderiv_realCoefficient e _ _ (hA.differentiable (by norm_num) x)]
    exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero e _ (hdiv x) q
  have h := real_operator_green_zero_boundary hS hnull OAI.Analysis.PDE.Dirichlet.coordinateVector
    (fun p q x ↦ OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hsu hsv hz hd
  have he (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) : OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian v x p q :=
    realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian v x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hv.contDiffAt)
  simpa only [he, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.PDE.Dirichlet.realGradient] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_cofactor_green_zero_boundary {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} (hS : IsOpen S) (hnull : volume (frontier S) = 0)
    {ψ u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (hsu : HasCompactSupport u) (hsv : HasCompactSupport v)
    (hz : ∀ x ∈ frontier S, u x = 0) :
    (∫ x in S, u x * OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
      -(∫ x in S, ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient v x q) := by
  have hA : ContDiff ℝ 1 (fun x ↦ OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) :=
    (OAI.OLinearAlgebra.Moore.contDiff_mooreCofactor n 1).comp (contDiff_quaternionHessian_one e hψ)
  have h := quaternion_current_green_zero_boundary e hS hnull hA
    (fun x b ↦ OAI.Analysis.Calculus.Quaternion.mooreCofactor_quaternionHessian_divergence e hψ.contDiffAt b)
    hu hv hsu hsv hz
  simpa only [OAI.OLinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hv.contDiffAt)] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_cofactor_energy_zero_boundary {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} (hS : IsOpen S) (hnull : volume (frontier S) = 0)
    {ψ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hs : HasCompactSupport u)
    (hz : ∀ x ∈ frontier S, u x = 0) :
    (∫ x in S, (-u x) * OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)) =
      ∫ x in S, (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x))
        (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x)).re := by
  have h := moore_cofactor_green_zero_boundary e hS hnull hψ
    (hu.of_le (by norm_num)) hu hs hs hz
  have he (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient u x q) =
        (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x))
          (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x)).re := by
    simp_rw [mul_assoc]
    exact realCoefficients_quadratic _ e (OAI.Analysis.PDE.Dirichlet.realGradient u x)
  simp_rw [he] at h
  simp_rw [neg_mul]
  rw [integral_neg, h, neg_neg]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_cofactor_energy_zero_boundary_nonneg {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} (hS : IsOpen S) (hnull : volume (frontier S) = 0)
    {ψ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hs : HasCompactSupport u)
    (hz : ∀ x ∈ frontier S, u x = 0)
    (hpos : ∀ x ∈ S, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)).PosSemidef) :
    0 ≤ ∫ x in S, (-u x) * OAI.OLinearAlgebra.Moore.mooreDifferential n
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  rw [moore_cofactor_energy_zero_boundary e hS hnull hψ hu hs hz]
  apply setIntegral_nonneg hS.measurableSet
  intro x hx
  exact (OAI.OLinearAlgebra.Moore.complexify_posSemidef_iff (OAI.OLinearAlgebra.Moore.mooreCofactor_isHermitian n _)).mp
    (OAI.OLinearAlgebra.Moore.mooreCofactor_posSemidef _ (hpos x hx)) _

end OAI.Analysis.PDE.Green
end
end WrapFile0393

noncomputable section WrapFile0394
noncomputable section
namespace OAI.Analysis.PDE.Green

open Matrix Set Filter MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Topology ContDiff Matrix.Norms.Elementwise MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_compact_extension_on_bounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : Bornology.IsBounded S) {k : ℕ∞}
    {u : E → ℝ} (hu : ContDiff ℝ k u) :
    ∃ v : E → ℝ, ContDiff ℝ k v ∧ HasCompactSupport v ∧
      ∀ x ∈ closure S, v =ᶠ[𝓝 x] u := by
  obtain ⟨R,hR,hsub⟩ := hS.closure.subset_ball_lt 0 (0 : E)
  let b : ContDiffBump (0 : E) := ⟨R,R+1,hR,lt_add_one R⟩
  refine ⟨fun x ↦ b x * u x, b.contDiff.mul hu, b.hasCompactSupport.mul_right, ?_⟩
  intro x hx
  filter_upwards [b.eventuallyEq_one_of_mem_ball (hsub hx)] with y hy
  change b y = 1 at hy
  rw [hy, one_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realGradient_congr_nhds {n s : ℕ} {u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s} (h : u =ᶠ[𝓝 x] v) : OAI.Analysis.PDE.Dirichlet.realGradient u x = OAI.Analysis.PDE.Dirichlet.realGradient v x := by
  funext p
  exact congrArg (fun D ↦ D (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) (h.fderiv_eq (𝕜 := ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_congr_nhds {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s} (h : u =ᶠ[𝓝 x] v) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x = OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x := by
  have he := (h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.PDE.Dirichlet.realHessian
  rw [he]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternion_current_green_bounded {n s : ℕ}
    (e : Fin s → Quaternion ℝ) {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)}
    (hS : IsOpen S) (hb : Bornology.IsBounded S) (hnull : volume (frontier S) = 0)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A)
    (hdiv : ∀ x b, OAI.Analysis.Calculus.Quaternion.strongDivergence e
      (fun p ↦ fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0)
    {u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (hz : ∀ x ∈ frontier S, u x = 0) :
    (∫ x in S, u x * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
      -(∫ x in S, ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient v x q) := by
  obtain ⟨u',hu',hsu,heu⟩ := exists_compact_extension_on_bounded hb hu
  obtain ⟨v',hv',hsv,hev⟩ := exists_compact_extension_on_bounded hb hv
  have hzu : ∀ x ∈ frontier S, u' x = 0 := by
    intro x hx
    rw [(heu x hx.1).self_of_nhds, hz x hx]
  calc
    _ = ∫ x in S, u' x * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v' x) := by
      apply setIntegral_congr_fun hS.measurableSet
      intro x hx
      dsimp only
      rw [(heu x (subset_closure hx)).self_of_nhds,
        quaternionHessian_congr_nhds e (hev x (subset_closure hx))]
    _ = -(∫ x in S, ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u' x p * OAI.Analysis.PDE.Dirichlet.realGradient v' x q) :=
      quaternion_current_green_zero_boundary e hS hnull hA hdiv hu' hv' hsu hsv hzu
    _ = _ := by
      congr 1
      apply setIntegral_congr_fun hS.measurableSet
      intro x hx
      dsimp only
      rw [realGradient_congr_nhds (heu x (subset_closure hx)),
        realGradient_congr_nhds (hev x (subset_closure hx))]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_cofactor_green_bounded {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} (hS : IsOpen S) (hb : Bornology.IsBounded S)
    (hnull : volume (frontier S) = 0)
    {ψ u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (hz : ∀ x ∈ frontier S, u x = 0) :
    (∫ x in S, u x * OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
      -(∫ x in S, ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient v x q) := by
  have hA : ContDiff ℝ 1 (fun x ↦ OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) :=
    (OAI.OLinearAlgebra.Moore.contDiff_mooreCofactor n 1).comp (contDiff_quaternionHessian_one e hψ)
  have h := quaternion_current_green_bounded e hS hb hnull hA
    (fun x b ↦ OAI.Analysis.Calculus.Quaternion.mooreCofactor_quaternionHessian_divergence e hψ.contDiffAt b) hu hv hz
  simpa only [OAI.OLinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hv.contDiffAt)] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_cofactor_energy_bounded {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} (hS : IsOpen S) (hb : Bornology.IsBounded S)
    (hnull : volume (frontier S) = 0)
    {ψ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hz : ∀ x ∈ frontier S, u x = 0) :
    (∫ x in S, (-u x) * OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)) =
      ∫ x in S, (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x))
        (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x)).re := by
  have h := moore_cofactor_green_bounded e hS hb hnull hψ (hu.of_le (by norm_num)) hu hz
  have he (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient u x q) =
        (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x))
          (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x)).re := by
    simp_rw [mul_assoc]
    exact realCoefficients_quadratic _ e (OAI.Analysis.PDE.Dirichlet.realGradient u x)
  simp_rw [he] at h
  simp_rw [neg_mul]
  rw [integral_neg, h, neg_neg]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_cofactor_energy_bounded_nonneg {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} (hS : IsOpen S) (hb : Bornology.IsBounded S)
    (hnull : volume (frontier S) = 0)
    {ψ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hz : ∀ x ∈ frontier S, u x = 0)
    (hpos : ∀ x ∈ S, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)).PosSemidef) :
    0 ≤ ∫ x in S, (-u x) * OAI.OLinearAlgebra.Moore.mooreDifferential n
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  rw [moore_cofactor_energy_bounded e hS hb hnull hψ hu hz]
  apply setIntegral_nonneg hS.measurableSet
  intro x hx
  exact (OAI.OLinearAlgebra.Moore.complexify_posSemidef_iff (OAI.OLinearAlgebra.Moore.mooreCofactor_isHermitian n _)).mp
    (OAI.OLinearAlgebra.Moore.mooreCofactor_posSemidef _ (hpos x hx)) _

end OAI.Analysis.PDE.Green
end
end WrapFile0394

noncomputable section WrapFile0396
noncomputable section
namespace OAI.Analysis.PDE.Energy

open Matrix Set MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open OAI.Analysis.PDE.Green
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_integrableOn_bounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {S : Set E} (hb : Bornology.IsBounded S)
    {f : E → ℝ} (hf : Continuous f) : IntegrableOn f S := by
  have hk : IsCompact (closure S) := Metric.isCompact_of_isClosed_isBounded
    isClosed_closure hb.closure
  exact (hf.continuousOn.integrableOn_compact hk).mono_set subset_closure

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def determinantMass {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)) (ψ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) : ℝ :=
  ∫ x in S, (-u x) * OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def determinantSegmentEnergy {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)) (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) : ℝ :=
  ∫ x in S, u x * ∫ t in (0 : ℝ)..1,
    OAI.OLinearAlgebra.Moore.mooreDet n (t • OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x +
      (1 - t) • OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def cofactorBackgroundMass {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)) (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) : ℝ :=
  ∫ x in S, (-u x) * OAI.OLinearAlgebra.Moore.mooreDifferential n
    (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)

section HessianContinuity
open scoped Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_quaternionHessian_three {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ) :
    Continuous (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ) :=
  (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one e hψ).continuous

end HessianContinuity

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_mass_integrand {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ) (hu : Continuous u) :
    Continuous (fun x ↦ (-u x) * OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) :=
  hu.neg.mul ((OAI.OLinearAlgebra.Moore.continuous_mooreDet n).comp (continuous_quaternionHessian_three e hψ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_background_integrand {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u) :
    Continuous (fun x ↦ (-u x) * OAI.OLinearAlgebra.Moore.mooreDifferential n
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) := by
  have hAc : Continuous (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y)) :=
    continuous_quaternionHessian_three e (hB.add hu)
  have hDc : Continuous (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B) :=
    continuous_quaternionHessian_three e hB
  have hpair : Continuous (fun x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s ↦
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x, OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) :=
    hAc.prodMk hDc
  have hd : Continuous (fun x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s ↦ OAI.OLinearAlgebra.Moore.mooreDifferential n
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) := by
    simpa only using! (OAI.OLinearAlgebra.Moore.continuous_mooreDifferential n).comp hpair
  exact hu.continuous.neg.mul hd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_sum {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x + OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x := by
  simpa only [one_smul] using OAI.Analysis.PDE.Dirichlet.quaternionHessian_add_smul e hB hu 1 x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_segment {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u)
    (t : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + t • u y) x =
      t • OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x +
        (1 - t) • OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x := by
  rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_add_smul e hB hu, hessian_sum e hB hu]
  module

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem determinantSegmentEnergy_eq_potential_integral {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u) :
    determinantSegmentEnergy e S B u =
      ∫ x in S, u x * ∫ t in (0 : ℝ)..1,
        OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + t • u y) x) := by
  simp_rw [hessian_segment e hB hu]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cofactor_background_bound {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)}
    (hS : IsOpen S) (hb : Bornology.IsBounded S) (hnull : volume (frontier S) = 0)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hz : ∀ x ∈ frontier S, u x = 0)
    (hpos : ∀ x ∈ S,
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x)).PosSemidef) :
    cofactorBackgroundMass e S B u ≤
      (n : ℝ) * determinantMass e S (fun y ↦ B y + u y) u := by
  let A := OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y)
  have hXi := continuous_integrableOn_bounded hb (continuous_mass_integrand e (hB.add hu) hu.continuous)
  have hYi := continuous_integrableOn_bounded hb (continuous_background_integrand e hB hu)
  have hp (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      (-u x) * OAI.OLinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) =
        (n : ℝ) * ((-u x) * OAI.OLinearAlgebra.Moore.mooreDet n (A x)) -
          (-u x) * OAI.OLinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) := by
    have he : OAI.OLinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) +
        OAI.OLinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) =
          (n : ℝ) * OAI.OLinearAlgebra.Moore.mooreDet n (A x) := by
      rw [← OAI.OLinearAlgebra.Moore.mooreDifferential_add,
        ← hessian_sum e (hB.of_le (by norm_num)) (hu.of_le (by norm_num)) x]
      exact OAI.OLinearAlgebra.Moore.mooreDifferential_self n (A x)
    linear_combination (-u x) * he
  have hg := OAI.Analysis.PDE.Green.moore_cofactor_energy_bounded_nonneg e hS hb hnull (hB.add hu)
    (hu.of_le (by norm_num)) hz hpos
  change 0 ≤ ∫ x in S, (-u x) * OAI.OLinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) at hg
  simp_rw [hp] at hg
  rw [integral_sub (hXi.const_mul _) hYi, integral_const_mul] at hg
  exact sub_nonneg.mp hg

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem determinant_segment_energy_formula {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s)} (hS : MeasurableSet S) (hb : Bornology.IsBounded S)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hrank : ∀ x ∈ S, ∃ w : Fin (n + 2) → Quaternion ℝ,
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x = OAI.Analysis.Calculus.Quaternion.outer w) :
    determinantSegmentEnergy e S B u =
      -(determinantMass e S (fun y ↦ B y + u y) u / ((n : ℝ) + 3) +
        cofactorBackgroundMass e S B u / (((n : ℝ) + 2) * ((n : ℝ) + 3))) := by
  let A := OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y)
  let D := OAI.Analysis.PDE.Dirichlet.quaternionHessian e B
  have hXi := continuous_integrableOn_bounded hb (continuous_mass_integrand e (hB.add hu) hu.continuous)
  have hYi := continuous_integrableOn_bounded hb (continuous_background_integrand e hB hu)
  have he : determinantSegmentEnergy e S B u =
      ∫ x in S, -(((-u x) * OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (A x)) / ((n : ℝ) + 3) +
        ((-u x) * OAI.OLinearAlgebra.Moore.mooreDifferential (n + 2) (A x) (D x)) /
          (((n : ℝ) + 2) * ((n : ℝ) + 3))) := by
    apply setIntegral_congr_fun hS
    intro x hx
    dsimp only
    obtain ⟨w,hw⟩ := hrank x hx
    change u x * (∫ t in (0 : ℝ)..1, OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (t • A x + (1-t) • D x)) = _
    have hw' : D x = OAI.Analysis.Calculus.Quaternion.outer w := hw
    rw [hw', OAI.OLinearAlgebra.Moore.integral_mooreDet_outer_segment]
    ring
  rw [he, integral_neg, integral_add (hXi.div_const _) (hYi.div_const _),
    integral_div, integral_div]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem determinant_energy_comparison {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s)}
    (hS : IsOpen S) (hb : Bornology.IsBounded S) (hnull : volume (frontier S) = 0)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hz : ∀ x ∈ frontier S, u x = 0) (hu0 : ∀ x ∈ S, u x ≤ 0)
    (hpos : ∀ x ∈ S,
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x)).PosSemidef)
    (hrank : ∀ x ∈ S, ∃ w : Fin (n + 2) → Quaternion ℝ,
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x = OAI.Analysis.Calculus.Quaternion.outer w) :
    ((n : ℝ) + 1) / ((n : ℝ) + 3) *
        determinantMass e S (fun y ↦ B y + u y) u ≤
      determinantMass e S (fun y ↦ B y + u y) u + determinantSegmentEnergy e S B u ∧
      determinantMass e S (fun y ↦ B y + u y) u + determinantSegmentEnergy e S B u ≤
        determinantMass e S (fun y ↦ B y + u y) u := by
  let X := determinantMass e S (fun y ↦ B y + u y) u
  let Y := cofactorBackgroundMass e S B u
  have hX : 0 ≤ X := by
    apply setIntegral_nonneg hS.measurableSet
    intro x hx
    exact mul_nonneg (neg_nonneg.mpr (hu0 x hx))
      (OAI.OLinearAlgebra.Moore.mooreDet_nonneg_of_complexify_posSemidef _ (hpos x hx))
  have hY : 0 ≤ Y := by
    apply setIntegral_nonneg hS.measurableSet
    intro x hx
    obtain ⟨w,hw⟩ := hrank x hx
    rw [hw]
    exact mul_nonneg (neg_nonneg.mpr (hu0 x hx))
      (OAI.OLinearAlgebra.Moore.mooreDifferential_outer_nonneg _ w (hpos x hx))
  have hYX : Y ≤ ((n : ℝ) + 2) * X := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      cofactor_background_bound e hS hb hnull hB hu hz hpos
  have hdim : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  have hc := segment_energy_comparison (n + 1) hX hY (by rw [hdim]; exact hYX)
  dsimp only at hc
  rw [integral_segment] at hc
  have hn : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
  rw [hn] at hc
  change _ ≤ X + determinantSegmentEnergy e S B u ∧
    X + determinantSegmentEnergy e S B u ≤ X
  rw [determinant_segment_energy_formula e hS.measurableSet hb hB hu hrank]
  have hn3 : (n : ℝ) + 1 + 2 = (n : ℝ) + 3 := by ring
  have hn2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
  rw [hn3, hn2] at hc
  simpa only [X, Y] using hc

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem determinantMass_of_equation {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} (hS : MeasurableSet S)
    (ψ u μ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (lam : ℝ)
    (heq : ∀ x ∈ S, OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) = lam * μ x) :
    determinantMass e S ψ u = lam * ∫ x in S, (-u x) * μ x := by
  rw [determinantMass, ← integral_const_mul]
  apply setIntegral_congr_fun hS
  intro x hx
  dsimp only
  rw [heq x hx]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem scaled_energy_comparison {a X R lam : ℝ} (hlam : 0 < lam)
    (h : a * (lam * X) ≤ lam * X + R ∧ lam * X + R ≤ lam * X) :
    a * X ≤ X + R / lam ∧ X + R / lam ≤ X := by
  have he : lam * (R / lam) = R := by field_simp
  constructor
  · apply (mul_le_mul_iff_left₀ hlam).mp
    nlinarith [h.1]
  · apply (mul_le_mul_iff_left₀ hlam).mp
    nlinarith [h.2]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalized_determinant_energy_comparison {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s)}
    (hS : IsOpen S) (hb : Bornology.IsBounded S) (hnull : volume (frontier S) = 0)
    {B u μ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hz : ∀ x ∈ frontier S, u x = 0) (hu0 : ∀ x ∈ S, u x ≤ 0)
    (hpos : ∀ x ∈ S,
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x)).PosSemidef)
    (hrank : ∀ x ∈ S, ∃ w : Fin (n + 2) → Quaternion ℝ,
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x = OAI.Analysis.Calculus.Quaternion.outer w) {lam : ℝ} (hlam : 0 < lam)
    (heq : ∀ x ∈ S,
      OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x) = lam * μ x) :
    let X₀ := ∫ x in S, (-u x) * μ x
    let E := determinantSegmentEnergy e S B u / lam
    ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ X₀ + E ∧ X₀ + E ≤ X₀ := by
  have h := determinant_energy_comparison e hS hb hnull hB hu hz hu0 hpos hrank
  rw [determinantMass_of_equation e hS.measurableSet _ _ _ lam heq] at h
  exact scaled_energy_comparison hlam h

end OAI.Analysis.PDE.Energy
end
end WrapFile0396

noncomputable section WrapFile0397
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter MeasureTheory
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def transitionSlope (t : ℝ) : ℝ := t * deriv Real.smoothTransition t

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem transition_deriv_zero_left {t : ℝ} (ht : t < 0) :
    deriv Real.smoothTransition t = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [gt_mem_nhds ht] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  rw [he.deriv_eq, deriv_const]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem transition_deriv_zero_right {t : ℝ} (ht : 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [lt_mem_nhds ht] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  rw [he.deriv_eq, deriv_const]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem transitionSlope_zero_nonpos {t : ℝ} (ht : t ≤ 0) : transitionSlope t = 0 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [transitionSlope]
  · simp [transitionSlope, transition_deriv_zero_left ht]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem transitionSlope_zero_right {t : ℝ} (ht : 1 < t) : transitionSlope t = 0 := by
  simp [transitionSlope, transition_deriv_zero_right ht]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_transitionSlope : Continuous transitionSlope := by
  have hd : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)
  exact continuous_id.mul hd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_transitionSlope_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖transitionSlope t‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.image continuous_transitionSlope).isBounded.exists_norm_le
  have h0 : 0 ≤ C := by
    have h := hC _ (mem_image_of_mem transitionSlope (show (0 : ℝ) ∈ Icc 0 1 by norm_num))
    simpa [transitionSlope] using h
  refine ⟨C,h0,?_⟩
  intro t
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact hC _ (mem_image_of_mem transitionSlope ht)
  · rcases not_and_or.mp ht with hleft | hright
    · rw [transitionSlope_zero_nonpos (le_of_lt (lt_of_not_ge hleft)), norm_zero]
      exact h0
    · rw [transitionSlope_zero_right (lt_of_not_ge hright), norm_zero]
      exact h0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def boundaryCutoff (r : ℝ) (k : ℕ) : ℝ := Real.smoothTransition (-((k : ℝ) + 1) * r)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eventually_cutoff_argument_gt_one {r : ℝ} (hr : r < 0) :
    ∀ᶠ k : ℕ in atTop, 1 < -((k : ℝ) + 1) * r := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / (-r))
  have hn : 1 < (N : ℝ) * (-r) := (div_lt_iff₀ (neg_pos.mpr hr)).mp hN
  filter_upwards [eventually_ge_atTop N] with k hk
  have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (neg_nonneg.mpr hr.le)
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundaryCutoff_tendsto {r : ℝ} (hr : r < 0) :
    Tendsto (boundaryCutoff r) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_cutoff_argument_gt_one hr] with k hk
  exact (Real.smoothTransition.one_of_one_le hk.le).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem transitionSlope_cutoff_tendsto (r : ℝ) :
    Tendsto (fun k : ℕ ↦ transitionSlope (-((k : ℝ) + 1) * r)) atTop (𝓝 0) := by
  by_cases hr : r < 0
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_cutoff_argument_gt_one hr] with k hk
    exact (transitionSlope_zero_right hk).symm
  · have hz (k : ℕ) : transitionSlope (-((k : ℝ) + 1) * r) = 0 := by
      apply transitionSlope_zero_nonpos
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (le_of_not_gt hr)
    simp only [hz]
    exact tendsto_const_nhds

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundaryCutoff_zero {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : boundaryCutoff r k = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hr

end OAI.Analysis.PDE.Green
end
end WrapFile0397

noncomputable section WrapFile0398
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter MeasureTheory
open scoped Topology

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {S : Set E}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_boundaryCutoff_tendsto {r f : E → ℝ}
    (hr : Continuous r) (hf : Continuous f) (hfi : IntegrableOn f S μ)
    (hneg : ∀ x ∈ S, r x < 0) (hS : MeasurableSet S) :
    Tendsto (fun k : ℕ ↦ ∫ x in S, boundaryCutoff (r x) k * f x ∂μ)
      atTop (𝓝 (∫ x in S, f x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
  · intro k
    exact ((Real.smoothTransition.continuous.comp (continuous_const.mul hr)).mul hf).aestronglyMeasurable
  · exact hfi.norm
  · intro k
    apply Filter.Eventually.of_forall
    intro x
    rw [norm_mul]
    have hc : ‖boundaryCutoff (r x) k‖ ≤ 1 := by
      unfold boundaryCutoff
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (norm_nonneg (f x))
  · filter_upwards [ae_restrict_mem hS] with x hx
    simpa only [one_mul] using (boundaryCutoff_tendsto (hneg x hx)).mul
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ f x) atTop (𝓝 (f x)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_transitionSlope_tendsto_zero {r b : E → ℝ}
    (hr : Continuous r) (hbi : IntegrableOn b S μ) :
    Tendsto (fun k : ℕ ↦ ∫ x in S, transitionSlope (-((k : ℝ) + 1) * r x) * b x ∂μ)
      atTop (𝓝 0) := by
  obtain ⟨C,hC0,hC⟩ := exists_transitionSlope_bound
  have h := tendsto_integral_of_dominated_convergence (μ := μ.restrict S)
    (F := fun k x ↦ transitionSlope (-((k : ℝ) + 1) * r x) * b x)
    (f := fun _ ↦ (0 : ℝ)) (fun x ↦ C * ‖b x‖) ?_ ?_ ?_ ?_
  · simpa only [integral_zero] using h
  · intro k
    exact (continuous_transitionSlope.comp (continuous_const.mul hr)).aestronglyMeasurable.mul
      hbi.aestronglyMeasurable
  · exact hbi.norm.const_mul C
  · intro k
    apply Filter.Eventually.of_forall
    intro x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg (b x))
  · apply Filter.Eventually.of_forall
    intro x
    simpa only [zero_mul] using (transitionSlope_cutoff_tendsto (r x)).mul
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ b x) atTop (𝓝 (b x)))

end OAI.Analysis.PDE.Green
end
end WrapFile0398

noncomputable section WrapFile0399
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter MeasureTheory Measure
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_boundaryCutoff {r : E → ℝ} (hr : ContDiff ℝ 1 r) (k : ℕ) :
    ContDiff ℝ 1 (fun x ↦ boundaryCutoff (r x) k) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul hr)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_boundaryCutoff {r : E → ℝ} (hr : ContDiff ℝ 1 r)
    (k : ℕ) (x v : E) :
    fderiv ℝ (fun y ↦ boundaryCutoff (r y) k) x v =
      (-((k : ℝ) + 1) * deriv Real.smoothTransition (-((k : ℝ) + 1) * r x)) *
        fderiv ℝ r x v := by
  have hi := ((hr.differentiable (by norm_num)) x).hasFDerivAt.const_mul (-((k : ℝ) + 1))
  have ho := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
    (-((k : ℝ) + 1) * r x)).hasDerivAt
  have he := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (ho.comp_hasFDerivAt x hi).fderiv
  simpa only [boundaryCutoff, Function.comp_def, r_smul_apply,
    smul_eq_mul, mul_assoc, mul_left_comm]
    using he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_boundaryCutoff [FiniteDimensional ℝ E]
    {r : E → ℝ} (hb : Bornology.IsBounded {x | r x < 0}) (k : ℕ) :
    HasCompactSupport (fun x ↦ boundaryCutoff (r x) k) := by
  have hs : Function.support (fun x ↦ boundaryCutoff (r x) k) ⊆ {x | r x < 0} := by
    intro x hx
    by_contra hn
    exact hx (boundaryCutoff_zero (le_of_not_gt hn) k)
  exact Metric.isCompact_of_isClosed_isBounded isClosed_closure (hb.subset hs).closure

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_divergence_zero_of_normal_factor [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)]
    {I : Type*} [Fintype I] (d : I → E) (F : I → E → ℝ)
    (hF : ∀ i, ContDiff ℝ 1 (F i)) {r b : E → ℝ} (hr : ContDiff ℝ 1 r)
    (hb : Bornology.IsBounded {x | r x < 0})
    (hbi : IntegrableOn b {x | r x < 0})
    (hfactor : ∀ x, (∑ i, fderiv ℝ r x (d i) * F i x) = r x * b x) :
    (∫ x in {x | r x < 0}, ∑ i, fderiv ℝ (F i) x (d i)) = 0 := by
  let S := {x : E | r x < 0}
  have hS : MeasurableSet S := isOpen_lt hr.continuous continuous_const |>.measurableSet
  let divF := fun x ↦ ∑ i, fderiv ℝ (F i) x (d i)
  have hdc : Continuous divF := continuous_finsetSum _ (fun i _ ↦ continuous_directional (hF i) (d i))
  have hdi : IntegrableOn divF S := OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb hdc
  have hpath (k : ℕ) :
      (∫ x in S, boundaryCutoff (r x) k * divF x) =
        -(∫ x in S, transitionSlope (-((k : ℝ) + 1) * r x) * b x) := by
    have hg := integral_divergence_by_parts (μ := volume) (contDiff_boundaryCutoff hr k)
      (hasCompactSupport_boundaryCutoff hb k) d F hF
    have hflux (x : E) :
        (∑ i, fderiv ℝ (fun y ↦ boundaryCutoff (r y) k) x (d i) * F i x) =
          transitionSlope (-((k : ℝ) + 1) * r x) * b x := by
      simp_rw [fderiv_boundaryCutoff hr]
      calc
        _ = (-((k : ℝ) + 1) * deriv Real.smoothTransition (-((k : ℝ) + 1) * r x)) *
            (∑ i, fderiv ℝ r x (d i) * F i x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [hfactor]; unfold transitionSlope; ring
    simp_rw [hflux] at hg
    have hleft : (∫ x, boundaryCutoff (r x) k * divF x) =
        ∫ x in S, boundaryCutoff (r x) k * divF x := by
      rw [← integral_indicator hS]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      by_cases hx : x ∈ S
      · simp [hx]
      · have hrx : 0 ≤ r x := le_of_not_gt hx
        simp [hx, boundaryCutoff_zero hrx k]
    have hright : (∫ x, transitionSlope (-((k : ℝ) + 1) * r x) * b x) =
        ∫ x in S, transitionSlope (-((k : ℝ) + 1) * r x) * b x := by
      rw [← integral_indicator hS]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      by_cases hx : x ∈ S
      · simp [hx]
      · have hrx : 0 ≤ r x := le_of_not_gt hx
        have ht : -((k : ℝ) + 1) * r x ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hrx
        simp only [Set.indicator_of_notMem hx, transitionSlope_zero_nonpos ht, zero_mul]
    change (∫ x, boundaryCutoff (r x) k * divF x) = _ at hg
    rw [hleft, hright] at hg
    exact hg
  have hlimit := integral_boundaryCutoff_tendsto hr.continuous hdc hdi (fun _ hx ↦ hx) hS
  have hzero := (integral_transitionSlope_tendsto_zero hr.continuous hbi).neg
  have ht : Tendsto (fun k : ℕ ↦ ∫ x in S, boundaryCutoff (r x) k * divF x) atTop (𝓝 0) := by
    simpa only [hpath, neg_zero] using hzero
  exact tendsto_nhds_unique hlimit ht

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrableOn_div_of_bound [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)]
    {S : Set E} (hS : MeasurableSet S) (hb : Bornology.IsBounded S)
    {r q : E → ℝ} (hr : Continuous r) (hq : Continuous q) (C : ℝ)
    (hrne : ∀ x ∈ S, r x ≠ 0) (hbound : ∀ x ∈ S, ‖q x‖ ≤ C * ‖r x‖) :
    IntegrableOn (fun x ↦ q x / r x) S := by
  have hsc : IsCompact (closure S) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  have : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hsc.measure_lt_top⟩
  apply (integrable_const C).mono' (hq.measurable.div hr.measurable).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hS] with x hx
  change ‖q x / r x‖ ≤ C
  rw [norm_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr (hrne x hx))).mpr (hbound x hx)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_divergence_zero_of_normal_bound [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)]
    {I : Type*} [Fintype I] (d : I → E) (F : I → E → ℝ)
    (hF : ∀ i, ContDiff ℝ 1 (F i)) {r : E → ℝ} (hr : ContDiff ℝ 1 r)
    (hb : Bornology.IsBounded {x | r x < 0}) (C : ℝ)
    (hzero : ∀ x, r x = 0 → (∑ i, fderiv ℝ r x (d i) * F i x) = 0)
    (hbound : ∀ x, r x < 0 → ‖∑ i, fderiv ℝ r x (d i) * F i x‖ ≤ C * ‖r x‖) :
    (∫ x in {x | r x < 0}, ∑ i, fderiv ℝ (F i) x (d i)) = 0 := by
  let q := fun x ↦ ∑ i, fderiv ℝ r x (d i) * F i x
  have hq : Continuous q := continuous_finsetSum _ (fun i _ ↦
    (continuous_directional hr (d i)).mul (hF i).continuous)
  have hS : MeasurableSet {x | r x < 0} :=
    (isOpen_lt hr.continuous continuous_const).measurableSet
  have hbi := integrableOn_div_of_bound hS hb hr.continuous hq C
    (fun _ hx ↦ ne_of_lt hx) hbound
  apply integral_divergence_zero_of_normal_factor d F hF hr hb hbi
  intro x
  change q x = r x * (q x / r x)
  by_cases hx : r x = 0
  · simp only [hx, zero_mul]
    exact hzero x hx
  · field_simp

end OAI.Analysis.PDE.Green
end
end WrapFile0399

noncomputable section WrapFile0407
noncomputable section
open Set Filter MeasureTheory Measure
open scoped Topology NNReal

namespace OAI.Analysis.PDE.Green

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem implicit_zero_local_bound
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (φ : ImplicitFunctionData ℝ E ℝ G) {q : E → ℝ} {q' : E →L[ℝ] ℝ}
    (hq : HasStrictFDerivAt q q' φ.pt)
    (hz : ∀ᶠ y in 𝓝 φ.pt, φ.leftFun y = φ.leftFun φ.pt → q y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 φ.pt,
      ‖q y‖ ≤ C * ‖φ.leftFun y - φ.leftFun φ.pt‖ := by
  have hG := φ.hasStrictFDerivAt.to_localInverse
  rw [HasStrictFDerivAt.localInverse_def] at hG
  change HasStrictFDerivAt φ.implicitFunction.uncurry _ _ at hG
  obtain ⟨K, U, hU, hKU⟩ := hG.exists_lipschitzOnWith
  obtain ⟨L, V, hV, hLV⟩ := hq.exists_lipschitzOnWith
  let R : E → E := fun y => φ.implicitFunction (φ.leftFun φ.pt) (φ.rightFun y)
  have hbase : φ.implicitFunction (φ.leftFun φ.pt) (φ.rightFun φ.pt) = φ.pt :=
    φ.implicitFunction_apply_image.self_of_nhds
  have hfix : Tendsto (fun y => (φ.leftFun φ.pt, φ.rightFun y)) (𝓝 φ.pt)
      (𝓝 (φ.prodFun φ.pt)) :=
    continuousAt_const.prodMk φ.hasStrictFDerivAt_rightFun.continuousAt
  have hR : Tendsto R (𝓝 φ.pt) (𝓝 φ.pt) := by
    simpa only [R, Function.comp_def, Function.uncurry_apply_pair, ImplicitFunctionData.prodFun_apply, hbase]
      using hG.continuousAt.tendsto.comp hfix
  refine ⟨(L : ℝ) * K, by positivity, ?_⟩
  filter_upwards [hV, hR hV, φ.hasStrictFDerivAt.continuousAt.tendsto hU,
    hfix hU, φ.implicitFunction_apply_image,
    φ.leftFun_implicitFunction_eq_leftFun, hR hz] with y hy hRy hUy hUfy hIy hrY hzY
  have hqR : q (R y) = 0 := hzY hrY
  have hdist : dist y (R y) ≤ (K : ℝ) * ‖φ.leftFun y - φ.leftFun φ.pt‖ := by
    calc
      dist y (R y) = dist (φ.implicitFunction.uncurry (φ.prodFun y))
          (φ.implicitFunction.uncurry (φ.leftFun φ.pt, φ.rightFun y)) := by
            simpa only [Function.uncurry_apply_pair, ImplicitFunctionData.prodFun_apply, R] using
              congrArg (fun z => dist z (R y)) hIy.symm
      _ ≤ (K : ℝ) * dist (φ.prodFun y) (φ.leftFun φ.pt, φ.rightFun y) :=
        hKU.dist_le_mul _ hUy _ hUfy
      _ = (K : ℝ) * ‖φ.leftFun y - φ.leftFun φ.pt‖ := by
        simp [ImplicitFunctionData.prodFun_apply, dist_eq_norm]
  calc
    ‖q y‖ = dist (q y) (q (R y)) := by rw [hqR, dist_zero_right]
    _ ≤ (L : ℝ) * dist y (R y) := hLV.dist_le_mul _ hy _ hRy
    _ ≤ (L : ℝ) * ((K : ℝ) * ‖φ.leftFun y - φ.leftFun φ.pt‖) :=
      mul_le_mul_of_nonneg_left hdist L.coe_nonneg
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem regular_zero_local_bound {r q : E → ℝ} {x : E}
    (hr : ContDiff ℝ 1 r) (hq : ContDiff ℝ 1 q)
    (hrne : fderiv ℝ r x ≠ 0) (hrx : r x = 0)
    (hz : ∀ y, r y = 0 → q y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ‖q y‖ ≤ C * ‖r y‖ := by
  let r' := fderiv ℝ r x
  let hsurj := OAI.Analysis.PDE.Dirichlet.real_linear_form_range_top r' hrne
  let φ := (hr.hasStrictFDerivAt (by norm_num) (x := x)).implicitFunctionDataOfComplemented
    r r' hsurj r'.ker_closedComplemented_of_finiteDimensional_range
  have hzero : ∀ᶠ y in 𝓝 φ.pt, φ.leftFun y = φ.leftFun φ.pt → q y = 0 := by
    apply Filter.Eventually.of_forall
    intro y hy
    apply hz y
    change r y = r x at hy
    exact hy.trans hrx
  simpa only [φ, HasStrictFDerivAt.implicitFunctionDataOfComplemented, hrx, sub_zero]
    using implicit_zero_local_bound φ (hq.hasStrictFDerivAt (by norm_num)) hzero

omit [NormedSpace ℝ E] [CompleteSpace E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nonzero_local_bound {r q : E → ℝ} {x : E}
    (hr : Continuous r) (hq : Continuous q) (hrx : r x ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ‖q y‖ ≤ C * ‖r y‖ := by
  let C := ‖q x / r x‖ + 1
  have hc : ContinuousAt (fun y => ‖q y / r y‖) x :=
    ((hq.continuousAt).div hr.continuousAt hrx).norm
  have he : ∀ᶠ y in 𝓝 x, ‖q y / r y‖ < C :=
    hc.eventually (gt_mem_nhds (by dsimp [C]; linarith))
  have hn : ∀ᶠ y in 𝓝 x, r y ≠ 0 := hr.continuousAt.eventually_ne hrx
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [he, hn] with y hy hyn
  rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hyn)] at hy
  exact hy.le

omit [NormedSpace ℝ E] [CompleteSpace E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_local_bound {K : Set E} (hK : IsCompact K) {q r : E → ℝ}
    (hlocal : ∀ x ∈ K, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ y in 𝓝 x, ‖q y‖ ≤ C * ‖r y‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ‖q y‖ ≤ C * ‖r y‖ := by
  classical
  choose C hC hloc using hlocal
  let U (x : E) (hx : x ∈ K) : Set E := {y | ‖q y‖ ≤ C x hx * ‖r y‖}
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' U hloc
  refine ⟨∑ x ∈ t, C x x.property, Finset.sum_nonneg (fun x _ => hC x x.property), ?_⟩
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (ht hy)
  have hle : C x x.property ≤ ∑ z ∈ t, C z z.property :=
    Finset.single_le_sum (f := fun z : K => C z z.property)
      (fun z _ => hC z z.property) hx
  exact hxy.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem regular_zero_compact_bound {K : Set E} (hK : IsCompact K) {r q : E → ℝ}
    (hr : ContDiff ℝ 1 r) (hq : ContDiff ℝ 1 q)
    (hrne : ∀ x ∈ K, r x = 0 → fderiv ℝ r x ≠ 0)
    (hz : ∀ y, r y = 0 → q y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ‖q y‖ ≤ C * ‖r y‖ := by
  apply compact_local_bound hK
  intro x hx
  by_cases hrx : r x = 0
  · exact regular_zero_local_bound hr hq (hrne x hx hrx) hrx hz
  · exact nonzero_local_bound hr.continuous hq.continuous hrx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_divergence_zero_of_tangent [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)]
    {I : Type*} [Fintype I] (d : I → E) (F : I → E → ℝ)
    (hF : ∀ i, ContDiff ℝ 1 (F i)) {r : E → ℝ} (hr : ContDiff ℝ 2 r)
    (hb : Bornology.IsBounded {x | r x < 0})
    (hrne : ∀ x ∈ closure {x | r x < 0}, r x = 0 → fderiv ℝ r x ≠ 0)
    (hzero : ∀ x, r x = 0 → (∑ i, fderiv ℝ r x (d i) * F i x) = 0) :
    (∫ x in {x | r x < 0}, ∑ i, fderiv ℝ (F i) x (d i)) = 0 := by
  let q := fun x => ∑ i, fderiv ℝ r x (d i) * F i x
  have hq : ContDiff ℝ 1 q := ContDiff.sum (fun i _ =>
    ((hr.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).mul (hF i))
  have hc : IsCompact (closure {x | r x < 0}) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  obtain ⟨C, _, hC⟩ := regular_zero_compact_bound hc (hr.of_le (by norm_num)) hq hrne hzero
  exact integral_divergence_zero_of_normal_bound d F hF (hr.of_le (by norm_num)) hb C
    hzero (fun x hx => hC x (subset_closure hx))

end OAI.Analysis.PDE.Green
end
end WrapFile0407

noncomputable section WrapFile0450
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter MeasureTheory
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_divergence_box_zero {m : ℕ} (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    (hface : ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      F i (i.insertNth (b i) y) = F i (i.insertNth (a i) y)) :
    (∫ x in Icc a b, ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) = 0 := by
  have hc : Continuous (fun x => ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) :=
    continuous_finsetSum _ (fun i _ => continuous_directional (hF i) (Pi.single i 1))
  rw [integral_divergence_of_hasFDerivAt_off_countable' a b hab F
    (fun i => fderiv ℝ (F i)) ∅ Set.countable_empty
    (fun i => (hF i).continuous.continuousOn)
    (fun x _ i => ((hF i).differentiable (by norm_num) x).hasFDerivAt)
    hc.integrableOn_Icc]
  apply Finset.sum_eq_zero
  intro i _
  rw [setIntegral_congr_fun measurableSet_Icc (hface i), sub_self]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem product_divergence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Type*} [Fintype I] (d : I → E) (F : I → E → ℝ)
    (hF : ∀ i, ContDiff ℝ 1 (F i)) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (x : E) :
    (∑ i, fderiv ℝ (fun y => φ y * F i y) x (d i)) =
      φ x * (∑ i, fderiv ℝ (F i) x (d i)) +
        ∑ i, fderiv ℝ φ x (d i) * F i x := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (fderiv ℝ (φ * F i) x) (d i) = _
  rw [fderiv_mul (hφ.differentiable (by norm_num) x)
    ((hF i).differentiable (by norm_num) x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_product_divergence_box {m : ℕ} (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {φ : (Fin (m + 1) → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hface : ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      φ (i.insertNth (b i) y) * F i (i.insertNth (b i) y) =
        φ (i.insertNth (a i) y) * F i (i.insertNth (a i) y)) :
    (∫ x in Icc a b, φ x * ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) =
      -(∫ x in Icc a b, ∑ i, fderiv ℝ φ x (Pi.single i 1) * F i x) := by
  have hz := integral_divergence_box_zero a b hab (fun i y => φ y * F i y)
    (fun i => hφ.mul (hF i)) hface
  simp_rw [product_divergence (fun i => Pi.single i 1) F hF hφ] at hz
  have hleft : Continuous (fun x => φ x * ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) :=
    hφ.continuous.mul (continuous_finsetSum _
      (fun i _ => continuous_directional (hF i) (Pi.single i 1)))
  have hright : Continuous (fun x => ∑ i, fderiv ℝ φ x (Pi.single i 1) * F i x) :=
    continuous_finsetSum _ (fun i _ =>
      (continuous_directional hφ (Pi.single i 1)).mul (hF i).continuous)
  rw [integral_add hleft.integrableOn_Icc hright.integrableOn_Icc] at hz
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_boundaryCutoff_inter_tendsto
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {K : Set E} {r f : E → ℝ}
    (hr : Continuous r) (hf : Continuous f) (hfi : IntegrableOn f K μ) :
    Tendsto (fun k : ℕ => ∫ x in K, boundaryCutoff (r x) k * f x ∂μ) atTop
      (𝓝 (∫ x in K ∩ {x | r x < 0}, f x ∂μ)) := by
  have hN : MeasurableSet {x | r x < 0} := (isOpen_lt hr continuous_const).measurableSet
  have ht : Tendsto (fun k : ℕ => ∫ x in K, boundaryCutoff (r x) k * f x ∂μ) atTop
      (𝓝 (∫ x in K, {x | r x < 0}.indicator f x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    · intro k
      exact ((Real.smoothTransition.continuous.comp (continuous_const.mul hr)).mul hf).aestronglyMeasurable
    · exact hfi.norm
    · intro k
      apply Filter.Eventually.of_forall
      intro x
      rw [norm_mul]
      have hc : ‖boundaryCutoff (r x) k‖ ≤ 1 := by
        unfold boundaryCutoff
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (norm_nonneg (f x))
    · apply Filter.Eventually.of_forall
      intro x
      by_cases hx : r x < 0
      · rw [Set.indicator_of_mem (show x ∈ {x | r x < 0} from hx)]
        simpa only [one_mul] using (boundaryCutoff_tendsto hx).mul
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (f x)))
      · rw [Set.indicator_of_notMem (show x ∉ {x | r x < 0} from hx)]
        simpa only [boundaryCutoff_zero (le_of_not_gt hx), zero_mul]
          using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  simpa only [integral_indicator hN, Measure.restrict_restrict hN, Set.inter_comm] using ht

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_divergence_cell_sublevel_zero {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (hzero : ∀ x, r x = 0 → ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x = 0)
    (hface : ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      (r (i.insertNth (b i) y) = r (i.insertNth (a i) y) ∧
        F i (i.insertNth (b i) y) = F i (i.insertNth (a i) y)) ∨
      (0 ≤ r (i.insertNth (b i) y) ∧ 0 ≤ r (i.insertNth (a i) y)) ∨
      (F i (i.insertNth (b i) y) = 0 ∧ F i (i.insertNth (a i) y) = 0)) :
    (∫ x in Icc a b ∩ {x | r x < 0}, ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) = 0 := by
  let q := fun x => ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x
  let β := fun x => q x / r x
  let divF := fun x => ∑ i, fderiv ℝ (F i) x (Pi.single i 1)
  have hq : ContDiff ℝ 1 q := ContDiff.sum (fun i _ =>
    ((hr.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).mul (hF i))
  obtain ⟨C, hC0, hC⟩ := regular_zero_compact_bound isCompact_Icc
    (hr.of_le (by norm_num)) hq hrne hzero
  have hβ : IntegrableOn β (Icc a b) := by
    change Integrable (q / r) (volume.restrict (Icc a b))
    apply (show IntegrableOn (fun _ : Fin (m + 1) → ℝ => C) (Icc a b) volume from
      continuous_const.integrableOn_Icc).mono'
      (hq.continuous.measurable.div hr.continuous.measurable).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    change ‖q x / r x‖ ≤ C
    by_cases hrx : r x = 0
    · simpa [hrx] using hC0
    · rw [norm_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr hrx)).mpr (hC x hx)
  have hfactor (x) : q x = r x * β x := by
    dsimp [β]
    by_cases hx : r x = 0
    · simpa only [hx, zero_mul] using hzero x hx
    · field_simp
  have hdc : Continuous divF := continuous_finsetSum _
    (fun i _ => continuous_directional (hF i) (Pi.single i 1))
  have hpath (k : ℕ) : (∫ x in Icc a b, boundaryCutoff (r x) k * divF x) =
      -(∫ x in Icc a b, transitionSlope (-((k : ℝ) + 1) * r x) * β x) := by
    have hg := integral_product_divergence_box a b hab F hF
      (contDiff_boundaryCutoff (hr.of_le (by norm_num)) k) (by
        intro i y hy
        rcases hface i y hy with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
        · rw [h1,h2]
        · rw [boundaryCutoff_zero h1, boundaryCutoff_zero h2]
          simp
        · rw [h1,h2]
          simp)
    have hflux (x : Fin (m + 1) → ℝ) :
        (∑ i, fderiv ℝ (fun y => boundaryCutoff (r y) k) x (Pi.single i 1) * F i x) =
          transitionSlope (-((k : ℝ) + 1) * r x) * β x := by
      simp_rw [fderiv_boundaryCutoff (hr.of_le (by norm_num))]
      calc
        _ = (-((k : ℝ) + 1) * deriv Real.smoothTransition (-((k : ℝ) + 1) * r x)) * q x := by
          dsimp [q]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [hfactor]; unfold transitionSlope; ring
    simpa only [hflux] using hg
  have ht := integral_boundaryCutoff_inter_tendsto (μ := volume) (K := Icc a b)
    hr.continuous hdc hdc.integrableOn_Icc
  have hz := (integral_transitionSlope_tendsto_zero hr.continuous hβ).neg
  have hz' : Tendsto (fun k : ℕ => ∫ x in Icc a b, boundaryCutoff (r x) k * divF x)
      atTop (𝓝 0) := by
    simpa only [hpath, neg_zero] using hz
  exact tendsto_nhds_unique ht hz'

end OAI.Analysis.PDE.Green
end
end WrapFile0450

noncomputable section WrapFile0408
noncomputable section
open Set Filter MeasureTheory Measure
open scoped Topology

namespace OAI.Analysis.PDE.Green

section Differential
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def secondGreenFlux (d : I → E) (K : I → I → E → ℝ) (u v : E → ℝ)
    (i : I) (x : E) : ℝ := u x * realFlux d K v i x - v x * realFlux d K u i x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_secondGreenFlux (d : I → E) (K : I → I → E → ℝ)
    {u v : E → ℝ} (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (i : I) :
    ContDiff ℝ 1 (secondGreenFlux d K u v i) :=
  ((hu.of_le (by norm_num)).mul (contDiff_realFlux d K hK hv i)).sub
    ((hv.of_le (by norm_num)).mul (contDiff_realFlux d K hK hu i))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weightedFlux_divergence (d : I → E) (F : I → E → ℝ)
    (hF : ∀ i, ContDiff ℝ 1 (F i)) {u : E → ℝ} (hu : ContDiff ℝ 1 u) (x : E) :
    (∑ i, fderiv ℝ (fun y => u y * F i y) x (d i)) =
      (∑ i, fderiv ℝ u x (d i) * F i x) + u x * (∑ i, fderiv ℝ (F i) x (d i)) := by
  simp_rw [fderiv_fun_mul (hu.differentiable (by norm_num) x)
    ((hF _).differentiable (by norm_num) x), r_add_apply, r_smul_apply, smul_eq_mul]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem secondGreenFlux_divergence (d : I → E) (K : I → I → E → ℝ)
    {u v : E → ℝ} (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hKs : ∀ i j x, K i j x = K j i x) (x : E) :
    (∑ i, fderiv ℝ (secondGreenFlux d K u v i) x (d i)) =
      u x * (∑ i, fderiv ℝ (realFlux d K v i) x (d i)) -
      v x * (∑ i, fderiv ℝ (realFlux d K u i) x (d i)) := by
  have hcross : (∑ i, fderiv ℝ u x (d i) * realFlux d K v i x) =
      ∑ i, fderiv ℝ v x (d i) * realFlux d K u i x := by
    simp only [realFlux, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hKs j i x]
    ring
  unfold secondGreenFlux
  simp_rw [fderiv_fun_sub
    (((hu.of_le (by norm_num)).mul (contDiff_realFlux d K hK hv _)).differentiable (by norm_num) x)
    (((hv.of_le (by norm_num)).mul (contDiff_realFlux d K hK hu _)).differentiable (by norm_num) x),
    r_sub_apply]
  rw [Finset.sum_sub_distrib,
    weightedFlux_divergence d _ (contDiff_realFlux d K hK hv) (hu.of_le (by norm_num)),
    weightedFlux_divergence d _ (contDiff_realFlux d K hK hu) (hv.of_le (by norm_num)), hcross]
  ring

end Differential

section Boundary
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [Fintype I]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem secondGreenFlux_tangent (d : I → E) (K : I → I → E → ℝ)
    {r u v : E → ℝ} (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hnormal : ∀ x, r x = 0 →
      (∑ i, ∑ j, K i j x * (fderiv ℝ r x (d i) * fderiv ℝ r x (d j))) = 0)
    (x : E) (hx : r x = 0) :
    (∑ i, fderiv ℝ r x (d i) * secondGreenFlux d K u v i x) = 0 := by
  by_cases hd : fderiv ℝ r x = 0
  · simp only [hd, r_zero_apply, zero_mul, Finset.sum_const_zero]
  obtain ⟨a, ha⟩ := OAI.Analysis.PDE.Dirichlet.level_set_gradient_factor
    (hr.hasStrictFDerivAt (by norm_num)) hd (hu.differentiable (by norm_num) x)
    (Filter.Eventually.of_forall (fun y hy => huz y (hy.trans hx)))
  have hflux (i : I) : secondGreenFlux d K u v i x =
      -v x * (∑ j, K i j x * (a * fderiv ℝ r x (d j))) := by
    unfold secondGreenFlux
    rw [huz x hx, zero_mul, zero_sub]
    simp only [realFlux, ha, r_smul_apply, smul_eq_mul]
    ring
  calc
    _ = -(v x * a) * (∑ i, ∑ j, K i j x *
        (fderiv ℝ r x (d i) * fderiv ℝ r x (d j))) := by
      simp only [hflux, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by rw [hnormal x hx]; ring

end Boundary

section Integral
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [IsAddHaarMeasure (volume : Measure E)] [Fintype I]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem real_operator_second_green (d : I → E) (K : I → I → E → ℝ)
    {r u v : E → ℝ} (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hKs : ∀ i j x, K i j x = K j i x)
    (hdiv : ∀ x j, ∑ i, fderiv ℝ (K i j) x (d i) = 0)
    (hb : Bornology.IsBounded {x | r x < 0})
    (hrne : ∀ x ∈ closure {x | r x < 0}, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hnormal : ∀ x, r x = 0 →
      (∑ i, ∑ j, K i j x * (fderiv ℝ r x (d i) * fderiv ℝ r x (d j))) = 0) :
    (∫ x in {x | r x < 0}, u x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x (d i) (d j))) =
    ∫ x in {x | r x < 0}, v x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ u) x (d i) (d j)) := by
  have hvF := contDiff_realFlux d K hK hv
  have huF := contDiff_realFlux d K hK hu
  have hvi : IntegrableOn (fun x => u x *
      (∑ i, fderiv ℝ (realFlux d K v i) x (d i))) {x | r x < 0} :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hu.continuous.mul
      (continuous_finsetSum _ (fun i _ => continuous_directional (hvF i) (d i))))
  have hui : IntegrableOn (fun x => v x *
      (∑ i, fderiv ℝ (realFlux d K u i) x (d i))) {x | r x < 0} :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hv.continuous.mul
      (continuous_finsetSum _ (fun i _ => continuous_directional (huF i) (d i))))
  have he := integral_divergence_zero_of_tangent d (secondGreenFlux d K u v)
    (contDiff_secondGreenFlux d K hK hu hv) hr hb hrne
    (secondGreenFlux_tangent d K hr hu huz hnormal)
  simp_rw [secondGreenFlux_divergence d K hK hu hv hKs] at he
  rw [integral_sub hvi hui] at he
  have heq := sub_eq_zero.mp he
  simpa only [realFlux_divergence d K hK hv hdiv,
    realFlux_divergence d K hK hu hdiv] using heq

end Integral

end OAI.Analysis.PDE.Green
end
end WrapFile0408

noncomputable section WrapFile1126
open Set MeasureTheory
open scoped ContDiff
noncomputable section

namespace OAI.Analysis.PDE.Variational

open OAI.Analysis.PDE.Green

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cell_weighted_energy_identity
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b) (j : Fin (m + 1))
    {u : (Fin (m + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (hzero : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      u (j.insertNth (b j) y) = 0) :
    (∫ x in Icc a b, u x ^ 2) =
      -(∫ x in Icc a b, 2 * u x * (x j - a j) * fderiv ℝ u x (Pi.single j 1)) := by
  let F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ :=
    fun i x ↦ if i = j then x j - a j else 0
  have hF : ∀ i, ContDiff ℝ 1 (F i) := by
    intro i
    by_cases hi : i = j
    · subst i
      have h : ContDiff ℝ 1 (fun x : Fin (m + 1) → ℝ ↦ x j - a j) :=
        (contDiff_apply ℝ (fun _ => ℝ) j).sub contDiff_const
      simpa [F] using h
    · simpa only [F, ite_eq_right hi] using (contDiff_const : ContDiff ℝ 1 (fun _ :
        (Fin (m + 1) → ℝ) ↦ (0 : ℝ)))
  have hdF (x : Fin (m + 1) → ℝ) :
      (∑ i, fderiv ℝ (F i) x (Pi.single i 1)) = 1 := by
    have hj : HasFDerivAt (F j)
        (ContinuousLinearMap.proj j : (Fin (m + 1) → ℝ) →L[ℝ] ℝ) x := by
      simpa [F] using
        (ContinuousLinearMap.proj j : (Fin (m + 1) → ℝ) →L[ℝ] ℝ).hasFDerivAt.sub_const (a j)
    rw [Finset.sum_eq_single j]
    · rw [hj.fderiv]
      simp
    · intro i _ hij
      simp [F, hij]
    · simp
  have hdu (x : Fin (m + 1) → ℝ) :
      fderiv ℝ (fun y ↦ u y ^ 2) x (Pi.single j 1) =
        2 * u x * fderiv ℝ u x (Pi.single j 1) := by
    rw [((hu.differentiable one_ne_zero x).hasFDerivAt.pow 2).fderiv]
    simp
  have hid := OAI.Analysis.PDE.Green.integral_product_divergence_box a b hab F hF (hu.pow 2) (by
    intro i y hy
    by_cases hij : i = j
    · subst i
      simp [F, hzero y hy]
    · simp [F, hij])
  simp only [hdF, mul_one] at hid
  convert hid using 2
  congr 1
  funext x
  simp only [F, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hdu]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cell_poincare_directional
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b) (j : Fin (m + 1))
    {u : (Fin (m + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (hzero : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      u (j.insertNth (b j) y) = 0) :
    (∫ x in Icc a b, u x ^ 2) ≤
      4 * (b j - a j) ^ 2 * (∫ x in Icc a b, (fderiv ℝ u x (Pi.single j 1)) ^ 2) := by
  let d := fun x ↦ fderiv ℝ u x (Pi.single j 1)
  have hd : Continuous d := OAI.Analysis.PDE.Green.continuous_directional hu (Pi.single j 1)
  have hsq : IntegrableOn (fun x ↦ u x ^ 2) (Icc a b) :=
    (hu.continuous.pow 2).integrableOn_Icc
  have hdsq : IntegrableOn (fun x ↦ d x ^ 2) (Icc a b) := (hd.pow 2).integrableOn_Icc
  have hw : IntegrableOn (fun x ↦ -(2 * u x * (x j - a j) * d x)) (Icc a b) :=
    ((((continuous_const.mul hu.continuous).mul ((continuous_apply j).sub continuous_const)).mul
      hd).neg).integrableOn_Icc
  have hbnd (x : Fin (m + 1) → ℝ) (hx : x ∈ Icc a b) :
      -(2 * u x * (x j - a j) * d x) ≤
        (1 / 2 : ℝ) * u x ^ 2 + 2 * (b j - a j) ^ 2 * d x ^ 2 := by
    have ht : 0 ≤ x j - a j := sub_nonneg.mpr (hx.1 j)
    have htL : x j - a j ≤ b j - a j := sub_le_sub_right (hx.2 j) (a j)
    have hL : (x j - a j) ^ 2 ≤ (b j - a j) ^ 2 :=
      pow_le_pow_left₀ ht htL 2
    have hs := sq_nonneg (u x + 2 * (x j - a j) * d x)
    have hm := mul_le_mul_of_nonneg_right hL (sq_nonneg (d x))
    nlinarith
  have hi := setIntegral_mono_on hw
    ((hsq.const_mul (1 / 2 : ℝ)).add (hdsq.const_mul (2 * (b j - a j) ^ 2)))
    measurableSet_Icc hbnd
  simp only [Pi.add_apply] at hi
  rw [integral_neg, ← cell_weighted_energy_identity a b hab j hu hzero,
    integral_add (hsq.const_mul (1 / 2 : ℝ))
      (hdsq.const_mul (2 * (b j - a j) ^ 2)), integral_const_mul, integral_const_mul] at hi
  change (∫ x in Icc a b, u x ^ 2) ≤
    4 * (b j - a j) ^ 2 * (∫ x in Icc a b, d x ^ 2)
  linarith

end OAI.Analysis.PDE.Variational
end
end WrapFile1126

noncomputable section WrapFile0410
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternion_current_second_green {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    (hdiv : ∀ x b, OAI.Analysis.Calculus.Quaternion.strongDivergence e
      (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0)
    {r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hb : Bornology.IsBounded {x | r x < 0})
    (hrne : ∀ x ∈ closure {x | r x < 0}, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hnormal : ∀ x, r x = 0 → (OAI.Analysis.PDE.Dirichlet.quaternionForm (A x) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x)).re = 0) :
    (∫ x in {x | r x < 0}, u x * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
      ∫ x in {x | r x < 0}, v x * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  have hK (p q : Fin n × Fin s) :
      ContDiff ℝ 1 (fun x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) :=
    (realCoefficientCLM e p q).contDiff.comp hA
  have hKs (p q : Fin n × Fin s) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q = OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) q p :=
    (congrFun (congrFun (OAI.Analysis.Calculus.Quaternion.realCoefficients_isSymm e (A x) (hAh x)) p) q).symm
  have hd (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (q : Fin n × Fin s) :
      (∑ p, fderiv ℝ (fun y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0 := by
    simp_rw [fderiv_realCoefficient e _ _ (hA.differentiable (by norm_num) x)]
    exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero e _ (hdiv x) q
  have hn (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (hx : r x = 0) :
      (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q *
        (fderiv ℝ r x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) * fderiv ℝ r x (OAI.Analysis.PDE.Dirichlet.coordinateVector q))) = 0 := by
    rw [realCoefficients_quadratic]
    exact hnormal x hx
  have h := real_operator_second_green OAI.Analysis.PDE.Dirichlet.coordinateVector
    (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hr hKs hd hb hrne huz hn
  have he (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (hf : ContDiff ℝ 2 f) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian f x p q :=
    realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian f x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hf.contDiffAt)
  simpa only [he u hu, he v hv, OAI.Analysis.PDE.Dirichlet.realHessian] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_cofactor_second_green {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hb : Bornology.IsBounded {x | r x < 0})
    (hrne : ∀ x ∈ closure {x | r x < 0}, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hnormal : ∀ x, r x = 0 → (OAI.Analysis.PDE.Dirichlet.quaternionForm
      (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x)).re = 0) :
    (∫ x in {x | r x < 0}, u x *
      OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in {x | r x < 0}, v x *
      OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  have hA : ContDiff ℝ 1 (fun x => OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) :=
    (OAI.OLinearAlgebra.Moore.contDiff_mooreCofactor n 1).comp (contDiff_quaternionHessian_one e hψ)
  have h := quaternion_current_second_green e hA (fun _ => OAI.OLinearAlgebra.Moore.mooreCofactor_isHermitian n _)
    (fun x b => OAI.Analysis.Calculus.Quaternion.mooreCofactor_quaternionHessian_divergence e hψ.contDiffAt b)
    hu hv hr hb hrne huz hnormal
  simpa only [OAI.OLinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hv.contDiffAt),
    OAI.OLinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hu.contDiffAt)] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_cofactor_second_green_of_tangential_kernel {n s : ℕ}
    (e : Fin s → Quaternion ℝ) {ψ r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hb : Bornology.IsBounded {x | r x < 0})
    (hrne : ∀ x ∈ closure {x | r x < 0}, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hkernel : ∀ x, r x = 0 → ∃ w : Fin n → Quaternion ℝ, w ≠ 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0 ∧ ∃ a : Quaternion ℝ,
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x *ᵥ w = fun i => OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x i * a) :
    (∫ x in {x | r x < 0}, u x *
      OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in {x | r x < 0}, v x *
      OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  apply moore_cofactor_second_green e hψ hu hv hr hb hrne huz
  intro x hx
  obtain ⟨w, hw, horth, a, ha⟩ := hkernel x hx
  exact OAI.OLinearAlgebra.Moore.mooreCofactor_normal_zero_of_tangential_kernel _
    (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e (hψ.of_le (by norm_num)).contDiffAt)
    _ w hw horth a ha

end OAI.Analysis.PDE.Green
end
end WrapFile0410

noncomputable section WrapFile1127
open Set MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev CellCoordinates (m : ℕ) := Fin (m + 1) → ℝ
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev CellVectors (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def cellGradient (u : CellCoordinates m → ℝ) (x : CellCoordinates m) : CellVectors m :=
  WithLp.toLp 2 (fun i ↦ fderiv ℝ u x (Pi.single i 1))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem cellGradient_apply (u : CellCoordinates m → ℝ) (x : CellCoordinates m)
    (i : Fin (m + 1)) : cellGradient u x i = fderiv ℝ u x (Pi.single i 1) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_cellGradient {u : CellCoordinates m → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (cellGradient u) := by
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun i ↦ OAI.Analysis.PDE.Green.continuous_directional hu (Pi.single i 1))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellGradient_add {u v : CellCoordinates m → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    cellGradient (u + v) = cellGradient u + cellGradient v := by
  funext x
  ext i
  simp only [cellGradient_apply, fderiv_add (hu x) (hv x), add_apply]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellGradient_smul (c : ℝ) {u : CellCoordinates m → ℝ}
    (hu : Differentiable ℝ u) : cellGradient (c • u) = c • cellGradient u := by
  funext x
  ext i
  simp only [cellGradient_apply, fderiv_const_smul (hu x), smul_apply]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem memLp_continuous_cell {H : Type*} [NormedAddCommGroup H]
    (a b : CellCoordinates m) {f : CellCoordinates m → H} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Icc a b)) := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  exact (hf.norm.pow 2).integrableOn_Icc

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def cellToL2 {H : Type*} [NormedAddCommGroup H]
    (a b : CellCoordinates m) (f : CellCoordinates m → H) (hf : Continuous f) :
    Lp H 2 (volume.restrict (Icc a b)) := (memLp_continuous_cell a b hf).toLp f

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellToL2_congr {H : Type*} [NormedAddCommGroup H]
    (a b : CellCoordinates m) {f g : CellCoordinates m → H}
    (hf : Continuous f) (hg : Continuous g) (h : f = g) :
    cellToL2 a b f hf = cellToL2 a b g hg := by subst g; rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellGradientToL2_add (a b : CellCoordinates m) {u v : CellCoordinates m → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    cellToL2 a b (cellGradient (u+v)) (continuous_cellGradient (hu.add hv)) =
      cellToL2 a b (cellGradient u) (continuous_cellGradient hu) +
      cellToL2 a b (cellGradient v) (continuous_cellGradient hv) := by
  exact (cellToL2_congr a b (continuous_cellGradient (hu.add hv))
    ((continuous_cellGradient hu).add (continuous_cellGradient hv))
    (cellGradient_add (hu.differentiable (by norm_num))
      (hv.differentiable (by norm_num)))).trans rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellGradientToL2_smul (a b : CellCoordinates m) (c : ℝ)
    {u : CellCoordinates m → ℝ} (hu : ContDiff ℝ 1 u) :
    cellToL2 a b (cellGradient (c • u)) (continuous_cellGradient (hu.const_smul c)) =
      c • cellToL2 a b (cellGradient u) (continuous_cellGradient hu) := by
  exact (cellToL2_congr a b (continuous_cellGradient (hu.const_smul c))
    ((continuous_cellGradient hu).const_smul c)
    (cellGradient_smul c (hu.differentiable (by norm_num)))).trans rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_sq_toLp_eq_integral {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure X} {f : X → H} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_sq_cellToL2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : CellCoordinates m) (f : CellCoordinates m → H) (hf : Continuous f) :
    ‖cellToL2 a b f hf‖ ^ 2 = ∫ x in Icc a b, ‖f x‖ ^ 2 :=
  norm_sq_toLp_eq_integral (memLp_continuous_cell a b hf)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cell_poincare_gradient
    (a b : CellCoordinates m) (hab : a ≤ b) (j : Fin (m + 1))
    {u : CellCoordinates m → ℝ} (hu : ContDiff ℝ 1 u)
    (hzero : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      u (j.insertNth (b j) y) = 0) :
    ‖cellToL2 a b u hu.continuous‖ ≤
      (2 * (b j - a j)) * ‖cellToL2 a b (cellGradient u) (continuous_cellGradient hu)‖ := by
  have hp := cell_poincare_directional a b hab j hu hzero
  have hdir : (∫ x in Icc a b, (fderiv ℝ u x (Pi.single j 1)) ^ 2) ≤
      ∫ x in Icc a b, ‖cellGradient u x‖ ^ 2 := by
    apply setIntegral_mono_on
      ((OAI.Analysis.PDE.Green.continuous_directional hu (Pi.single j 1)).pow 2).integrableOn_Icc
      (((continuous_cellGradient hu).norm).pow 2).integrableOn_Icc measurableSet_Icc
    intro x _
    change (fderiv ℝ u x (Pi.single j 1)) ^ 2 ≤ ‖cellGradient u x‖ ^ 2
    have hn := PiLp.norm_apply_le (cellGradient u x) j
    simpa only [cellGradient_apply, Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hv := norm_sq_cellToL2 a b u hu.continuous
  simp only [Real.norm_eq_abs, sq_abs] at hv
  have hg := norm_sq_cellToL2 a b (cellGradient u) (continuous_cellGradient hu)
  have hc : 0 ≤ 4 * (b j - a j) ^ 2 := by positivity
  have hsq := hp.trans (mul_le_mul_of_nonneg_left hdir hc)
  rw [← hv, ← hg] at hsq
  have hL : 0 ≤ b j - a j := sub_nonneg.mpr (hab j)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith [hsq]

end OAI.Analysis.PDE.Variational
end
end WrapFile1127

noncomputable section WrapFile0412
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternion_tensor_mulVec {n : ℕ} (p q v : Fin n → Quaternion ℝ) :
    (Matrix.of (fun i j => p i * star (q j))) *ᵥ v = fun i => p i * (star q ⬝ᵥ v) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_assoc, Finset.mul_sum, Pi.star_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_add_mul {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u)
    (t : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x + t • OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x := by
  simpa only [smul_eq_mul] using OAI.Analysis.PDE.Dirichlet.quaternionHessian_add_smul e hB hu t x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_pencil_tangential_kernel {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {r u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (t : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hrne : fderiv ℝ r x ≠ 0) (hx : r x = 0)
    (huz : ∀ y, r y = 0 → u y = 0) (v : Fin n → Quaternion ℝ)
    (hRv : OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ v = 0)
    (hBv : OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ v = 0)
    (horth : star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ v = 0) :
    ∃ a : Quaternion ℝ, OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x *ᵥ v =
      fun i => OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x i * a := by
  have hz : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0 :=
    Filter.Eventually.of_forall (fun y hy => huz y (hy.trans hx))
  obtain ⟨a, ha⟩ := OAI.Analysis.PDE.Dirichlet.level_set_gradient_factor (hr.hasStrictFDerivAt (by norm_num))
    hrne (hu.differentiable (by norm_num) x) hz
  obtain ⟨l, hl⟩ := OAI.Analysis.PDE.Dirichlet.boundary_quaternionHessian_decomposition e hr hu hrne hz ha
  refine ⟨t • (star l ⬝ᵥ v), ?_⟩
  rw [quaternionHessian_add_mul e hB hu t x, hl]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hBv, hRv,
    quaternion_tensor_mulVec, horth, mul_zero, smul_zero, zero_add]
  funext i
  change t • (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x i * (star l ⬝ᵥ v) + 0) =
    OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x i * (t • (star l ⬝ᵥ v))
  rw [add_zero]
  exact (mul_smul_comm t (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x i) (star l ⬝ᵥ v)).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_pencil_normal_cofactor_zero {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {r u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (t : ℝ)
    (huz : ∀ y, r y = 0 → u y = 0)
    (hcommon : ∀ x, r x = 0 → ∃ v : Fin n → Quaternion ℝ, v ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ v = 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ v = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ v = 0)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (hx : r x = 0) :
    (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x))
      (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x)).re = 0 := by
  by_cases hd : fderiv ℝ r x = 0
  · have hg : OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x = 0 := by
      funext i
      simp [OAI.Analysis.PDE.Dirichlet.quaternionGradient, OAI.Analysis.Calculus.Quaternion.gradientMap, OAI.Analysis.PDE.Dirichlet.realGradient, hd]
    simp [hg, OAI.Analysis.PDE.Dirichlet.quaternionForm]
  obtain ⟨v, hv, hRv, hBv, horth⟩ := hcommon x hx
  obtain ⟨a, ha⟩ := boundary_pencil_tangential_kernel e hr hu hB t x hd hx huz v hRv hBv horth
  exact OAI.OLinearAlgebra.Moore.mooreCofactor_normal_zero_of_tangential_kernel _
    (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e (hB.add (contDiff_const.mul hu)).contDiffAt)
    _ v hv horth a ha

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pencil_second_green {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {r u B v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B) (hv : ContDiff ℝ 2 v) (t : ℝ)
    (hb : Bornology.IsBounded {x | r x < 0})
    (hrne : ∀ x ∈ closure {x | r x < 0}, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ y, r y = 0 → u y = 0)
    (hcommon : ∀ x, r x = 0 → ∃ w : Fin n → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) :
    (∫ x in {x | r x < 0}, u x * OAI.OLinearAlgebra.Moore.mooreDifferential n
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in {x | r x < 0}, v x * OAI.OLinearAlgebra.Moore.mooreDifferential n
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  exact moore_cofactor_second_green e (hB.add (contDiff_const.mul hu))
    (hu.of_le (by norm_num)) hv hr hb hrne huz
    (boundary_pencil_normal_cofactor_zero e hr (hu.of_le (by norm_num))
      (hB.of_le (by norm_num)) t huz hcommon)

end OAI.Analysis.PDE.Green
end
end WrapFile0412

noncomputable section WrapFile0416
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix MeasureTheory Measure OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore

section Fubini
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [IsAddHaarMeasure (volume : Measure E)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_interval_swap_bounded {S : Set E} (hb : Bornology.IsBounded S)
    {f : ℝ × E → ℝ} (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, ∫ x in S, f (t, x)) =
      ∫ x in S, ∫ t in (0 : ℝ)..1, f (t, x) := by
  simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  apply integral_integral_swap
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hbI : Bornology.IsBounded (Ioc (0 : ℝ) 1) :=
    isCompact_Icc.isBounded.subset Ioc_subset_Icc_self
  exact OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded (hbI.prod hb) hf

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure E)] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_pencil_density {n : ℕ} {w : E → ℝ}
    {A D V : E → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hw : Continuous w) (hA : Continuous A) (hD : Continuous D) (hV : Continuous V) :
    Continuous (fun p : ℝ × E => w p.2 * OAI.OLinearAlgebra.Moore.mooreDifferential n
      (A p.2 + p.1 • D p.2) (V p.2)) := by
  have hmat : Continuous (fun p : ℝ × E => A p.2 + p.1 • D p.2) :=
    (hA.comp continuous_snd).add (continuous_fst.smul (hD.comp continuous_snd))
  have hp : Continuous (fun p : ℝ × E =>
      (A p.2 + p.1 • D p.2, V p.2)) := hmat.prodMk (hV.comp continuous_snd)
  have hd : Continuous (fun p : ℝ × E =>
      OAI.OLinearAlgebra.Moore.mooreDifferential n (A p.2 + p.1 • D p.2) (V p.2)) := by
    simpa only using! (OAI.OLinearAlgebra.Moore.continuous_mooreDifferential n).comp hp
  exact (hw.comp continuous_snd).mul hd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrate_pencil_green {n : ℕ} {S : Set E} (hb : Bornology.IsBounded S)
    {u v : E → ℝ} {A D V : E → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hu : Continuous u) (hv : Continuous v)
    (hA : Continuous A) (hD : Continuous D) (hV : Continuous V)
    (hgreen : ∀ t : ℝ,
      (∫ x in S, u x * OAI.OLinearAlgebra.Moore.mooreDifferential n (A x + t • D x) (V x)) =
      ∫ x in S, v x * OAI.OLinearAlgebra.Moore.mooreDifferential n (A x + t • D x) (D x)) :
    (∫ x in S, ∫ t in (0 : ℝ)..1, u x * OAI.OLinearAlgebra.Moore.mooreDifferential n (A x + t • D x) (V x)) =
      ∫ x in S, v x * (OAI.OLinearAlgebra.Moore.mooreDet n (A x + D x) - OAI.OLinearAlgebra.Moore.mooreDet n (A x)) := by
  rw [← integral_interval_swap_bounded hb (continuous_pencil_density hu hA hD hV)]
  simp_rw [hgreen]
  rw [integral_interval_swap_bounded hb (continuous_pencil_density hv hA hD hD)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rw [intervalIntegral.integral_const_mul, OAI.OLinearAlgebra.Moore.integral_mooreDifferential_affine]
  simp

end Fubini

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem determinant_pencil_energy_variation {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {r u B v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B) (hv : ContDiff ℝ 3 v)
    (hb : Bornology.IsBounded {x | r x < 0})
    (hrne : ∀ x ∈ closure {x | r x < 0}, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ y, r y = 0 → u y = 0)
    (hcommon : ∀ x, r x = 0 → ∃ w : Fin n → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) :
    (∫ x in {x | r x < 0}, ∫ t in (0 : ℝ)..1, u x * OAI.OLinearAlgebra.Moore.mooreDifferential n
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in {x | r x < 0}, v x *
      (OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) -
        OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) := by
  have hgreen (t : ℝ) := pencil_second_green e hr hu hB (hv.of_le (by norm_num)) t
    hb hrne huz hcommon
  simp_rw [quaternionHessian_add_mul e (hB.of_le (by norm_num)) (hu.of_le (by norm_num))] at hgreen ⊢
  have he := integrate_pencil_green hb hu.continuous hv.continuous
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hB)
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hu)
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hv) hgreen
  simpa only [OAI.Analysis.PDE.Energy.hessian_sum e (hB.of_le (by norm_num)) (hu.of_le (by norm_num))] using he

end OAI.Analysis.PDE.Green
end
end WrapFile0416

noncomputable section WrapFile0457
noncomputable section
namespace OAI.Analysis.PDE.Energy

open Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem current_hessian_energy_inequality {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))
    (hA : (OAI.OLinearAlgebra.Moore.complexify A).PosSemidef) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)
    (hD : (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix
      Fin.succ Fin.succ)).PosDef)
    {lam : ℝ} (hlam : 0 < lam)
    (hdet : OAI.OLinearAlgebra.Moore.mooreDet n ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix
      Fin.succ Fin.succ) = lam * (A 0 0).re)
    (hann : OAI.OLinearAlgebra.Moore.realTrace (A * OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0) :
    lam⁻¹ * OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) ≤
      OAI.OLinearAlgebra.Moore.realTrace (A * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  let Q := OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x
  have hQ : Q.IsHermitian := OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e (hB.add hu).contDiffAt
  have hs := OAI.OLinearAlgebra.Moore.schur_determinant_energy_inequality A hA (Q 0 0).re (fun i => Q i.succ 0)
    (Q.submatrix Fin.succ Fin.succ) hD lam hlam.le hdet
  rw [← OAI.OLinearAlgebra.Moore.hermitianBlock_reconstruct Q hQ] at hs
  change OAI.OLinearAlgebra.Moore.mooreDet (n + 1) Q ≤ lam * OAI.OLinearAlgebra.Moore.realTrace (A * Q) at hs
  have hpair : OAI.OLinearAlgebra.Moore.realTrace (A * Q) = OAI.OLinearAlgebra.Moore.realTrace (A * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
    dsimp only [Q]
    rw [hessian_sum e hB hu, Matrix.mul_add, OAI.OLinearAlgebra.Moore.realTrace_add, hann, zero_add]
  rw [hpair] at hs
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ hlam).mpr (by simpa only [mul_comm] using hs)

end OAI.Analysis.PDE.Energy
end
end WrapFile0457
