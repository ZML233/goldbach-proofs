import Mathlib.Analysis.Calculus.ImplicitContDiff
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part045
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part047
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part051
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part052

noncomputable section WrapFile0968
open Set
open scoped Matrix.Norms.Elementwise ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {m s : ℕ} {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance nonlinearC2BoundedSMul : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance nonlinearC2ContinuousSMul : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def mooreDirichletOperator (hα : 0 ≤ α) (e : Fin s → Q)
    (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) : OAI.Analysis.Normed.Function.Holder.HolderMap K ℝ α :=
  OAI.Analysis.Normed.Function.Holder.mooreDetField hα m (quaternionHessianField hΩK α e f)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_mooreDirichletOperator (hα : 0 ≤ α) (e : Fin s → Q) (k : ℕ∞ω) :
    ContDiff ℝ k (mooreDirichletOperator (hΩK := hΩK) hα e) :=
  (OAI.Analysis.Normed.Function.Holder.contDiff_mooreDetField hα m k).comp (quaternionHessianField hΩK α e).contDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDirichletOperator_eq (hΩ : IsOpen Ω) (hα : 0 ≤ α) (e : Fin s → Q)
    (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) {x : CoordinateSpace m s} (hx : x ∈ Ω) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (mooreDirichletOperator hα e f) ⟨x, hΩK hx⟩ =
      OAI.OLinearAlgebra.Moore.mooreDet m (quaternionHessian e (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f)) x) := by
  rw [mooreDirichletOperator, OAI.Analysis.Normed.Function.Holder.value_mooreDetField, quaternionHessianField_eq hΩ hΩK α e f hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_mooreDirichletOperator_value (hΩ : IsOpen Ω) (hα : 0 ≤ α)
    (e : Fin s → Q) (f w : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    {x : CoordinateSpace m s} (hx : x ∈ Ω) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (fderiv ℝ (mooreDirichletOperator hα e) f w) ⟨x, hΩK hx⟩ =
      OAI.OLinearAlgebra.Moore.mooreDifferential m
        (quaternionHessian e (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f)) x)
        (quaternionHessian e (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value w)) x) := by
  let J := quaternionHessianField hΩK α e
  have hF := ((OAI.Analysis.Normed.Function.Holder.contDiff_mooreDetField (X := K) hα m 1).differentiable
    (by norm_num) (J f)).hasFDerivAt
  have hchain : HasFDerivAt (mooreDirichletOperator hα e)
      ((fderiv ℝ (OAI.Analysis.Normed.Function.Holder.mooreDetField hα m) (J f)).comp J) f :=
    hF.comp f J.hasFDerivAt
  have hEq : fderiv ℝ (mooreDirichletOperator hα e) f =
      (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.mooreDetField hα m) (J f)).comp J := hchain.fderiv
  rw [hEq, ContinuousLinearMap.comp_apply, OAI.Analysis.Normed.Function.Holder.fderiv_mooreDetField_value]
  dsimp only [J]
  rw [quaternionHessianField_eq hΩ hΩK α e f hx, quaternionHessianField_eq hΩ hΩK α e w hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_background_dirichlet (hα : 0 ≤ α) (e : Fin s → Q)
    (b : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (k : ℕ∞ω) :
    ContDiff ℝ k (fun u : OAI.Analysis.Normed.Function.Holder.C2Holder.DirichletSpace (F := ℝ) hΩK α ↦
      mooreDirichletOperator hα e (b + u.val)) := by
  have hF : ContDiff ℝ k (mooreDirichletOperator (hΩK := hΩK) hα e) :=
    contDiff_mooreDirichletOperator hα e k
  generalize mooreDirichletOperator (hΩK := hΩK) hα e = Fop at hF ⊢
  have hin : ContDiff ℝ k (fun u : OAI.Analysis.Normed.Function.Holder.C2Holder.DirichletSpace (F := ℝ) hΩK α ↦
      b + (OAI.Analysis.Normed.Function.Holder.C2Holder.zeroTrace (F := ℝ) (hΩK := hΩK) (α := α)).subtypeL u) :=
    (contDiff_const (n := k) (c := b)).add
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.zeroTrace (F := ℝ) (hΩK := hΩK) (α := α)).subtypeL.contDiff (n := k))
  exact hF.comp hin

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0968

noncomputable section WrapFile1327
open Set
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_mooreDirichletOperator_positive {m s : ℕ}
    {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
    (hΩ : IsOpen Ω) (hα : 0 ≤ α) (e : Fin s → Q)
    (f w : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    {x : CoordinateSpace m s} (hx : x ∈ Ω)
    (hpos : (OAI.OLinearAlgebra.Moore.complexify
      (quaternionHessian e (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f)) x)).PosDef) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (fderiv ℝ (mooreDirichletOperator hα e) f w) ⟨x, hΩK hx⟩ =
      OAI.OLinearAlgebra.Moore.mooreDet m (quaternionHessian e (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f)) x) *
        (((OAI.OLinearAlgebra.Moore.complexify (quaternionHessian e (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f)) x))⁻¹ *
          OAI.OLinearAlgebra.Moore.complexify (quaternionHessian e (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value w)) x)).trace.re / 2) := by
  rw [fderiv_mooreDirichletOperator_value hΩ hα e f w hx]
  apply OAI.OLinearAlgebra.Moore.mooreDifferential_eq_complex_inverse _ _ hpos
  exact quaternionHessian_isHermitian e
    ((OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value hΩ w).contDiffAt (hΩ.mem_nhds hx))

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1327

noncomputable section WrapFile1328
open Set Filter InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def detOperatorFunctional {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) →ₗ[ℝ] ℝ :=
  (OAI.OLinearAlgebra.Moore.mooreDifferentialLinear n A).comp
    ((hessianMatrixLinear OAI.Analysis.Calculus.Quaternion.fourSlots).comp operatorCoordinateMatrix)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def detRealOperator {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 :=
  OAI.Analysis.PDE.Elliptic.symmetricTraceDual (EuclideanSpace.basisFun (Fin n × Fin 4) ℝ)
    (detOperatorFunctional A)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem detRealOperator_isSymmetric {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (detRealOperator A).toLinearMap.IsSymmetric := OAI.Analysis.PDE.Elliptic.symmetricTraceDual_isSymmetric _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_detRealOperator (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (detRealOperator (n := n)) := by
  unfold detRealOperator OAI.Analysis.PDE.Elliptic.symmetricTraceDual
  apply ContDiff.sum
  intro j _
  apply ContDiff.sum
  intro i _
  change ContDiff ℝ k (fun A : Matrix (Fin n) (Fin n) Q ↦
    (OAI.OLinearAlgebra.Moore.mooreDifferential n A
      (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (operatorCoordinateMatrix
        (rankOne ℝ ((EuclideanSpace.basisFun (Fin n × Fin 4) ℝ) i)
          ((EuclideanSpace.basisFun (Fin n × Fin 4) ℝ) j)))) / 2) • _)
  exact ((OAI.OLinearAlgebra.Moore.contDiff_mooreDifferential_left n k _).div_const 2).smul contDiff_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem detRealOperator_symbol {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v : CoordinateSpace n 4) :
    inner ℝ v (detRealOperator A v) =
      OAI.OLinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots v)) := by
  rw [detRealOperator, OAI.Analysis.PDE.Elliptic.symmetricTraceDual_symbol]
  change OAI.OLinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots
    (operatorCoordinateMatrix (rankOne ℝ v v))) = _
  rw [operatorCoordinateMatrix_rankOne, OAI.Analysis.Calculus.Quaternion.hessianMap_rankOne]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem detRealOperator_symbol_eq_log {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (hA : (OAI.OLinearAlgebra.Moore.complexify A).PosDef) (v : CoordinateSpace n 4) :
    inner ℝ v (detRealOperator A v) = OAI.OLinearAlgebra.Moore.mooreDet n A * logPrincipalSymbol A v := by
  rw [detRealOperator_symbol, logPrincipalSymbol]
  exact (mul_div_cancel₀ _ (OAI.OLinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef A hA).ne').symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem detRealOperator_elliptic_bounds {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Q) (hA : (OAI.OLinearAlgebra.Moore.complexify A).PosDef)
    {a B lam L : ℝ} (_ : 0 ≤ a) (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    (hdet : a ≤ OAI.OLinearAlgebra.Moore.mooreDet n A ∧ OAI.OLinearAlgebra.Moore.mooreDet n A ≤ B)
    (hell : ∀ v : CoordinateSpace n 4,
      lam * ‖v‖ ^ 2 ≤ logPrincipalSymbol A v ∧ logPrincipalSymbol A v ≤ L * ‖v‖ ^ 2)
    (v : CoordinateSpace n 4) :
    (a * lam) * ‖v‖ ^ 2 ≤ inner ℝ v (detRealOperator A v) ∧
      inner ℝ v (detRealOperator A v) ≤ (B * L) * ‖v‖ ^ 2 := by
  rw [detRealOperator_symbol_eq_log A hA]
  have hp : 0 ≤ OAI.OLinearAlgebra.Moore.mooreDet n A := (OAI.OLinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef A hA).le
  constructor
  · calc
      (a * lam) * ‖v‖ ^ 2 = a * (lam * ‖v‖ ^ 2) := by ring
      _ ≤ OAI.OLinearAlgebra.Moore.mooreDet n A * logPrincipalSymbol A v :=
        mul_le_mul hdet.1 (hell v).1 (mul_nonneg hlam (sq_nonneg _)) hp
  · calc
      OAI.OLinearAlgebra.Moore.mooreDet n A * logPrincipalSymbol A v ≤ OAI.OLinearAlgebra.Moore.mooreDet n A * (L * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hell v).2 hp
      _ ≤ B * (L * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hdet.2 (mul_nonneg hL (sq_nonneg _))
      _ = (B * L) * ‖v‖ ^ 2 := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem detRealOperator_linearization {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    {f : CoordinateSpace n 4 → ℝ} (hf : ContDiff ℝ 2 f) (x : CoordinateSpace n 4) :
    OAI.Analysis.PDE.Elliptic.ellipticTrace (fun y ↦ detRealOperator (A y)) f x = mooreLinearization A f x := by
  change OAI.Analysis.PDE.Elliptic.traceRight (fderiv ℝ (gradient f) x)
    (OAI.Analysis.PDE.Elliptic.symmetricTraceDual _ (detOperatorFunctional (A x))) = _
  rw [OAI.Analysis.PDE.Elliptic.symmetricTraceDual_represents _ _ _ (OAI.Analysis.PDE.Elliptic.fderiv_gradient_isSymmetric hf x)]
  change OAI.OLinearAlgebra.Moore.mooreDifferential n (A x)
    (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (operatorCoordinateMatrix (fderiv ℝ (gradient f) x))) = _
  rw [operatorCoordinateMatrix_fderiv_gradient hf]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem detRealOperator_linearization_at {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    {f : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (hf : ContDiffAt ℝ 2 f x) :
    OAI.Analysis.PDE.Elliptic.ellipticTrace (fun y ↦ detRealOperator (A y)) f x = mooreLinearization A f x := by
  obtain ⟨g, hg, heq⟩ := exists_contDiff_extension_near_point hf
  have hgrad : gradient g =ᶠ[𝓝 x] gradient f := by
    filter_upwards [heq.fderiv (𝕜 := ℝ)] with y hy
    exact congrArg (fun L ↦ (toDual ℝ (CoordinateSpace n 4)).symm L) hy
  have hD := hgrad.fderiv_eq (𝕜 := ℝ)
  have hH := quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots heq
  have h := detRealOperator_linearization A hg x
  unfold OAI.Analysis.PDE.Elliptic.ellipticTrace at h ⊢
  unfold mooreLinearization at h ⊢
  rw [hD, hH] at h
  exact h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_mooreDirichletOperator_ellipticTrace {n : ℕ}
    {Ω K : Set (CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α : ℝ}
    (hΩ : IsOpen Ω) (hα : 0 ≤ α) (f w : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    {x : CoordinateSpace n 4} (hx : x ∈ Ω) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (fderiv ℝ (mooreDirichletOperator hα OAI.Analysis.Calculus.Quaternion.fourSlots) f w) ⟨x, hΩK hx⟩ =
      OAI.Analysis.PDE.Elliptic.ellipticTrace (fun y ↦ detRealOperator
        (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f)) y))
        (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value w)) x := by
  rw [fderiv_mooreDirichletOperator_value hΩ hα OAI.Analysis.Calculus.Quaternion.fourSlots f w hx]
  exact (detRealOperator_linearization_at _
    ((OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value hΩ w).contDiffAt (hΩ.mem_nhds hx))).symm

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1328

noncomputable section WrapFile1349
open Set InnerProductSpace MeasureTheory
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Green OAI.Analysis.PDE.Elliptic

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def mooreRealMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
  OAI.Analysis.Calculus.Quaternion.realCoefficients OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.OLinearAlgebra.Moore.mooreCofactor n A)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreRealMatrix_isSymm {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (mooreRealMatrix A).IsSymm :=
  OAI.Analysis.Calculus.Quaternion.realCoefficients_isSymm OAI.Analysis.Calculus.Quaternion.fourSlots _ (OAI.OLinearAlgebra.Moore.mooreCofactor_isHermitian n A)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreRealMatrix_quadratic {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v : CoordinateSpace n 4) :
    (∑ p, ∑ q, mooreRealMatrix A p q * (v p * v q)) =
      inner ℝ v (detRealOperator A v) := by
  rw [detRealOperator_symbol]
  change (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.OLinearAlgebra.Moore.mooreCofactor n A) p q * (v p * v q)) = _
  rw [OAI.Analysis.PDE.Green.realCoefficients_quadratic, ← OAI.OLinearAlgebra.Moore.realTrace_mul_outer,
    OAI.OLinearAlgebra.Moore.mooreCofactor_pairing n A _ (OAI.Analysis.Calculus.Quaternion.outer_isHermitian _)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreRealMatrix_elliptic_bounds {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Q) (hA : (OAI.OLinearAlgebra.Moore.complexify A).PosDef)
    {a B lam L : ℝ} (ha : 0 ≤ a) (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    (hdet : a ≤ OAI.OLinearAlgebra.Moore.mooreDet n A ∧ OAI.OLinearAlgebra.Moore.mooreDet n A ≤ B)
    (hell : ∀ v : CoordinateSpace n 4,
      lam * ‖v‖ ^ 2 ≤ logPrincipalSymbol A v ∧ logPrincipalSymbol A v ≤ L * ‖v‖ ^ 2)
    (v : CoordinateSpace n 4) :
    (a * lam) * ‖v‖ ^ 2 ≤ (∑ p, ∑ q, mooreRealMatrix A p q * (v p * v q)) ∧
      (∑ p, ∑ q, mooreRealMatrix A p q * (v p * v q)) ≤ (B * L) * ‖v‖ ^ 2 := by
  rw [mooreRealMatrix_quadratic]
  exact detRealOperator_elliptic_bounds A hA ha hlam hL hdet hell v

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreRealMatrix_linearization_at {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    {w : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (hw : ContDiffAt ℝ 2 w x) :
    indexedNondivergenceOperator (fun y ↦ mooreRealMatrix (A y)) w x =
      mooreLinearization A w x := by
  change (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.OLinearAlgebra.Moore.mooreCofactor n (A x)) p q *
    realHessian w x p q) = _
  rw [← OAI.Analysis.PDE.Green.realTrace_hessianMap _ OAI.Analysis.Calculus.Quaternion.fourSlots _ (realHessian_isSymm hw)]
  exact OAI.OLinearAlgebra.Moore.mooreCofactor_pairing n (A x) _ (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hw)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreRealMatrix_divergence {n : ℕ} {ψ : CoordinateSpace n 4 → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (x : CoordinateSpace n 4) (q : Fin n × Fin 4) :
    (∑ p, fderiv ℝ (fun y ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) p q)
      x (coordinateVector p)) = 0 := by
  have hA : ContDiff ℝ 1 (fun y ↦ OAI.OLinearAlgebra.Moore.mooreCofactor n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) :=
    (OAI.OLinearAlgebra.Moore.contDiff_mooreCofactor n 1).comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots hψ)
  change (∑ p, fderiv ℝ (fun y ↦ OAI.Analysis.Calculus.Quaternion.realCoefficients OAI.Analysis.Calculus.Quaternion.fourSlots
    (OAI.OLinearAlgebra.Moore.mooreCofactor n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) p q) x (coordinateVector p)) = 0
  simp_rw [OAI.Analysis.PDE.Green.fderiv_realCoefficient OAI.Analysis.Calculus.Quaternion.fourSlots _ _ (hA.differentiable one_ne_zero x)]
  exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero OAI.Analysis.Calculus.Quaternion.fourSlots _
    (fun b ↦ OAI.Analysis.Calculus.Quaternion.mooreCofactor_quaternionHessian_divergence OAI.Analysis.Calculus.Quaternion.fourSlots hψ.contDiffAt b) q

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem detRealOperator_green {n : ℕ} {ψ u v : CoordinateSpace n 4 → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (hs : HasCompactSupport u) :
    (∫ x, u x * OAI.Analysis.PDE.Elliptic.ellipticTrace
      (fun y ↦ detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) v x) =
      -(∫ x, ∑ p, ∑ q, mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) p q *
        realGradient u x p * realGradient v x q) := by
  simp_rw [detRealOperator_linearization _ hv]
  exact OAI.Analysis.PDE.Green.moore_cofactor_green OAI.Analysis.Calculus.Quaternion.fourSlots hψ hu hv hs

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1349

noncomputable section WrapFile1350
open Set Filter InnerProductSpace
open scoped Topology Matrix Matrix.Norms.Elementwise MatrixOrder ComplexOrder ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Green OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_mooreRealMatrix (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (mooreRealMatrix (n := n)) := by
  apply contDiff_pi.mpr
  intro p
  apply contDiff_pi.mpr
  intro q
  exact (OAI.Analysis.PDE.Green.realCoefficientCLM OAI.Analysis.Calculus.Quaternion.fourSlots p q).contDiff.comp (OAI.OLinearAlgebra.Moore.contDiff_mooreCofactor n k)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreRealMatrix_dotProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v : CoordinateSpace n 4) :
    star (v : Fin n × Fin 4 → ℝ) ⬝ᵥ (mooreRealMatrix A *ᵥ (v : Fin n × Fin 4 → ℝ)) =
      inner ℝ v (detRealOperator A v) := by
  rw [← mooreRealMatrix_quadratic]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreRealMatrix_posDef {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (hA : (OAI.OLinearAlgebra.Moore.complexify A).PosDef) : (mooreRealMatrix A).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.ext
    intro p q
    change mooreRealMatrix A q p = mooreRealMatrix A p q
    exact congrFun (congrFun (mooreRealMatrix_isSymm A) p) q
  · intro x hx
    let v : CoordinateSpace n 4 := WithLp.toLp 2 x
    have hv : v ≠ 0 := by
      intro hv0
      apply hx
      funext p
      exact congrArg (fun w : CoordinateSpace n 4 ↦ w p) hv0
    change 0 < star (v : Fin n × Fin 4 → ℝ) ⬝ᵥ
      (mooreRealMatrix A *ᵥ (v : Fin n × Fin 4 → ℝ))
    rw [mooreRealMatrix_dotProduct, detRealOperator_symbol_eq_log A hA]
    exact mul_pos (OAI.OLinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef A hA)
      (logPrincipalSymbol_pos A hA v hv)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreRealMatrix_divergence_at {n : ℕ} {ψ : CoordinateSpace n 4 → ℝ}
    {x : CoordinateSpace n 4} (hψ : ContDiffAt ℝ 3 ψ x) (q : Fin n × Fin 4) :
    (∑ p, fderiv ℝ (fun y ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) p q)
      x (coordinateVector p)) = 0 := by
  obtain ⟨g, hg, heq⟩ := exists_contDiff_extension_near_point hψ
  have hh : quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g =ᶠ[𝓝 x] quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ := by
    filter_upwards [heq.eventuallyEq_nhds] with y hy
    exact quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hy
  have hder (p : Fin n × Fin 4) :
      fderiv ℝ (fun y ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y) p q) x =
      fderiv ℝ (fun y ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) p q) x := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hh] with y hy
    rw [hy]
  simp_rw [← hder]
  exact mooreRealMatrix_divergence hg x q

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_mooreRealMatrix_holder_bound {n : ℕ}
    {Ω K : Set (CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α : ℝ}
    (hα : 0 ≤ α) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α, ‖f‖ ≤ R →
      ∃ a : OAI.Analysis.Normed.Function.Holder.HolderMap K (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α,
        (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value a x =
          mooreRealMatrix (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots f) x)) ∧
        ‖a‖ ≤ C := by
  let J := quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots
  obtain ⟨C, hC, hcompose⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_compose_contDiff_bound
    (X := K) (contDiff_mooreRealMatrix n 1) hα (mul_nonneg (norm_nonneg J) hR)
  refine ⟨C * (1 + ‖J‖ * R), mul_nonneg hC (by positivity), ?_⟩
  intro f hf
  have hJ : ‖J f‖ ≤ ‖J‖ * R := (J.le_opNorm f).trans
    (mul_le_mul_of_nonneg_left hf (norm_nonneg J))
  obtain ⟨a, ha, hnorm⟩ := hcompose (J f) hJ
  refine ⟨a, ha, hnorm.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by linarith) hC

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1350

noncomputable section WrapFile1329
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_detRealCoefficient_bound {n : ℕ}
    {Ω K : Set (CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α : ℝ}
    (hα : 0 ≤ α) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α, ‖f‖ ≤ R →
      ∃ a : OAI.Analysis.Normed.Function.Holder.HolderMap K (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) α,
        (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value a x =
          detRealOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots f) x)) ∧
        ‖a‖ ≤ C := by
  let J := quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots
  obtain ⟨C, hC, hcompose⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_compose_contDiff_bound
    (X := K) (contDiff_detRealOperator n 1) hα (mul_nonneg (norm_nonneg J) hR)
  refine ⟨C * (1 + ‖J‖ * R), mul_nonneg hC (by positivity), ?_⟩
  intro f hf
  have hJ : ‖J f‖ ≤ ‖J‖ * R := (J.le_opNorm f).trans
    (mul_le_mul_of_nonneg_left hf (norm_nonneg J))
  obtain ⟨a, ha, hnorm⟩ := hcompose (J f) hJ
  refine ⟨a, ha, hnorm.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by linarith) hC

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_detRealCoefficient {n : ℕ}
    {Ω K : Set (CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α : ℝ}
    (hΩ : IsOpen Ω) (hα : 0 ≤ α) (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :
    ∃ a : OAI.Analysis.Normed.Function.Holder.HolderMap K (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) α,
      ∀ x : CoordinateSpace n 4, ∀ hx : x ∈ Ω,
        OAI.Analysis.Normed.Function.Holder.HolderMap.value a ⟨x, hΩK hx⟩ =
          detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots
            (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f)) x) := by
  obtain ⟨C, hC, hall⟩ := exists_detRealCoefficient_bound (hΩK := hΩK) hα (norm_nonneg f)
  obtain ⟨a, ha, hnorm⟩ := hall f le_rfl
  refine ⟨a, ?_⟩
  intro x hx
  rw [ha, quaternionHessianField_eq hΩ hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots f hx]

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1329

noncomputable section WrapFile1688
open Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder

variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def indexedFlux (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (x : EuclideanSpace ℝ I) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun i ↦ ∑ j, A x i j * fderiv ℝ u x (EuclideanSpace.single j 1))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def indexedDivergence (H : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (x : EuclideanSpace ℝ I) : ℝ :=
  ∑ i, fderiv ℝ (fun y ↦ H y i) x (EuclideanSpace.single i 1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_indexedFlux
    {A : EuclideanSpace ℝ I → Matrix I I ℝ}
    {u : EuclideanSpace ℝ I → ℝ} (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (indexedFlux A u) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).symm
  change ContDiff ℝ 1 (L ∘ fun x i ↦
    ∑ j, A x i j * fderiv ℝ u x (EuclideanSpace.single j 1))
  apply L.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  apply ContDiff.sum
  intro j _
  exact (contDiff_pi.mp (contDiff_pi.mp hA i) j).mul
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indexedDivergence_flux
    {A : EuclideanSpace ℝ I → Matrix I I ℝ}
    {u : EuclideanSpace ℝ I → ℝ}
    (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ I) :
    indexedDivergence (indexedFlux A u) x =
      indexedNondivergenceOperator A u x +
        ∑ j, (∑ i, fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single i 1)) *
          fderiv ℝ u x (EuclideanSpace.single j 1) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have ha (i j : I) : DifferentiableAt ℝ (fun y ↦ A y i j) x :=
    (contDiff_pi.mp (contDiff_pi.mp hA i) j).differentiable one_ne_zero x
  have hg (j : I) : DifferentiableAt ℝ
      (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x :=
    (hd.clm_apply contDiff_const).differentiable one_ne_zero x
  have he (i : I) :
      fderiv ℝ (fun y ↦ indexedFlux A u y i) x (EuclideanSpace.single i 1) =
        ∑ j, (A x i j *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single i 1) *
            fderiv ℝ u x (EuclideanSpace.single j 1)) := by
    change fderiv ℝ (fun y ↦ ∑ j, A y i j *
      fderiv ℝ u y (EuclideanSpace.single j 1)) x _ = _
    have hs : fderiv ℝ (fun y ↦ ∑ j, A y i j *
        fderiv ℝ u y (EuclideanSpace.single j 1)) x =
        ∑ j, fderiv ℝ (fun y ↦ A y i j *
          fderiv ℝ u y (EuclideanSpace.single j 1)) x :=
      fderiv_fun_sum (u := Finset.univ)
        (A := fun j y ↦ A y i j * fderiv ℝ u y (EuclideanSpace.single j 1))
        (fun j _ ↦ (ha i j).mul (hg j))
    rw [hs]
    simp only [sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_fun_mul (ha i j) (hg j)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [OAI.Analysis.PDE.Schauder.fderiv_apply_const _ x _ _ (hd.differentiable one_ne_zero x)]
    ring
  unfold indexedDivergence
  simp_rw [he, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_flux_divergence {n : ℕ} {ψ u : CoordinateSpace n 4 → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (hu : ContDiff ℝ 2 u) (x : CoordinateSpace n 4) :
    indexedDivergence
      (indexedFlux (fun y ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) u) x =
        mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u x := by
  have hA : ContDiff ℝ 1
      (fun y ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) :=
    (contDiff_mooreRealMatrix n 1).comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots hψ)
  rw [indexedDivergence_flux hA hu]
  have hz (j : Fin n × Fin 4) :
      (∑ i, fderiv ℝ (fun y ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) i j)
        x (EuclideanSpace.single i 1)) = 0 := mooreRealMatrix_divergence hψ x j
  simp only [hz, zero_mul, Finset.sum_const_zero, add_zero]
  exact mooreRealMatrix_linearization_at _ hu.contDiffAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indexedFlux_congr_germ
    {A B : EuclideanSpace ℝ I → Matrix I I ℝ} {u v : EuclideanSpace ℝ I → ℝ}
    {x : EuclideanSpace ℝ I} (hA : A =ᶠ[𝓝 x] B) (hu : u =ᶠ[𝓝 x] v) :
    indexedFlux A u =ᶠ[𝓝 x] indexedFlux B v := by
  filter_upwards [hA, hu.eventuallyEq_nhds] with y hy hv
  simp only [indexedFlux, hy, hv.fderiv_eq]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indexedDivergence_congr_germ
    {H G : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {x : EuclideanSpace ℝ I}
    (h : H =ᶠ[𝓝 x] G) : indexedDivergence H x = indexedDivergence G x := by
  apply Finset.sum_congr rfl
  intro i _
  have hi : (fun y ↦ H y i) =ᶠ[𝓝 x] (fun y ↦ G y i) := h.fun_comp (fun z ↦ z i)
  rw [hi.fderiv_eq]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_flux_divergence_at {n : ℕ} {ψ u : CoordinateSpace n 4 → ℝ}
    {x : CoordinateSpace n 4} (hψ : ContDiffAt ℝ 3 ψ x) (hu : ContDiffAt ℝ 2 u x) :
    indexedDivergence
      (indexedFlux (fun y ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) u) x =
        mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u x := by
  obtain ⟨Ψ, hΨ, heΨ⟩ := exists_contDiff_extension_near_point hψ
  obtain ⟨v, hv, hev⟩ := exists_contDiff_extension_near_point hu
  have hH : quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots Ψ =ᶠ[𝓝 x] quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ := by
    filter_upwards [heΨ.eventuallyEq_nhds] with y hy
    exact quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hy
  have hflux := indexedFlux_congr_germ
    (hH.fun_comp (fun a ↦ mooreRealMatrix a)) hev
  simp only [Function.comp_def] at hflux
  rw [← indexedDivergence_congr_germ hflux, moore_flux_divergence hΨ hv]
  unfold mooreLinearization
  rw [hH.self_of_nhds, quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hev]

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1688

noncomputable section WrapFile1330
noncomputable section
open Set
open scoped Matrix.Norms.Elementwise BoundedContinuousFunction MatrixOrder ComplexOrder

namespace OAI.Analysis.Normed.Function.Holder.HolderMap

variable {X : Type*} [MetricSpace X] {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_positive_reciprocal (hα : 0 ≤ α) (f : HolderMap X ℝ α)
    {μ : ℝ} (hμ : 0 < μ) (hf : ∀ x, μ ≤ HolderMap.value f x) :
    ∃ g : HolderMap X ℝ α, (∀ x, HolderMap.value g x = (HolderMap.value f x)⁻¹) ∧
      ‖g‖ ≤ μ⁻¹ + (μ*μ)⁻¹ * ‖f‖ := by
  have hp (x : X) : 0 < HolderMap.value f x := hμ.trans_le (hf x)
  let g : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => (HolderMap.value f x)⁻¹)
    ((HolderMap.value f).continuous.inv₀ (fun x => (hp x).ne')) μ⁻¹ (fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hp x))]
      exact inv_anti₀ hμ (hf x))
  have hg : ∀ x y, ‖g x-g y‖ ≤ ((μ*μ)⁻¹ * ‖f‖) * (dist x y)^α := by
    intro x y
    have hxy : 0 < HolderMap.value f x * HolderMap.value f y := mul_pos (hp x) (hp y)
    have hprod : μ*μ ≤ HolderMap.value f x * HolderMap.value f y := mul_le_mul (hf x) (hf y) hμ.le (hp x).le
    have hi : (HolderMap.value f x)⁻¹-(HolderMap.value f y)⁻¹ =
        (HolderMap.value f y-HolderMap.value f x)/(HolderMap.value f x*HolderMap.value f y) := by
      field_simp [(hp x).ne', (hp y).ne']
    change ‖(HolderMap.value f x)⁻¹-(HolderMap.value f y)⁻¹‖ ≤ _
    rw [hi, norm_div, Real.norm_of_nonneg hxy.le, norm_sub_rev]
    calc
      _ ≤ (‖f‖*(dist x y)^α)/(μ*μ) :=
        div_le_div₀ (by positivity) (HolderMap.norm_sub_le f x y) (mul_pos hμ hμ) hprod
      _ = _ := by ring
  refine ⟨HolderMap.ofBounded hα g hg, fun x => rfl, ?_⟩
  have hgn : ‖g‖ ≤ μ⁻¹ := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (inv_nonneg.mpr hμ.le) _
  apply (HolderMap.norm_ofBounded_le hα g (by positivity) hg).trans
  exact max_le ((hgn.trans (le_add_of_nonneg_right (by positivity))))
    (le_add_of_nonneg_left (by positivity))

end OAI.Analysis.Normed.Function.Holder.HolderMap
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance logCoefficientEndGroup (n : ℕ) :
    NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance logCoefficientEndSpace (n : ℕ) :
    NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance logCoefficientEndEndGroup (n : ℕ) :
    NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ]
      (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance logCoefficientEndEndSpace (n : ℕ) :
    NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ]
      (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem logRealOperator_eq_smul_detRealOperator {n : ℕ}
    (A : Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q) :
    OAI.Analysis.PDE.Dirichlet.logRealOperator A = (OAI.OLinearAlgebra.Moore.mooreDet n A)⁻¹ • OAI.Analysis.PDE.Dirichlet.detRealOperator A := by
  unfold OAI.Analysis.PDE.Dirichlet.logRealOperator OAI.Analysis.PDE.Dirichlet.detRealOperator OAI.Analysis.PDE.Elliptic.symmetricTraceDual
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul]
  congr 1
  change ((OAI.OLinearAlgebra.Moore.mooreDet n A)⁻¹ * OAI.Analysis.PDE.Dirichlet.detOperatorFunctional A _) / 2 = _
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_logRealOperator_holder_bound {X : Type*} [MetricSpace X]
    (n : ℕ) {α R μ : ℝ} (hα : 0 ≤ α) (hR : 0 ≤ R) (hμ : 0 < μ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ A : HolderMap X (Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q) α, ‖A‖ ≤ R →
      (∀ x, μ ≤ OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x)) →
      ∃ B : HolderMap X (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) α,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x)) ∧ ‖B‖ ≤ C := by
  obtain ⟨Cd, hCd, hd⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_compose_contDiff_bound
    (X := X) (OAI.OLinearAlgebra.Moore.contDiff_mooreDet n 1) hα hR
  obtain ⟨Ca, hCa, ha⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_compose_contDiff_bound
    (X := X) (OAI.Analysis.PDE.Dirichlet.contDiff_detRealOperator n 1) hα hR
  let L : ℝ →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ]
      (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) := ContinuousLinearMap.lsmul ℝ ℝ
  let C := (2*‖L‖) * (μ⁻¹+(μ*μ)⁻¹*(Cd*(1+R))) * (Ca*(1+R))
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro A hA hdet
  obtain ⟨d, hed, hdn⟩ := hd A hA
  obtain ⟨a, hea, han⟩ := ha A hA
  obtain ⟨dI, heI, hIn⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_positive_reciprocal hα d hμ
    (fun x => by rw [hed]; exact hdet x)
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.bilinear hα L dI a, ?_, ?_⟩
  · intro x
    rw [OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear, heI, hed, hea, OAI.Analysis.PDE.Dirichlet.logRealOperator_eq_smul_detRealOperator]
    rfl
  · apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_bilinear_le hα L dI a).trans
    have hd' : ‖d‖ ≤ Cd*(1+R) := hdn.trans (mul_le_mul_of_nonneg_left (by linarith) hCd)
    have ha' : ‖a‖ ≤ Ca*(1+R) := han.trans (mul_le_mul_of_nonneg_left (by linarith) hCa)
    have hi' : ‖dI‖ ≤ μ⁻¹+(μ*μ)⁻¹*(Cd*(1+R)) := hIn.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd'
        (inv_nonneg.mpr (mul_nonneg hμ.le hμ.le))))
    dsimp only [C]
    gcongr

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_lower_of_uniform_positive {n : ℕ}
    (A : Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q) {lam : ℝ} (hlam : 0 < lam)
    (hA : (OAI.OLinearAlgebra.Moore.complexify (A - lam • 1)).PosSemidef) : lam^n ≤ OAI.OLinearAlgebra.Moore.mooreDet n A := by
  have hI : (OAI.OLinearAlgebra.Moore.complexify (lam • (1 : Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q))).PosDef := by
    rw [OAI.OLinearAlgebra.Moore.complexify_real_smul, OAI.OLinearAlgebra.Moore.complexify_one]
    exact Matrix.PosDef.one.smul hlam
  simpa only [OAI.OLinearAlgebra.Moore.mooreDet_smul, OAI.OLinearAlgebra.Moore.mooreDet_identity, mul_one] using
    OAI.OLinearAlgebra.Moore.mooreDet_le_of_posSemidef_difference (lam • 1) A hI hA

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_logRealOperator_holder_bound_of_uniform_positive
    {X : Type*} [MetricSpace X] (n : ℕ) {α R lam : ℝ}
    (hα : 0 ≤ α) (hR : 0 ≤ R) (hlam : 0 < lam) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ A : HolderMap X (Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q) α, ‖A‖ ≤ R →
      (∀ x, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x - lam • 1)).PosSemidef) →
      ∃ B : HolderMap X (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) α,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x)) ∧ ‖B‖ ≤ C := by
  obtain ⟨C, hC, hc⟩ := OAI.Analysis.PDE.Dirichlet.exists_logRealOperator_holder_bound (X := X) n hα hR (pow_pos hlam n)
  exact ⟨C, hC, fun A hA hp => hc A hA (fun x =>
    OAI.Analysis.PDE.Dirichlet.mooreDet_lower_of_uniform_positive _ hlam (hp x))⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_logRealCoefficient_bound {n : ℕ}
    {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α R μ : ℝ}
    (hα : 0 ≤ α) (hR : 0 ≤ R) (hμ : 0 < μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : C2Holder (F := ℝ) hΩK α, ‖U‖ ≤ R →
      (∀ x : K, μ ≤ OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots U) x)) →
      ∃ B : HolderMap K (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) α,
        (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x =
          OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots U) x)) ∧
        ‖B‖ ≤ C := by
  let J := OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots
  obtain ⟨C, hC, hc⟩ := OAI.Analysis.PDE.Dirichlet.exists_logRealOperator_holder_bound (X := K) n hα
    (mul_nonneg (norm_nonneg J) hR) hμ
  refine ⟨C, hC, fun U hU hdet => hc (J U) ?_ hdet⟩
  exact (J.le_opNorm U).trans (mul_le_mul_of_nonneg_left hU (norm_nonneg J))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_logRealCoefficient_bound_of_uniform_positive {n : ℕ}
    {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α R lam : ℝ}
    (hα : 0 ≤ α) (hR : 0 ≤ R) (hlam : 0 < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : C2Holder (F := ℝ) hΩK α, ‖U‖ ≤ R →
      (∀ x : K, (OAI.OLinearAlgebra.Moore.complexify
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots U) x - lam • 1)).PosSemidef) →
      ∃ B : HolderMap K (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) α,
        (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x =
          OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots U) x)) ∧
        ‖B‖ ≤ C := by
  obtain ⟨C, hC, hc⟩ := OAI.Analysis.PDE.Dirichlet.exists_logRealCoefficient_bound (hΩK := hΩK) hα hR (pow_pos hlam n)
  exact ⟨C, hC, fun U hU hp => hc U hU (fun x =>
    OAI.Analysis.PDE.Dirichlet.mooreDet_lower_of_uniform_positive _ hlam (hp x))⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1330

noncomputable section WrapFile1331
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

variable {X : Type*} [MetricSpace X] {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def scalarHolderMul (hα : 0 ≤ α) (f g : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α) : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.bilinear hα (ContinuousLinearMap.lsmul ℝ ℝ) f g

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem value_scalarHolderMul (hα : 0 ≤ α) (f g : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (scalarHolderMul hα f g) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value f x * OAI.Analysis.Normed.Function.Holder.HolderMap.value g x := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem scalarHolderMul_norm_le (hα : 0 ≤ α) (f g : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α) :
    ‖scalarHolderMul hα f g‖ ≤ 2 * ‖f‖ * ‖g‖ := by
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_bilinear_le hα (ContinuousLinearMap.lsmul ℝ ℝ) f g).trans
  gcongr
  simp

variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_pure_normal_third_holder
    {S : Set (EuclideanSpace ℝ I)} (hα : 0 ≤ α)
    {u : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 3 u) (k : I)
    (a : EuclideanSpace ℝ I → Matrix I I ℝ)
    (A T : I × I → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α) (R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
    (hA : ∀ p (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (A p) x = a x p.1 p.2)
    (hT : ∀ p, p ≠ (k,k) → ∀ x : S,
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (T p) x = tangentThirdEntry u k p.1 p.2 x)
    {μ : ℝ} (hμ : 0 < μ) (hpos : ∀ x : S, μ ≤ a x k k)
    (heq : ∀ x : S, OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a
      (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) :
    ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α,
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x =
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))) x
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)) ∧
      ‖H‖ ≤ 2 * (μ⁻¹ + (μ*μ)⁻¹ * ‖A (k,k)‖) *
        (‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * ‖T p‖) := by
  obtain ⟨aI, haI, hnI⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_positive_reciprocal hα (A (k,k)) hμ
    (fun x => by rw [hA]; exact hpos x)
  let U := R - ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), scalarHolderMul hα (A p) (T p)
  have hU : ‖U‖ ≤ ‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * ‖T p‖ := by
    apply (norm_sub_le _ _).trans
    apply add_le_add le_rfl
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun p _ => scalarHolderMul_norm_le hα (A p) (T p)))
  refine ⟨scalarHolderMul hα aI U, ?_, ?_⟩
  · intro x
    have hneq : a x k k ≠ 0 := (hμ.trans_le (hpos x)).ne'
    rw [value_scalarHolderMul, haI, hA, pure_normal_third_eq hu a k x _ hneq (heq x)]
    have hUv : OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x -
        ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k),
          a x p.1 p.2 * tangentThirdEntry u k p.1 p.2 x := by
      change OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM U x = _
      simp only [U, map_sub, map_sum, BoundedContinuousFunction.sub_apply,
        BoundedContinuousFunction.sum_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro p hp
      exact congrArg₂ (fun a b : ℝ => a*b) (hA p x) (hT p (Finset.mem_erase.mp hp).1 x)
    rw [hUv]
    ring
  · exact (scalarHolderMul_norm_le hα aI U).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hnI (by norm_num)) hU (norm_nonneg _)
        (by positivity))

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1331

noncomputable section WrapFile0970
open Set Module
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {m s : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : CoordinateSpace m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDirichletOperator_latticePeriodic
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hf : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f))) :
    LatticePeriodic e b
      (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (mooreDirichletOperator hα slots f))) := by
  apply OAI.Analysis.Normed.Function.Holder.latticePeriodic_boundary_field hΩK hKΩ hΩper hKper
    ((hf.quaternionHessian slots).comp (OAI.OLinearAlgebra.Moore.mooreDet m))
  intro x hx
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ (hΩK hx)]
  exact mooreDirichletOperator_eq hΩ hα slots f hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def periodicMooreDirichletOperator
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :
    OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := K) (α := α) e b := by
  refine ⟨mooreDirichletOperator hα slots (v + u.val), ?_⟩
  apply mooreDirichletOperator_latticePeriodic hΩ hKΩ hΩper hKper hα slots
  change LatticePeriodic e b
    (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v + OAI.Analysis.Normed.Function.Holder.C2Holder.value u.val))
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_add]
  exact hv.add u.property.2

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0970

noncomputable section WrapFile0972
open Set Module
open scoped ContDiff
noncomputable section

namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {m s : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : CoordinateSpace m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicC2BoundedSMul : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicC2ContinuousSMul : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul

omit [Fintype ι] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_periodicMooreDirichletOperator
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v))) :
    ContDiff ℝ ∞ (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) := by
  apply OAI.Analysis.Normed.Operator.ClosedSubspace.contDiff_infty_of_isometry
    (OAI.Analysis.Normed.Function.Holder.latticeHolder (K := K) (α := α) e b).subtypeₗᵢ
  change ContDiff ℝ ∞ (fun u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace
    (hΩK := hΩK) (α := α) e b ↦ mooreDirichletOperator hα slots (v + u.val))
  have hF : ContDiff ℝ ∞ (mooreDirichletOperator (hΩK := hΩK) hα slots) :=
    contDiff_mooreDirichletOperator hα slots ∞
  generalize mooreDirichletOperator (hΩK := hΩK) hα slots = Fop at hF ⊢
  have hin : ContDiff ℝ ∞ (fun u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace
      (hΩK := hΩK) (α := α) e b ↦
      v + (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL u) :=
    (contDiff_const (n := ∞) (c := v)).add
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL.contDiff (n := ∞))
  exact hF.comp hin

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_periodicMooreDirichletOperator_nat
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v))) (k : ℕ) :
    ContDiff ℝ k (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) :=
  (contDiff_periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv).of_le
    (by simp)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0972

noncomputable section WrapFile0973
open Set Module Filter
open scoped ContDiff Topology
noncomputable section

namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {m s : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : CoordinateSpace m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}

omit [Fintype ι] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicMooreDirichlet_localInverse
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)
    (L : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b ≃L[ℝ]
      OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := K) (α := α) e b)
    (hL : fderiv ℝ (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) u =
      L.toContinuousLinearMap) :
    let F := periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv
    ∃ G : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := K) (α := α) e b →
      OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b,
      ContDiffAt ℝ ∞ G (F u) ∧ G (F u) = u ∧
      (∀ᶠ y in 𝓝 (F u), F (G y) = y) ∧
      (∀ᶠ z in 𝓝 u, G (F z) = z) := by
  let : Fact (IsOpen Ω) := ⟨hΩ⟩
  dsimp only
  let F := periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv
  have hF : ContDiff ℝ ∞ F :=
    contDiff_periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv
  have hd : HasFDerivAt F L.toContinuousLinearMap u := by
    rw [← hL]
    exact (hF.differentiable (by simp) u).hasFDerivAt
  have hs := hF.contDiffAt.hasStrictFDerivAt' hd (by simp)
  refine ⟨hF.contDiffAt.localInverse hd (by simp),
    hF.contDiffAt.to_localInverse hd (by simp), ?_, ?_, ?_⟩
  · exact hF.contDiffAt.localInverse_apply_image hd (by simp)
  · exact hs.eventually_right_inverse
  · exact hs.eventually_left_inverse

omit [Fintype ι] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicMooreDirichlet_image_mem_nhds
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)
    (L : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b ≃L[ℝ]
      OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := K) (α := α) e b)
    (hL : fderiv ℝ (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) u =
      L.toContinuousLinearMap)
    {U : Set (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)}
    (hU : U ∈ 𝓝 u) :
    (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) '' U ∈
      𝓝 (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv u) := by
  let F := periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv
  obtain ⟨G, hG, hGu, hr, _⟩ :=
    periodicMooreDirichlet_localInverse hΩ hKΩ hΩper hKper hα slots v hv u L hL
  have ht : Tendsto G (𝓝 (F u)) (𝓝 u) := by
    simpa only [ContinuousAt, hGu] using hG.continuousAt
  change F '' U ∈ 𝓝 (F u)
  filter_upwards [ht hU, hr] with y hy hxy
  exact ⟨G y, hy, hxy⟩

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_image_periodicMooreDirichlet
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    {U : Set (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)}
    (hU : IsOpen U)
    (hL : ∀ u ∈ U, ∃ L :
      OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b ≃L[ℝ]
        OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := K) (α := α) e b,
      fderiv ℝ (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) u =
        L.toContinuousLinearMap) :
    IsOpen ((periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨L, hL⟩ := hL u hu
  exact periodicMooreDirichlet_image_mem_nhds hΩ hKΩ hΩper hKper hα slots v hv u L hL
    (hU.mem_nhds hu)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0973

noncomputable section WrapFile1670
open Set InnerProductSpace
open scoped Matrix Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreRealMatrix_bilinear {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v w : CoordinateSpace n 4) :
    (v : Fin n × Fin 4 → ℝ) ⬝ᵥ (mooreRealMatrix A *ᵥ (w : Fin n × Fin 4 → ℝ)) =
      inner ℝ v (detRealOperator A w) := by
  have hv := mooreRealMatrix_dotProduct A v
  have hw := mooreRealMatrix_dotProduct A w
  have hs := mooreRealMatrix_dotProduct A (v + w)
  simp only [star_trivial] at hv hw hs
  change ((v : Fin n × Fin 4 → ℝ) + (w : Fin n × Fin 4 → ℝ)) ⬝ᵥ
    (mooreRealMatrix A *ᵥ ((v : Fin n × Fin 4 → ℝ) + (w : Fin n × Fin 4 → ℝ))) =
      inner ℝ (v + w) (detRealOperator A (v + w)) at hs
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, map_add,
    inner_add_left, inner_add_right] at hs
  have hm := (mooreRealMatrix_isSymm A).dotProduct_mulVec_comm
    (x := (v : Fin n × Fin 4 → ℝ)) (y := (w : Fin n × Fin 4 → ℝ))
  have ht : inner ℝ w (detRealOperator A v) = inner ℝ v (detRealOperator A w) := by
    calc
      inner ℝ w (detRealOperator A v) = inner ℝ (detRealOperator A v) w :=
        real_inner_comm _ _
      _ = _ := detRealOperator_isSymmetric A v w
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreRealMatrix_bilinear_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v w : CoordinateSpace n 4) :
    (∑ p, ∑ q, mooreRealMatrix A p q * v p * w q) =
      inner ℝ v (detRealOperator A w) := by
  rw [← mooreRealMatrix_bilinear]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem operatorCoordinateMatrix_detRealOperator {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Q) :
    operatorCoordinateMatrix (detRealOperator A) = mooreRealMatrix A := by
  apply Matrix.ext
  intro p q
  have h := mooreRealMatrix_bilinear A (coordinateVector q) (coordinateVector p)
  have he : (coordinateVector q : Fin n × Fin 4 → ℝ) ⬝ᵥ
      (mooreRealMatrix A *ᵥ (coordinateVector p : Fin n × Fin 4 → ℝ)) =
        mooreRealMatrix A q p := by
    simp [dotProduct, Matrix.mulVec, coordinateVector, PiLp.single_apply]
  rw [he] at h
  change inner ℝ (detRealOperator A (coordinateVector p)) (coordinateVector q) = _
  rw [real_inner_comm, ← h]
  exact congrFun (congrFun (mooreRealMatrix_isSymm A) p) q

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1670

noncomputable section WrapFile0974
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

section ParameterTrick

variable {P X Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_of_implicit_global_uniqueness
    (Q : P × X → Y) {a : P} {x : X} {q : ℕ∞ω}
    (hQ : ContDiffAt ℝ q Q (a, x)) (hq : q ≠ 0)
    (hderiv : ((fderiv ℝ Q (a, x)).comp (ContinuousLinearMap.inr ℝ P X)).IsInvertible)
    (c : P → X) {S : Set X} (hS : S ∈ 𝓝 x)
    (hunique : ∀ᶠ t in 𝓝 a, ∀ y ∈ S, Q (t, y) = Q (a, x) → y = c t) :
    ContDiffAt ℝ q c a := by
  let g : P → X := hQ.implicitFunction hq hderiv
  have hg : ContDiffAt ℝ q g a := hQ.contDiffAt_implicitFunction hq hderiv
  have hga : g a = x := hQ.implicitFunction_apply_self hq hderiv
  have hgS : ∀ᶠ t in 𝓝 a, g t ∈ S := by
    have ht : Tendsto g (𝓝 a) (𝓝 x) := by simpa only [hga] using hg.continuousAt.tendsto
    exact ht hS
  have he : c =ᶠ[𝓝 a] g := by
    filter_upwards [hunique, hgS, hQ.eventually_apply_implicitFunction hq hderiv]
      with t ht hgt hQt
    exact (ht (g t) hgt hQt).symm
  exact hg.congr_of_eventuallyEq he

end ParameterTrick

section Invertibility

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eventually_fderiv_isInvertible
    {F : X → Y} {x : X} (hF : ContDiffAt ℝ ∞ F x)
    (hL : (fderiv ℝ F x).IsInvertible) :
    ∀ᶠ y in 𝓝 x, (fderiv ℝ F y).IsInvertible := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ F) x := hF.fderiv_right (by simp)
  have hc : ContinuousAt (fderiv ℝ F) x := hd.continuousAt
  exact hc.tendsto.eventually hL.eventually_nhds

end Invertibility

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0974

noncomputable section WrapFile1581
noncomputable section
open Set
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance actualLogEndGroup (n : ℕ) :
    NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance actualLogEndSpace (n : ℕ) :
    NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_actual_log_coefficient_bound {n : ℕ}
    {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α R μ : ℝ}
    (hα : 0 ≤ α) (hR : 0 ≤ R) (hμ : 0 < μ) :
    ∃ N ≥ 0, ∀ (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α),
      ‖U‖ ≤ R →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x ∈ K, μ ≤ OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)) →
      ∃ A : OAI.Analysis.Normed.Function.Holder.HolderMap K (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) α,
        ‖A‖ ≤ N ∧ ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) := by
  obtain ⟨N,hN,hfield⟩ := OAI.Analysis.PDE.Dirichlet.exists_logRealCoefficient_bound (hΩK := hΩK) hα hR hμ
  refine ⟨N,hN,?_⟩
  intro u U hUn hU₂ hdet
  have hH (x : K) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots U) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x := by
    change OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j => OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x
      (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)) = _
    rw [hU₂]
    rfl
  obtain ⟨A,hA,hAn⟩ := hfield U hUn (fun x => by rw [hH]; exact hdet x x.property)
  exact ⟨A,hAn,fun x => (hA x).trans (congrArg OAI.Analysis.PDE.Dirichlet.logRealOperator (hH x))⟩

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1581

noncomputable section WrapFile1743
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_of_continuous_implicit_equation
    (Q : E × X → Y) (u : E → X) {x : E} {q : ℕ∞ω}
    (hQ : ContDiffAt ℝ q Q (x, u x)) (hq : q ≠ 0)
    (hD : ((fderiv ℝ Q (x, u x)).comp (ContinuousLinearMap.inr ℝ E X)).IsInvertible)
    (hu : ContinuousAt u x)
    (he : ∀ᶠ y in 𝓝 x, Q (y, u y) = Q (x, u x)) :
    ContDiffAt ℝ q u x := by
  let g : E → X := hQ.implicitFunction hq hD
  have hg : ContDiffAt ℝ q g x := hQ.contDiffAt_implicitFunction hq hD
  have ht : Tendsto (fun y ↦ (y, u y)) (𝓝 x) (𝓝 (x, u x)) :=
    (continuousAt_id.prodMk hu).tendsto
  have hiff := ht.eventually (hQ.eventually_apply_eq_iff_implicitFunction hq hD)
  have heq : u =ᶠ[𝓝 x] g := by
    filter_upwards [he, hiff] with y hy hiy
    exact (hiy.mp hy).symm
  exact hg.congr_of_eventuallyEq heq

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1743

noncomputable section WrapFile1702
open Set Filter Module
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem abs_matrix_pairing_le {I : Type*} [Fintype I]
    (A R : Matrix I I ℝ) :
    |∑ i, ∑ j, A i j * R i j| ≤ (Fintype.card I : ℝ)^2 * ‖A‖ * ‖R‖ := by
  classical
  calc
    _ ≤ ∑ i, ∑ j, |A i j * R i j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : I, ∑ _j : I, ‖A‖ * ‖R‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul
        ((norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i))
        ((norm_le_pi_norm (R i) j).trans (norm_le_pi_norm R i))
        (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem abs_mooreLinearization_sub_le {n : ℕ}
    (A B : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 2 r) (x : CoordinateSpace n 4) :
    |mooreLinearization A r x - mooreLinearization B r x| ≤
      (Fintype.card (Fin n × Fin 4) : ℝ)^2 *
        ‖mooreRealMatrix (A x) - mooreRealMatrix (B x)‖ * ‖realHessian r x‖ := by
  rw [← mooreRealMatrix_linearization_at A hr.contDiffAt,
    ← mooreRealMatrix_linearization_at B hr.contDiffAt]
  change |(∑ p, ∑ q, mooreRealMatrix (A x) p q * realHessian r x p q) -
    (∑ p, ∑ q, mooreRealMatrix (B x) p q * realHessian r x p q)| ≤ _
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
  exact abs_matrix_pairing_le _ _

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_moore_defining_positive_lower
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r ψ : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hψ : ContDiff ℝ 2 ψ) (hψp : LatticePeriodic e lat ψ)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, r x ≤ 0 →
      c ≤ mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) r x := by
  by_cases hne : ({x | r x ≤ 0} : Set (CoordinateSpace n 4)).Nonempty
  · have hp : Continuous (fun x : CoordinateSpace n 4 ↦
        (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x, quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)) :=
      (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hψ).prodMk
        (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hr)
    have hc : Continuous (mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) r) :=
      (OAI.OLinearAlgebra.Moore.continuous_mooreDifferential n).comp
        (f := fun x : CoordinateSpace n 4 ↦
          (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x, quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)) hp
    apply exists_lattice_positive_lower e lat hK hr.continuous hrp hbounded hne hc.continuousOn
    · intro x l
      unfold mooreLinearization
      rw [(hψp.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots) x l, (hrp.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots) x l]
    · intro x hx
      apply OAI.OLinearAlgebra.Moore.mooreDifferential_pos_of_posDef _ _ (hψpos x hx) (hrpos x hx).posSemidef
      intro hz
      let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have hh := (hrpos x hx).det_pos
      simp only [hz, OAI.OLinearAlgebra.Moore.complexify_zero, Matrix.det_zero, lt_self_iff_false] at hh
  · exact ⟨1, zero_lt_one, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eventually_periodic_moore_defining_lower
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r ψ : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hψ : ContDiff ℝ 2 ψ) (hψp : LatticePeriodic e lat ψ)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (u : ℕ → CoordinateSpace n 4 → ℝ)
    (hc : TendstoUniformlyOn (fun j x ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
      (fun x ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) atTop {x | r x ≤ 0}) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ j, N ≤ j → ∀ x, r x ≤ 0 →
      c ≤ mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j)) r x := by
  obtain ⟨c, hcpos, hcmin⟩ := periodic_moore_defining_positive_lower hn e lat hK
    hr hrp hbounded hψ hψp hrpos hψpos
  have hRp : LatticePeriodic e lat (realHessian r) := by
    intro x l
    ext i j
    simp only [realHessian]
    have hfd := hrp.fderiv.fderiv x l
    unfold r_fderiv at hfd
    rw [hfd]
  obtain ⟨M, hM, hRM⟩ := exists_lattice_norm_bound e lat hK hr.continuous hrp hbounded
    (continuous_realHessian hr).continuousOn hRp
  let D : ℝ := (Fintype.card (Fin n × Fin 4) : ℝ)^2 * M + 1
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.mp hc (c / (2 * D)) (by positivity))
  refine ⟨c/2, by positivity, N, ?_⟩
  intro j hj x hx
  have he : ‖mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x) -
      mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)‖ < c / (2 * D) := by
    simpa only [dist_eq_norm, norm_sub_rev] using hN j hj x hx
  have hb := abs_mooreLinearization_sub_le (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j))
    (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) hr x
  have hbound : |mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j)) r x -
      mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) r x| ≤ c/2 := by
    calc
      _ ≤ (Fintype.card (Fin n × Fin 4) : ℝ)^2 *
          ‖mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x) -
            mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)‖ * M :=
        hb.trans (mul_le_mul_of_nonneg_left (hRM x hx) (by positivity))
      _ ≤ D * ‖mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x) -
            mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)‖ := by
        dsimp [D]
        nlinarith [norm_nonneg (mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x) -
          mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x))]
      _ ≤ D * (c / (2 * D)) := mul_le_mul_of_nonneg_left he.le hD.le
      _ = c/2 := by field_simp
  have hbase := hcmin x hx
  have habs := (abs_le.mp hbound).1
  linarith

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1702

noncomputable section WrapFile1744
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem scalar_clm_isInvertible (L : ℝ →L[ℝ] ℝ) (hL : L 1 ≠ 0) :
    L.IsInvertible := by
  have he (t : ℝ) : L t = t * L 1 := by
    simpa only [smul_eq_mul, mul_one] using L.map_smul t (1 : ℝ)
  have hi : Function.Injective L := by
    intro a b hab
    rw [he a, he b] at hab
    exact mul_right_cancel₀ hL hab
  have hs : Function.Surjective L := by
    intro y
    refine ⟨y / L 1, ?_⟩
    rw [he, div_mul_cancel₀ _ hL]
  exact ⟨ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs), rfl⟩

variable {E Z H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance bootstrapFirstGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance bootstrapFirstSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance bootstrapSecondGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance bootstrapSecondSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_second_variable {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Q : P × X → Y} {p : P} {x : X} (hQ : DifferentiableAt ℝ Q (p,x)) :
    fderiv ℝ (fun y ↦ Q (p,y)) x =
      (fderiv ℝ Q (p,x)).comp (ContinuousLinearMap.inr ℝ P X) := by
  have hi : HasFDerivAt (fun y : X ↦ (p,y)) (ContinuousLinearMap.inr ℝ P X) x := by
    change HasFDerivAt (fun y : X ↦ (p,y))
      ((0 : X →L[ℝ] P).prod (ContinuousLinearMap.id ℝ X)) x
    simpa only [id_eq] using (hasFDerivAt_const p x).prodMk (hasFDerivAt_id x)
  exact (hQ.hasFDerivAt.comp x hi).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_normal_component
    (F : Z × H → ℝ) (b : E → Z) (R : E → H) (N : H) (u : E → ℝ)
    {x : E} {k : ℕ} (hk : 1 ≤ k)
    (hF : ContDiffAt ℝ k F (b x, R x + u x • N))
    (hb : ContDiffAt ℝ k b x) (hR : ContDiffAt ℝ k R x)
    (hu : ContinuousAt u x)
    (he : ∀ᶠ y in 𝓝 x, F (b y, R y + u y • N) = F (b x, R x + u x • N))
    (hell : fderiv ℝ F (b x, R x + u x • N) (0,N) ≠ 0) :
    ContDiffAt ℝ k u x := by
  let Q : E × ℝ → ℝ := fun p ↦ F (b p.1, R p.1 + p.2 • N)
  have hQ : ContDiffAt ℝ k Q (x,u x) := hF.comp (x,u x)
    ((hb.comp (x,u x) contDiffAt_fst).prodMk
      ((hR.comp (x,u x) contDiffAt_fst).add (contDiffAt_snd.smul contDiffAt_const)))
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hs : HasDerivAt (fun t : ℝ ↦ F (b x, R x + t • N))
      (fderiv ℝ F (b x, R x + u x • N) (0,N)) (u x) := by
    apply (hF.differentiableAt hk').hasFDerivAt.comp_hasDerivAt
    simpa only [one_smul, zero_add, Pi.add_apply, id_eq] using
      (hasDerivAt_const (u x) (b x)).prodMk
        ((hasDerivAt_const (u x) (R x)).add ((hasDerivAt_id (u x)).smul_const N))
  have hD : ((fderiv ℝ Q (x,u x)).comp (ContinuousLinearMap.inr ℝ E ℝ)).IsInvertible := by
    rw [← fderiv_second_variable (hQ.differentiableAt hk')]
    apply scalar_clm_isInvertible
    change fderiv ℝ (fun t : ℝ ↦ F (b x, R x + t • N)) (u x) 1 ≠ 0
    rw [hs.hasFDerivAt.fderiv]
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hell
  exact contDiffAt_of_continuous_implicit_equation Q u hQ (by exact_mod_cast (by omega : k ≠ 0)) hD hu he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_of_nonlinear_equation_and_tangents [FiniteDimensional ℝ E]
    (F : (E × (E →L[ℝ] ℝ)) × (E →L[ℝ] E →L[ℝ] ℝ) → ℝ)
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    {f : E → ℝ} {x : E} {k : ℕ} (hk : 1 ≤ k)
    (hf : ContDiffAt ℝ (k+1) f x)
    (ht : ∀ v, ℓ v = 0 → ContDiffAt ℝ (k+1) (constantDirectional f v) x)
    (hF : ContDiffAt ℝ k F ((x,fderiv ℝ f x),fderiv ℝ (fderiv ℝ f) x))
    (he : ∀ᶠ y in 𝓝 x, F ((y,fderiv ℝ f y),fderiv ℝ (fderiv ℝ f) y) =
      F ((x,fderiv ℝ f x),fderiv ℝ (fderiv ℝ f) x))
    (hell : fderiv ℝ F ((x,fderiv ℝ f x),fderiv ℝ (fderiv ℝ f) x)
      (0,ℓ.smulRight ℓ) ≠ 0) :
    ContDiffAt ℝ (k+2) f x := by
  have hf2 : ContDiffAt ℝ 2 f x := hf.of_le (by exact_mod_cast (by omega : 2 ≤ k+1))
  let R := normalJetRemainder ℓ ν f
  let u : E → ℝ := fun y ↦ fderiv ℝ (fderiv ℝ f) y ν ν
  have hsplit (y : E) : R y + u y • ℓ.smulRight ℓ = fderiv ℝ (fderiv ℝ f) y := by
    dsimp [R,u,normalJetRemainder]
    exact sub_add_cancel _ _
  have hR : ContDiffAt ℝ k R x := contDiffAt_normalJetRemainder ℓ ν hν hf2 ht
  have hu : ContinuousAt u x :=
    (((hf2.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply
      continuousAt_const).clm_apply continuousAt_const
  have hub : ContDiffAt ℝ k u x := by
    apply contDiffAt_normal_component F (fun y ↦ (y,fderiv ℝ f y)) R (ℓ.smulRight ℓ) u hk
    · simpa only [hsplit] using hF
    · exact contDiffAt_id.prodMk (hf.fderiv_right (by simp))
    · exact hR
    · exact hu
    · simpa only [hsplit] using he
    · simpa only [hsplit] using hell
  apply contDiffAt_of_hessian_field hf2
  have hD := hR.add (hub.smul (contDiffAt_const (c := ℓ.smulRight ℓ)))
  exact hD.congr_of_eventuallyEq (Eventually.of_forall (fun y ↦ (hsplit y).symm))

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1744

noncomputable section WrapFile1703
open Set Filter Module
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_moore_C0_bound_of_barrier
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧
      ∀ A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ),
      (∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef) →
      (∀ x, r x < 0 → c ≤ mooreLinearization A r x) →
      ∀ G : ℝ, 0 ≤ G → ∀ f : CoordinateSpace n 4 → ℝ,
      ContDiff ℝ 2 f → LatticePeriodic e lat f →
      (∀ x, r x = 0 → f x = 0) →
      (∀ x, r x < 0 → |mooreLinearization A f x| ≤ G) →
      ∀ x, r x ≤ 0 → |f x| ≤ B * G := by
  obtain ⟨R, hR, hRb⟩ := exists_lattice_norm_bound e lat hK hr.continuous hrp hbounded
    hr.continuous.continuousOn hrp
  refine ⟨R/c, div_pos hR hc, ?_⟩
  intro A hA hAr G hG f hf hfp hf0 hLf x hx
  have hbound := moore_linearized_barrier_estimate_lattice e lat hK hr hf hrp hfp
    hbounded hA (B := 0) (c := G/c) (fun y hy ↦ ?_)
    (fun y hy ↦ hc.trans_le (hAr y hy)) (fun y hy ↦ by simp [hf0 y hy]) x hx
  · calc
      |f x| ≤ 0 - (G/c) * r x := hbound
      _ = (G/c) * (-r x) := by ring
      _ ≤ (G/c) * R := mul_le_mul_of_nonneg_left
        ((neg_le_abs (r x)).trans (hRb x hx)) (div_nonneg hG hc.le)
      _ = (R/c)*G := by ring
  · calc
      |mooreLinearization A f y| ≤ G := hLf y hy
      _ = (G/c)*c := (div_mul_cancel₀ G hc.ne').symm
      _ ≤ (G/c)*mooreLinearization A r y :=
        mul_le_mul_of_nonneg_left (hAr y hy) (div_nonneg hG hc.le)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eventually_periodic_moore_C0_bound
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r ψ : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hψ : ContDiff ℝ 2 ψ) (hψp : LatticePeriodic e lat ψ)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (u : ℕ → CoordinateSpace n 4 → ℝ)
    (hc : TendstoUniformlyOn (fun j x ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
      (fun x ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) atTop {x | r x ≤ 0}) :
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ j, N ≤ j →
      (∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)).PosDef) →
      ∀ G : ℝ, 0 ≤ G → ∀ f : CoordinateSpace n 4 → ℝ,
      ContDiff ℝ 2 f → LatticePeriodic e lat f →
      (∀ x, r x = 0 → f x = 0) →
      (∀ x, r x < 0 → |mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j)) f x| ≤ G) →
      ∀ x, r x ≤ 0 → |f x| ≤ B * G := by
  obtain ⟨c, hcc, N, hN⟩ := eventually_periodic_moore_defining_lower hn e lat hK hr hrp
    hbounded hψ hψp hrpos hψpos u hc
  obtain ⟨B, hB, hBd⟩ := periodic_moore_C0_bound_of_barrier e lat hK hr hrp hbounded hcc
  exact ⟨B, hB, N, fun j hj hpos ↦ hBd _ hpos (fun x hx ↦ hN j hj x hx.le)⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1703

noncomputable section WrapFile1745
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E Z H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffWithinAt_of_continuous_implicit_equation
    (Q : Z × ℝ → ℝ) (b : E → Z) (u : E → ℝ) {S : Set E} {x : E} {q : ℕ∞ω}
    (hQ : ContDiffAt ℝ q Q (b x,u x)) (hq : q ≠ 0)
    (hD : ((fderiv ℝ Q (b x,u x)).comp (ContinuousLinearMap.inr ℝ Z ℝ)).IsInvertible)
    (hb : ContDiffWithinAt ℝ q b S x) (hu : ContinuousWithinAt u S x)
    (he : ∀ᶠ y in 𝓝[S] x, Q (b y,u y) = Q (b x,u x)) :
    ContDiffWithinAt ℝ q u S x := by
  let g : Z → ℝ := hQ.implicitFunction hq hD
  have hg : ContDiffAt ℝ q g (b x) := hQ.contDiffAt_implicitFunction hq hD
  have ht : Tendsto (fun y ↦ (b y,u y)) (𝓝[S] x) (𝓝 (b x,u x)) :=
    hb.continuousWithinAt.prodMk hu
  have hiff := ht.eventually (hQ.eventually_apply_eq_iff_implicitFunction hq hD)
  have heq : u =ᶠ[𝓝[S] x] (fun y ↦ g (b y)) := by
    filter_upwards [he,hiff] with y hy hiy
    exact (hiy.mp hy).symm
  apply (hg.comp_contDiffWithinAt x hb).congr_of_eventuallyEq heq
  exact (hQ.implicitFunction_apply_self hq hD).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffWithinAt_normal_component
    (F : Z × H → ℝ) (b : E → Z) (R : E → H) (N : H) (u : E → ℝ)
    {S : Set E} {x : E} {k : ℕ} (hk : 1 ≤ k)
    (hF : ContDiffAt ℝ k F (b x,R x + u x • N))
    (hb : ContDiffWithinAt ℝ k b S x) (hR : ContDiffWithinAt ℝ k R S x)
    (hu : ContinuousWithinAt u S x)
    (he : ∀ᶠ y in 𝓝[S] x, F (b y,R y + u y • N) = F (b x,R x + u x • N))
    (hell : fderiv ℝ F (b x,R x + u x • N) (0,N) ≠ 0) :
    ContDiffWithinAt ℝ k u S x := by
  let Q : (Z × H) × ℝ → ℝ := fun p ↦ F (p.1.1,p.1.2 + p.2 • N)
  have hQ : ContDiffAt ℝ k Q ((b x,R x),u x) := hF.comp ((b x,R x),u x)
    ((contDiffAt_fst.fst).prodMk
      (contDiffAt_fst.snd.add (contDiffAt_snd.smul contDiffAt_const)))
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hs : HasDerivAt (fun t : ℝ ↦ F (b x,R x + t • N))
      (fderiv ℝ F (b x,R x + u x • N) (0,N)) (u x) := by
    apply (hF.differentiableAt hk').hasFDerivAt.comp_hasDerivAt
    simpa only [one_smul,zero_add,Pi.add_apply,id_eq] using
      (hasDerivAt_const (u x) (b x)).prodMk
        ((hasDerivAt_const (u x) (R x)).add ((hasDerivAt_id (u x)).smul_const N))
  have hD : ((fderiv ℝ Q ((b x,R x),u x)).comp
      (ContinuousLinearMap.inr ℝ (Z × H) ℝ)).IsInvertible := by
    rw [← fderiv_second_variable (hQ.differentiableAt hk')]
    apply scalar_clm_isInvertible
    change fderiv ℝ (fun t : ℝ ↦ F (b x,R x + t • N)) (u x) 1 ≠ 0
    rw [hs.hasFDerivAt.fderiv]
    simpa only [ContinuousLinearMap.toSpanSingleton_apply,one_smul] using hell
  exact contDiffWithinAt_of_continuous_implicit_equation Q (fun y ↦ (b y,R y)) u
    hQ hk' hD (hb.prodMk hR) hu he

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1745

noncomputable section WrapFile1711
open Set
open scoped Matrix.Norms.Elementwise ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {m s : ℕ} {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedC2BoundedSMul : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedC2ContinuousSMul : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_mooreDirichletOperator_eq
    (hα : 0 ≤ α) (slots : Fin s → Q) (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :
    fderiv ℝ (mooreDirichletOperator hα slots) f =
      (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.mooreDetField hα m) (quaternionHessianField hΩK α slots f)).comp
        (quaternionHessianField hΩK α slots) := by
  let J := quaternionHessianField hΩK α slots
  have hF := ((OAI.Analysis.Normed.Function.Holder.contDiff_mooreDetField (X := K) hα m 1).differentiable
    (by norm_num) (J f)).hasFDerivAt
  have hchain : HasFDerivAt (mooreDirichletOperator hα slots)
      ((fderiv ℝ (OAI.Analysis.Normed.Function.Holder.mooreDetField hα m) (J f)).comp J) f :=
    hF.comp f J.hasFDerivAt
  exact hchain.fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_mooreDirichletOperator_closed_value
    (hα : 0 ≤ α) (slots : Fin s → Q) (f w : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (x : K) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (fderiv ℝ (mooreDirichletOperator hα slots) f w) x =
      OAI.OLinearAlgebra.Moore.mooreDifferential m
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α slots f) x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α slots w) x) := by
  rw [fderiv_mooreDirichletOperator_eq, ContinuousLinearMap.comp_apply]
  exact OAI.Analysis.Normed.Function.Holder.fderiv_mooreDetField_value hα m
    (quaternionHessianField hΩK α slots f) (quaternionHessianField hΩK α slots w) x

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1711

noncomputable section WrapFile1713
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {m s : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : CoordinateSpace m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance derivativeC2NormedGroup :
    NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup hΩK α
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance derivativeC2NormedSpace :
    NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace hΩK α
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance derivativeC2BoundedSMul : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance derivativeC2ContinuousSMul : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul

omit [Fintype ι] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_periodicMooreDirichletOperator_coe
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u w : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :
    (fderiv ℝ (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) u w).val =
      fderiv ℝ (mooreDirichletOperator (hΩK := hΩK) hα slots) (v + u.val) w.val := by
  let X := OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b
  let Y := OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := K) (α := α) e b
  let iX : X →L[ℝ] OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α :=
    { toFun := Subtype.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_subtype_val }
  let iY : Y →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap K ℝ α :=
    { toFun := Subtype.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_subtype_val }
  have hcdF := contDiff_periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv
  have hcdG := contDiff_mooreDirichletOperator (hΩK := hΩK) hα slots 1
  have hF := hcdF.differentiable (by simp) u
  have hout := hcdG.differentiable one_ne_zero (v + iX u)
  have hcomm : ∀ x : X, iY (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv x) =
      mooreDirichletOperator (hΩK := hΩK) hα slots (v + iX x) := fun _ ↦ rfl
  have hres := derivative_commuting_inclusions iX iY
    (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv)
    (mooreDirichletOperator (hΩK := hΩK) hα slots) v u w hF hout hcomm
  exact hres

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_periodicMooreDirichletOperator_closed_value
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u w : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) (x : K) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value
      (fderiv ℝ (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) u w).val x =
      OAI.OLinearAlgebra.Moore.mooreDifferential m
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α slots (v + u.val)) x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α slots w.val) x) := by
  rw [fderiv_periodicMooreDirichletOperator_coe]
  exact fderiv_mooreDirichletOperator_closed_value hα slots (v + u.val) w.val x

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1713
