import Mathlib.Topology.ContinuousMap.Compact
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part033
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part034
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part036

noncomputable section WrapFile0471
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_periodic_add
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (w : E) (h : ∀ x, f (x + w) = f x) (x : E) :
    fderiv ℝ f (x + w) = fderiv ℝ f x := by
  rw [← fderiv_comp_add_right w]
  congr 1
  exact funext h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_periodic_add
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (w : E) (h : ∀ x, f (x + w) = f x) (x : E) :
    fderiv ℝ (fderiv ℝ f) (x + w) = fderiv ℝ (fderiv ℝ f) x :=
  fderiv_periodic_add (fderiv ℝ f) w (fderiv_periodic_add f w h) x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_periodic_add {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (h : ∀ x, f (x + w) = f x) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e f (x + w) = OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x := by
  unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.PDE.Dirichlet.realHessian
  rw [second_fderiv_periodic_add f w h]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem secondGreenFlux_periodic_add
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (d : I → E) (K : I → I → E → ℝ) (u v : E → ℝ) (w : E)
    (hK : ∀ i j x, K i j (x + w) = K i j x)
    (hu : ∀ x, u (x + w) = u x) (hv : ∀ x, v (x + w) = v x)
    (i : I) (x : E) :
    secondGreenFlux d K u v i (x + w) = secondGreenFlux d K u v i x := by
  simp only [secondGreenFlux, realFlux, hu, hv, hK,
    fderiv_periodic_add u w hu, fderiv_periodic_add v w hv]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem secondGreenFlux_zero_of_test_jet
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (d : I → E) (K : I → I → E → ℝ) (u v : E → ℝ) (x : E)
    (hv : v x = 0) (hdv : fderiv ℝ v x = 0) (i : I) :
    secondGreenFlux d K u v i x = 0 := by
  simp [secondGreenFlux, realFlux, hv, hdv]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cofactor_secondGreenFlux_periodic_add {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (ψ u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hψ : ∀ x, ψ (x + w) = ψ x)
    (hu : ∀ x, u (x + w) = u x) (hv : ∀ x, v (x + w) = v x)
    (i : Fin n × Fin s) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ y)) p q)
      u v i (x + w) =
    secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ y)) p q)
      u v i x := by
  apply secondGreenFlux_periodic_add _ _ _ _ w _ hu hv
  intro p q y
  rw [quaternionHessian_periodic_add e ψ w hψ]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem insertNth_eq_add_single {m : ℕ} (i : Fin (m + 1)) (a b : ℝ) (y : Fin m → ℝ) :
    i.insertNth b y = i.insertNth a y + (Pi.single i (b - a) : Fin (m + 1) → ℝ) := by
  ext j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
    simp

end OAI.Analysis.PDE.Green
end
end WrapFile0471

noncomputable section WrapFile0901
open Set Module
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

open OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_zeroExtension_evaluation (x : E) :
    Continuous (fun f : K →ᵇ ℝ ↦ boundedZeroExtension f x) := by
  by_cases hx : x ∈ K
  · simp only [boundedZeroExtension_apply _ hx]
    exact (BoundedContinuousFunction.evalCLM ℝ (⟨x, hx⟩ : K)).continuous
  · have heq : (fun f : K →ᵇ ℝ ↦ boundedZeroExtension f x) = fun _ ↦ 0 := by
      funext f
      simp [boundedZeroExtension, OAI.Analysis.PDE.Dirichlet.zeroExtend, hx]
    rw [heq]
    exact continuous_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def latticeBCF (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) : Submodule ℝ (K →ᵇ ℝ) :=
  { carrier := {f | OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension f)}
    zero_mem' := by
      change OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension (0 : K →ᵇ ℝ))
      rw [boundedZeroExtension_zero]
      intro x l
      rfl
    , add_mem' := by
      intro f g hf hg
      change OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension (f + g))
      rw [boundedZeroExtension_add]
      exact hf.add hg
    smul_mem' := by
      intro c f hf
      change OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension (c • f))
      rw [boundedZeroExtension_smul]
      exact hf.smul c }

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isClosed_latticeBCF (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    IsClosed (latticeBCF (K := K) e b : Set (K →ᵇ ℝ)) := by
  change IsClosed {f : K →ᵇ ℝ | ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
    boundedZeroExtension f (e.symm ((e x).1 + (l : P), (e x).2)) = boundedZeroExtension f x}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro l
  exact isClosed_eq (continuous_zeroExtension_evaluation _) (continuous_zeroExtension_evaluation x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def latticeHolder (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) : Submodule ℝ (HolderMap K ℝ α) :=
  (latticeBCF e b).comap OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM.toLinearMap

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isClosed_latticeHolder (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    IsClosed (latticeHolder (K := K) (α := α) e b : Set (HolderMap K ℝ α)) :=
  (isClosed_latticeBCF e b).preimage OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM.continuous

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev LatticeHolderSpace (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) : Type _ :=
  ↥(latticeHolder (K := K) (α := α) e b)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
instance (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    CompleteSpace (LatticeHolderSpace (K := K) (α := α) e b) :=
  (isClosed_latticeHolder (K := K) (α := α) e b).isComplete.completeSpace_coe

namespace C2Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def latticeDirichlet (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    Submodule ℝ (C2Holder (F := ℝ) hΩK α) :=
  C2Holder.zeroTrace ⊓ (latticeBCF e b).comap C2Holder.valueCLM.toLinearMap

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isClosed_latticeDirichlet (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    IsClosed (C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b : Set (C2Holder (F := ℝ) hΩK α)) :=
  C2Holder.isClosed_zeroTrace.inter ((isClosed_latticeBCF e b).preimage C2Holder.valueCLM.continuous)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev LatticeDirichletSpace (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) : Type _ :=
  ↥(C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
instance [Fact (IsOpen Ω)] (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    CompleteSpace (C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :=
  (C2Holder.isClosed_latticeDirichlet (hΩK := hΩK) (α := α) e b).isComplete.completeSpace_coe

end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end WrapFile0901

noncomputable section WrapFile0902
open Set Module
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

open OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

omit [Fintype ι] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_scalar_holder_extension
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set E} [Nonempty K]
    (hK : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x ↦ x ∈ K))
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (f : HolderMap K ℝ α)
    (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value f))) :
    ∃ g : HolderMap E ℝ α, ‖g‖ ≤ ‖f‖ ∧
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.HolderMap.value g) ∧
      (∀ y : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value g y = OAI.Analysis.Normed.Function.Holder.HolderMap.value f y) := by
  obtain ⟨g, hgn, hg, hgf⟩ := exists_scalar_holder_extension hα hα1 f
  refine ⟨g, hgn, ?_, hgf⟩
  intro x l
  rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq, hg, hg]
  let t : E := e.symm ((l : P), 0)
  have hmem (y : E) : t + y ∈ K ↔ y ∈ K := by
    apply Iff.of_eq
    simpa only [t, OAI.Analysis.PDE.Dirichlet.lattice_translate_eq] using hK y l
  let σ : K ≃ K :=
    { toFun := fun y ↦ ⟨t + y, (hmem y).mpr y.property⟩
      invFun := fun y ↦ ⟨-t + y, (hmem (-t + y)).mp (by simp)⟩
      left_inv := fun y ↦ Subtype.ext (by simp)
      right_inv := fun y ↦ Subtype.ext (by simp) }
  have hσ (y : K) : (σ y : E) = (IsometryEquiv.addLeft t) y := rfl
  have hfv (y : K) : OAI.Analysis.Normed.Function.Holder.HolderMap.value f (σ y) = OAI.Analysis.Normed.Function.Holder.HolderMap.value f y := by
    have hy := hf y l
    rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq] at hy
    change boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) (t + y) =
      boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) y at hy
    rw [boundedZeroExtension_apply _ ((hmem y).mpr y.property),
      boundedZeroExtension_apply _ y.property] at hy
    exact hy
  exact boundedHolderExtension_isometry (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) ‖f‖ ‖f‖ α
    (IsometryEquiv.addLeft t) σ hσ hfv x

end OAI.Analysis.Normed.Function.Holder
end
end WrapFile0902

noncomputable section WrapFile0947
open Set Filter MeasureTheory Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothData_uniform_bound {m : ℕ}
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) {B : ℝ} (hf : ∀ x, |f x| ≤ B)
    (x : EuclideanSpace ℝ (Fin m)) : |OAI.Analysis.PDE.Schauder.smoothData φ f x| ≤ B := by
  rw [← Real.norm_eq_abs]
  change ‖∫ y, φ.normed volume y * f (x - y)‖ ≤ B
  have h := norm_integral_le_of_norm_le (φ.integrable_normed.mul_const B)
    (Eventually.of_forall fun y ↦ show ‖φ.normed volume y * f (x - y)‖ ≤ φ.normed volume y * B from by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed y), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hf _) (φ.nonneg_normed y))
  simpa only [integral_mul_const, φ.integral_normed, one_mul] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothData_tendstoUniformly {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) {H α : ℝ}
    (hH : 0 ≤ H) (hα : 0 < α)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) :
    TendstoUniformly (fun j ↦ OAI.Analysis.PDE.Schauder.smoothData (OAI.Analysis.PDE.Schauder.standardMollifier m j) f) f atTop := by
  have ht : Tendsto (fun j ↦ H * (OAI.Analysis.PDE.Schauder.standardMollifier m j).rOut ^ α) atTop (𝓝 0) := by
    simpa using ((OAI.Analysis.PDE.Schauder.standardMollifier_radius_tendsto m).rpow_const_nhds_zero hα).const_mul H
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [ht (Iio_mem_nhds hε)] with j hj
  intro x
  have hlt := (OAI.Analysis.PDE.Schauder.smoothData_error (OAI.Analysis.PDE.Schauder.standardMollifier m j) f hf hH hα.le hh x).trans_lt hj
  simpa only [Real.dist_eq, abs_sub_comm] using hlt

variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothData_latticePeriodic
    (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : LatticePeriodic e b f) :
    LatticePeriodic e b (OAI.Analysis.PDE.Schauder.smoothData φ f) := by
  intro x l
  rw [lattice_translate_eq]
  change (∫ y, φ.normed volume y * f (e.symm ((l : P), 0) + x - y)) =
    ∫ y, φ.normed volume y * f (x - y)
  apply integral_congr_ae
  filter_upwards with y
  have h := hf (x - y) l
  rw [lattice_translate_eq] at h
  rw [add_sub_assoc, h]

omit [Fintype ι] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_smooth_holder_approximation
    (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set (EuclideanSpace ℝ (Fin m))} [Nonempty K]
    (hK : LatticePeriodic e b (fun x ↦ x ∈ K))
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (f : OAI.Analysis.Normed.Function.Holder.HolderMap K ℝ α)
    (hf : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value f))) :
    ∃ F : ℕ → EuclideanSpace ℝ (Fin m) → ℝ,
      (∀ j, ContDiff ℝ ∞ (F j)) ∧ (∀ j, LatticePeriodic e b (F j)) ∧
      (∀ j x, |F j x| ≤ ‖f‖) ∧
      (∀ j x y, |F j x - F j y| ≤ ‖f‖ * dist x y ^ α) ∧
      TendstoUniformly (fun j (y : K) ↦ F j y) (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) atTop := by
  obtain ⟨g, hgn, hgp, hgf⟩ := OAI.Analysis.Normed.Function.Holder.exists_periodic_scalar_holder_extension e b hK hα hα1 f hf
  let F : ℕ → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun j ↦ OAI.Analysis.PDE.Schauder.smoothData (OAI.Analysis.PDE.Schauder.standardMollifier m j) (OAI.Analysis.Normed.Function.Holder.HolderMap.value g)
  have hgB (x) : |OAI.Analysis.Normed.Function.Holder.HolderMap.value g x| ≤ ‖f‖ := by
    have h : |OAI.Analysis.Normed.Function.Holder.HolderMap.value g x| ≤ ‖g‖ := by
      simpa only [Real.norm_eq_abs] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le g x
    exact h.trans hgn
  have hgH (x y) : |OAI.Analysis.Normed.Function.Holder.HolderMap.value g x - OAI.Analysis.Normed.Function.Holder.HolderMap.value g y| ≤ ‖f‖ * ‖x - y‖ ^ α := by
    have h := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le g x y
    rw [Real.norm_eq_abs, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right hgn (Real.rpow_nonneg (norm_nonneg _) _))
  refine ⟨F, fun j ↦ OAI.Analysis.PDE.Schauder.contDiff_smoothData _ _ (OAI.Analysis.Normed.Function.Holder.HolderMap.value g).continuous,
    fun j ↦ smoothData_latticePeriodic e b _ _ hgp,
    fun j x ↦ smoothData_uniform_bound _ _ hgB x, ?_, ?_⟩
  · intro j x y
    simpa only [dist_eq_norm] using OAI.Analysis.PDE.Schauder.smoothData_holder (OAI.Analysis.PDE.Schauder.standardMollifier m j)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value g) (OAI.Analysis.Normed.Function.Holder.HolderMap.value g).continuous hgH x y
  · have ht := smoothData_tendstoUniformly (OAI.Analysis.Normed.Function.Holder.HolderMap.value g) (OAI.Analysis.Normed.Function.Holder.HolderMap.value g).continuous
      (norm_nonneg f) hα hgH
    have hs := ht.comp (fun y : K ↦ (y : EuclideanSpace ℝ (Fin m)))
    simpa only [F, Function.comp_def, hgf] using hs

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0947

noncomputable section WrapFile0948
open Set Filter MeasureTheory
open scoped Topology ContDiff Convolution
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def smoothField (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) : EuclideanSpace ℝ (Fin m) → F :=
  (φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothField_eq_integral (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) (x : EuclideanSpace ℝ (Fin m)) :
    smoothField φ f x = ∫ y, φ.normed volume y • f (x-y) := rfl

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_smoothField (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : Continuous f) (x : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun y ↦ φ.normed volume y • f (x-y)) :=
  φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    φ.continuous_normed hf.locallyIntegrable x

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_smoothField (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : Continuous f) :
    ContDiff ℝ ∞ (smoothField φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    φ.contDiff_normed hf.locallyIntegrable

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothField_uniform_bound (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) {B : ℝ} (hf : ∀ x, ‖f x‖ ≤ B)
    (x : EuclideanSpace ℝ (Fin m)) : ‖smoothField φ f x‖ ≤ B := by
  rw [smoothField_eq_integral]
  have h := norm_integral_le_of_norm_le (φ.integrable_normed.mul_const B)
    (Eventually.of_forall fun y ↦ show ‖φ.normed volume y • f (x-y)‖ ≤ φ.normed volume y * B from by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg_normed y)]
      exact mul_le_mul_of_nonneg_left (hf _) (φ.nonneg_normed y))
  simpa only [integral_mul_const,φ.integral_normed,one_mul] using h

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothField_holder (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : Continuous f) {H α : ℝ}
    (hh : ∀ x y, ‖f x-f y‖ ≤ H*‖x-y‖^α) (x z : EuclideanSpace ℝ (Fin m)) :
    ‖smoothField φ f x-smoothField φ f z‖ ≤ H*‖x-z‖^α := by
  rw [smoothField_eq_integral,smoothField_eq_integral,
    ←integral_sub (integrable_smoothField φ f hf x) (integrable_smoothField φ f hf z)]
  have hbound : ∀ᵐ y, ‖φ.normed volume y • f (x-y)-φ.normed volume y • f (z-y)‖ ≤
      φ.normed volume y*(H*‖x-z‖^α) := by
    filter_upwards with y
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg_normed y)]
    apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed y)
    have he : x-y-(z-y)=x-z := by abel
    simpa only [he] using hh (x-y) (z-y)
  have hb := norm_integral_le_of_norm_le (φ.integrable_normed.mul_const (H*‖x-z‖^α)) hbound
  simpa only [integral_mul_const,φ.integral_normed,one_mul] using hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothField_error (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : Continuous f) {H α : ℝ}
    (hH : 0 ≤ H) (hα : 0 ≤ α) (hh : ∀ x y, ‖f x-f y‖ ≤ H*‖x-y‖^α)
    (x : EuclideanSpace ℝ (Fin m)) :
    ‖smoothField φ f x-f x‖ ≤ H*φ.rOut^α := by
  have h := φ.dist_normed_convolution_le (μ := volume) hf.aestronglyMeasurable
    (x₀ := x) (ε := H*φ.rOut^α) (fun y hy ↦ ?_)
  · simpa only [smoothField,dist_eq_norm] using h
  · rw [dist_eq_norm]
    exact (hh y x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (by simpa only [Metric.mem_ball,dist_eq_norm] using hy.le) hα) hH)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothField_tendstoUniformly
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : Continuous f) {H α : ℝ}
    (hH : 0 ≤ H) (hα : 0 < α) (hh : ∀ x y, ‖f x-f y‖ ≤ H*‖x-y‖^α) :
    TendstoUniformly (fun j ↦ smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f) f atTop := by
  have ht : Tendsto (fun j ↦ H*(OAI.Analysis.PDE.Schauder.standardMollifier m j).rOut^α) atTop (𝓝 0) := by
    simpa using ((OAI.Analysis.PDE.Schauder.standardMollifier_radius_tendsto m).rpow_const_nhds_zero hα).const_mul H
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [ht (Iio_mem_nhds hε)] with j hj
  intro x
  have hlt := (smoothField_error (OAI.Analysis.PDE.Schauder.standardMollifier m j) f hf hH hα.le hh x).trans_lt hj
  simpa only [dist_eq_norm,norm_sub_rev] using hlt

end OAI.Analysis.Calculus.Coefficients
end
end WrapFile0948

noncomputable section WrapFile0949
open Set Filter MeasureTheory Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothField_periodic
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) (v : EuclideanSpace ℝ (Fin m))
    (hf : ∀ x, f (x+v)=f x) : ∀ x, smoothField φ f (x+v)=smoothField φ f x := by
  intro x
  simp only [smoothField_eq_integral]
  apply integral_congr_ae
  filter_upwards with y
  rw [show x+v-y=(x-y)+v by abel,hf]

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothField_latticePeriodic
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (smoothField φ f) := by
  intro x l
  rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq]
  rw [add_comm]
  apply smoothField_periodic φ f
  intro y
  have h := hf y l
  rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq] at h
  simpa only [add_comm] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_smooth_field_approximation
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {α : ℝ} (hα : 0 < α) (f : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) F α)
    (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.HolderMap.value f)) :
    ∃ A : ℕ → EuclideanSpace ℝ (Fin m) → F,
      (∀ j, ContDiff ℝ ∞ (A j)) ∧ (∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (A j)) ∧
      (∀ j x, ‖A j x‖ ≤ ‖f‖) ∧
      (∀ j x y, ‖A j x-A j y‖ ≤ ‖f‖*dist x y^α) ∧
      TendstoUniformly A (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) atTop := by
  have hH (x y : EuclideanSpace ℝ (Fin m)) :
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value f x-OAI.Analysis.Normed.Function.Holder.HolderMap.value f y‖ ≤ ‖f‖*‖x-y‖^α := by
    simpa only [dist_eq_norm] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f x y
  refine ⟨fun j ↦ smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) (OAI.Analysis.Normed.Function.Holder.HolderMap.value f),
    fun j ↦ contDiff_smoothField _ _ (OAI.Analysis.Normed.Function.Holder.HolderMap.value f).continuous,
    fun j ↦ smoothField_latticePeriodic e b _ _ hf,
    fun j x ↦ smoothField_uniform_bound _ _ (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f) x,?_,?_⟩
  · intro j x y
    simpa only [dist_eq_norm] using smoothField_holder _ _ (OAI.Analysis.Normed.Function.Holder.HolderMap.value f).continuous hH x y
  · exact smoothField_tendstoUniformly _ (OAI.Analysis.Normed.Function.Holder.HolderMap.value f).continuous (norm_nonneg f) hα hH

end OAI.Analysis.Calculus.Coefficients
end
end WrapFile0949

noncomputable section WrapFile0950
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_smoothField
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : ContDiff ℝ 1 f)
    (x₀ : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (smoothField φ f) (smoothField φ (fderiv ℝ f) x₀) x₀ := by
  have hDf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  obtain ⟨C,hC⟩ := (isCompact_closedBall x₀ (φ.rOut+1)).exists_bound_of_continuousOn hDf.continuousOn
  change HasFDerivAt (fun x ↦ ∫ y, φ.normed volume y • f (x-y))
    (∫ y, φ.normed volume y • fderiv ℝ f (x₀-y)) x₀
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds x₀ zero_lt_one)
  · exact Eventually.of_forall fun x ↦
      (φ.continuous_normed.smul (hf.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · exact integrable_smoothField φ f hf.continuous x₀
  · exact (φ.continuous_normed.smul (hDf.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro y x hx
    change ‖φ.normed volume y • fderiv ℝ f (x-y)‖ ≤ φ.normed volume y*C
    by_cases hy : φ.normed volume y = 0
    · simp [hy]
    · have hyball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) φ.rOut := by
        rw [←φ.support_normed_eq (μ := volume)]
        exact hy
      have hyNorm : ‖y‖ < φ.rOut := by simpa only [Metric.mem_ball,dist_zero_right] using hyball
      have hxDist : dist x x₀ < 1 := hx
      have hxy : x-y ∈ Metric.closedBall x₀ (φ.rOut+1) := by
        rw [Metric.mem_closedBall,dist_eq_norm]
        calc
          ‖x-y-x₀‖ = ‖(x-x₀)-y‖ := by congr 1; abel
          _ ≤ ‖x-x₀‖+‖y‖ := norm_sub_le _ _
          _ ≤ φ.rOut+1 := by rw [←dist_eq_norm]; linarith
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg_normed y)]
      exact mul_le_mul_of_nonneg_left (hC (x-y) hxy) (φ.nonneg_normed y)
  · exact φ.integrable_normed.mul_const C
  · apply Eventually.of_forall
    intro y x _
    have hd : HasFDerivAt (fun x ↦ f (x-y)) (fderiv ℝ f (x-y)) x := by
      simpa using! (hf.differentiable one_ne_zero (x-y)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const y)
    exact hd.const_smul (φ.normed volume y)

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_smoothField
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : ContDiff ℝ 1 f) :
    fderiv ℝ (smoothField φ f) = smoothField φ (fderiv ℝ f) := by
  funext x
  exact (hasFDerivAt_smoothField φ f hf x).fderiv

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_smoothField
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : ContDiff ℝ 2 f) :
    fderiv ℝ (fderiv ℝ (smoothField φ f)) = smoothField φ (fderiv ℝ (fderiv ℝ f)) := by
  rw [fderiv_smoothField φ f (hf.of_le (by norm_num))]
  exact fderiv_smoothField φ _ (hf.fderiv_right (by norm_num))

end OAI.Analysis.Calculus.Coefficients
end
end WrapFile0950

noncomputable section WrapFile0951
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Schauder

variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothField_tendstoLocallyUniformly
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : Continuous f) :
    TendstoLocallyUniformly (fun j ↦ smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f) f atTop := by
  apply Metric.tendstoLocallyUniformly_iff.mpr
  intro ε hε x
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x)) (ε/4) (by positivity)
  refine ⟨ball x (δ/2),ball_mem_nhds x (half_pos hδ),?_⟩
  filter_upwards [(OAI.Analysis.PDE.Schauder.standardMollifier_radius_tendsto m) (Iio_mem_nhds (half_pos hδ))] with j hj
  change (OAI.Analysis.PDE.Schauder.standardMollifier m j).rOut < δ/2 at hj
  intro z hz
  have hz' : dist z x < δ/2 := hz
  have hzx : dist z x < δ := lt_trans hz' (half_lt_self hδ)
  have hc := (OAI.Analysis.PDE.Schauder.standardMollifier m j).dist_normed_convolution_le (μ := volume)
    hf.aestronglyMeasurable (x₀ := z) (ε := ε/2) (fun y hy ↦ ?_)
  · change dist (f z) (smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f z) < ε
    have hc' : dist (f z) (smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f z) ≤ ε/2 := by
      simpa only [smoothField,dist_comm] using hc
    exact hc'.trans_lt (half_lt_self hε)
  · have hy' : dist y z < (OAI.Analysis.PDE.Schauder.standardMollifier m j).rOut := hy
    have hyx : dist y x < δ := by
      calc
        dist y x ≤ dist y z+dist z x := dist_triangle _ _ _
        _ < δ := by linarith
    calc
      dist (f y) (f z) ≤ dist (f y) (f x)+dist (f x) (f z) := dist_triangle _ _ _
      _ ≤ ε/2 := by
        have h1 := hclose hyx
        have h2 := hclose hzx
        rw [dist_comm (f x) (f z)]
        linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothField_tendstoUniformlyOn_compact
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : Continuous f)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) :
    TendstoUniformlyOn (fun j ↦ smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f) f atTop K :=
  (tendstoLocallyUniformly_iff_forall_isCompact.mp (smoothField_tendstoLocallyUniformly f hf)) K hK

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothField_two_jet_tendstoUniformlyOn_compact
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : ContDiff ℝ 2 f)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) :
    TendstoUniformlyOn (fun j ↦ smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f) f atTop K ∧
    TendstoUniformlyOn (fun j ↦ fderiv ℝ (smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f))
      (fderiv ℝ f) atTop K ∧
    TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f)))
      (fderiv ℝ (fderiv ℝ f)) atTop K := by
  let : CompleteSpace (EuclideanSpace ℝ (Fin m) →L[ℝ] F) := inferInstance
  let : CompleteSpace (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] F) := inferInstance
  refine ⟨smoothField_tendstoUniformlyOn_compact f hf.continuous hK,?_,?_⟩
  · simp_rw [fderiv_smoothField _ f (hf.of_le (by norm_num))]
    exact smoothField_tendstoUniformlyOn_compact _ (hf.continuous_fderiv (by norm_num)) hK
  · simp_rw [second_fderiv_smoothField _ f hf]
    exact smoothField_tendstoUniformlyOn_compact _
      ((hf.fderiv_right (by norm_num : (1 : ℕ∞ω)+1 ≤ 2)).continuous_fderiv one_ne_zero) hK

end OAI.Analysis.Calculus.Coefficients
end
end WrapFile0951

noncomputable section WrapFile0952
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Schauder

variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem standardMollifier_radius_le_one (j : ℕ) :
    (OAI.Analysis.PDE.Schauder.standardMollifier m j).rOut ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothField_bound_on_ball
    (f : EuclideanSpace ℝ (Fin m) → F) {R B : ℝ}
    (hf : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) (R+1), ‖f x‖ ≤ B)
    (j : ℕ) {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ closedBall 0 R) :
    ‖smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f x‖ ≤ B := by
  let φ := OAI.Analysis.PDE.Schauder.standardMollifier m j
  rw [smoothField_eq_integral]
  have h := norm_integral_le_of_norm_le (φ.integrable_normed.mul_const B)
    (Eventually.of_forall fun y ↦ show ‖φ.normed volume y • f (x-y)‖ ≤ φ.normed volume y*B from by
      by_cases hy : φ.normed volume y=0
      · simp [hy]
      · have hys : y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) φ.rOut := by
          rw [←φ.support_normed_eq (μ := volume)]; exact hy
        have hyN : ‖y‖ ≤ 1 := by
          have hy' : ‖y‖ < φ.rOut := by simpa only [mem_ball,dist_zero_right] using hys
          exact hy'.le.trans (standardMollifier_radius_le_one j)
        have hxN : ‖x‖ ≤ R := by simpa only [mem_closedBall,dist_zero_right] using hx
        have hxy : x-y ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) (R+1) := by
          simpa only [mem_closedBall,dist_zero_right] using
            (norm_sub_le x y).trans (add_le_add hxN hyN)
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg_normed y)]
        exact mul_le_mul_of_nonneg_left (hf (x-y) hxy) (φ.nonneg_normed y))
  simpa only [integral_mul_const,φ.integral_normed,one_mul] using h

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothField_uniform_bound_on_compact
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : Continuous f)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j x, x ∈ K → ‖smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f x‖ ≤ B := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) (R+1)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro j x hx
  apply (smoothField_bound_on_ball f hB j ?_).trans (le_max_left _ _)
  simpa only [mem_closedBall,dist_zero_right,id_eq] using hR x hx

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothField_uniform_derivative_bound_on_compact
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : ContDiff ℝ 1 f)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j x, x ∈ K → ‖fderiv ℝ (smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f) x‖ ≤ B := by
  simp_rw [fderiv_smoothField _ f hf]
  exact smoothField_uniform_bound_on_compact _ (hf.continuous_fderiv one_ne_zero) hK

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothField_uniform_lipschitz_on_compact
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : ContDiff ℝ 1 f)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j x, x ∈ K → ∀ y, y ∈ K →
      ‖smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f x-smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f y‖ ≤ B*‖x-y‖ := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  have hsub : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin m)) R := by
    intro x hx
    simpa only [mem_closedBall,dist_zero_right,id_eq] using hR x hx
  obtain ⟨B,hB,hDf⟩ := smoothField_uniform_derivative_bound_on_compact f hf
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R)
  refine ⟨B,hB,?_⟩
  intro j x hx y hy
  exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (contDiff_smoothField _ f hf.continuous).differentiable (by simp) z)
    (fun z hz ↦ hDf j z hz) (hsub hy) (hsub hx)

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothField_uniform_holder_on_compact
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : ContDiff ℝ 1 f)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j x, x ∈ K → ∀ y, y ∈ K →
      ‖smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f x-smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f y‖ ≤ B*‖x-y‖^α := by
  obtain ⟨U,hU,hu⟩ := smoothField_uniform_bound_on_compact f hf.continuous hK
  obtain ⟨L,hL,hl⟩ := smoothField_uniform_lipschitz_on_compact f hf hK
  refine ⟨L+2*U,by positivity,?_⟩
  intro j x hx y hy
  by_cases hd : ‖x-y‖ ≤ 1
  · have hp := Real.self_le_rpow_of_le_one (norm_nonneg (x-y)) hd hα1
    exact (hl j x hx y hy).trans ((mul_le_mul_of_nonneg_left hp hL).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)))
  · have hp : 1 ≤ ‖x-y‖^α := Real.one_le_rpow (le_of_not_ge hd) hα
    have hb : ‖smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f x-smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f y‖ ≤ 2*U :=
      (norm_sub_le _ _).trans (by linarith [hu j x hx,hu j y hy])
    calc
      _ ≤ 2*U := hb
      _ ≤ 2*U*‖x-y‖^α := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)

end OAI.Analysis.Calculus.Coefficients
end
end WrapFile0952

noncomputable section WrapFile0953
open Set Filter MeasureTheory Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Dirichlet

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothField_uniform_two_jet_bounds
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 3 f)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ B : ℝ, 0 < B ∧
      (∀ j x, x ∈ K → ‖smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f x‖ ≤ B) ∧
      (∀ j x, x ∈ K → ‖fderiv ℝ (smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f) x‖ ≤ B) ∧
      (∀ j x, x ∈ K → ‖fderiv ℝ (fderiv ℝ (smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f)) x‖ ≤ B) ∧
      (∀ j x, x ∈ K → ∀ y, y ∈ K →
        ‖fderiv ℝ (fderiv ℝ (smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f)) x-
          fderiv ℝ (fderiv ℝ (smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f)) y‖ ≤ B*dist x y^α) := by
  let : CompleteSpace (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
  let : CompleteSpace (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hd1 : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) := hd1.fderiv_right (by norm_num)
  obtain ⟨B₀,hB₀,h₀⟩ := smoothField_uniform_bound_on_compact f hf.continuous hK
  obtain ⟨B₁,hB₁,h₁⟩ := smoothField_uniform_derivative_bound_on_compact f hf1 hK
  obtain ⟨B₂,hB₂,h₂⟩ := smoothField_uniform_bound_on_compact _ hd2.continuous hK
  obtain ⟨H,hH,hholder⟩ := smoothField_uniform_holder_on_compact _ hd2 hK hα hα1
  let B := B₀+B₁+B₂+H+1
  have h₀B : B₀ ≤ B := by dsimp [B]; linarith
  have h₁B : B₁ ≤ B := by dsimp [B]; linarith
  have h₂B : B₂ ≤ B := by dsimp [B]; linarith
  have hHB : H ≤ B := by dsimp [B]; linarith
  refine ⟨B,by dsimp [B]; positivity,
    fun j x hx ↦ (h₀ j x hx).trans h₀B,fun j x hx ↦ (h₁ j x hx).trans h₁B,?_,?_⟩
  · intro j x hx
    rw [second_fderiv_smoothField _ f hf2]
    exact (h₂ j x hx).trans h₂B
  · intro j x hx y hy
    rw [second_fderiv_smoothField _ f hf2]
    simpa only [dist_eq_norm] using (hholder j x hx y hy).trans
      (mul_le_mul_of_nonneg_right hHB (Real.rpow_nonneg (norm_nonneg _) _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_smooth_potential_approximation
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 3 f)
    (hfp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ u : ℕ → EuclideanSpace ℝ (Fin m) → ℝ,
      (∀ j, ContDiff ℝ ∞ (u j)) ∧ (∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (u j)) ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin m)), IsCompact K →
        TendstoUniformlyOn u f atTop K ∧
        TendstoUniformlyOn (fun j ↦ fderiv ℝ (u j)) (fderiv ℝ f) atTop K ∧
        TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (u j))) (fderiv ℝ (fderiv ℝ f)) atTop K ∧
        ∃ B : ℝ, 0 < B ∧
          (∀ j x, x ∈ K → ‖u j x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ‖fderiv ℝ (u j) x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ‖fderiv ℝ (fderiv ℝ (u j)) x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ∀ y, y ∈ K →
            ‖fderiv ℝ (fderiv ℝ (u j)) x-fderiv ℝ (fderiv ℝ (u j)) y‖ ≤ B*dist x y^α) := by
  refine ⟨fun j ↦ smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f,
    fun j ↦ contDiff_smoothField _ f hf.continuous,
    fun j ↦ smoothField_latticePeriodic e b _ f hfp,?_⟩
  intro K hK
  obtain ⟨h₀,h₁,h₂⟩ := smoothField_two_jet_tendstoUniformlyOn_compact f (hf.of_le (by norm_num)) hK
  exact ⟨h₀,h₁,h₂,smoothField_uniform_two_jet_bounds f hf hK hα hα1⟩

end OAI.Analysis.Calculus.Coefficients
end
end WrapFile0953

noncomputable section WrapFile0955
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

variable {X F G : Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smooth_composition_uniform_holder
    (Φ : F → G) (hΦ : ContDiff ℝ 1 Φ)
    (u : ℕ → X → F) (f : X → F) {K : Set X}
    (hc : TendstoUniformlyOn u f atTop K)
    {R H α : ℝ} (_ : 0 ≤ R) (hH : 0 ≤ H)
    (hu : ∀ j x, x ∈ K → ‖u j x‖ ≤ R)
    (hf : ∀ x, x ∈ K → ‖f x‖ ≤ R)
    (hh : ∀ j x, x ∈ K → ∀ y, y ∈ K →
      ‖u j x-u j y‖ ≤ H*dist x y^α) :
    TendstoUniformlyOn (fun j x ↦ Φ (u j x)) (fun x ↦ Φ (f x)) atTop K ∧
    ∃ C : ℝ, 0 < C ∧
      (∀ j x, x ∈ K → ‖Φ (u j x)‖ ≤ C) ∧
      (∀ j x, x ∈ K → ∀ y, y ∈ K →
        ‖Φ (u j x)-Φ (u j y)‖ ≤ C*dist x y^α) := by
  obtain ⟨L,hL⟩ := hΦ.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : F) R) (isCompact_closedBall (0 : F) R)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : F) R).exists_bound_of_continuousOn
    hΦ.continuous.continuousOn
  have hu' j x (hx : x ∈ K) : u j x ∈ closedBall (0 : F) R := by
    simpa only [mem_closedBall,dist_zero_right] using hu j x hx
  have hf' x (hx : x ∈ K) : f x ∈ closedBall (0 : F) R := by
    simpa only [mem_closedBall,dist_zero_right] using hf x hx
  constructor
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hLp : 0 < (L : ℝ)+1 := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc
      (ε/((L : ℝ)+1)) (div_pos hε hLp)] with j hj
    intro x hx
    have h := hL.dist_le_mul _ (hf' x hx) _ (hu' j x hx)
    have hbound : (L : ℝ)*dist (f x) (u j x) < ε := by
      calc
        (L : ℝ)*dist (f x) (u j x) ≤ ((L : ℝ)+1)*dist (f x) (u j x) :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < ((L : ℝ)+1)*(ε/((L : ℝ)+1)) :=
          mul_lt_mul_of_pos_left (hj x hx) hLp
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hLp)
    exact h.trans_lt hbound
  · refine ⟨max M 0+(L : ℝ)*H+1,by positivity,?_,?_⟩
    · intro j x hx
      exact (hM _ (hu' j x hx)).trans (by nlinarith [le_max_left M 0,L.coe_nonneg])
    · intro j x hx y hy
      have h := hL.dist_le_mul _ (hu' j x hx) _ (hu' j y hy)
      rw [dist_eq_norm,dist_eq_norm] at h
      refine h.trans ((mul_le_mul_of_nonneg_left (hh j x hx y hy) L.coe_nonneg).trans ?_)
      have hLH : (L : ℝ)*H ≤ max M 0+(L : ℝ)*H+1 := by nlinarith [le_max_right M 0]
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right hLH (Real.rpow_nonneg dist_nonneg α)

end OAI.Analysis.Calculus.Coefficients
end
end WrapFile0955

noncomputable section WrapFile0957
open Set Filter Metric Module InnerProductSpace
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem elliptic_lower_bound_of_norm_sub_le
    (A B : H →L[ℝ] H) {lam ε : ℝ}
    (hA : ∀ v, lam*‖v‖^2 ≤ inner ℝ v (A v)) (hAB : ‖A-B‖ ≤ ε) (v : H) :
    (lam-ε)*‖v‖^2 ≤ inner ℝ v (B v) := by
  have hi : inner ℝ v (A v)-inner ℝ v (B v) ≤ ε*‖v‖^2 := by
    calc
      inner ℝ v (A v)-inner ℝ v (B v) = inner ℝ v ((A-B) v) := by
        simp only [sub_apply,inner_sub_right]
      _ ≤ |inner ℝ v ((A-B) v)| := le_abs_self _
      _ ≤ ‖v‖*‖(A-B) v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖*(‖A-B‖*‖v‖) := mul_le_mul_of_nonneg_left ((A-B).le_opNorm v) (norm_nonneg _)
      _ ≤ ‖v‖*(ε*‖v‖) := by gcongr
      _ = ε*‖v‖^2 := by ring
  nlinarith [hA v]

omit [NormedSpace ℝ E] [ProperSpace E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_elliptic_neighborhood
    (A : E → H →L[ℝ] H) (hA : Continuous A)
    (a : ℕ → E → H →L[ℝ] H) {K : Set E} (_ : IsCompact K)
    (hc : TendstoUniformlyOn a A atTop (cthickening 1 K))
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ K, ∀ v, lam*‖v‖^2 ≤ inner ℝ v (A x v)) :
    ∃ O : Set E, IsOpen O ∧ K ⊆ O ∧ O ⊆ cthickening 1 K ∧
      ∃ N : ℕ, ∀ j, N ≤ j → ∀ x ∈ O, ∀ v,
        (lam/2)*‖v‖^2 ≤ inner ℝ v (a j x v) := by
  let O : Set E := ⋃ x : K, ball (x : E) 1 ∩ A ⁻¹' ball (A x) (lam/4)
  have ho : IsOpen O := isOpen_iUnion (fun x ↦ isOpen_ball.inter (hA.isOpen_preimage _ isOpen_ball))
  have hKO : K ⊆ O := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,⟨by simp,by simpa using (by linarith : (0 : ℝ) < lam/4)⟩⟩
  have hOT : O ⊆ cthickening 1 K := by
    intro x hx
    obtain ⟨y,hy,_⟩ := mem_iUnion.mp hx
    exact ((closedBall_subset_cthickening_singleton _ _).trans
      (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr y.property))) (ball_subset_closedBall hy)
  have hc' := Metric.tendstoUniformlyOn_iff.mp hc (lam/4) (by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hc'
  refine ⟨O,ho,hKO,hOT,N,?_⟩
  intro j hj x hx v
  obtain ⟨y,hy,hyA⟩ := mem_iUnion.mp hx
  have hxy : ‖A y-a j x‖ ≤ lam/2 := by
    have h₁ : ‖A y-A x‖ < lam/4 := by
      simpa only [mem_preimage,mem_ball,dist_eq_norm,norm_sub_rev] using hyA
    have h₂ : ‖A x-a j x‖ < lam/4 := by
      simpa only [dist_eq_norm] using hN j hj x (hOT hx)
    exact (norm_sub_le_norm_sub_add_norm_sub (A y) (A x) (a j x)).trans (by linarith)
  have h := elliptic_lower_bound_of_norm_sub_le (A y) (a j x) (hell y y.property) hxy v
  convert h using 1 ; ring

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
open OAI.Analysis.PDE.Dirichlet

omit [ProperSpace E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_elliptic_neighborhood
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (A : E → H →L[ℝ] H) (hA : Continuous A)
    (a : ℕ → E → H →L[ℝ] H) (hap : ∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (a j))
    {K D : Set E} (hK : IsCompact K)
    (hrep : ∀ x ∈ D, OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x ∈ K)
    (hc : TendstoUniformlyOn a A atTop (cthickening 1 K))
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ K, ∀ v, lam*‖v‖^2 ≤ inner ℝ v (A x v)) :
    ∃ O : Set E, IsOpen O ∧ D ⊆ O ∧
      ∃ N : ℕ, ∀ j, N ≤ j → ∀ x ∈ O, ∀ v,
        (lam/2)*‖v‖^2 ≤ inner ℝ v (a j x v) := by
  obtain ⟨W,hW,hKW,_,N,hN⟩ := compact_elliptic_neighborhood A hA a hK hc hlam hell
  let O : Set E := ⋃ l : Submodule.span ℤ (range b), (fun x ↦ e.symm ((l : P),0)+x) ⁻¹' W
  have ho : IsOpen O := isOpen_iUnion (fun l ↦ hW.preimage (continuous_const.add continuous_id))
  refine ⟨O,ho,?_,N,?_⟩
  · intro x hx
    let l : Submodule.span ℤ (range b) := -ZSpan.floor b (e x).1
    apply mem_iUnion.mpr
    refine ⟨l,?_⟩
    change e.symm ((l : P),0)+x ∈ W
    have heq : e.symm ((l : P),0)+x = OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x := by
      rw [← OAI.Analysis.PDE.Dirichlet.lattice_translate_eq]
      simp only [l,OAI.Analysis.PDE.Dirichlet.latticeRepresentative,ZSpan.fract_apply,Submodule.coe_neg,sub_eq_add_neg]
    rw [heq]
    exact hKW (hrep x hx)
  · intro j hj x hx v
    obtain ⟨l,hl⟩ := mem_iUnion.mp hx
    have h := hN j hj (e.symm ((l : P),0)+x) hl v
    have hp := hap j x l
    rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq] at hp
    rwa [hp] at h

end OAI.Analysis.Calculus.Coefficients
end
end WrapFile0957

noncomputable section WrapFile0958
open Set Filter Metric Module
open scoped Topology
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Dirichlet

variable {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tendstoUniformlyOn_nat_add {X Y : Type*} [PseudoMetricSpace Y]
    {u : ℕ → X → Y} {f : X → Y} {S : Set X}
    (h : TendstoUniformlyOn u f atTop S) (N : ℕ) :
    TendstoUniformlyOn (fun j ↦ u (N+j)) f atTop S := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp h ε hε)
  exact eventually_atTop.2 ⟨M,fun j hj ↦ hM (N+j) (by omega)⟩

omit [ProperSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_tendstoUniformlyOn_sublevel
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u : ℕ → E → F) (f : E → F)
    (hu : ∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (u j)) (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    (hc : TendstoUniformlyOn u f atTop (OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b K r)) :
    TendstoUniformlyOn u f atTop {x | r x ≤ 0} := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc ε hε] with j hj
  intro x hx
  have h := hj (OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x)
    (OAI.Analysis.PDE.Dirichlet.latticeRepresentative_mem_sublevelCell e b hr hbounded hx)
  rwa [hf.representative,(hu j).representative] at h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_global_bound_holder_of_compact_bounds
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hK : IsCompact K) (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u : ℕ → E → F) (hu : ∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (u j))
    {α : ℝ} (hα : 0 ≤ α)
    (hb : ∀ S : Set E, IsCompact S → ∃ C : ℝ, 0 < C ∧
      (∀ j x, x ∈ S → ‖u j x‖ ≤ C) ∧
      (∀ j x, x ∈ S → ∀ y, y ∈ S → ‖u j x-u j y‖ ≤ C*dist x y^α)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ j x, r x ≤ 0 → ‖u j x‖ ≤ C) ∧
      (∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 → ‖u j x-u j y‖ ≤ C*dist x y^α) := by
  let S := OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b K r
  have hS : IsCompact S := OAI.Analysis.PDE.Dirichlet.isCompact_latticeSublevelCell e b hK hr
  obtain ⟨C,hC,hCB,hCH⟩ := hb (cthickening 1 S) hS.cthickening
  have hsub : S ⊆ cthickening 1 S := by
    intro x hx
    exact ((closedBall_subset_cthickening_singleton x 1).trans
      (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr hx))) (by simp)
  have hB j x (hx : r x ≤ 0) : ‖u j x‖ ≤ C := by
    rw [← (hu j).representative x]
    exact hCB j _ (hsub (OAI.Analysis.PDE.Dirichlet.latticeRepresentative_mem_sublevelCell e b hrp hbounded hx))
  have hH := OAI.Analysis.PDE.Dirichlet.lattice_holder_of_thickened_cell e b hrp hbounded u hu hα hC.le hC.le hB
    (fun j x hx y hy ↦ hCH j x hx.1 y hy.1)
  refine ⟨C+2*C,by positivity,?_,hH⟩
  intro j x hx
  exact (hB j x hx).trans (by linarith)

end OAI.Analysis.Calculus.Coefficients
end
end WrapFile0958

noncomputable section WrapFile0960
open Set Filter Module Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smooth_jet_compact_holder_bound
    (f : E → F) (hf : ContDiff ℝ 1 f) {K : Set E} (hK : IsCompact K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ (∀ x ∈ K, ‖f x‖ ≤ C) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖f x-f y‖ ≤ C*dist x y^α := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  have hsub : K ⊆ closedBall (0 : E) R := by
    intro x hx
    simpa only [mem_closedBall,dist_zero_right,id_eq] using hR x hx
  obtain ⟨L,hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : E) R) (isCompact_closedBall (0 : E) R)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  let U := max M 0
  have hU : 0 ≤ U := le_max_right _ _
  have hU' x (hx : x ∈ K) : ‖f x‖ ≤ U := (hM x hx).trans (le_max_left _ _)
  refine ⟨(L : ℝ)+2*U+1,by positivity,?_,?_⟩
  · intro x hx
    exact (hU' x hx).trans (by nlinarith [L.coe_nonneg])
  · intro x hx y hy
    by_cases hd : dist x y ≤ 1
    · have hp := Real.self_le_rpow_of_le_one dist_nonneg hd hα1
      have hxy : ‖f x-f y‖ ≤ (L : ℝ)*dist x y := by
        simpa only [dist_eq_norm] using hL.dist_le_mul x (hsub hx) y (hsub hy)
      exact hxy.trans ((mul_le_mul_of_nonneg_left hp L.coe_nonneg).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg dist_nonneg α)))
    · have hp : 1 ≤ dist x y^α := Real.one_le_rpow (le_of_not_ge hd) hα
      have hb : ‖f x-f y‖ ≤ 2*U := (norm_sub_le _ _).trans (by linarith [hU' x hx,hU' y hy])
      calc
        _ ≤ 2*U := hb
        _ ≤ 2*U*(dist x y)^α := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [L.coe_nonneg]) (Real.rpow_nonneg dist_nonneg α)

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_smooth_jet_holder_bound
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f : E → F) (hf : ContDiff ℝ 1 f) (hfp : LatticePeriodic e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ (∀ x, r x ≤ 0 → ‖f x‖ ≤ C) ∧
      ∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 → ‖f x-f y‖ ≤ C*dist x y^α := by
  obtain ⟨C,hC,hCB,hCH⟩ := OAI.Analysis.Calculus.Coefficients.periodic_global_bound_holder_of_compact_bounds
    e b hK hr hrp hbounded (fun _ : ℕ ↦ f) (fun _ ↦ hfp) hα (by
      intro S hS
      obtain ⟨M,hM,hMB,hMH⟩ := smooth_jet_compact_holder_bound f hf hS hα hα1
      exact ⟨M,hM,fun _ ↦ hMB,fun _ ↦ hMH⟩)
  exact ⟨C,hC,hCB 0,hCH 0⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0960

noncomputable section WrapFile0969
open Set Module
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

open OAI.Analysis.PDE.Dirichlet

variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}

omit [Fintype ι] [NormedSpace ℝ F] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticePeriodic_boundary_field
    (hΩK : Ω ⊆ K) (hKΩ : K ⊆ closure Ω)
    (hΩper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x ↦ x ∈ K))
    {f : E → F} (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f) (g : K →ᵇ F)
    (heq : EqOn (boundedZeroExtension g) f Ω) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension g) := by
  intro x l
  let t : E := e.symm ((l : P), 0)
  have hKmap : MapsTo (fun y : E ↦ t + y) K K := by
    intro y hy
    have h := hKper y l
    rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq] at h
    exact h.mpr hy
  have hΩmap : MapsTo (fun y : E ↦ t + y) Ω Ω := by
    intro y hy
    have h := hΩper y l
    rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq] at h
    exact h.mpr hy
  have hi : EqOn (fun y : E ↦ boundedZeroExtension g (t + y))
      (boundedZeroExtension g) Ω := by
    intro y hy
    calc
      boundedZeroExtension g (t + y) = f (t + y) := heq (hΩmap hy)
      _ = f y := by simpa only [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq] using hf y l
      _ = boundedZeroExtension g y := (heq hy).symm
  have hc : ContinuousOn (fun y : E ↦ boundedZeroExtension g (t + y)) K :=
    (continuousOn_boundedZeroExtension g).comp
      (continuous_const.add continuous_id).continuousOn hKmap
  have hk := hi.of_subset_closure hc (continuousOn_boundedZeroExtension g) hΩK hKΩ
  rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq]
  by_cases hx : x ∈ K
  · exact hk hx
  · have htx : t + x ∉ K := by
      have h := hKper x l
      rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq] at h
      exact fun ht ↦ hx (h.mp ht)
    change boundedZeroExtension g (t + x) = boundedZeroExtension g x
    simp [boundedZeroExtension, OAI.Analysis.PDE.Dirichlet.zeroExtend, hx, htx]

namespace C2Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicFirstNormedGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicFirstNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicSecondNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicSecondNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticePeriodic_secondDerivative (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x ↦ x ∈ K))
    (u : C2Holder (F := F) hΩK α)
    (hu : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension (C2Holder.value u))) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b
      (boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative u)) := by
  apply latticePeriodic_boundary_field hΩK hKΩ hΩper hKper hu.fderiv.fderiv
  intro x hx
  rw [boundedZeroExtension_apply _ (hΩK hx)]
  exact (C2Holder.genuine_derivatives hΩ u hx).2.symm

end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end WrapFile0969

noncomputable section WrapFile1631
open Set Module Filter Metric
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cauchySeq_bcf_of_lattice_cell {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u : ℕ → ({x | r x ≤ 0} →ᵇ F))
    (huper : ∀ n, LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (u n)))
    (hu : UniformCauchySeqOn (fun n ↦ OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (u n)) atTop
      (latticeSublevelCell e lat K r)) : CauchySeq u := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, ?_⟩
  intro m hm n hn
  apply lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [dist_eq_norm]
  apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
  intro x
  let y := latticeRepresentative e lat x
  have hy : y ∈ latticeSublevelCell e lat K r :=
    latticeRepresentative_mem_sublevelCell e lat hr hbounded x.property
  have hmrep := (huper m).representative x
  have hnrep := (huper n).representative x
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ x.property] at hmrep hnrep
  have hsmall := hN m hm n hn y hy
  change dist (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (u m) (latticeRepresentative e lat x))
    (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (u n) (latticeRepresentative e lat x)) < ε / 2 at hsmall
  rw [hmrep, hnrep, dist_eq_norm] at hsmall
  exact hsmall.le

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1631

noncomputable section WrapFile1005
open Set Module
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

open OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_C2Holder {E F J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) {α N : ℝ}
    (hα : 0 ≤ α) (hN : 0 ≤ N) (f : J → E → F)
    (hf : ∀ i, ContDiff ℝ 2 (f i))
    (h₀ : ∀ i x, x ∈ K → ‖f i x‖ ≤ N)
    (h₁ : ∀ i x, x ∈ K → ‖fderiv ℝ (f i) x‖ ≤ N)
    (h₂ : ∀ i x, x ∈ K → ‖fderiv ℝ (fderiv ℝ (f i)) x‖ ≤ N)
    (hh : ∀ i x, x ∈ K → ∀ y, y ∈ K →
      ‖fderiv ℝ (fderiv ℝ (f i)) x - fderiv ℝ (fderiv ℝ (f i)) y‖ ≤ N * (dist x y) ^ α) :
    ∃ Φ : J → C2Holder (F := F) hΩK α, ∀ i, ‖Φ i‖ ≤ N ∧
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ i) x = f i x) ∧
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (Φ i) x = fderiv ℝ (f i) x) ∧
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Φ i) x = fderiv ℝ (fderiv ℝ (f i)) x) := by
  let Φ := fun i ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.ofContDiff hΩ hΩK hα (f i) (hf i) (h₀ i) (h₁ i) (h₂ i) (hh i)
  refine ⟨Φ, fun i ↦ ⟨?_, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  apply OAI.Analysis.Normed.Function.Holder.C2Holder.norm_le_of_bounds hα hN
  · intro x; exact h₀ i x x.property
  · intro x; exact h₁ i x x.property
  · intro x; exact h₂ i x x.property
  · intro x y; exact hh i x x.property y y.property

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticePeriodic_of_value_eq {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    (hK : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x ↦ x ∈ K))
    (u : C2Holder (F := F) hΩK α) (f : E → F)
    (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f) (hu : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value u x = f x) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value u)) := by
  intro x l
  let y := e.symm ((e x).1 + (l : P), (e x).2)
  have hy : y ∈ K ↔ x ∈ K := Iff.of_eq (hK x l)
  by_cases hx : x ∈ K
  · change boundedZeroExtension _ y = boundedZeroExtension _ x
    rw [boundedZeroExtension_apply _ (hy.mpr hx), boundedZeroExtension_apply _ hx, hu, hu]
    exact hf x l
  · have hy' : y ∉ K := fun h ↦ hx (hy.mp h)
    change boundedZeroExtension _ y = boundedZeroExtension _ x
    simp only [boundedZeroExtension, OAI.Analysis.PDE.Dirichlet.zeroExtend, dite_eq_right hx, dite_eq_right hy']

end OAI.Analysis.Normed.Function.Holder
end
end WrapFile1005

noncomputable section WrapFile1632
open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticePeriodic_bcf_of_eq {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {S : Set E}
    (hS : LatticePeriodic e lat (fun x ↦ x ∈ S)) (u : S →ᵇ F) (f : E → F)
    (hf : LatticePeriodic e lat f) (hu : ∀ x : S, u x = f x) :
    LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension u) := by
  intro x l
  let y := e.symm ((e x).1 + (l : P), (e x).2)
  have hy : y ∈ S ↔ x ∈ S := Iff.of_eq (hS x l)
  by_cases hx : x ∈ S
  · change OAI.Analysis.Normed.Function.Holder.boundedZeroExtension u y = OAI.Analysis.Normed.Function.Holder.boundedZeroExtension u x
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ (hy.mpr hx), OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ hx, hu, hu]
    exact hf x l
  · have hy' : y ∉ S := fun h ↦ hx (hy.mp h)
    change OAI.Analysis.Normed.Function.Holder.boundedZeroExtension u y = OAI.Analysis.Normed.Function.Holder.boundedZeroExtension u x
    simp only [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension, zeroExtend, dite_eq_right hx, dite_eq_right hy']

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cauchySeq_bcf_of_lattice_uniform_limit {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u : ℕ → ({x | r x ≤ 0} →ᵇ F)) (f : ℕ → E → F)
    (hf : ∀ n, LatticePeriodic e lat (f n))
    (hu : ∀ n (x : {x | r x ≤ 0}), u n x = f n x)
    (v : latticeSublevelCell e lat K r → F)
    (hlim : TendstoUniformly (fun n (x : latticeSublevelCell e lat K r) ↦ f n x) v atTop) :
    CauchySeq u := by
  apply cauchySeq_bcf_of_lattice_cell e lat hr hbounded u
    (fun n ↦ latticePeriodic_bcf_of_eq (hr.comp (fun t ↦ t ≤ 0)) (u n) (f n) (hf n) (hu n))
  have hl : TendstoUniformly
      (fun n (x : latticeSublevelCell e lat K r) ↦ OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (u n) x) v atTop := by
    convert hlim using 1
    funext n x
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ x.property.2, hu]
  exact (uniform_limit_zeroExtend hl).uniformCauchySeqOn

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1632

noncomputable section WrapFile1006
open Set Module
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E P V ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance jetFirstNormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance jetFirstNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance jetSecondNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance jetSecondNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_C2Holder_jet
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (u : E → ℝ) (hu : ContDiff ℝ 3 u) (hup : LatticePeriodic e b u)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ∃ C : ℝ, 0 < C ∧ ‖v‖ ≤ C ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value v x = u x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative v x = fderiv ℝ u x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v x = fderiv ℝ (fderiv ℝ u) x) ∧
      LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)) := by
  have hD : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hD₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) := hD.fderiv_right (by norm_num)
  obtain ⟨M₀,hM₀,hm₀⟩ := exists_lattice_norm_bound e b hK hr hrp hbounded hu.continuous.continuousOn hup
  obtain ⟨M₁,hM₁,hm₁⟩ := exists_lattice_norm_bound e b hK hr hrp hbounded hD.continuous.continuousOn hup.fderiv
  obtain ⟨M₂,hM₂,hm₂,hh⟩ := periodic_smooth_jet_holder_bound e b hK hr hrp hbounded
    (fderiv ℝ (fderiv ℝ u)) hD₂ hup.fderiv.fderiv hα hα1
  let v := OAI.Analysis.Normed.Function.Holder.C2Holder.ofContDiff (isOpen_lt hr continuous_const) hΩD hα u
    (hu.of_le (by norm_num)) hm₀ hm₁ hm₂ hh
  have hv (x : {x | r x ≤ 0}) : OAI.Analysis.Normed.Function.Holder.C2Holder.value v x = u x := rfl
  refine ⟨v,M₀+M₁+M₂,by positivity,?_,hv,fun _ ↦ rfl,fun _ ↦ rfl,?_⟩
  · apply OAI.Analysis.Normed.Function.Holder.C2Holder.norm_le_of_bounds hα (by positivity)
    · intro x
      exact (hm₀ x x.property).trans (by linarith)
    · intro x
      exact (hm₁ x x.property).trans (by linarith)
    · intro x
      exact (hm₂ x x.property).trans (by linarith)
    · intro x y
      exact (hh x x.property y y.property).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α))
  · exact OAI.Analysis.Normed.Function.Holder.latticePeriodic_of_value_eq (hrp.comp (fun t ↦ t ≤ 0)) v u hup hv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_dirichlet_C2Holder_jet
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (u : E → ℝ) (hu : ContDiff ℝ 3 u) (hup : LatticePeriodic e b u)
    (hu0 : ∀ x, r x = 0 → u x = 0)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ∃ C : ℝ, 0 < C ∧ ‖v‖ ≤ C ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value v x = u x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative v x = fderiv ℝ u x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v x = fderiv ℝ (fderiv ℝ u) x) ∧
      v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e b := by
  obtain ⟨v,C,hC,hv,hv₀,hv₁,hv₂,hvp⟩ := exists_periodic_C2Holder_jet e b hK hr hrp hbounded
    (hΩD := hΩD) u hu hup hα hα1
  refine ⟨v,C,hC,hv,hv₀,hv₁,hv₂,?_,hvp⟩
  intro x hx
  rw [hv₀]
  exact hu0 x (le_antisymm x.property (not_lt.mp hx))

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1006

noncomputable section WrapFile1651
open Set Filter MeasureTheory Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

omit [Fintype ι] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_isometric_periodic_smooth_holder_approximation {m : ℕ}
    (L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set E} [Nonempty K] (hK : LatticePeriodic e b (fun x ↦ x ∈ K))
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (f : OAI.Analysis.Normed.Function.Holder.HolderMap K ℝ α)
    (hf : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value f))) :
    ∃ F : ℕ → E → ℝ,
      (∀ j, ContDiff ℝ ∞ (F j)) ∧ (∀ j, LatticePeriodic e b (F j)) ∧
      (∀ j x, |F j x| ≤ ‖f‖) ∧
      (∀ j x y, |F j x - F j y| ≤ ‖f‖ * dist x y ^ α) ∧
      TendstoUniformly (fun j (y : K) ↦ F j y) (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) atTop := by
  obtain ⟨g, hgn, hgp, hgf⟩ := OAI.Analysis.Normed.Function.Holder.exists_periodic_scalar_holder_extension e b hK hα hα1 f hf
  let g' : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ OAI.Analysis.Normed.Function.Holder.HolderMap.value g (L.symm y)
  let e' : EuclideanSpace ℝ (Fin m) ≃L[ℝ] P × V :=
    L.symm.toContinuousLinearEquiv.trans e
  have hgc : Continuous g' := (OAI.Analysis.Normed.Function.Holder.HolderMap.value g).continuous.comp L.symm.continuous
  have hgB (x) : |g' x| ≤ ‖f‖ := by
    have h : |g' x| ≤ ‖g‖ := by
      simpa only [g', Real.norm_eq_abs] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le g (L.symm x)
    exact h.trans hgn
  have hgH (x y) : |g' x - g' y| ≤ ‖f‖ * ‖x - y‖ ^ α := by
    have h := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le g (L.symm x) (L.symm y)
    rw [Real.norm_eq_abs, L.symm.isometry.dist_eq, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right hgn (Real.rpow_nonneg (norm_nonneg _) _))
  have hgp' : LatticePeriodic e' b g' := by
    intro x l
    simpa [e', g'] using hgp (L.symm x) l
  let G : ℕ → EuclideanSpace ℝ (Fin m) → ℝ := fun j ↦ OAI.Analysis.PDE.Schauder.smoothData (OAI.Analysis.PDE.Schauder.standardMollifier m j) g'
  let F : ℕ → E → ℝ := fun j x ↦ G j (L x)
  have hFp (j) : LatticePeriodic e b (F j) := by
    intro x l
    have h := smoothData_latticePeriodic e' b (OAI.Analysis.PDE.Schauder.standardMollifier m j) g' hgp' (L x) l
    simpa [e', F, G] using h
  refine ⟨F, fun j ↦ (OAI.Analysis.PDE.Schauder.contDiff_smoothData _ _ hgc).comp L.contDiff, hFp,
    fun j x ↦ smoothData_uniform_bound _ _ hgB (L x), ?_, ?_⟩
  · intro j x y
    have h := OAI.Analysis.PDE.Schauder.smoothData_holder (OAI.Analysis.PDE.Schauder.standardMollifier m j) g' hgc hgH (L x) (L y)
    simpa only [F, G, ← dist_eq_norm, L.isometry.dist_eq] using h
  · have ht := smoothData_tendstoUniformly g' hgc (norm_nonneg f) hα hgH
    have hs := ht.comp (fun y : K ↦ L y)
    simpa only [F, G, g', Function.comp_def, L.symm_apply_apply, hgf] using hs

omit [Fintype ι] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_fourSlot_periodic_smooth_holder_approximation {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set (CoordinateSpace n 4)} [Nonempty K]
    (hK : LatticePeriodic e b (fun x ↦ x ∈ K))
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (f : OAI.Analysis.Normed.Function.Holder.HolderMap K ℝ α)
    (hf : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value f))) :
    ∃ F : ℕ → CoordinateSpace n 4 → ℝ,
      (∀ j, ContDiff ℝ ∞ (F j)) ∧ (∀ j, LatticePeriodic e b (F j)) ∧
      (∀ j x, |F j x| ≤ ‖f‖) ∧
      (∀ j x y, |F j x - F j y| ≤ ‖f‖ * dist x y ^ α) ∧
      TendstoUniformly (fun j (y : K) ↦ F j y) (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) atTop :=
  exists_isometric_periodic_smooth_holder_approximation (flattenFourSlots n) e b hK hα hα1 f hf

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1651

noncomputable section WrapFile0961
open Set Module
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_holder_field
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f : E → F) (hf : ContDiff ℝ 1 f) (hfp : LatticePeriodic e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α,
      ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = f x := by
  obtain ⟨C, _, hn, hh⟩ := periodic_smooth_jet_holder_bound e b hK hr hrp hbounded f hf hfp hα hα1
  let f₀ : {x | r x ≤ 0} →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f x) (hf.continuous.comp continuous_subtype_val) C (fun x => hn x x.property)
  have hholder : ∀ x y, ‖f₀ x-f₀ y‖ ≤ C*dist x y^α :=
    fun x y => hh x x.property y y.property
  exact ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα f₀ hholder, fun _ => rfl⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicThirdFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicThirdFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicThirdSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicThirdSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicThirdThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicThirdThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_third_derivative_field
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u : E → ℝ) (hu : ContDiff ℝ 4 u) (hup : LatticePeriodic e b u)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x := by
  have h₁ : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) := h₂.fderiv_right (by norm_num)
  exact exists_periodic_holder_field e b hK hr hrp hbounded _ h₃
    hup.fderiv.fderiv.fderiv hα hα1

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0961

noncomputable section WrapFile0986
open Set Module
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {α : ℝ} {r : E → ℝ}

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holder_value_eq_of_periodic
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
    (hT : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value T)))
    (x y : {x | r x ≤ 0}) (l : Submodule.span ℤ (Set.range b))
    (hy : (y : E) = e.symm ((e (x:E)).1+(l:P),(e (x:E)).2)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value T y = OAI.Analysis.Normed.Function.Holder.HolderMap.value T x := by
  have h := hT x l
  rw [← hy,OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ y.property,OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ x.property] at h
  exact h

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holder_periodic_of_value_eq
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
    (hT : ∀ (x y : {x | r x ≤ 0}) (l : Submodule.span ℤ (Set.range b)),
      (y : E) = e.symm ((e (x:E)).1+(l:P),(e (x:E)).2) →
      OAI.Analysis.Normed.Function.Holder.HolderMap.value T y = OAI.Analysis.Normed.Function.Holder.HolderMap.value T x) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value T)) := by
  intro x l
  by_cases hx : r x ≤ 0
  · have hy : r (e.symm ((e x).1+(l:P),(e x).2)) ≤ 0 := by rw [hr x l]; exact hx
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.HolderMap.value T)
      (show e.symm ((e x).1+(l:P),(e x).2) ∈ {x | r x ≤ 0} from hy),
      OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.HolderMap.value T) (show x ∈ {x | r x ≤ 0} from hx)]
    exact hT ⟨x,hx⟩ ⟨_,hy⟩ l rfl
  · have hy : ¬ r (e.symm ((e x).1+(l:P),(e x).2)) ≤ 0 := by rw [hr x l]; exact hx
    simp only [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension,OAI.Analysis.PDE.Dirichlet.zeroExtend,Set.mem_ofPred_eq,dite_eq_right hx,dite_eq_right hy]

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holder_periodic_of_actual
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α) (f : E → F) (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    (hT : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = f x) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value T)) := by
  apply holder_periodic_of_value_eq e b hr T
  intro x y l hy
  rw [hT,hT,hy]
  exact hf x l

end OAI.Analysis.PDE.Schauder
end
end WrapFile0986

noncomputable section WrapFile1644
noncomputable section
open Set Module
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

open OAI.Analysis.PDE.Dirichlet

variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance gradientPeriodFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance gradientPeriodFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticePeriodic_firstDerivative (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => x ∈ Ω))
    (hKper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => x ∈ K))
    (u : C2Holder (F := F) hΩK α)
    (hu : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension (C2Holder.value u))) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension (C2Holder.firstDerivative u)) := by
  apply latticePeriodic_boundary_field hΩK hKΩ hΩper hKper hu.fderiv
  intro x hx
  rw [boundedZeroExtension_apply _ (hΩK hx)]
  exact (C2Holder.genuine_derivatives hΩ u hx).1.symm

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end WrapFile1644

noncomputable section WrapFile0962
open Set Metric Module
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_holder_control_ball
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ (f : E → F) (T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α) (M : ℝ),
      0 ≤ M → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f →
      (∀ x ∈ closedBall 0 R, DifferentiableAt ℝ f x) →
      (∀ x ∈ closedBall 0 R, ‖f x‖ ≤ M) →
      (∀ x ∈ closedBall 0 R, ‖fderiv ℝ f x‖ ≤ M) →
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = f x) → ‖T‖ ≤ 4 * M := by
  let S := OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b K r
  have hS : IsCompact S := OAI.Analysis.PDE.Dirichlet.isCompact_latticeSublevelCell e b hK hr
  obtain ⟨R₀,hR₀⟩ := hS.cthickening.exists_bound_of_continuousOn
    (f := fun x : E => x) continuous_id.continuousOn
  let R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hball : cthickening 1 S ⊆ closedBall 0 R := by
    intro x hx
    simpa only [mem_closedBall,dist_zero_right] using (hR₀ x hx).trans (le_max_left R₀ 1)
  have hsub : S ⊆ cthickening 1 S := by
    intro x hx
    exact ((closedBall_subset_cthickening_singleton x 1).trans
      (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr hx))) (by simp)
  refine ⟨R,hR,?_⟩
  intro f T M hM hp hd hf hD hT
  have hnorm (x) (hx : r x ≤ 0) : ‖f x‖ ≤ M := by
    rw [← hp.representative x]
    exact hf _ (hball (hsub (OAI.Analysis.PDE.Dirichlet.latticeRepresentative_mem_sublevelCell e b hrp hbounded hx)))
  have hlocal : ∀ x ∈ cthickening 1 S, ∀ y ∈ cthickening 1 S,
      ‖f x-f y‖ ≤ (2*M)*dist x y^α := by
    intro x hx y hy
    by_cases hxy : dist x y ≤ 1
    · have h := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
        hd hD (hball hy) (hball hx)
      have hm : ‖f x-f y‖ ≤ M*dist x y := by simpa only [dist_eq_norm] using h
      have hpw := Real.self_le_rpow_of_le_one dist_nonneg hxy hα1
      exact hm.trans ((mul_le_mul_of_nonneg_left hpw hM).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α)))
    · have hpw : 1 ≤ dist x y^α := Real.one_le_rpow (le_of_not_ge hxy) hα
      have hn : ‖f x-f y‖ ≤ 2*M := (norm_sub_le _ _).trans
        (by linarith [hf x (hball hx),hf y (hball hy)])
      exact hn.trans (le_mul_of_one_le_right (by positivity) hpw)
  have hholder := OAI.Analysis.PDE.Dirichlet.lattice_holder_of_thickened_cell e b hrp hbounded
    (fun _ : Unit => f) (fun _ => hp) hα (by positivity : 0 ≤ 2*M) hM
    (fun _ => hnorm) (fun _ x hx y hy => hlocal x hx.1 y hy.1)
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (by positivity : 0 ≤ 4*M)
  · intro x
    rw [hT]
    exact (hnorm x x.property).trans (by linarith)
  · intro x y
    rw [hT,hT]
    simpa only [show 2*M+2*M = 4*M by ring,Subtype.dist_eq] using
      hholder () x x.property y y.property

end OAI.Analysis.PDE.Schauder
end
end WrapFile0962

noncomputable section WrapFile0963
open Set Filter Metric Module
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

variable {E P V F I A : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I]
  [TopologicalSpace A]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def compactParameterCurry {S : Set E} (f : A → E → F)
    (hf : Continuous (fun z : A × E => f z.1 z.2)) (a : A) : C(S,F) :=
  ⟨fun x => f a x, hf.comp (continuous_const.prodMk continuous_subtype_val)⟩

omit [NormedSpace ℝ E] [ProperSpace E] [NormedSpace ℝ F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_compactParameterCurry {S : Set E} [CompactSpace S]
    (f : A → E → F) (hf : Continuous (fun z : A × E => f z.1 z.2)) :
    Continuous (compactParameterCurry (S := S) f hf) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_periodic_holder_family
    (e : E ≃L[ℝ] P × V) (b : Basis I ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (f : A → E → F) (T : A → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
    (hf : Continuous (fun z : A × E => f z.1 z.2))
    (hD : Continuous (fun z : A × E => fderiv ℝ (f z.1) z.2))
    (hd : ∀ a x, DifferentiableAt ℝ (f a) x)
    (hp : ∀ a, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (f a))
    (hT : ∀ a x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T a) x = f a x) : Continuous T := by
  obtain ⟨R,hR,hcontrol⟩ := exists_periodic_holder_control_ball
    (F := F) e b hK hr hrp hbounded hα hα1
  let S := closedBall (0 : E) R
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) R)
  let c := compactParameterCurry (S := S) f hf
  let d := compactParameterCurry (S := S) (fun a x => fderiv ℝ (f a) x) hD
  have hc : Continuous c := continuous_compactParameterCurry f hf
  have hdc : Continuous d := continuous_compactParameterCurry _ hD
  apply continuous_iff_continuousAt.mpr
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hce : ∀ᶠ t in 𝓝 a, dist (c t) (c a) < ε/8 :=
    (Metric.tendsto_nhds.mp (hc.continuousAt (x := a))) (ε/8) (by positivity)
  have hde : ∀ᶠ t in 𝓝 a, dist (d t) (d a) < ε/8 :=
    (Metric.tendsto_nhds.mp (hdc.continuousAt (x := a))) (ε/8) (by positivity)
  filter_upwards [hce,hde] with t ht hdt
  have hB x (hx : x ∈ S) : ‖f t x-f a x‖ ≤ ε/8 := by
    have h := ContinuousMap.norm_coe_le_norm (c t-c a) ⟨x,hx⟩
    exact h.trans (le_of_lt (by simpa only [dist_eq_norm] using ht))
  have hDB x (hx : x ∈ S) : ‖fderiv ℝ (f t) x-fderiv ℝ (f a) x‖ ≤ ε/8 := by
    have h := ContinuousMap.norm_coe_le_norm (d t-d a) ⟨x,hx⟩
    exact h.trans (le_of_lt (by simpa only [dist_eq_norm] using hdt))
  have hnorm := hcontrol (fun x => f t x-f a x) (T t-T a) (ε/8) (by positivity)
    (fun x l => by dsimp only; rw [hp t x l,hp a x l])
    (fun x _ => (hd t x).sub (hd a x)) hB
    (fun x hx => by
      have he : fderiv ℝ (fun x => f t x-f a x) x =
          fderiv ℝ (f t) x-fderiv ℝ (f a) x := by
        simpa only [Pi.sub_apply] using! fderiv_sub (hd t x) (hd a x)
      rw [he]
      exact hDB x hx)
    (fun x => by change OAI.Analysis.Normed.Function.Holder.HolderMap.value (T t) x-OAI.Analysis.Normed.Function.Holder.HolderMap.value (T a) x = _; rw [hT,hT])
  rw [dist_eq_norm]
  exact hnorm.trans_lt (by linarith)

end OAI.Analysis.PDE.Schauder
end
end WrapFile0963

noncomputable section WrapFile1853
open Set Module Filter
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticePeriodic_restriction_zeroExtension
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set E}
    (hK : LatticePeriodic e lat (fun x ↦ x ∈ K))
    (f : E → ℝ) (hf : LatticePeriodic e lat f) (g : K →ᵇ ℝ)
    (hg : ∀ x : K, g x = f x) : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension g) := by
  intro x l
  have hm := Iff.of_eq (hK x l)
  by_cases hx : x ∈ K
  · rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply g (hm.mpr hx), OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply g hx, hg, hg]
    exact hf x l
  · have hy := mt hm.mp hx
    simp only [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension, zeroExtend, dite_eq_right hx, dite_eq_right hy]

omit [Fintype ι] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_bounded_smooth_latticeHolder_approximation {m : ℕ}
    (L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set E} [Nonempty K] (hK : LatticePeriodic e lat (fun x ↦ x ∈ K))
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := K) (α := α) e lat) :
    ∃ (F : ℕ → E → ℝ) (φ : ℕ → OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := K) (α := α) e lat),
      (∀ j, ContDiff ℝ ∞ (F j)) ∧ (∀ j, LatticePeriodic e lat (F j)) ∧
      (∀ j, ‖φ j‖ ≤ ‖f‖) ∧
      (∀ j (x : K), OAI.Analysis.Normed.Function.Holder.HolderMap.value (φ j).val x = F j x) ∧
      TendstoUniformly (fun j ↦ OAI.Analysis.Normed.Function.Holder.HolderMap.value (φ j).val) (OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val) atTop := by
  obtain ⟨F, hFs, hFp, hFB, hFH, hFlim⟩ :=
    exists_isometric_periodic_smooth_holder_approximation L e lat hK hα hα1 f.val f.property
  let G (j : ℕ) : K →ᵇ ℝ := OAI.Analysis.Normed.Function.Holder.boundedRestriction (F j) (hFs j).continuous.continuousOn ‖f.val‖
    (fun x _ ↦ by simpa only [Real.norm_eq_abs] using hFB j x)
  have hGH (j : ℕ) (x y : K) : ‖G j x - G j y‖ ≤ ‖f.val‖ * dist x y ^ α := by
    change ‖F j x - F j y‖ ≤ ‖f.val‖ * dist (x : E) (y : E) ^ α
    simpa only [Real.norm_eq_abs] using hFH j x y
  let φ₀ (j : ℕ) : OAI.Analysis.Normed.Function.Holder.HolderMap K ℝ α := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα.le (G j) (hGH j)
  have hφper (j : ℕ) : φ₀ j ∈ OAI.Analysis.Normed.Function.Holder.latticeHolder e lat :=
    latticePeriodic_restriction_zeroExtension e lat hK (F j) (hFp j) (G j) (fun _ ↦ rfl)
  let φ (j : ℕ) : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := K) (α := α) e lat := ⟨φ₀ j, hφper j⟩
  refine ⟨F, φ, hFs, hFp, ?_, fun _ _ ↦ rfl, hFlim⟩
  intro j
  change ‖φ₀ j‖ ≤ ‖f.val‖
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα.le (norm_nonneg f.val)
  · intro x
    change ‖F j x‖ ≤ ‖f.val‖
    simpa only [Real.norm_eq_abs] using hFB j x
  · exact hGH j

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1853
