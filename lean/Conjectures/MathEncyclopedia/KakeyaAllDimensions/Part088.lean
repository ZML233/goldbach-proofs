import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part078
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part081
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part082
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part084

noncomputable section WrapFile1698
open Set Filter Module
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_equality_on_regular_closed_sublevel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r f g : E → ℝ} (hr : ContDiff ℝ 1 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ x, r x < 0 → f x = g x) :
    ∀ x, r x ≤ 0 → f x = g x := by
  have hcl := OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular r hr hreg
  intro x hx
  have hxcl : x ∈ closure ({x | r x < 0} : Set E) := by
    rw [hcl]
    exact hx
  exact closure_minimal (s := {x | r x < 0})
    (t := {x | f x = g x}) heq (isClosed_eq hf hg) hxcl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreLinearization_on_closed_sublevel {n : ℕ}
    {r ψ u F : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hu : ContDiff ℝ 2 u) (hF : Continuous F)
    (heq : ∀ x, r x < 0 → mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u x = F x) :
    ∀ x, r x ≤ 0 → mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u x = F x := by
  have hp : Continuous (fun x : CoordinateSpace n 4 ↦
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x, quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)) :=
    (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hψ).prodMk
      (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hu)
  have hc : Continuous (mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u) :=
    (OAI.OLinearAlgebra.Moore.continuous_mooreDifferential n).comp
      (f := fun x : CoordinateSpace n 4 ↦
        (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x, quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)) hp
  exact continuous_equality_on_regular_closed_sublevel hr hreg hc hF heq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDet_on_closed_sublevel {n : ℕ}
    {r u F : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hu : ContDiff ℝ 2 u) (hF : Continuous F)
    (heq : ∀ x, r x < 0 → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) = F x) :
    ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) = F x :=
  continuous_equality_on_regular_closed_sublevel hr hreg (continuous_mooreHessian OAI.Analysis.Calculus.Quaternion.fourSlots hu) hF heq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreLinearization_C2Holder_on_closed_sublevel {n : ℕ}
    {r ψ u F : CoordinateSpace n 4 → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hu : ContDiff ℝ 2 u) (hF : Continuous F)
    (heq : ∀ x, r x < 0 → mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u x = F x)
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hv : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v x = fderiv ℝ (fderiv ℝ u) x) :
    ∀ x : {x | r x ≤ 0}, OAI.OLinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = F x := by
  intro x
  rw [quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots v u x (hv x)]
  exact mooreLinearization_on_closed_sublevel hr hreg hψ hu hF heq x x.property

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1698

noncomputable section WrapFile1699
open Set Module
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_moore_C2Holder_jet_of_solution
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r ψ u g : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 1 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hu : ContDiff ℝ 3 u)
    (hup : LatticePeriodic e lat u) (hu0 : ∀ x, r x = 0 → u x = 0)
    (hg : Continuous g)
    (hueq : ∀ x, r x < 0 → mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u x = g x)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α,
      v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧ ∃ C : ℝ, 0 < C ∧ ‖v‖ ≤ C ∧
        (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value v x = u x) ∧
        (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative v x = fderiv ℝ u x) ∧
        (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v x = fderiv ℝ (fderiv ℝ u) x) ∧
        (∀ x : {x | r x ≤ 0}, OAI.OLinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
          (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = g x) := by
  obtain ⟨v, C, hC, hvnorm, hv0, hv1, hv2, hv⟩ :=
    exists_periodic_dirichlet_C2Holder_jet e lat hK hr.continuous hrp hbounded
      (hΩD := hΩD) u hu hup hu0 hα hα1
  refine ⟨v, hv, C, hC, hvnorm, hv0, hv1, hv2, ?_⟩
  exact mooreLinearization_C2Holder_on_closed_sublevel hr hreg hψ
    (hu.of_le (by norm_num)) hg hueq v hv2

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1699

noncomputable section WrapFile1700
open Set Module
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  [Fintype ι]

omit [FiniteDimensional ℝ P] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_moore_dirichlet_C2Holder_solution
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r ψ g : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ ∞ ψ) (hψp : LatticePeriodic e lat ψ)
    (hpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (hg : ContDiff ℝ ∞ g) (hgp : LatticePeriodic e lat g)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u ∧ LatticePeriodic e lat u ∧
      (∀ x, r x = 0 → u x = 0) ∧
      ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α,
        v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧ ∃ C : ℝ, 0 < C ∧ ‖v‖ ≤ C ∧
          (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value v x = u x) ∧
          (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative v x = fderiv ℝ u x) ∧
          (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v x =
            fderiv ℝ (fderiv ℝ u) x) ∧
          (∀ x : {x | r x ≤ 0}, OAI.OLinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
            (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = g x) := by
  obtain ⟨u, hu, hup, hu0, hueq⟩ := exists_smooth_moore_dirichlet_solution
    hn e lat hK hr hrp hbounded hreg hψ hψp hpos hg hgp 3 (by norm_num)
  refine ⟨u, hu, hup, hu0, ?_⟩
  exact periodic_moore_C2Holder_jet_of_solution e lat hK (hr.of_le (by norm_num))
    hrp hbounded hreg (hψ.of_le (by norm_num)) hu hup hu0 hg.continuous hueq hα hα1

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1700

noncomputable section WrapFile1701
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughApproxFirstGroup : NormedAddCommGroup (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughApproxFirstSpace : NormedSpace ℝ (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughApproxSecondGroup : NormedAddCommGroup
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughApproxSecondSpace : NormedSpace ℝ
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def MooreDirichletSchauderEstimate
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ)
    (A : D → Matrix (Fin n) (Fin n) Q) (C : ℝ) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∀ F : CoordinateSpace n 4 → ℝ,
    (∀ x : D, |F x| ≤ B) →
    (∀ x y : D, |F x - F y| ≤ B * dist x y ^ α) →
    ∀ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α,
      v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat →
      (∀ x : D, OAI.OLinearAlgebra.Moore.mooreDifferential n (A x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = F x) →
      ‖v‖ ≤ C * B

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]

omit [FiniteDimensional ℝ P] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_rough_moore_solution_of_positive_smooth_approximants
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α C : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (ψ : ℕ → CoordinateSpace n 4 → ℝ)
    (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) (hψp : ∀ j, LatticePeriodic e lat (ψ j))
    (hpos : ∀ j x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (ψ j) x)).PosDef)
    (A₀ : {x | r x ≤ 0} → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x : {x | r x ≤ 0}, Tendsto
      (fun j ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (ψ j) x) atTop (𝓝 (A₀ x)))
    (hestimate : ∀ j, MooreDirichletSchauderEstimate e lat hΩD α
      (fun x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (ψ j) x) C)
    (f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat) :
    ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖v‖ ≤ C * ‖f‖ ∧
      v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      ∀ x, OAI.OLinearAlgebra.Moore.mooreDifferential n (A₀ x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x := by
  let : NeZero n := ⟨by omega⟩
  have hD : LatticePeriodic e lat (fun x ↦ x ∈ ({x | r x ≤ 0} : Set (CoordinateSpace n 4))) :=
    hrp.comp (fun t ↦ t ≤ 0)
  obtain ⟨F, hFs, hFp, hFB, hFH, hFlim⟩ :=
    exists_fourSlot_periodic_smooth_holder_approximation e lat hD hα hα1 f.val f.property
  have hsol (j : ℕ) := exists_smooth_moore_dirichlet_C2Holder_solution hn e lat hK
    hr hrp hbounded hreg (hψ j) (hψp j) (hpos j) (hFs j) (hFp j) (hΩD := hΩD) hα.le hα1
  choose u hu hup hu0 v hv B hB hvB hv0 hv1 hv2 heq using hsol
  have hvnorm (j : ℕ) : ‖v j‖ ≤ C * ‖f‖ := by
    exact hestimate j ‖f‖ (norm_nonneg f) (F j) (fun x ↦ hFB j x)
      (fun x y ↦ hFH j x y) (v j) (hv j) (heq j)
  exact exists_moore_dirichlet_solution_of_smooth_approximants e lat hK
    (hr.of_le (by norm_num)) hrp hbounded hreg hα (mul_nonneg hC (norm_nonneg f))
    (fun j x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (ψ j) x) A₀ hA F (OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val)
    (fun x ↦ hFlim.tendsto_at x) u (fun j ↦ (hu j).of_le (by norm_num)) hup v hvnorm hv
    hv0 hv1 hv2 heq

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1701

noncomputable section WrapFile1704
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughSupFirstGroup : NormedAddCommGroup (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughSupFirstSpace : NormedSpace ℝ (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughSupSecondGroup : NormedAddCommGroup
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughSupSecondSpace : NormedSpace ℝ
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def MooreDirichletSchauderSupEstimate
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ)
    (A : D → Matrix (Fin n) (Fin n) Q) (C : ℝ) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∀ F : CoordinateSpace n 4 → ℝ,
    (∀ x : D, |F x| ≤ B) →
    (∀ x y : D, |F x - F y| ≤ B * dist x y ^ α) →
    ∀ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α,
      v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat →
      ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u → LatticePeriodic e lat u →
      (∀ x, x ∈ D → x ∉ Ω → u x = 0) →
      (∀ x : D, OAI.Analysis.Normed.Function.Holder.C2Holder.value v x = u x) →
      (∀ x : D, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative v x = fderiv ℝ u x) →
      (∀ x : D, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x : D, OAI.OLinearAlgebra.Moore.mooreDifferential n (A x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = F x) →
      ‖v‖ ≤ C * (B + ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value v‖)

omit [Fintype ι] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_schauder_bound_of_C0
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r : CoordinateSpace n 4 → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α C B G : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    (hest : MooreDirichletSchauderSupEstimate e lat hΩD α (fun x ↦ A x) C)
    (hbound : ∀ u : CoordinateSpace n 4 → ℝ,
      ContDiff ℝ 2 u → LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x < 0 → |mooreLinearization A u x| ≤ G) →
      ∀ x, r x ≤ 0 → |u x| ≤ B * G)
    (F : CoordinateSpace n 4 → ℝ)
    (hF : ∀ x : {x | r x ≤ 0}, |F x| ≤ G)
    (hFH : ∀ x y : {x | r x ≤ 0}, |F x - F y| ≤ G * dist x y ^ α)
    (u : CoordinateSpace n 4 → ℝ) (hu : ContDiff ℝ 3 u)
    (hup : LatticePeriodic e lat u) (hu0 : ∀ x, r x = 0 → u x = 0)
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) (hv : v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat)
    (hv0 : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value v x = u x)
    (hv1 : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative v x = fderiv ℝ u x)
    (hv2 : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v x = fderiv ℝ (fderiv ℝ u) x)
    (heq : ∀ x : {x | r x ≤ 0}, OAI.OLinearAlgebra.Moore.mooreDifferential n (A x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = F x) :
    ‖v‖ ≤ (C * (1 + B)) * G := by
  have hLu (x : CoordinateSpace n 4) (hx : r x < 0) :
      |mooreLinearization A u x| ≤ G := by
    have hx' := heq ⟨x, hx.le⟩
    rw [quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots v u ⟨x, hx.le⟩
      (hv2 ⟨x, hx.le⟩)] at hx'
    change |OAI.OLinearAlgebra.Moore.mooreDifferential n (A x) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)| ≤ G
    rw [hx']
    exact hF ⟨x, hx.le⟩
  have hvB : ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value v‖ ≤ B * G :=
    (BoundedContinuousFunction.norm_le (mul_nonneg hB hG)).2 (fun x ↦ by
      simpa only [Real.norm_eq_abs, hv0] using
        hbound u (hu.of_le (by norm_num)) hup hu0 hLu x x.property)
  calc
    ‖v‖ ≤ C * (G + ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value v‖) := hest G hG F hF hFH v hv u hu hup
      (fun x hx hx' ↦ hu0 x (le_antisymm hx (not_lt.mp hx'))) hv0 hv1 hv2 heq
    _ ≤ C * (G + B * G) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hvB) hC
    _ = (C * (1 + B)) * G := by ring

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]

omit [FiniteDimensional ℝ P] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_rough_moore_solution_of_schauder_and_C0
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α C B : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (ψ : ℕ → CoordinateSpace n 4 → ℝ)
    (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) (hψp : ∀ j, LatticePeriodic e lat (ψ j))
    (hpos : ∀ j x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (ψ j) x)).PosDef)
    (A₀ : {x | r x ≤ 0} → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x : {x | r x ≤ 0}, Tendsto
      (fun j ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (ψ j) x) atTop (𝓝 (A₀ x)))
    (hestimate : ∀ j, MooreDirichletSchauderSupEstimate e lat hΩD α
      (fun x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (ψ j) x) C)
    (hbound : ∀ j G, 0 ≤ G → ∀ u : CoordinateSpace n 4 → ℝ,
      ContDiff ℝ 2 u → LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x < 0 → |mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (ψ j)) u x| ≤ G) →
      ∀ x, r x ≤ 0 → |u x| ≤ B * G)
    (f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat) :
    ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖v‖ ≤ (C * (1 + B)) * ‖f‖ ∧
      v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      ∀ x, OAI.OLinearAlgebra.Moore.mooreDifferential n (A₀ x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x := by
  let : NeZero n := ⟨by omega⟩
  have hD : LatticePeriodic e lat (fun x ↦ x ∈ ({x | r x ≤ 0} : Set (CoordinateSpace n 4))) :=
    hrp.comp (fun t ↦ t ≤ 0)
  obtain ⟨F, hFs, hFp, hFB, hFH, hFlim⟩ :=
    exists_fourSlot_periodic_smooth_holder_approximation e lat hD hα hα1 f.val f.property
  have hsol (j : ℕ) := exists_smooth_moore_dirichlet_C2Holder_solution hn e lat hK
    hr hrp hbounded hreg (hψ j) (hψp j) (hpos j) (hFs j) (hFp j) (hΩD := hΩD) hα.le hα1
  choose u hu hup hu0 v hv D hDp hvD hv0 hv1 hv2 heq using hsol
  have hvnorm (j : ℕ) : ‖v j‖ ≤ (C * (1 + B)) * ‖f‖ :=
    moore_schauder_bound_of_C0 e lat hC hB (norm_nonneg f) _ (hestimate j)
      (hbound j ‖f‖ (norm_nonneg f)) (F j) (fun x ↦ hFB j x) (fun x y ↦ hFH j x y)
      (u j) (hu j) (hup j) (hu0 j) (v j) (hv j) (hv0 j) (hv1 j) (hv2 j) (heq j)
  exact exists_moore_dirichlet_solution_of_smooth_approximants e lat hK
    (hr.of_le (by norm_num)) hrp hbounded hreg hα
    (mul_nonneg (mul_nonneg hC (by linarith)) (norm_nonneg f))
    (fun j x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (ψ j) x) A₀ hA F (OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val)
    (fun x ↦ hFlim.tendsto_at x) u (fun j ↦ (hu j).of_le (by norm_num)) hup v hvnorm hv
    hv0 hv1 hv2 heq

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1704

noncomputable section WrapFile1708
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Green

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def UniformPeriodicMooreSchauderEstimate
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ) : Prop :=
  ∀ lam M : ℝ, 0 < lam → 0 < M → ∃ C : ℝ, 0 < C ∧
    ∀ ψ : CoordinateSpace n 4 → ℝ, ContDiff ℝ ∞ ψ → LatticePeriodic e lat ψ →
    (∀ x ∈ D, (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) →
    (∀ x ∈ D, ∀ v : CoordinateSpace n 4,
      lam * ‖v‖ ^ 2 ≤ inner ℝ v (detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v)) →
    (∀ x ∈ D, ‖detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)‖ ≤ M) →
    (∀ x ∈ D, ∀ y ∈ D,
      ‖detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) -
        detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)‖ ≤ M * dist x y ^ α) →
    MooreDirichletSchauderSupEstimate e lat hΩD α
      (fun x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) C

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_positive_schauder_approximation
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hschauder : UniformPeriodicMooreSchauderEstimate e lat hΩD α)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) :
    ∃ u : ℕ → CoordinateSpace n 4 → ℝ, ∃ S : ℝ, 0 < S ∧
      (∀ j, ContDiff ℝ ∞ (u j)) ∧ (∀ j, LatticePeriodic e lat (u j)) ∧
      (∀ j x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)).PosDef) ∧
      TendstoUniformlyOn (fun j x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)
        (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) atTop {x | r x ≤ 0} ∧
      TendstoUniformlyOn (fun j x ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
        (fun x ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) atTop {x | r x ≤ 0} ∧
      (∀ j, MooreDirichletSchauderSupEstimate e lat hΩD α
        (fun x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x) S) := by
  obtain ⟨u, O, lam, M, hO, hDO, hlam, hM, hu, hup, hupos, hdiv,
    hell, hnorm, hholder, hmatnorm, hmatholder, hHlim, hOlim, hMlim⟩ :=
    OAI.Analysis.Calculus.Coefficients.exists_periodic_admissible_cofactor_approximation hn e lat hK
      hr hrp hbounded ψ hψ hψp hψpos hα hα1
  obtain ⟨S, hS, hSb⟩ := hschauder lam M hlam hM
  refine ⟨u, S, hS, hu, hup, hupos, hHlim, hMlim, ?_⟩
  intro j
  exact hSb (u j) (hu j) (hup j) (hupos j)
    (fun x hx ↦ hell j x (hDO hx)) (hnorm j) (hholder j)

omit [FiniteDimensional ℝ P] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_rough_moore_solution_of_convergent_cofactor_family
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α S : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hS : 0 < S)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (u : ℕ → CoordinateSpace n 4 → ℝ)
    (hu : ∀ j, ContDiff ℝ ∞ (u j)) (hup : ∀ j, LatticePeriodic e lat (u j))
    (hupos : ∀ j x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)).PosDef)
    (hHlim : TendstoUniformlyOn (fun j x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) atTop {x | r x ≤ 0})
    (hMlim : TendstoUniformlyOn (fun j x ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
      (fun x ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) atTop {x | r x ≤ 0})
    (hSest : ∀ j, MooreDirichletSchauderSupEstimate e lat hΩD α
      (fun x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x) S) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat,
      ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖v‖ ≤ C * ‖f‖ ∧
        v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
        ∀ x : {x | r x ≤ 0}, OAI.OLinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
          (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) =
            OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x := by
  obtain ⟨B, hB, N, hNb⟩ := eventually_periodic_moore_C0_bound hn e lat hK
    (hr.of_le (by simp)) hrp hbounded (hψ.of_le (by norm_num)) hψp hrpos hψpos u hMlim
  refine ⟨S * (1 + B), mul_pos hS (by linarith), ?_⟩
  intro f
  apply exists_rough_moore_solution_of_schauder_and_C0 hn e lat hK hr hrp hbounded hreg
    hα hα1 hS.le hB.le (fun j ↦ u (N + j)) (fun j ↦ hu (N + j))
    (fun j ↦ hup (N + j)) (fun j ↦ hupos (N + j))
    (fun x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) ?_ (fun j ↦ hSest (N + j)) ?_ f
  · intro x
    exact ((OAI.Analysis.Calculus.Coefficients.tendstoUniformlyOn_nat_add hHlim N).tendsto_at x.property)
  · intro j G hG
    exact hNb (N + j) (by omega) (fun x hx ↦ hupos (N + j) x hx.le) G hG

omit [FiniteDimensional ℝ P] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_C3_moore_dirichlet_solution_of_uniform_schauder
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1)
    (hschauder : UniformPeriodicMooreSchauderEstimate e lat hΩD α)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat,
      ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖v‖ ≤ C * ‖f‖ ∧
        v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
        ∀ x : {x | r x ≤ 0}, OAI.OLinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
          (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) =
            OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x := by
  obtain ⟨u, S, hS, hu, hup, hupos, hHlim, hMlim, hSest⟩ :=
    exists_positive_schauder_approximation hn e lat hK hr.continuous hrp hbounded
      hα.le hα1 hschauder ψ hψ hψp hψpos
  exact exists_rough_moore_solution_of_convergent_cofactor_family hn e lat hK hr hrp hbounded
    hreg hrpos hα hα1 hS ψ hψ hψp hψpos u hu hup hupos hHlim hMlim hSest

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1708

noncomputable section WrapFile1710
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def MooreDirichletSolvable
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ)
    (A : D → Matrix (Fin n) (Fin n) Q) : Prop :=
  ∀ f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat,
    ∃ w : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, w ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      ∀ x, OAI.OLinearAlgebra.Moore.mooreDifferential n (A x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots w) x) = OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem MooreDirichletSolvable.congr
    {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α : ℝ}
    {A B : D → Matrix (Fin n) (Fin n) Q}
    (h : MooreDirichletSolvable e lat hΩD α A) (hAB : ∀ x, B x = A x) :
    MooreDirichletSolvable e lat hΩD α B := by
  have he : B = A := funext hAB
  rwa [he]

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDirichletSolvable_of_bounded
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α : ℝ}
    (A : D → Matrix (Fin n) (Fin n) Q)
    (h : ∃ C : ℝ, 0 < C ∧
      ∀ f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat,
      ∃ w : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖w‖ ≤ C * ‖f‖ ∧
        w ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
        ∀ x, OAI.OLinearAlgebra.Moore.mooreDifferential n (A x)
          (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots w) x) = OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x) :
    MooreDirichletSolvable e lat hΩD α A := by
  obtain ⟨C, hC, h⟩ := h
  intro f
  obtain ⟨w, hwC, hw, hwe⟩ := h f
  exact ⟨w, hw, hwe⟩

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]

omit [FiniteDimensional ℝ P] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDirichletSolvable_of_uniform_schauder
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1)
    (hschauder : UniformPeriodicMooreSchauderEstimate e lat hΩD α)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) :
    MooreDirichletSolvable e lat hΩD α (fun x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) :=
  mooreDirichletSolvable_of_bounded e lat _
    (exists_C3_moore_dirichlet_solution_of_uniform_schauder
      hn e lat hK hr hrp hbounded hreg hrpos hα hα1 hschauder ψ hψ hψp hψpos)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1710

noncomputable section WrapFile1719
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseC2BoundedSMul {Ω D : Set (CoordinateSpace n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) :=
  NormedSpace.toIsBoundedSMul
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseC2ContinuousSMul {Ω D : Set (CoordinateSpace n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) :=
  IsBoundedSMul.continuousSMul

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_periodicMooreDirichletOperator_surjective_of_solvability
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α : ℝ}
    (hΩ : IsOpen Ω) (hclosure : D ⊆ closure Ω)
    (hΩp : LatticePeriodic e lat (fun x ↦ x ∈ Ω))
    (hDp : LatticePeriodic e lat (fun x ↦ x ∈ D))
    (hα : 0 ≤ α) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hv : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat)
    (hsolve : MooreDirichletSolvable e lat hΩD α
      (fun x ↦ OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (v + u.val)) x)) :
    Function.Surjective (fderiv ℝ
      (periodicMooreDirichletOperator hΩ hclosure hΩp hDp hα OAI.Analysis.Calculus.Quaternion.fourSlots v hv) u) := by
  intro f
  obtain ⟨w, hw, hwe⟩ := hsolve f
  refine ⟨⟨w, hw⟩, ?_⟩
  apply Subtype.ext
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
  ext x
  rw [fderiv_periodicMooreDirichletOperator_closed_value]
  exact hwe x

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]

omit [FiniteDimensional ℝ P] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_periodicMooreDirichletOperator_surjective_of_uniform_schauder
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1)
    (hschauder : UniformPeriodicMooreSchauderEstimate e lat hΩD α)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hv : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat)
    (hH : ∀ x : {x | r x ≤ 0},
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (v + u.val)) x =
        quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) :
    Function.Surjective (fderiv ℝ (periodicMooreDirichletOperator
      (isOpen_lt hr.continuous continuous_const) hclosure
      (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le OAI.Analysis.Calculus.Quaternion.fourSlots v hv) u) := by
  apply fderiv_periodicMooreDirichletOperator_surjective_of_solvability
    e lat (isOpen_lt hr.continuous continuous_const) hclosure
    (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le v hv u
  exact (mooreDirichletSolvable_of_uniform_schauder
    hn e lat hK hr hrp hbounded hreg hrpos hα hα1 hschauder ψ hψ hψp hψpos).congr hH

omit [FiniteDimensional ℝ P] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_periodicMooreDirichletOperator_bijective_of_uniform_schauder
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1)
    (hschauder : UniformPeriodicMooreSchauderEstimate e lat hΩD α)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hv : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat)
    (hH : ∀ x : {x | r x ≤ 0},
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (v + u.val)) x =
        quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) :
    Function.Bijective (fderiv ℝ (periodicMooreDirichletOperator
      (isOpen_lt hr.continuous continuous_const) hclosure
      (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le OAI.Analysis.Calculus.Quaternion.fourSlots v hv) u) := by
  refine ⟨?_, fderiv_periodicMooreDirichletOperator_surjective_of_uniform_schauder
    hn e lat hK hr hrp hbounded hreg hrpos hclosure hα hα1 hschauder ψ hψ hψp hψpos v hv u hH⟩
  apply fderiv_periodicMooreDirichletOperator_injective hn e lat hK
    (hr.of_le (by simp)) hrp hbounded hclosure
    (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le v hv u
  · intro x hx
    rw [hH]
    exact hψpos x hx.le
  · intro x hx
    exact hrpos x hx.le

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1719

noncomputable section WrapFile1720
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]

omit [FiniteDimensional ℝ P] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodicMooreDirichlet_derivative_equiv_of_uniform_schauder
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1)
    (hschauder : UniformPeriodicMooreSchauderEstimate e lat hΩD α)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hv : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat)
    (hH : ∀ x : {x | r x ≤ 0},
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (v + u.val)) x =
        quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) :
    ∃ L : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat ≃L[ℝ]
        OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat,
      fderiv ℝ (periodicMooreDirichletOperator
        (isOpen_lt hr.continuous continuous_const) hclosure
        (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le OAI.Analysis.Calculus.Quaternion.fourSlots v hv) u =
          L.toContinuousLinearMap := by
  let : Fact (IsOpen {x | r x < 0}) := ⟨isOpen_lt hr.continuous continuous_const⟩
  let X := OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat
  let Y := OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat
  let T : X →L[ℝ] Y := fderiv ℝ (periodicMooreDirichletOperator
    (isOpen_lt hr.continuous continuous_const) hclosure
    (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le OAI.Analysis.Calculus.Quaternion.fourSlots v hv) u
  have hbij : Function.Bijective T :=
    fderiv_periodicMooreDirichletOperator_bijective_of_uniform_schauder
      hn e lat hK hr hrp hbounded hreg hrpos hclosure hα hα1 hschauder ψ hψ hψp hψpos v hv u hH
  let L : X ≃L[ℝ] Y := ContinuousLinearEquiv.ofBijective
    (E := X) (F := Y) (σ := RingHom.id ℝ) (σ' := RingHom.id ℝ) T
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  refine ⟨L, ?_⟩
  apply ContinuousLinearMap.ext
  intro w
  rfl

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1720

noncomputable section WrapFile1394
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseThirdFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseThirdFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseThirdSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseThirdSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseThirdThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseThirdThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseThirdFieldGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseThirdFieldSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseThirdFieldSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseThirdFieldSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseThirdFieldThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseThirdFieldThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance

omit [DecidableEq I] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_fixed_compact_chart_jets {S : Set (EuclideanSpace ℝ I)} (hS : IsCompact S)
    {P : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hP : ContDiff ℝ 4 P) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ (J : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
      (J₂ : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
      (J₃ : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α),
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ P x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J₂ x = fderiv ℝ (fderiv ℝ P) x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J₃ x = fderiv ℝ (fderiv ℝ (fderiv ℝ P)) x) := by
  have h₁ : ContDiff ℝ 3 (fderiv ℝ P) := hP.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ P)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ P))) := h₂.fderiv_right (by norm_num)
  obtain ⟨J, hJ⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact hS _ (h₁.of_le (by norm_num)) hα hα1
  obtain ⟨J₂, hJ₂⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact hS _ (h₂.of_le (by norm_num)) hα hα1
  obtain ⟨J₃, hJ₃⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact hS _ h₃ hα hα1
  exact ⟨J, J₂, J₃, hJ, hJ₂, hJ₃⟩

omit [DecidableEq I] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_pulledback_jet_holders {S K : Set (EuclideanSpace ℝ I)} {α L N M : ℝ}
    (hα : 0 ≤ α) (hL : 0 ≤ L) (hN : 0 ≤ N) (hM : 0 ≤ M)
    (p : S → K) (hp : Continuous p) (hpl : ∀ x y, dist (p x) (p y) ≤ L*dist x y)
    (v : (EuclideanSpace ℝ I) → ℝ) (hv : ContDiff ℝ 3 v) (hvb : OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn v K α N)
    (hvn : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ ≤ M)
    (hvh : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y‖ ≤ M*‖x-y‖^α) :
    ∃ (D : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
      (H : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
      (T : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α),
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ v (p x)) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ v) (p x)) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ v)) (p x)) ∧
      ‖D‖ ≤ max 1 (L^α)*N ∧ ‖H‖ ≤ max 1 (L^α)*N ∧ ‖T‖ ≤ max 1 (L^α)*M := by
  obtain ⟨D, H, hD, hH, hDn, hHn⟩ := OAI.Analysis.Normed.Function.Holder.exists_lower_jet_holder hα hN v (hv.of_le (by norm_num)) hvb
  have hvc : Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) :=
    continuous_third_composition hv (contDiff_id : ContDiff ℝ 3 (id : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)))
  obtain ⟨T, hT, hTn⟩ := OAI.Analysis.Normed.Function.Holder.exists_holder_field_of_bounds hα hM _ hvc.continuousOn hvn hvh
  obtain ⟨D', hD', hD'n⟩ := OAI.Analysis.Normed.Function.Holder.exists_holder_lipschitz_pullback hα D p hp hL hpl
  obtain ⟨H', hH', hH'n⟩ := OAI.Analysis.Normed.Function.Holder.exists_holder_lipschitz_pullback hα H p hp hL hpl
  obtain ⟨T', hT', hT'n⟩ := OAI.Analysis.Normed.Function.Holder.exists_holder_lipschitz_pullback hα T p hp hL hpl
  have hB : 0 ≤ max 1 (L^α) := le_trans (by norm_num) (le_max_left _ _)
  exact ⟨D', H', T', fun x => (hD' x).trans (hD _), fun x => (hH' x).trans (hH _),
    fun x => (hT' x).trans (hT _),
    hD'n.trans (mul_le_mul_of_nonneg_left hDn hB),
    hH'n.trans (mul_le_mul_of_nonneg_left hHn hB),
    hT'n.trans (mul_le_mul_of_nonneg_left hTn hB)⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_inverse_chart_third_holder {S : Set (EuclideanSpace ℝ I)} (hS : IsCompact S)
    {P : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hP : ContDiff ℝ 4 P) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ K : Set (EuclideanSpace ℝ I), MapsTo P S K → ∀ v u : (EuclideanSpace ℝ I) → ℝ, ContDiff ℝ 3 v →
      (∀ x ∈ S, (fun y => v (P y)) =ᶠ[𝓝 x] u) →
      ∀ N M : ℝ, 0 ≤ N → 0 ≤ M → OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn v K α N →
      (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ ≤ M) →
      (∀ x ∈ K, ∀ y ∈ K,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y‖ ≤
          M*‖x-y‖^α) →
      ∃ U : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
        (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) ∧
        ‖U‖ ≤ C*(N+M) := by
  obtain ⟨J, J₂, J₃, hJ, hJ₂, hJ₃⟩ := exists_fixed_compact_chart_jets hS hP hα hα1
  obtain ⟨L, hL, _, hLip⟩ := OAI.Analysis.PDE.Dirichlet.smooth_jet_compact_holder_bound P (hP.of_le (by norm_num))
    hS (by norm_num : (0 : ℝ) ≤ 1) le_rfl
  let B := max 1 (L^α)
  have hB : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  let C := (Fintype.card I : ℝ)^3*(8*B*‖J‖^3+12*B*‖J₂‖*‖J‖+2*B*‖J₃‖)+1
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro K hPK v u hv heq N M hN hM hvb hvn hvh
  let p : S → K := fun x => ⟨P x, hPK x.property⟩
  have hp : Continuous p := (hP.continuous.comp continuous_subtype_val).subtype_mk _
  have hpl (x y : S) : dist (p x) (p y) ≤ L*dist x y := by
    simpa only [p, Subtype.dist_eq, dist_eq_norm, Real.rpow_one] using hLip x x.property y y.property
  obtain ⟨D', H', T', hD', hH', hT', hD'n, hH'n, hT'n⟩ :=
    exists_pulledback_jet_holders hα hL.le hN hM p hp hpl v hv hvb hvn hvh
  obtain ⟨U, hU, hUn⟩ := exists_composed_third_holder hα hv (hP.of_le (by norm_num))
    D' H' T' J J₂ J₃ hD' hH' hT' hJ hJ₂ hJ₃
  refine ⟨U, ?_, hUn.trans ?_⟩
  · intro x
    exact (hU x).trans (((heq x x.property).fderiv.fderiv).fderiv_eq)
  · exact third_chain_linear_bound (by positivity) (norm_nonneg J) (norm_nonneg J₂)
      (norm_nonneg J₃) hB hB hN hM hD'n hH'n hT'n

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1394

noncomputable section WrapFile1395
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

variable {I : Type*} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseSubFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseSubFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseSubSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseSubSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseSubThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseSubThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_inverse_subtracted_third_holder {S : Set (EuclideanSpace ℝ I)} (hS : IsCompact S)
    {P : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hP : ContDiff ℝ 4 P) (B₀ : (EuclideanSpace ℝ I) → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ K : Set (EuclideanSpace ℝ I), MapsTo P S K → ∀ v u : (EuclideanSpace ℝ I) → ℝ,
      ContDiff ℝ 3 v → ContDiff ℝ 3 u →
      (∀ x ∈ S, (fun y => v (P y)) =ᶠ[𝓝 x] (fun y => u y-B₀ y)) →
      ∀ N M : ℝ, 0 ≤ N → 0 ≤ M → OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn v K α N →
      (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ ≤ M) →
      (∀ x ∈ K, ∀ y ∈ K,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y‖ ≤
          M*‖x-y‖^α) →
      ∃ U : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
        (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) ∧
        ‖U‖ ≤ C*(1+N+M) := by
  obtain ⟨C₀, hC₀, hreturn⟩ := exists_inverse_chart_third_holder hS hP hα hα1
  obtain ⟨Q, hQ⟩ := exists_fixed_third_holder hS B₀ hB₀ hα hα1
  refine ⟨C₀+‖Q‖+1, by positivity, ?_⟩
  intro K hPK v u hv hu heq N M hN hM hvb hvn hvh
  obtain ⟨T, hT, hTn⟩ := hreturn K hPK v (fun y => u y-B₀ y) hv heq N M hN hM hvb hvn hvh
  obtain ⟨V, hV, hn⟩ := exists_restored_third_holder hu (hB₀.of_le (by norm_num)) T Q hT hQ
  exact ⟨V, hV, hn.trans (third_background_bound hC₀.le (norm_nonneg Q) hN hM hTn)⟩

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1395

noncomputable section WrapFile1396
noncomputable section
open Set Filter Metric
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

variable {I : Type*} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdCoverFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdCoverFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdCoverSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdCoverSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdCoverThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdCoverThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance

omit [DecidableEq I] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_level_chart_coverage {P G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} {a : (EuclideanSpace ℝ I)}
    {r ℓ : (EuclideanSpace ℝ I) → ℝ} {c : ℝ} (hc : 0 < c)
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hG0 : G 0 = a)
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : (EuclideanSpace ℝ I))] id)
    (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = -c*ℓ z)
    (hra : r a = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R > 0, ∃ V : Set (EuclideanSpace ℝ I), IsOpen V ∧ a ∈ V ∧ closedBall a R ⊆ V ∧
      (∀ x ∈ V, G (P x) = x) ∧
      MapsTo P (closedBall a R ∩ {x | r x ≤ 0}) (ball 0 δ ∩ {z | 0 ≤ ℓ z}) := by
  obtain ⟨_, R, hR, V, hV, haV, hRV, hleft, hPV⟩ :=
    exists_inverse_chart_neighborhood hP hG hG0 hinv (lt_min hδ zero_lt_one)
  refine ⟨R, hR, V, hV, haV, hRV, hleft, ?_⟩
  intro x hx
  have hxV := hRV hx.1
  have hsmall := hPV hxV
  have hb : P x ∈ closedBall 0 2 := by
    apply ball_subset_closedBall
    exact ball_subset_ball (by exact (min_le_right δ 1).trans (by norm_num)) hsmall
  have heq : r x = -c*ℓ (P x) := by
    simpa only [hleft x hxV, hra, sub_zero] using hlevel (P x) hb
  refine ⟨ball_subset_ball (min_le_left δ 1) hsmall, ?_⟩
  have hrx : r x ≤ 0 := hx.2
  change 0 ≤ ℓ (P x)
  rw [heq] at hrx
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_physical_third_return {P G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} {a : (EuclideanSpace ℝ I)}
    {r ℓ : (EuclideanSpace ℝ I) → ℝ} {c : ℝ} (hc : 0 < c) (hr : Continuous r)
    (hP : ContDiff ℝ 4 P) (hG : ContDiff ℝ 4 G) (hG0 : G 0 = a)
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : (EuclideanSpace ℝ I))] id)
    (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = -c*ℓ z)
    (hra : r a = 0) (B₀ : (EuclideanSpace ℝ I) → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α δ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ : 0 < δ) :
    ∃ R > 0, ∃ C > 0, ∀ u : (EuclideanSpace ℝ I) → ℝ, ContDiff ℝ 3 u →
      ∀ N M : ℝ, 0 ≤ N → 0 ≤ M →
      OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn (fun z => u (G z)-B₀ (G z))
        (ball 0 δ ∩ {z | 0 ≤ ℓ z}) α N →
      (∀ z ∈ ball 0 δ ∩ {z | 0 ≤ ℓ z},
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)-B₀ (G y)))) z‖ ≤ M) →
      (∀ z ∈ ball 0 δ ∩ {z | 0 ≤ ℓ z}, ∀ w ∈ ball 0 δ ∩ {z | 0 ≤ ℓ z},
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)-B₀ (G y)))) z-
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)-B₀ (G y)))) w‖ ≤
            M*‖z-w‖^α) →
      (∀ x ∈ closedBall a R, r x ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ C*(1+N+M)) ∧
      (∀ x ∈ closedBall a R, r x ≤ 0 → ∀ y ∈ closedBall a R, r y ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-
          fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤ C*(1+N+M)*‖x-y‖^α) := by
  obtain ⟨R, hR, V, hV, _, hRV, hleft, hmaps⟩ := exists_level_chart_coverage hc
    (hP.of_le (by norm_num)) (hG.of_le (by norm_num)) hG0 hinv hlevel hra hδ
  have hcompact : IsCompact (closedBall a R ∩ {x | r x ≤ 0}) :=
    (isCompact_closedBall a R).inter_right (isClosed_le hr continuous_const)
  obtain ⟨C, hC, hreturn⟩ := exists_inverse_subtracted_third_holder hcompact hP B₀ hB₀ hα hα1
  refine ⟨R, hR, C, hC, ?_⟩
  intro u hu N M hN hM hb hn hh
  have heq (x) (hx : x ∈ closedBall a R ∩ {x | r x ≤ 0}) :
      (fun y => u (G (P y))-B₀ (G (P y))) =ᶠ[𝓝 x] (fun y => u y-B₀ y) := by
    filter_upwards [hV.mem_nhds (hRV hx.1)] with y hy
    rw [hleft y hy]
  obtain ⟨T, hT, hTn⟩ := hreturn _ hmaps _ u
    ((hu.sub (hB₀.of_le (by norm_num))).comp (hG.of_le (by norm_num)))
    hu heq N M hN hM hb hn hh
  constructor
  · intro x hx hrx
    rw [← hT ⟨x, hx, hrx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le T _).trans hTn
  · intro x hx hrx y hy hry
    rw [← hT ⟨x, hx, hrx⟩, ← hT ⟨y, hy, hry⟩]
    have hbound := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le T ⟨x, hx, hrx⟩ ⟨y, hy, hry⟩
    exact hbound.trans (mul_le_mul_of_nonneg_right hTn (by positivity))

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1396

noncomputable section WrapFile1650
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

open OAI.Analysis.PDE.Elliptic

variable {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance gradientBoundaryFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance gradientBoundaryFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance

omit [DecidableEq I] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_first_jet_holder_bound
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ I)) (k : Fin m) {r : (EuclideanSpace ℝ I) → ℝ}
    (hr : ContDiff ℝ ∞ r)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    {a : (EuclideanSpace ℝ I)} (ha : r a = 0) (hreg : fderiv ℝ r a ≠ 0)
    {α : ℝ} (hα1 : α ≤ 1) :
    ∃ ρ > 0, ∃ C > 0, ∀ U : C2Holder (F := ℝ) hΩK α,
      ∀ x ∈ closedBall a ρ, r x ≤ 0 → ∀ y ∈ closedBall a ρ, r y ≤ 0 →
      ‖boundedZeroExtension (C2Holder.firstDerivative U) x-boundedZeroExtension (C2Holder.firstDerivative U) y‖ ≤
        C*‖U‖*dist x y^α := by
  obtain ⟨c,G,P,hc,hG,hP,hG0,hchart⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_physical_smooth_coordinate_chart e k hr a hreg
  let S := OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e k
  have hclosed (z : (EuclideanSpace ℝ I)) (hz : z ∈ closure S) :
      e.symm z ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2) := by
    simpa only [S, OAI.Analysis.PDE.Elliptic.closure_positiveIsometryHalfPatch, mem_preimage] using hz
  have hball (z : (EuclideanSpace ℝ I)) (hz : z ∈ closure S) : z ∈ closedBall 0 2 := by
    have hn : ‖z‖ ≤ (1/2 : ℝ) := by
      simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using (hclosed z hz).1
    simpa only [mem_closedBall, dist_zero_right] using hn.trans (by norm_num)
  have hGK : MapsTo G (closure S) {x | r x ≤ 0} := by
    intro z hz
    have h := (hchart z (hball z hz)).2
    have hp : 0 ≤ e.symm z k := (hclosed z hz).2
    change r (G z) ≤ 0
    rw [ha, sub_zero] at h
    nlinarith
  have hGΩ : MapsTo G S {x | r x < 0} := by
    intro z hz
    have hp : 0 < e.symm z k := hz.2
    have h := (hchart z (hball z (subset_closure hz))).2
    change r (G z) < 0
    rw [ha, sub_zero] at h
    nlinarith
  obtain ⟨R,hR,V,_,_,hRV,hleft,hPV⟩ := OAI.Analysis.PDE.Elliptic.exists_level_chart_coverage hc
    (hP.of_le (by simp)) (hG.of_le (by simp)) hG0
    (hchart 0 (mem_closedBall_self (by norm_num))).1
    (fun z hz => (hchart z hz).2) ha (by norm_num : (0 : ℝ) < 1/4)
  let ρ := min R (1/2)
  have hρ : 0 < ρ := lt_min hR (by norm_num)
  have hsmall : closedBall a ρ ⊆ closedBall a R := closedBall_subset_closedBall (min_le_left _ _)
  have hmaps : MapsTo P (closedBall a ρ ∩ {x | r x ≤ 0}) (closure S) := by
    intro x hx
    have hp := hPV ⟨hsmall hx.1,hx.2⟩
    change P x ∈ closure (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e k)
    rw [OAI.Analysis.PDE.Elliptic.closure_positiveIsometryHalfPatch]
    change e.symm (P x) ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2)
    refine ⟨?_,hp.2⟩
    have hn : ‖P x‖ < (1/4 : ℝ) := by simpa only [mem_ball, dist_zero_right] using hp.1
    simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using hn.le.trans (by norm_num)
  obtain ⟨C,hC,hbound⟩ := C2Holder.chart_first_jet_holder_bound hΩK
    (OAI.Analysis.PDE.Elliptic.isOpen_positiveIsometryHalfPatch e k) (OAI.Analysis.PDE.Elliptic.convex_positiveIsometryHalfPatch e k)
    (OAI.Analysis.PDE.Elliptic.isCompact_closure_positiveIsometryHalfPatch e k)
    (hG.of_le (by simp)) (hP.of_le (by simp)) hGK hGΩ
    (min_le_right R (1/2)) hα1 hmaps
    (fun x hx => hleft x (hRV (hsmall hx.1)))
  exact ⟨ρ,hρ,C,hC,hbound⟩

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end WrapFile1650

noncomputable section WrapFile1652
noncomputable section
open Set Metric Module
open scoped ContDiff
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Elliptic

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance gradientLiftFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance gradientLiftFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_first_jet_local_holder
    (hn : 0 < n) {r : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} (hr : ContDiff ℝ ∞ r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    {α : ℝ} (hα1 : α ≤ 1) :
    ∀ a, r a ≤ 0 → ∃ ρ > 0, ∃ C > 0,
      ∀ U : C2Holder (F := ℝ) hΩK α,
        ∀ x ∈ closedBall a ρ, r x ≤ 0 → ∀ y ∈ closedBall a ρ, r y ≤ 0 →
        ‖boundedZeroExtension (C2Holder.firstDerivative U) x-boundedZeroExtension (C2Holder.firstDerivative U) y‖ ≤
          C*‖U‖*dist x y^α := by
    intro a ha
    rcases lt_or_eq_of_le ha with hneg | hzero
    · exact C2Holder.interior_first_jet_holder_bound hΩK (isOpen_lt hr.continuous continuous_const) hneg hα1
    · let e₀ : (EuclideanSpace ℝ (Fin (n*4))) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) := (OAI.Analysis.PDE.Dirichlet.flattenFourSlots n).symm
      let k : Fin (n*4) := ⟨0,by omega⟩
      exact C2Holder.boundary_first_jet_holder_bound e₀ k hr hΩK hzero (hreg a hzero) hα1
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_lattice_gradient_holder_clm
    (hn : 0 < n) (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} (hr : ContDiff ℝ ∞ r)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ L : C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b →L[ℝ]
        HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α,
      ∀ U, OAI.Analysis.Normed.Function.Holder.HolderMap.value (L U) = C2Holder.firstDerivative U.val := by
  have hKΩ : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular r (hr.of_le (by simp)) hreg]
  exact C2Holder.exists_lattice_gradient_holder_clm_of_local e b hK hr.continuous
    hrp hbounded hΩK hKΩ hα (C2Holder.physical_first_jet_local_holder hn hr hreg hΩK hα1)

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end WrapFile1652

noncomputable section WrapFile1653
noncomputable section
open Set Metric Module
open scoped ContDiff
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance gradientFieldFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance gradientFieldFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_periodic_gradient_field
    (hn : 0 < n) (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} (hr : ContDiff ℝ ∞ r)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ U : C2Holder (F := ℝ) hΩK α,
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension (C2Holder.value U)) →
      ∃ W : HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α,
        OAI.Analysis.Normed.Function.Holder.HolderMap.value W = C2Holder.firstDerivative U ∧ ‖W‖ ≤ C*‖U‖ := by
  have hKΩ : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular r (hr.of_le (by simp)) hreg]
  obtain ⟨C,hC,hbound⟩ := C2Holder.uniform_periodic_gradient_holder_of_local e b hK hr.continuous
    hrp hbounded hΩK hKΩ hα (C2Holder.physical_first_jet_local_holder hn hr hreg hΩK hα1)
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro U hU
  have hholder := hbound ⟨U,hU⟩
  let W := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα.le (C2Holder.firstDerivative U) hholder
  refine ⟨W,rfl,?_⟩
  have hW := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα.le (C2Holder.firstDerivative U)
    (mul_nonneg hC.le (norm_nonneg U)) hholder
  refine hW.trans (max_le ?_ ?_)
  · exact (C2Holder.norm_firstDerivative_le U).trans
      (le_mul_of_one_le_left (norm_nonneg U) (le_max_left _ _))
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg U)

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end WrapFile1653

noncomputable section WrapFile1779
open Set Module
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
namespace Inst_latticeJetsDualGroup
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance latticeJetsDualGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
end Inst_latticeJetsDualGroup
open scoped Inst_latticeJetsDualGroup
namespace Inst_latticeJetsDualSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance latticeJetsDualSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
end Inst_latticeJetsDualSpace
open scoped Inst_latticeJetsDualSpace
namespace Inst_latticeJetsSecondGroup
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance latticeJetsSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
end Inst_latticeJetsSecondGroup
open scoped Inst_latticeJetsSecondGroup
namespace Inst_latticeJetsSecondSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance latticeJetsSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
end Inst_latticeJetsSecondSpace
open scoped Inst_latticeJetsSecondSpace

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure LatticeJetLifts {r : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    (α : ℝ) (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P) where
  first : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b →L[ℝ]
    OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α
  second : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b →L[ℝ]
    OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α
  first_value : ∀ U, OAI.Analysis.Normed.Function.Holder.HolderMap.value (first U) = OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U.val
  second_value : ∀ U, OAI.Analysis.Normed.Function.Holder.HolderMap.value (second U) = OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U.val
  first_periodic : ∀ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (first U)))
  second_periodic : ∀ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (second U)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nonempty_latticeJetLifts
    (hn : 0 < n) (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} (hr : ContDiff ℝ ∞ r)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    Nonempty (LatticeJetLifts hΩK α e b) := by
  obtain ⟨D₁,hD₁⟩ := OAI.Analysis.Normed.Function.Holder.C2Holder.exists_lattice_gradient_holder_clm hn e b hK hr hrp hbounded hreg hΩK hα hα1
  let D₂ := OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM.comp (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL
  have hD₂ U : OAI.Analysis.Normed.Function.Holder.HolderMap.value (D₂ U) = OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U.val := rfl
  have hopen : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  have hKΩ : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular r (hr.of_le (by simp)) hreg]
  have hpΩ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => x ∈ {x | r x < 0}) := by
    intro x l
    change (r (e.symm ((e x).1+(l:P),(e x).2)) < 0) = (r x < 0)
    rw [hrp x l]
  have hpK : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => x ∈ {x | r x ≤ 0}) := by
    intro x l
    change (r (e.symm ((e x).1+(l:P),(e x).2)) ≤ 0) = (r x ≤ 0)
    rw [hrp x l]
  refine ⟨⟨D₁,D₂,hD₁,hD₂,?_,?_⟩⟩
  · intro U
    rw [hD₁]
    exact OAI.Analysis.Normed.Function.Holder.C2Holder.latticePeriodic_firstDerivative hopen hKΩ hpΩ hpK U.val U.property.2
  · intro U
    rw [hD₂]
    exact OAI.Analysis.Normed.Function.Holder.C2Holder.latticePeriodic_secondDerivative hopen hKΩ hpΩ hpK U.val U.property.2

end OAI.Analysis.PDE.Schauder
end
end WrapFile1779

noncomputable section WrapFile1783
open Set Module
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
  {B₀ f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicDeformationFields.mooreOperator_periodic
    (C : PeriodicDeformationFields r α I Φ B₀ f e b)
    (J : LatticeJetLifts hΩK α e b) (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α)
    {t : ℝ} (ht : t ∈ I) (v : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :
    C.fields.mooreOperator hα J.first J.second (t,v) ∈ OAI.Analysis.Normed.Function.Holder.latticeHolder e b := by
  have hmain : transformedBackgroundMooreField hα (C.fields.background t)
      (C.fields.jacobian t) (C.fields.curvature t) (J.first v) (J.second v) ∈
      OAI.Analysis.Normed.Function.Holder.latticeHolder e b :=
    transformedBackgroundMooreField_periodic e b hr hα _ _ _ _ _
      (C.background_periodic t ht) (C.jacobian_periodic t ht)
      (C.curvature_periodic t ht) (J.first_periodic v) (J.second_periodic v)
  exact (OAI.Analysis.Normed.Function.Holder.latticeHolder e b).sub_mem hmain (C.source_periodic t ht)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def PeriodicDeformationFields.periodicOperator
    (C : PeriodicDeformationFields r α I Φ B₀ f e b)
    (J : LatticeJetLifts hΩK α e b) (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α)
    (p : ℝ × OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :
    OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e b := by
  classical
  exact if ht : p.1 ∈ I then
    ⟨C.fields.mooreOperator hα J.first J.second p,C.mooreOperator_periodic J hr hα ht p.2⟩
  else 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicDeformationFields.coe_periodicOperator
    (C : PeriodicDeformationFields r α I Φ B₀ f e b)
    (J : LatticeJetLifts hΩK α e b) (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α)
    (p : ℝ × OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)
    (hp : p.1 ∈ I) :
    (C.periodicOperator J hr hα p).val = C.fields.mooreOperator hα J.first J.second p := by
  simp only [PeriodicDeformationFields.periodicOperator,dite_eq_left hp]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicDeformationFields.contDiffOn_periodicOperator
    (C : PeriodicDeformationFields r α I Φ B₀ f e b)
    (J : LatticeJetLifts hΩK α e b) (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α)
    (hI : IsOpen I) :
    ContDiffOn ℝ ∞ (C.periodicOperator J hr hα) {p | p.1 ∈ I} := by
  apply OAI.Analysis.Normed.Operator.ClosedSubspace.contDiffOn_infty_of_isometry
    (OAI.Analysis.Normed.Function.Holder.latticeHolder (K := {x | r x ≤ 0}) (α := α) e b).subtypeₗᵢ
    (hI.preimage continuous_fst)
  exact (C.fields.contDiffOn_mooreOperator hα J.first J.second).congr
    (fun p hp => C.coe_periodicOperator J hr hα p hp)

end OAI.Analysis.PDE.Schauder
end
end WrapFile1783

noncomputable section WrapFile1786
open Set Metric Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
  {B₀ f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem DeformationFields.hessianField_eq_pushback
    (C : DeformationFields r α I Φ B₀ f) (J : LatticeJetLifts hΩK α e b)
    (hα : 0 ≤ α) (hr : Continuous r) (hB : ContDiff ℝ 2 B₀)
    {t : ℝ} (ht : t ∈ I) (hbij : Function.Bijective (fun x => Φ (t,x)))
    (hi : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t)) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hx : r x < 0) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField hα J.first J.second (t,v)) ⟨x,hx.le⟩ =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (physicalPushback B₀ (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t) v) (Φ (t,x)) := by
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr continuous_const
  apply C.hessianField_value hα J.first J.second ht v
    (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v.val)) ⟨x,hx.le⟩ hbij hB.contDiffAt
    ((OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value hΩ v.val).contDiffAt (hΩ.mem_nhds hx)) hi.contDiffAt
  · rw [J.first_value]
    exact (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives hΩ v.val hx).1.symm
  · rw [J.second_value]
    exact (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives hΩ v.val hx).2.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicDeformationFields.pushback_equation
    (C : PeriodicDeformationFields r α I Φ B₀ f e b) (J : LatticeJetLifts hΩK α e b)
    (hα : 0 ≤ α) (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hB : ContDiff ℝ 2 B₀)
    {t : ℝ} (ht : t ∈ I) (hbij : Function.Bijective (fun x => Φ (t,x)))
    (hi : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t)) (hlevel : ∀ x, r (Φ (t,x)) = r x)
    (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hzero : C.periodicOperator J hrp hα (t,v) = 0) :
    ∀ y, r y < 0 → OAI.OLinearAlgebra.Moore.mooreDet n
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (physicalPushback B₀ (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t) v) y) = f y := by
  intro y hy
  let x := OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t y
  have hx : r x < 0 := by
    simpa only [x,OAI.Analysis.PDE.Dirichlet.inverseFamily_preserves_level t hbij r hlevel y] using hy
  have hxy : Φ (t,x) = y := Function.invFun_eq (hbij.surjective y)
  have hfield := C.fields.hessianField_eq_pushback J hα hr hB ht hbij hi v hx
  have hz : C.fields.mooreOperator hα J.first J.second (t,v) = 0 := by
    rw [← C.coe_periodicOperator J hrp hα (t,v) ht,hzero]
    rfl
  have hv := congrArg (fun A => OAI.Analysis.Normed.Function.Holder.HolderMap.value A (⟨x,hx.le⟩ : {x | r x ≤ 0})) hz
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value (transformedBackgroundMooreField hα (C.fields.background t)
    (C.fields.jacobian t) (C.fields.curvature t) (J.first v) (J.second v)) ⟨x,hx.le⟩ -
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.fields.source t) ⟨x,hx.le⟩ = 0 at hv
  rw [transformedBackgroundMooreField,OAI.Analysis.Normed.Function.Holder.value_mooreDetField] at hv
  change OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.fields.hessianField hα J.first J.second (t,v))
    ⟨x,hx.le⟩) - OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.fields.source t) ⟨x,hx.le⟩ = 0 at hv
  rw [hfield,C.fields.source_value t ht,hxy] at hv
  exact sub_eq_zero.mp hv

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem DeformationFields.pushback_positive
    (C : DeformationFields r α I Φ B₀ f) (J : LatticeJetLifts hΩK α e b)
    (hα : 0 ≤ α) (hr : Continuous r) (hB : ContDiff ℝ 2 B₀)
    {t : ℝ} (ht : t ∈ I) (hbij : Function.Bijective (fun x => Φ (t,x)))
    (hi : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t)) (hlevel : ∀ x, r (Φ (t,x)) = r x)
    (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hpos : ∀ x : {x | r x ≤ 0}, ∀ z ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
      0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField hα J.first J.second (t,v)) x) z).re) :
    ∀ y, r y < 0 → (OAI.OLinearAlgebra.Moore.complexify
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (physicalPushback B₀ (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t) v) y)).PosDef := by
  intro y hy
  let x := OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t y
  have hx : r x < 0 := by
    simpa only [x,OAI.Analysis.PDE.Dirichlet.inverseFamily_preserves_level t hbij r hlevel y] using hy
  have hxy : Φ (t,x) = y := Function.invFun_eq (hbij.surjective y)
  have hc := contDiffOn_physicalPushback hr hB hi (OAI.Analysis.PDE.Dirichlet.inverseFamily_preserves_level t hbij r hlevel) v
  have hherm := OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots
    (hc.contDiffAt ((isOpen_lt hr (continuous_const : Continuous fun _ => (0 : ℝ))).mem_nhds
      (show _ ∈ {z | r z < 0} from hy)))
  apply (OAI.Analysis.PDE.Dirichlet.complexify_posDef_iff_unit_sphere _ hherm).mpr
  intro z hz
  have hh := C.hessianField_eq_pushback J hα hr hB ht hbij hi v hx
  rw [hxy] at hh
  rw [← hh]
  exact hpos ⟨x,hx.le⟩ z hz

end OAI.Analysis.PDE.Schauder
end
end WrapFile1786

noncomputable section WrapFile1920
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterOpDualGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterOpDualSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterOpSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterOpSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterOpEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterOpEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterOpMapGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterOpMapSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def ParameterJetFields.mooreOperator (C : ParameterJetFields r α U e b)
    (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ℝ α :=
  transformedBackgroundMooreField hα (C.background p.1) (C.jacobian p.1)
    (C.curvature p.1) (J.first p.2) (J.second p.2) - C.source p.1

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ParameterJetFields.contDiffOn_mooreOperator
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) :
    ContDiffOn ℝ ∞ (C.mooreOperator J hα) {p | p.1 ∈ U} := by
  have hB₀ : ContDiffOn ℝ ∞ (fun p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.background p.1) {p | p.1 ∈ U} :=
    C.background_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hJ : ContDiffOn ℝ ∞ (fun p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.jacobian p.1) {p | p.1 ∈ U} :=
    C.jacobian_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hT : ContDiffOn ℝ ∞ (fun p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.curvature p.1) {p | p.1 ∈ U} :=
    C.curvature_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hF : ContDiffOn ℝ ∞ (fun p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.source p.1) {p | p.1 ∈ U} :=
    C.source_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hp : ContDiffOn ℝ ∞ (fun p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => J.first p.2) {p | p.1 ∈ U} :=
    (J.first.contDiff.comp contDiff_snd).contDiffOn
  have hB : ContDiffOn ℝ ∞ (fun p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => J.second p.2) {p | p.1 ∈ U} :=
    (J.second.contDiff.comp contDiff_snd).contDiffOn
  exact (contDiffOn_transformedBackgroundMooreField hα hB₀ hJ hT hp hB).sub hF

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ParameterJetFields.mooreOperator_periodic
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α) {z : Z} (hz : z ∈ U) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    C.mooreOperator J hα (z,v) ∈ OAI.Analysis.Normed.Function.Holder.latticeHolder e b := by
  have hmain := transformedBackgroundMooreField_periodic e b hr hα
    (C.background z) (C.jacobian z) (C.curvature z) (J.first v) (J.second v)
    (C.background_periodic z hz) (C.jacobian_periodic z hz)
    (C.curvature_periodic z hz) (J.first_periodic v) (J.second_periodic v)
  exact (OAI.Analysis.Normed.Function.Holder.latticeHolder e b).sub_mem hmain (C.source_periodic z hz)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def ParameterJetFields.periodicOperator (C : ParameterJetFields r α U e b)
    (J : LatticeJetLifts hΩK α e b) (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α)
    (p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e b := by
  classical
  exact if hz : p.1 ∈ U then
    ⟨C.mooreOperator J hα p,C.mooreOperator_periodic J hr hα hz p.2⟩ else 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ParameterJetFields.coe_periodicOperator (C : ParameterJetFields r α U e b)
    (J : LatticeJetLifts hΩK α e b) (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α)
    (p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hp : p.1 ∈ U) :
    (C.periodicOperator J hr hα p).val = C.mooreOperator J hα p := by
  simp only [ParameterJetFields.periodicOperator,dite_eq_left hp]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ParameterJetFields.contDiffOn_periodicOperator (C : ParameterJetFields r α U e b)
    (J : LatticeJetLifts hΩK α e b) (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α)
    (hU : IsOpen U) : ContDiffOn ℝ ∞ (C.periodicOperator J hr hα) {p | p.1 ∈ U} := by
  apply OAI.Analysis.Normed.Operator.ClosedSubspace.contDiffOn_infty_of_isometry
    (OAI.Analysis.Normed.Function.Holder.latticeHolder (K := {x | r x ≤ 0}) (α := α) e b).subtypeₗᵢ (hU.preimage continuous_fst)
  exact (C.contDiffOn_mooreOperator J hα).congr
    (fun p hp => C.coe_periodicOperator J hr hα p hp)

end OAI.Analysis.PDE.Schauder
end
end WrapFile1920
