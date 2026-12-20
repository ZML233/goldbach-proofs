import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part094
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part096
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part097
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part098
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part099

noncomputable section WrapFile1865
noncomputable section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def IsCompactLowerFamily {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : I → X →L[ℝ] Y) : Prop :=
  ∀ i : ℕ → I, ∃ (φ : ℕ → ℕ) (L : X →L[ℝ] Y) (C : ℝ),
    StrictMono φ ∧ 0 ≤ C ∧ (∀ x, ‖x‖ ≤ C*‖L x‖) ∧
      Tendsto (fun k => A (i (φ k))) atTop (𝓝 L)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def HasLowerOperatorLimit {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : I → X →L[ℝ] Y) (i : ℕ → I) : Prop :=
  ∃ (φ : ℕ → ℕ) (L : X →L[ℝ] Y) (C : ℝ),
    StrictMono φ ∧ 0 ≤ C ∧ (∀ x, ‖x‖ ≤ C*‖L x‖) ∧
      Tendsto (fun k => A (i (φ k))) atTop (𝓝 L)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasLowerOperatorLimit.of_continuous
    {X Y I Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace Z]
    (A : Z → X →L[ℝ] Y) (f : I → Z) (i : ℕ → I)
    (φ : ℕ → ℕ) (z : Z) (hφ : StrictMono φ)
    (hlim : Tendsto (fun k => f (i (φ k))) atTop (𝓝 z))
    (hA : Continuous A) (hb : ∃ C > 0, ∀ x, ‖x‖ ≤ C * ‖A z x‖) :
    HasLowerOperatorLimit (fun j => A (f j)) i := by
  obtain ⟨C,hC,hb⟩ := hb
  exact ⟨φ,A z,C,hφ,hC.le,hb,(hA.tendsto z).comp hlim⟩

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformInverseFirstGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformInverseFirstSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformInverseSecondGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformInverseSecondSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformInverseC2Bounded {Ω D : Set (CoordinateSpace (n+1) 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := NormedSpace.toIsBoundedSMul
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformInverseC2Continuous {Ω D : Set (CoordinateSpace (n+1) 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := IsBoundedSMul.continuousSMul

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def pathMooreLinearization
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (s : SmoothPathSolution e lat r B₀ F₀ F₁) :
    OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := d.exponent/2) e lat →L[ℝ]
      OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ℝ (d.exponent/2) :=
  restrictedMooreDerivative hΩK (div_nonneg d.exponent_pos.le (by norm_num)) e lat
    (OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf d.exponent_pos.le (d.jets s))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def UniformRestrictedInverseBound
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (C : ℝ) : Prop :=
  ∀ (s : SmoothPathSolution e lat r B₀ F₀ F₁)
      (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := d.exponent/2) e lat),
      ‖u‖ ≤ C * ‖restrictedMooreDerivative hΩK (div_nonneg d.exponent_pos.le (by norm_num)) e lat
        (OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf d.exponent_pos.le (d.jets s)) u‖

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasC3CompactLimit.lower_operator_limit
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (seq : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁)
    (hcompact : HasC3CompactLimit e lat d seq) :
    HasLowerOperatorLimit (pathMooreLinearization e lat d) seq := by
  have hβ : 0 < d.exponent/2 := div_pos d.exponent_pos (by norm_num)
  have hβ1 : d.exponent/2 < 1 := by linarith [d.exponent_lt_one]
  obtain ⟨φ,g,ψ,hφ,hlim,hψ,hψp,hgp,hfield,hpos⟩ := hcompact
  have hb := restrictedMooreDerivative_bounded_below (n := n+1) (hΩD := hΩK)
    (by omega) e lat hK hr hrper hbounded hreg hrpos hβ hβ1 g hgp ψ hψ hψp hpos hfield
  exact OAI.Analysis.PDE.Dirichlet.HasLowerOperatorLimit.of_continuous
    (restrictedMooreDerivative hΩK hβ.le e lat)
    (fun s => OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf d.exponent_pos.le (d.jets s)) seq φ g hφ hlim
    (continuous_restrictedMooreDerivative hΩK hβ.le e lat) hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.compact_lower_path_linearization
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    IsCompactLowerFamily (pathMooreLinearization e lat d) := by
  have hne : {x | r x ≤ 0}.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty {x | r x ≤ 0})
    exact ⟨x,x.property⟩
  intro seq
  exact OAI.Analysis.PDE.Dirichlet.HasC3CompactLimit.lower_operator_limit e lat hK d hr hrper hbounded hreg hrpos seq
    (OAI.Analysis.PDE.Dirichlet.InteriorThirdPathData.exists_C3_compact_limit e lat hK d hr hB₀ hF₀ hF₁
      hrper hBper hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁ seq)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.uniform_restricted_inverse_bound
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ C > 0, UniformRestrictedInverseBound e lat d C := by
  exact uniform_lower_bound_of_subsequence_lower_bound (pathMooreLinearization e lat d)
    (OAI.Analysis.PDE.Dirichlet.InteriorThirdPathData.compact_lower_path_linearization e lat hK d hr hB₀ hF₀ hF₁
      hrper hBper hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1865

noncomputable section WrapFile1868
noncomputable section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Schauder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformDirichletFirstGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformDirichletFirstSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformDirichletSecondGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformDirichletSecondSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def UniformPathMooreSolvability
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (C : ℝ) : Prop :=
  ∀ (s : SmoothPathSolution e lat r B₀ F₀ F₁)
    (f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := d.exponent/2) e lat),
    ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (d.exponent/2), ‖U‖ ≤ C*‖f‖ ∧
      U ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      ∀ x : {x | r x ≤ 0},
        OAI.OLinearAlgebra.Moore.mooreDifferential (n+1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x)
          (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK (d.exponent/2) OAI.Analysis.Calculus.Quaternion.fourSlots U) x) =
            OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.uniform_moore_dirichlet_solvability
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ C > 0, UniformPathMooreSolvability e lat d C := by
  obtain ⟨C,hC,hbound⟩ := OAI.Analysis.PDE.Dirichlet.InteriorThirdPathData.uniform_restricted_inverse_bound
    e lat hK d hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁
  refine ⟨C,hC,?_⟩
  intro s f
  have hψ : ContDiff ℝ 3 (fun y => B₀ y+s.u y) := (hB₀.add s.smooth).of_le (by norm_num)
  have hψpos := quaternionHessian_posDef_on_regular_sublevel
    (hr.of_le (by simp)) hreg (hψ.of_le (by norm_num))
    (contDiff_densityPath hF₀ hF₁ s.t).continuous
    (fun x hx => densityPath_pos (hpos₀ x hx) (hpos₁ x hx) s.parameter)
    s.positive s.equation
  apply moore_solution_estimate_of_restricted_bound (hΩD := hΩK)
    (by omega) e lat hK hr hrper hbounded hreg hrpos
    (div_pos d.exponent_pos (by norm_num)) (by linarith [d.exponent_lt_one])
    (OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf d.exponent_pos.le (d.jets s)) C (hbound s)
    (fun y => B₀ y+s.u y) hψ (hBper.add s.periodic) hψpos _ f
  intro x
  exact quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots
    (OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf d.exponent_pos.le (d.jets s)) _ x
    (by
      rw [OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_lowerHalf]
      exact d.jet_second s x)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1868

noncomputable section WrapFile1869
noncomputable section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Schauder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
namespace Inst_uniformClassicalFirstGroup
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance uniformClassicalFirstGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
end Inst_uniformClassicalFirstGroup
open scoped Inst_uniformClassicalFirstGroup
namespace Inst_uniformClassicalFirstSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance uniformClassicalFirstSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
end Inst_uniformClassicalFirstSpace
open scoped Inst_uniformClassicalFirstSpace
namespace Inst_uniformClassicalSecondGroup
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance uniformClassicalSecondGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
end Inst_uniformClassicalSecondGroup
open scoped Inst_uniformClassicalSecondGroup
namespace Inst_uniformClassicalSecondSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance uniformClassicalSecondSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
end Inst_uniformClassicalSecondSpace
open scoped Inst_uniformClassicalSecondSpace

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def UniformPathClassicalEstimate
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (C : ℝ) : Prop :=
  ∀ (s : SmoothPathSolution e lat r B₀ F₀ F₁)
    (f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := d.exponent/2) e lat)
    (w : (CoordinateSpace (n+1) 4) → ℝ), ContDiff ℝ 2 w → LatticePeriodic e lat w →
    (∀ x, r x = 0 → w x = 0) →
    (∀ x (hx : r x < 0),
      mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y)) w x =
        OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val ⟨x,hΩK hx⟩) →
    ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (d.exponent/2), ‖U‖ ≤ C*‖f‖ ∧
      U ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      (∀ x : {x | r x ≤ 0}, w x = OAI.Analysis.Normed.Function.Holder.C2Holder.value U x) ∧
      (∀ x : {x | r x ≤ 0}, fderiv ℝ w x = OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x) ∧
      (∀ x : {x | r x ≤ 0}, fderiv ℝ (fderiv ℝ w) x = OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x)

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.classical_estimate_of_uniform_solvability
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    {C : ℝ} (hsolve : UniformPathMooreSolvability e lat d C) :
    UniformPathClassicalEstimate e lat d C := by
  intro s f w hw hwp hwzero hwL
  have hψ : ContDiff ℝ 2 (fun y => B₀ y+s.u y) := (hB₀.add s.smooth).of_le (by norm_num)
  have hψpos := quaternionHessian_posDef_on_regular_sublevel
    (hr.of_le (by simp)) hreg hψ (contDiff_densityPath hF₀ hF₁ s.t).continuous
    (fun x hx => densityPath_pos (hpos₀ x hx) (hpos₁ x hx) s.parameter)
    s.positive s.equation
  have hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular r (hr.of_le (by simp)) hreg]
  obtain ⟨c,hc,hclower⟩ := periodic_moore_defining_positive_lower (by omega) e lat hK
    (hr.of_le (by simp)) hrper hbounded hψ (hBper.add s.periodic) hrpos hψpos
  obtain ⟨U,hUnorm,hU,hUL⟩ := hsolve s f
  refine ⟨U,hUnorm,hU,?_⟩
  apply moore_classical_eq_banach_jets e lat hK (hr.of_le (by simp)) hrper hbounded
    hclosure (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y))
    (fun x hx => hψpos x hx.le) (fun x hx => hc.trans_le (hclower x hx.le))
    U hU w hw hwp hwzero
  intro x hx
  exact (hwL x hx).trans (hUL ⟨x,hΩK hx⟩).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.uniform_classical_estimate
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ C > 0, UniformPathClassicalEstimate e lat d C := by
  obtain ⟨C,hC,hsolve⟩ := OAI.Analysis.PDE.Dirichlet.InteriorThirdPathData.uniform_moore_dirichlet_solvability
    e lat hK d hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁
  exact ⟨C,hC,OAI.Analysis.PDE.Dirichlet.InteriorThirdPathData.classical_estimate_of_uniform_solvability
    e lat hK d hr hB₀ hF₀ hF₁ hrper hBper hbounded hreg hrpos hpos₀ hpos₁ hsolve⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1869

noncomputable section WrapFile1870
noncomputable section
open Set Module
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Elliptic

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_norm_bound_mono {X : Type*} [Norm X] {P : X → Prop}
    {a b : ℝ} (h : ∃ x : X, ‖x‖ ≤ a ∧ P x) (hab : a ≤ b) :
    ∃ x : X, ‖x‖ ≤ b ∧ P x := by
  obtain ⟨x,hx,hP⟩ := h
  exact ⟨x,hx.trans hab,hP⟩

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
open scoped Inst_uniformClassicalFirstGroup Inst_uniformClassicalFirstSpace Inst_uniformClassicalSecondGroup Inst_uniformClassicalSecondSpace

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem UniformPathClassicalEstimate.second_tangent
    {e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK} {C : ℝ}
    (hsolve : UniformPathClassicalEstimate e lat d C)
    (s : SmoothPathSolution e lat r B₀ F₀ F₁)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x=0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (T S : (CoordinateSpace (n+1) 4) → (CoordinateSpace (n+1) 4)) (hT : ContDiff ℝ 3 T) (hS : ContDiff ℝ 2 S)
    (hTp : LatticePeriodic e lat T) (hSp : LatticePeriodic e lat S)
    (hTtan : ∀ x, r x=0 → fderiv ℝ r x (T x)=0)
    (hStan : ∀ x, r x=0 → fderiv ℝ r x (S x)=0)
    (F : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := d.exponent/2) e lat)
    (hF : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value F.val x = mooreSecondBackgroundForcing
      (fun y => B₀ y+s.u y) B₀ (densityPath F₀ F₁ s.t) T S x) :
    ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (d.exponent/2),
      ‖U‖ ≤ C*‖F‖ ∧ U ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S x = OAI.Analysis.Normed.Function.Holder.C2Holder.value U x) ∧
      (∀ x : {x | r x ≤ 0},
        fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S) x = OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x) ∧
      (∀ x : {x | r x ≤ 0},
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S)) x =
          OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x) := by
  obtain ⟨hw,hwp,hwzero,heq⟩ := s.second_tangent_classical_equation
    hr hreg hB₀ hF₀ hF₁ T S hT hS hTp hSp hTtan hStan
  exact hsolve s F (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S)
    hw hwp hwzero (fun x hx => (heq x hx).trans (hF ⟨x,hΩK hx⟩).symm)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem UniformPathClassicalEstimate.uniform_second_tangent
    {e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK} {C B : ℝ}
    (hsolve : UniformPathClassicalEstimate e lat d C) (hC : 0 < C) (hB : 0 < B)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x=0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (T S : (CoordinateSpace (n+1) 4) → (CoordinateSpace (n+1) 4)) (hT : ContDiff ℝ 3 T) (hS : ContDiff ℝ 2 S)
    (hTp : LatticePeriodic e lat T) (hSp : LatticePeriodic e lat S)
    (hTtan : ∀ x, r x=0 → fderiv ℝ r x (T x)=0)
    (hStan : ∀ x, r x=0 → fderiv ℝ r x (S x)=0)
    (hsource : ∀ s : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ F : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := d.exponent/2) e lat,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value F.val x = mooreSecondBackgroundForcing
          (fun y => B₀ y+s.u y) B₀ (densityPath F₀ F₁ s.t) T S x) ∧ ‖F‖ ≤ B) :
    ∃ M > 0, ∀ s : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (d.exponent/2),
        ‖U‖ ≤ M ∧ U ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
        (∀ x : {x | r x ≤ 0}, OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S x = OAI.Analysis.Normed.Function.Holder.C2Holder.value U x) ∧
        (∀ x : {x | r x ≤ 0},
          fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S) x = OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x) ∧
        (∀ x : {x | r x ≤ 0},
          fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S)) x =
            OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x) := by
  refine ⟨C*B,mul_pos hC hB,?_⟩
  intro s
  obtain ⟨F,eF,nF⟩ := hsource s
  exact exists_norm_bound_mono
    (OAI.Analysis.PDE.Dirichlet.UniformPathClassicalEstimate.second_tangent
      (n := n) (e := e) (lat := lat) (r := r) (B₀ := B₀) (F₀ := F₀) (F₁ := F₁)
      (hΩK := hΩK) (d := d) (C := C) hsolve s hr hreg hB₀ hF₀ hF₁
      T S hT hS hTp hSp hTtan hStan F eF)
    (mul_le_mul_of_nonneg_left nF hC.le)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1870

noncomputable section WrapFile1871
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder
open OAI.Analysis.PDE.Dirichlet
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Elliptic

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
open scoped OAI.Analysis.PDE.Dirichlet.Inst_uniformClassicalFirstGroup OAI.Analysis.PDE.Dirichlet.Inst_uniformClassicalFirstSpace OAI.Analysis.PDE.Dirichlet.Inst_uniformClassicalSecondGroup OAI.Analysis.PDE.Dirichlet.Inst_uniformClassicalSecondSpace

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.uniform_second_tangent_C2Holder_of_classical_estimate
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (_ : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (T S : (CoordinateSpace (n+1) 4) → (CoordinateSpace (n+1) 4)) (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 4 S)
    (hTp : LatticePeriodic e lat T) (hSp : LatticePeriodic e lat S)
    (hTtan : ∀ x, r x=0 → fderiv ℝ r x (T x)=0)
    (hStan : ∀ x, r x=0 → fderiv ℝ r x (S x)=0)
    (hclassical : ∃ C > 0, UniformPathClassicalEstimate e lat d C) :
    ∃ M > 0, ∀ s : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (d.exponent/2),
        ‖U‖ ≤ M ∧ U ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
        (∀ x : {x | r x ≤ 0}, OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S x = OAI.Analysis.Normed.Function.Holder.C2Holder.value U x) ∧
        (∀ x : {x | r x ≤ 0},
          fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S) x = OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x) ∧
        (∀ x : {x | r x ≤ 0},
          fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S)) x =
            OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x) := by
  obtain ⟨B,hB,hsource⟩ := d.uniform_second_background_forcing_half (by omega) e lat hK hr
    hB₀ hF₀ hF₁ hrp hBp hp₀ hp₁ hbounded
    (by obtain ⟨x⟩ := (inferInstance : Nonempty {x | r x ≤ 0}); exact ⟨x,x.property⟩)
    hreg hpos₀ hpos₁ T S hT hS hTp hSp
  obtain ⟨C,hC,hsolve⟩ := hclassical
  exact OAI.Analysis.PDE.Dirichlet.UniformPathClassicalEstimate.uniform_second_tangent
    (n := n) (e := e) (lat := lat) (r := r) (B₀ := B₀) (F₀ := F₀) (F₁ := F₁)
    (hΩK := hΩK) (d := d) (C := C) (B := B) hsolve hC hB
    (hr.of_le (by simp)) hreg (hB₀.of_le (by norm_num))
    (hF₀.of_le (by norm_num)) (hF₁.of_le (by norm_num)) T S
    (hT.of_le (by norm_num)) (hS.of_le (by norm_num)) hTp hSp hTtan hStan hsource

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.uniform_second_tangent_C2Holder
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (T S : (CoordinateSpace (n+1) 4) → (CoordinateSpace (n+1) 4)) (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 4 S)
    (hTp : LatticePeriodic e lat T) (hSp : LatticePeriodic e lat S)
    (hTtan : ∀ x, r x=0 → fderiv ℝ r x (T x)=0)
    (hStan : ∀ x, r x=0 → fderiv ℝ r x (S x)=0) :
    ∃ M > 0, ∀ s : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (d.exponent/2),
        ‖U‖ ≤ M ∧ U ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
        (∀ x : {x | r x ≤ 0}, OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S x = OAI.Analysis.Normed.Function.Holder.C2Holder.value U x) ∧
        (∀ x : {x | r x ≤ 0},
          fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S) x = OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x) ∧
        (∀ x : {x | r x ≤ 0},
          fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S)) x =
            OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x) := by
  apply d.uniform_second_tangent_C2Holder_of_classical_estimate (n := n) e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁ T S hT hS hTp hSp hTtan hStan
  exact OAI.Analysis.PDE.Dirichlet.InteriorThirdPathData.uniform_classical_estimate (n := n) e lat hK d hr
    (hB₀.of_le (by norm_num)) (hF₀.of_le (by norm_num)) (hF₁.of_le (by norm_num))
    hrp hBp hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁

end OAI.Analysis.PDE.Schauder
end
end WrapFile1871

noncomputable section WrapFile1875
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Elliptic OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι I : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [Fintype I]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthFrame1Group : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthFrame1Space : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthFrame2Group : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthFrame2Space : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.uniform_fourth_frame_data
    (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (T : I → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4)) (hT : ∀ i, ContDiff ℝ 4 (T i))
    (hTp : ∀ i, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat (T i)) (k : I)
    (htan : ∀ i, i ≠ k → ∀ x, r x=0 → fderiv ℝ r x (T i x)=0) :
    ∃ M > 0, ∃ Q > 0, ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
      (∀ i, i ≠ k → ∀ j, j ≠ k → ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (d.exponent/2),
        ‖U‖ ≤ M ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u (T i)) (T j) x) ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x =
          fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u (T i)) (T j)) x) ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x =
          fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u (T i)) (T j))) x)) ∧
      ∃ R : I → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ℝ (d.exponent/2),
        (∀ i, ‖R i‖ ≤ Q) ∧
        (∀ i (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.HolderMap.value (R i) x =
          OAI.Analysis.PDE.Elliptic.ellipticTrace (fun y => OAI.Analysis.PDE.Dirichlet.detRealOperator
            (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z => B₀ z+s.u z) y))
            (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u (T i)) (T k)) x) := by
  classical
  let J := {ij : I × I // ij.1 ≠ k ∧ ij.2 ≠ k}
  have hex (ij : J) := d.uniform_second_tangent_C2Holder e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁ (T ij.val.1) (T ij.val.2)
    (hT _) (hT _) (hTp _) (hTp _) (htan _ ij.property.1) (htan _ ij.property.2)
  choose M hM hjets using hex
  have hne : {x | r x ≤ 0}.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty {x | r x ≤ 0})
    exact ⟨x,x.property⟩
  have hrex (i : I) := d.uniform_second_background_forcing_half (by omega) e lat hK
    hr hB₀ hF₀ hF₁ hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁
    (T i) (T k) (hT i) (hT k) (hTp i) (hTp k)
  choose Q hQ hsource using hrex
  let M₀ := (∑ ij, M ij)+1
  let Q₀ := (∑ i, Q i)+1
  have hM₀ : 0 < M₀ := by
    have hs : 0 ≤ ∑ ij, M ij := Finset.sum_nonneg (fun ij _ => (hM ij).le)
    dsimp [M₀]; linarith
  have hQ₀ : 0 < Q₀ := by
    have hs : 0 ≤ ∑ i, Q i := Finset.sum_nonneg (fun i _ => (hQ i).le)
    dsimp [Q₀]; linarith
  have hMM (ij : J) : M ij ≤ M₀ := by
    have hs : M ij ≤ ∑ j, M j :=
      Finset.single_le_sum (fun j _ => (hM j).le) (Finset.mem_univ ij)
    dsimp [M₀]; linarith
  have hQQ (i : I) : Q i ≤ Q₀ := by
    have hs : Q i ≤ ∑ j, Q j :=
      Finset.single_le_sum (fun j _ => (hQ j).le) (Finset.mem_univ i)
    dsimp [Q₀]; linarith
  refine ⟨M₀,hM₀,Q₀,hQ₀,?_⟩
  intro s
  constructor
  · intro i hi j hj
    let ij : J := ⟨(i,j),hi,hj⟩
    obtain ⟨U,hUn,_,hU,hU₁,hU₂⟩ := hjets ij s
    exact ⟨U,hUn.trans (hMM ij),fun x => (hU x).symm,
      fun x => (hU₁ x).symm,fun x => (hU₂ x).symm⟩
  · choose F hF hFn using (fun i => hsource i s)
    refine ⟨fun i => (F i).val,fun i => (hFn i).trans (hQQ i),?_⟩
    intro i x
    exact (hF i x).trans (s.second_field_equation_on_closed_sublevel
      (hr.of_le (by simp)) hreg hB₀ hF₀ hF₁ (T i) (T k)
      (hT i) ((hT k).of_le (by norm_num)) x x.property).symm

end OAI.Analysis.PDE.Schauder
end
end WrapFile1875

noncomputable section WrapFile1892
noncomputable section
open Set Filter Module
open scoped ContDiff Topology ComplexOrder
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Elliptic OAI.OLinearAlgebra.Moore OAI.Analysis.Calculus.SmoothExtension

variable {n m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthChart1Group : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthChart1Space : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthChart2Group : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthChart2Space : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthChart3Group : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthChart3Space : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthChartEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthChartEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4)) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.uniform_fourth_chart_estimate
    (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (e₀ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4)) (k : Fin m)
    (G Q : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4)) (hG : ContDiff ℝ 4 G) (hQ : ContDiff ℝ 3 Q)
    {S D : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4)} (hS : IsOpen S) (hSc : Convex ℝ S)
    (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (hGK : MapsTo G (closure S) {x | r x ≤ 0}) (hGΩ : MapsTo G S {x | r x < 0})
    (hD : IsCompact D) (hDc : Convex ℝ D) (hDS : D ⊆ closure S)
    (hinv : ∀ z ∈ D, (fun y => Q (G y)) =ᶠ[𝓝 z] id)
    (T : Fin m → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4)) (hT : ∀ i, ContDiff ℝ 4 (T i))
    (hTp : ∀ i, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat (T i))
    (htan : ∀ i, i ≠ k → ∀ x, r x=0 → fderiv ℝ r x (T i x)=0)
    (hTg : ∀ i z, z ∈ D →
      T i =ᶠ[𝓝 (G z)] OAI.Analysis.PDE.Elliptic.chartTangentField G Q (e₀ (EuclideanSpace.single i 1))) :
    ∃ C > 0, ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
      OAI.Analysis.PDE.Elliptic.HasFourthHolderBound D (d.exponent/2) (s.u ∘ G) C := by
  have hα : 0 ≤ d.exponent/2 := (half_pos d.exponent_pos).le
  have hα1 : d.exponent/2 ≤ 1 := by linarith [d.exponent_lt_one]
  have hne : {x | r x ≤ 0}.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty {x | r x ≤ 0})
    exact ⟨x,x.property⟩
  obtain ⟨L,hL,hlower⟩ := d.uniform_subtracted_chart_jets (by omega) e lat hK hr
    (hB₀.of_le (by norm_num)) (hF₀.of_le (by norm_num)) (hF₁.of_le (by norm_num))
    hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁ G hG hS hSc hcompact hdiam hGK hGΩ
  obtain ⟨M,hM,R,hR,hframe⟩ := d.uniform_fourth_frame_data e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁ T hT hTp k htan
  obtain ⟨N,hN,hcoeff⟩ := d.uniform_det_coefficient_half
  obtain ⟨C,hC,hchart⟩ := OAI.Analysis.PDE.Elliptic.exists_fourth_chart_bound_of_physical_data e₀ hG hQ hD hDc
    (fun x hx => hGK (hDS hx)) (hΩK := hΩK)
    (fun x hx y hy => hdiam x (hDS hx) y (hDS hy)) hinv hα hα1
    d.lower_pos d.upper_nonneg hN.le
  refine ⟨C*(M+R+L),mul_pos hC (by positivity),?_⟩
  intro s
  obtain ⟨_,Ds,hDs,hDsn⟩ := hlower s
  let g : D → closure S := fun x => ⟨x,hDS x.property⟩
  have hg : Isometry g := fun x y => rfl
  let D' := holderIsometricPullback hα g hg Ds
  have hD'n : ‖D'‖ ≤ L := (norm_holderIsometricPullback_le hα g hg Ds).trans hDsn
  have hD' (x : D) : OAI.Analysis.Normed.Function.Holder.HolderMap.value D' x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (s.u ∘ G))) x := hDs (g x)
  obtain ⟨A,hA,hAn⟩ := hcoeff s
  obtain ⟨hjets,Fs,hFsn,hFs⟩ := hframe s
  exact hchart s.u s.smooth T (fun i => (hT i).of_le (by norm_num)) k hTg
    (fun y => OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z => B₀ z+s.u z) y))
    A hA hAn (fun _ _ => OAI.Analysis.PDE.Dirichlet.detRealOperator_isSymmetric _)
    (fun x hx v => (d.closed_coefficient_bounds (hr.of_le (by simp)) hreg
      (hB₀.of_le (by norm_num)) s x hx v).1)
    (fun x hx v => (d.closed_coefficient_bounds (hr.of_le (by simp)) hreg
      (hB₀.of_le (by norm_num)) s x hx v).2)
    D' hD' M R L hM.le hR.le hL.le hD'n hjets Fs hFsn hFs

end OAI.Analysis.PDE.Schauder
end
end WrapFile1892

noncomputable section WrapFile1903
noncomputable section
open Set Filter Metric Module
open scoped ContDiff Topology ComplexOrder
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Elliptic OAI.OLinearAlgebra.Moore OAI.Analysis.Calculus.SmoothExtension

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthBoundary1Group : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthBoundary1Space : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthBoundary2Group : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthBoundary2Space : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthBoundary3Group : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthBoundary3Space : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.boundary_fourth_estimate
    (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    {a : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4)} (hra : r a = 0) :
    ∃ ρ > 0, ∃ C > 0, ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
      OAI.Analysis.PDE.Elliptic.HasFourthHolderBound (closedBall a ρ ∩ {x | r x ≤ 0}) (d.exponent/2)
        (fun y => B₀ y+s.u y) C := by
  classical
  let e₀ : (EuclideanSpace ℝ (Fin ((n+1)*4))) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) := (OAI.Analysis.PDE.Dirichlet.flattenFourSlots (n+1)).symm
  let k : Fin ((n+1)*4) := ⟨0,by omega⟩
  obtain ⟨c,G,Q,δ,T,hc,hG,hQ,hG0,hchart,hδ,hT,hTp,htan,hTg⟩ :=
    OAI.Analysis.Calculus.SmoothExtension.exists_periodic_fourth_boundary_chart e lat e₀ k hr hrp a (hreg a hra)
  have h0 : (0 : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4)) ∈ closedBall 0 2 := mem_closedBall_self (by norm_num)
  let S := OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k
  let D := closure S ∩ closedBall 0 δ
  have hSC : IsCompact (closure S) := OAI.Analysis.PDE.Elliptic.isCompact_closure_positiveIsometryHalfPatch e₀ k
  have hSc : Convex ℝ S := OAI.Analysis.PDE.Elliptic.convex_positiveIsometryHalfPatch e₀ k
  obtain ⟨hball,hGK,hGΩ⟩ := OAI.Analysis.Calculus.SmoothExtension.fourth_positive_chart_properties e₀ k hra hc G
    (fun z hz => (hchart z hz).2)
  obtain ⟨M,hM,hfourth⟩ := d.uniform_fourth_chart_estimate e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁ e₀ k G Q
    (hG.of_le (by simp)) (hQ.of_le (by simp)) (OAI.Analysis.PDE.Elliptic.isOpen_positiveIsometryHalfPatch e₀ k)
    hSc hSC (OAI.Analysis.PDE.Elliptic.diameter_positiveIsometryHalfPatch e₀ k) hGK hGΩ
    (hSC.inter_right isClosed_closedBall) (hSc.closure.inter (convex_closedBall 0 δ))
    (fun _ hx => hx.1) (fun z hz => (hchart z (hball hz.1)).1)
    T (fun i => (hT i).of_le (by simp)) hTp htan (fun i z hz => hTg i z hz.2)
  have hne : {x | r x ≤ 0}.Nonempty := ⟨a,hra.le⟩
  obtain ⟨L,hL,hlower⟩ := d.uniform_subtracted_chart_jets (by omega) e lat hK hr
    (hB₀.of_le (by norm_num)) (hF₀.of_le (by norm_num)) (hF₁.of_le (by norm_num))
    hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁ G (hG.of_le (by simp))
    (OAI.Analysis.PDE.Elliptic.isOpen_positiveIsometryHalfPatch e₀ k) hSc hSC (OAI.Analysis.PDE.Elliptic.diameter_positiveIsometryHalfPatch e₀ k) hGK hGΩ
  let ε := min δ (1/2)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  let A := ball (0 : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4)) ε ∩ {z | 0 ≤ (e₀.symm z) k}
  have hAS : A ⊆ closure S := by
    intro z hz
    rw [OAI.Analysis.PDE.Elliptic.closure_positiveIsometryHalfPatch]
    refine ⟨?_,hz.2⟩
    have hzε : ‖z‖ < ε := by simpa only [mem_ball,dist_zero_right] using hz.1
    simpa only [mem_closedBall,dist_zero_right,e₀.symm.norm_map] using
      hzε.le.trans (min_le_right δ (1/2))
  have hAD : A ⊆ D := by
    intro z hz
    exact ⟨hAS hz,closedBall_subset_closedBall (min_le_left δ (1/2))
      (ball_subset_closedBall hz.1)⟩
  have hα : 0 ≤ d.exponent/2 := (half_pos d.exponent_pos).le
  have hα1 : d.exponent/2 ≤ 1 := by linarith [d.exponent_lt_one]
  obtain ⟨ρ,hρ,C,hC,hreturn⟩ := OAI.Analysis.PDE.Elliptic.exists_physical_fourth_return hc hr.continuous
    (hQ.of_le (by simp)) (hG.of_le (by simp)) hG0 (hchart 0 h0).1
    (fun z hz => (hchart z hz).2) hra B₀ hB₀ hα hα1 hε
  refine ⟨ρ,hρ,C*(1+L+M),mul_pos hC (by positivity),?_⟩
  intro s
  obtain ⟨hlo,Ds,hDs,hDsn⟩ := hlower s
  have heq : (fun z => (B₀ (G z)+s.u (G z))-B₀ (G z)) = s.u ∘ G := by
    funext z; dsimp only [Function.comp_apply]; ring
  apply hreturn _ ((hB₀.of_le (by norm_num)).add s.smooth) L M hL.le hM.le
  · rw [heq]
    exact ⟨fun x hx => hlo.value x (hAS hx),fun x hx => hlo.first x (hAS hx),
      fun x hx => hlo.second x (hAS hx),fun x hx y hy => hlo.value_sub x (hAS hx) y (hAS hy),
      fun x hx y hy => hlo.first_sub x (hAS hx) y (hAS hy),
      fun x hx y hy => hlo.second_sub x (hAS hx) y (hAS hy)⟩
  · rw [heq]
    intro z hz
    rw [← hDs ⟨z,hAS hz⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le Ds _).trans hDsn
  · rw [heq]
    intro z hz w hw
    rw [← hDs ⟨z,hAS hz⟩,← hDs ⟨w,hAS hw⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le Ds _ _).trans (by
      simpa only [Subtype.dist_eq,dist_eq_norm] using
        mul_le_mul_of_nonneg_right hDsn (Real.rpow_nonneg (dist_nonneg (x := (⟨z,hAS hz⟩ : closure S))
          (y := ⟨w,hAS hw⟩)) (d.exponent/2)))
  · rw [heq]
    exact (hfourth s).restrict hAD hα

end OAI.Analysis.PDE.Schauder
end
end WrapFile1903

noncomputable section WrapFile1873
noncomputable section
open Set Module Metric
open scoped ContDiff ComplexOrder
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Elliptic OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.uniform_remainder_double_field_bounds
    (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    OAI.Analysis.PDE.Dirichlet.UniformPeriodicDoubleFieldBounds e lat r (d.exponent/2)
      (fun s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁ => s.u) := by
  intro T W hT hW hTp hWp hTtan hWtan
  obtain ⟨M,hM,hjets⟩ := d.uniform_second_tangent_C2Holder e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁ T W
    (hT.of_le (by simp)) (hW.of_le (by simp)) hTp hWp hTtan hWtan
  refine ⟨M,hM,?_⟩
  intro s
  obtain ⟨U,hUn,_,_,_,hU₂⟩ := hjets s
  exact OAI.Analysis.PDE.Elliptic.hasDoubleFieldHolderBound_of_C2Holder U hUn (fun x => (hU₂ x).symm)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.interior_fourth_estimate
    (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    {a : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4)} (ha : r a < 0) :
    ∃ ρ > 0, ∃ C > 0, ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
      OAI.Analysis.PDE.Elliptic.HasFourthHolderBound (closedBall a ρ ∩ {x | r x ≤ 0}) (d.exponent/2)
        (fun y => B₀ y+s.u y) C := by
  have hfields := d.uniform_remainder_double_field_bounds e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁
  have hα : 0 ≤ d.exponent/2 := (half_pos d.exponent_pos).le
  have hα1 : d.exponent/2 ≤ 1 := by linarith [d.exponent_lt_one]
  obtain ⟨ρ,hρ,C,hC,hbound⟩ := hfields.interior_fourth_bound hr.continuous hrp hα
    (fun s => s.smooth) ha
  have hc : IsCompact (closedBall a ρ ∩ {x | r x ≤ 0}) :=
    (isCompact_closedBall a ρ).inter_right (isClosed_le hr.continuous continuous_const)
  obtain ⟨B,hB⟩ := OAI.Analysis.PDE.Elliptic.exists_fixed_fourth_holder hc B₀ hB₀ hα hα1
  refine ⟨ρ,hρ,C+‖B‖,add_pos_of_pos_of_nonneg hC (norm_nonneg B),?_⟩
  intro s
  have heq : (fun y => (B₀ y+s.u y)-B₀ y) = s.u := by funext y; ring
  have hsub : OAI.Analysis.PDE.Elliptic.HasFourthHolderBound (closedBall a ρ ∩ {x | r x ≤ 0}) (d.exponent/2)
      (fun y => (B₀ y+s.u y)-B₀ y) C := by
    rw [heq]
    exact hbound s
  exact OAI.Analysis.PDE.Elliptic.restored_fourth_holder ((hB₀.of_le (by norm_num)).add s.smooth)
    (hB₀.of_le (by norm_num)) hsub B hB

end OAI.Analysis.PDE.Schauder
end
end WrapFile1873

noncomputable section WrapFile1906
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Elliptic OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.uniform_fourth_holder
    (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ C > 0, ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
      OAI.Analysis.PDE.Elliptic.HasFourthHolderBound {x | r x ≤ 0} (d.exponent/2) (fun y => B₀ y+s.u y) C := by
  apply OAI.Analysis.PDE.Dirichlet.uniform_fourth_holder_of_local e lat hK hr.continuous hrp hbounded
    (fun s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁ => fun y => B₀ y+s.u y)
    (fun s => (hB₀.of_le (by norm_num)).add s.smooth)
    (fun s => hBp.add s.periodic) (half_pos d.exponent_pos)
  intro x hx
  rcases eq_or_lt_of_le hx with hboundary | hinterior
  · exact d.boundary_fourth_estimate e lat hK hr hB₀ hF₀ hF₁ hrp hBp hp₀ hp₁
      hbounded hreg hrpos hpos₀ hpos₁ hboundary
  · exact d.interior_fourth_estimate e lat hK hr hB₀ hF₀ hF₁ hrp hBp hp₀ hp₁
      hbounded hreg hrpos hpos₀ hpos₁ hinterior

end OAI.Analysis.PDE.Schauder
end
end WrapFile1906

noncomputable section WrapFile1907
noncomputable section
open Set Filter Module
open scoped Topology ContDiff ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Elliptic OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_densityPath_solvable_of_open
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F : (CoordinateSpace (n+1) 4) → ℝ}
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ ∞ B₀) (hF : ContDiff ℝ ∞ F)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hFp : LatticePeriodic e lat F)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hbase : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet (n+1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hpos : ∀ x, r x ≤ 0 → 0 < F x)
    (hopen : ∀ s : SmoothPathSolution e lat r B₀ (initialDensity B₀ r) F,
      ∀ᶠ t in 𝓝 s.t, t ∈ Icc (0 : ℝ) 1 →
        SmoothPathSolvable e lat r B₀ (initialDensity B₀ r) F t) :
    ∀ t ∈ Icc (0 : ℝ) 1, SmoothPathSolvable e lat r B₀ (initialDensity B₀ r) F t := by
  let : Nonempty {x | r x ≤ 0} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0} := fun x hx => (show r x < 0 from hx).le
  have hF₀ := contDiff_initialDensity_infty hB₀ hr
  have hp₀ := initialDensity_periodic e lat hBp hrp
  have hpos₀ : ∀ x, r x ≤ 0 → 0 < initialDensity B₀ r x := fun x hx =>
    initialDensity_pos (hB₀.of_le (by simp)) (hr.of_le (by simp)) (hbase x hx) (hrpos x hx)
  obtain ⟨d⟩ := nonempty_initialPathData (hΩK := hΩD) e lat hK hr hB₀ hF
    hrp hBp hFp hbounded hne hreg hrpos hbase hdet hpos
  have hfourth := d.uniform_fourth_holder e lat hK hr (hB₀.of_le (by simp))
    (hF₀.of_le (by simp)) (hF.of_le (by simp)) hrp hBp hp₀ hFp hbounded hreg hrpos hpos₀ hpos
  have hlimits : HasC4PathLimits e lat d := hasC4PathLimits_of_uniform_fourth e lat hK d hr
    (hB₀.of_le (by simp)) (hF₀.of_le (by simp)) (hF.of_le (by simp))
    hrp hBp hp₀ hFp hbounded hne hreg hpos₀ hpos hfourth
  apply OAI.Analysis.PDE.Dirichlet.SmoothPathSolvable.all_parameters e lat
  · exact ⟨OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.initial e lat r B₀ F
      (hr.of_le (by simp)) (hB₀.of_le (by simp)) hrp hbase hrpos,rfl⟩
  · exact OAI.Analysis.PDE.Dirichlet.InteriorThirdPathData.sequentially_closed_of_C4_limits e lat hK d hr
      (hB₀.of_le (by simp)) (hF₀.of_le (by simp)) (hF.of_le (by simp))
      hrp hBp hbounded hreg hpos₀ hpos hlimits
  · exact hopen

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1907

noncomputable section WrapFile0802
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Metric MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_output_X0_lower {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hv : ∀ η ∈ K, ‖gaussianVelocity η‖ < 1) (A N F B : ℝ)
    (hA : 0 ≤ A) (hN : 0 ≤ N) (hF : 0 ≤ F) (hB : 0 ≤ B) :
    ∃ c h₀ L₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ 10000 ≤ L₀ ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
      (h L : ℝ), 0 < h → h ≤ h₀ → L₀ ≤ L →
      ∀ {ι : Type} [Fintype ι] (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ),
      (∀ k, 0 < κ k) →
      (∀ k i, ∃ m : ℤ, inner ℝ (packetSpatialFrequency (κ k) (v k))
        (R (EuclideanSpace.single i 1)) = (m : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      (Fintype.card ι : ℝ) ≤ N / h ^ (n + 2) →
      (∀ k, κ k ≤ F / h) → (∀ k, ‖(⟨cR k, cI k⟩ : ℂ)‖ ≤ B) →
      (∀ k, (∑ i, |v k i| ^ 2) ≤ 1 / 1600) →
      ∀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3, h * L ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ →
      ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4 * (h * L) →
      ∀ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ,
      ContDiffOn ℝ 2 u {x | spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0} →
      ContinuousOn u {x | spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0} →
      (∀ x, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 → u x ≤ 0) →
      (∀ x, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0 →
        (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w =>
          largeBackground (n + 1) h * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + u w) x)).PosSemidef) →
      (∀ x, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0 →
        OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w =>
          largeBackground (n + 1) h * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + u w) x) =
        largeBackground (n + 1) h *
          (physicalLatticeCurrent R h (h * L) κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z x) 0 0).re) →
      c * h ^ 2 * L ^ (1 - (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        (gaussianDerivativeOrder (n + 1) : ℝ)) *
        (∫ y in physicalSpatialCell R,
          ‖packetBaseWave κ cR cI v (physicalNullTime (n + 1) (z (0, 0))) y‖ ^
            (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)))) ≤
      ∫ x in spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z),
        (-u x) * (physicalLatticeCurrent R h (h * L) κ cR cI v
          (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z x) 0 0).re := by
  obtain ⟨c, C, h₀, L₀, hc, hC, hh₀, hh₀1, hL₀, hpoint⟩ :=
    packet_output_pointwise_gain hK hpos hv A N F B hA hN hF hB
  obtain ⟨v₀, hv₀, hvol⟩ := physicalOutputPatch_volume_semiclassical (n + 1)
  let p : ℝ := ((n : ℝ) + 2) / ((n : ℝ) + 1)
  have hp : 0 < p := by dsimp [p]; positivity
  refine ⟨c * v₀ / C ^ p, h₀, L₀, by positivity, hh₀, hh₀1, hL₀, ?_⟩
  intro R h L hh hsmall hL ι _ κ cR cI v hκ hm hf hs hcount hfreq hcoeff hvel
    z ht ht' u hu huc hu0 hPSD hPDE
  have hL0 : 0 < L := by linarith
  have ha : 0 < h * L := mul_pos hh hL0
  let τ := OAI.Analysis.PDE.Green.energyComplexTime z
  let P := physicalOutputPatch (d := n + 1) (h * L) τ (Real.sqrt L)⁻¹
  have hγ0 : 0 ≤ (Real.sqrt L)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg L)
  have hγ1 : (Real.sqrt L)⁻¹ ≤ (1 / 100 : ℝ) := by
    have h100 : 100 ≤ Real.sqrt L := by
      rw [Real.le_sqrt (by norm_num) hL0.le]
      norm_num
      linarith
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100) h100
  have hPc : IsCompact P := isCompact_physicalOutputPatch (h * L) τ (Real.sqrt L)⁻¹ ha ht hγ0 hγ1
  have hPT := physicalOutputPatch_subset (d := n + 1) (h * L) τ (Real.sqrt L)⁻¹ ha ht hγ0 hγ1
  let den : ℝ := C * h ^ (2 * (n + 1)) * L ^ ((gaussianDerivativeOrder (n + 1) : ℝ) + (n + 1))
  let w := packetBaseWave κ cR cI v (physicalNullTime (n + 1) (z (0, 0)))
  let g : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) → ℝ := fun y => (‖w y‖ ^ 2 / den) ^ p
  have hden : 0 < den := by dsimp [den]; positivity
  have hw : Continuous w := continuous_finiteWave _ _
  have hgc : Continuous g :=
    ((hw.norm.pow 2).div_const den).rpow_const (fun _ => Or.inr hp.le)
  let f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ := fun x => (-u x) *
    (physicalLatticeCurrent R h (h * L) κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z x) 0 0).re
  have hfi := integrable_packet_weighted_physicalCell R h (h * L) hh ha κ cR cI v z ht huc
  have hf0 (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hx : spatialDefiningFunction (n + 1) (h * L) τ x < 0) : 0 ≤ f x := by
    apply mul_nonneg (neg_nonneg.mpr (hu0 x hx.le))
    apply le_of_lt
    apply physicalLatticeCurrent_time_pos R h (h * L) hh ha.ne' κ cR cI v
    · rw [physicalToNullCurrentPoint_fiber_imaginary]
      exact (OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular (h * L) τ ha ht
        (hx.le.trans (by norm_num))).1
    · rw [physicalToNullCurrentPoint_fiber_imaginary]
      exact hx.le
  have hlow (y : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)) (_hy : y ∈ closedPhysicalSpatialCell R)
      (q : Option (Fin (n + 1)) → ℂ) (hq : q ∈ P) :
      (c * h ^ 2) * g y ≤ f (spatialPacketEmbedding (n + 1) y q) :=
    hpoint R h L hh hsmall hL κ cR cI v hκ hm hf hs hcount hfreq hcoeff hvel
      z ht ht' u hu huc hu0 hPSD hPDE y q hq
  have hraw := physical_patch_integral_lower R (h * L) τ
    (OAI.Analysis.PDE.Green.isOpen_physical_fiber (h * L) τ ha ht).measurableSet
    hPc.measurableSet hPT hPc.measure_ne_top hfi
    (hgc.continuousOn.integrableOn_compact (isCompact_closedPhysicalSpatialCell R)) hf0
    (c * h ^ 2) hlow
  have hg0 : 0 ≤ ∫ y in physicalSpatialCell R, g y :=
    integral_nonneg (fun y => Real.rpow_nonneg (div_nonneg (sq_nonneg _) hden.le) p)
  have hvbound := hvol h L τ hh (hL₀.trans hL) ht ht'
  have hsmallvol := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hvbound (mul_nonneg hc.le (sq_nonneg h))) hg0
  have hbound := hsmallvol.trans hraw
  let D : ℝ := (C ^ p)⁻¹ * (h ^ (2 * (n + 2)))⁻¹ *
    L ^ (-p * ((gaussianDerivativeOrder (n + 1) : ℝ) + (n + 1)))
  have hgeq : g = fun y => D * ‖w y‖ ^ (2 * p) := by
    funext y
    exact output_normalized_power n hC hh hL0 (norm_nonneg (w y))
  rw [hgeq, integral_const_mul] at hbound
  change (c * h ^ 2) * (v₀ * h ^ (2 * (n + 2)) * L ^ (n + 3)) *
    (D * (∫ y in physicalSpatialCell R, ‖w y‖ ^ (2 * p))) ≤ _ at hbound
  rw [← mul_assoc, output_volume_weight_scale n c v₀ C hh hL0] at hbound
  exact hbound

end OAI.Analysis.PDE.Concentration
end
end WrapFile0802

noncomputable section WrapFile0804
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Metric MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_output_X0_normalized {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hcap : ∀ η ∈ K, ‖gaussianVelocity η‖ ≤ 1 / 40) (A : ℝ) (hA : 0 ≤ A) :
    ∃ c h₀ L₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ 10000 ≤ L₀ ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ (h L : ℝ), 0 < h → h ≤ h₀ → L₀ ≤ L →
      ∀ {ι : Type} [Fintype ι] (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
      (m : ι → Option (Fin (n + 1)) → ℤ), Function.Injective m →
      (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k))
        (R (EuclideanSpace.single i 1)) = (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      (∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) →
      ∀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3, h * L ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ →
      ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4 * (h * L) →
      ∀ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ,
      ContDiffOn ℝ 2 u {x | spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0} →
      ContinuousOn u {x | spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0} →
      (∀ x, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 → u x ≤ 0) →
      (∀ x, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0 →
        (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w =>
          largeBackground (n + 1) h * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + u w) x)).PosSemidef) →
      (∀ x, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0 →
        OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w =>
          largeBackground (n + 1) h * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + u w) x) =
        largeBackground (n + 1) h *
          (physicalLatticeCurrent R h (h * L) κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z x) 0 0).re) →
      c * h ^ 2 * L ^ (1 - (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        (gaussianDerivativeOrder (n + 1) : ℝ)) *
        (∫ y in physicalSpatialCell R,
          ‖packetBaseWave κ cR cI v (physicalNullTime (n + 1) (z (0, 0))) y‖ ^
            (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)))) ≤
      ∫ x in spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z),
        (-u x) * (physicalLatticeCurrent R h (h * L) κ cR cI v
          (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z x) 0 0).re := by
  obtain ⟨N, hN, hcount⟩ := compact_angular_frequency_count hK
  obtain ⟨F, hF, hfreq⟩ := compact_packet_frequency_bound hK
  have hv : ∀ η ∈ K, ‖gaussianVelocity η‖ < 1 := by
    intro η hη
    linarith [hcap η hη]
  obtain ⟨c, h₀, L₀, hc, hh₀, hh₀1, hL₀, hbound⟩ :=
    packet_output_X0_lower hK hpos hv A N F 1 hA hN.le hF.le (by norm_num)
  refine ⟨c, h₀, L₀, hc, hh₀, hh₀1, hL₀, ?_⟩
  intro R hR h L hh hsmall hL ι _ κ cR cI v m hinj hκ hm hf hs hnorm
  apply hbound R h L hh hsmall hL κ cR cI v hκ (fun k i => ⟨m k i, hm k i⟩) hf hs
  · apply (le_div_iff₀ (pow_pos hh (n + 2))).mpr
    exact hcount R hR h hh (hsmall.trans hh₀1) _ m hinj hf hm
  · intro k
    exact hfreq (v k) hh (hκ k) (hf k)
  · exact packet_coefficient_le_one R κ cR cI v m hinj hm hnorm
  · intro k
    exact packet_velocity_bound (v k) hh (hκ k) (hcap _ (hf k))

end OAI.Analysis.PDE.Concentration
end
end WrapFile0804

noncomputable section WrapFile1784
open Set Metric Filter Module
open scoped Topology ContDiff Matrix.Norms.Elementwise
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
local instance positiveDualGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance positiveDualSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance positiveSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance positiveSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def DeformationFields.PositiveAt (C : DeformationFields r α I Φ B₀ f)
    (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (p : ℝ × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) : Prop :=
  ∀ x : {x | r x ≤ 0}, ∀ z ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
    0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField hα J.first J.second p) x) z).re

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicDeformationFields.eventually_positive_hessianField
    (C : PeriodicDeformationFields r α I Φ B₀ f e b) (J : LatticeJetLifts hΩK α e b)
    {K : Set V} (hK : IsCompact K) (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hα : 0 ≤ α) (hI : IsOpen I) (h0 : 0 ∈ I) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hpos : C.fields.PositiveAt J hα (0,v₀)) :
    ∀ᶠ p : ℝ × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) in 𝓝 (0,v₀), p.1 ∈ I ∧ C.fields.PositiveAt J hα p := by
  have hopen : IsOpen {p : ℝ × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) | p.1 ∈ I} := hI.preimage continuous_fst
  have hA : ContinuousAt (C.fields.hessianField hα J.first J.second) (0,v₀) :=
    ((C.fields.contDiffOn_hessianField hα J.first J.second (0,v₀) h0).contDiffAt
      (hopen.mem_nhds h0)).continuousAt
  have hnear : ∀ᶠ p : ℝ × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) in 𝓝 (0,v₀), p.1 ∈ I := hopen.mem_nhds h0
  have hp := eventually_unit_positive_periodic_holder e b hK hr hrp hbounded
    (C.fields.hessianField hα J.first J.second) hA
    (hnear.mono (fun p hp => C.hessianField_periodic J hrp hα hp p.2)) hpos
  exact hnear.and hp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicDeformationFields.exists_implicit_curve_near
    (C : PeriodicDeformationFields r α I Φ B₀ f e b) (J : LatticeJetLifts hΩK α e b)
    (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hα : 0 ≤ α) (hI : IsOpen I) (h0 : 0 ∈ I) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hzero : C.periodicOperator J hrp hα (0,v₀) = 0)
    (hder : ((fderiv ℝ (C.periodicOperator J hrp hα) (0,v₀)).comp
      (ContinuousLinearMap.inr ℝ ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))).IsInvertible)
    {N : Set (ℝ × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))} (hN : N ∈ 𝓝 (0,v₀)) :
    ∃ v : ℝ → (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b), ContDiffAt ℝ ∞ v 0 ∧ v 0 = v₀ ∧
      ∀ᶠ t in 𝓝 0, (t,v t) ∈ N ∧ C.periodicOperator J hrp hα (t,v t) = 0 := by
  let : Fact (IsOpen {x | r x < 0}) := ⟨isOpen_lt hr continuous_const⟩
  have hopen : IsOpen {p : ℝ × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) | p.1 ∈ I} := hI.preimage continuous_fst
  have hQ := (C.contDiffOn_periodicOperator J hrp hα hI (0,v₀) h0).contDiffAt
    (hopen.mem_nhds h0)
  exact exists_smooth_implicit_curve (C.periodicOperator J hrp hα) v₀ hQ hzero hder hN

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicDeformationFields.exists_positive_implicit_curve
    (C : PeriodicDeformationFields r α I Φ B₀ f e b) (J : LatticeJetLifts hΩK α e b)
    {K : Set V} (hK : IsCompact K) (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hα : 0 ≤ α) (hI : IsOpen I) (h0 : 0 ∈ I) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hzero : C.periodicOperator J hrp hα (0,v₀) = 0)
    (hder : ((fderiv ℝ (C.periodicOperator J hrp hα) (0,v₀)).comp
      (ContinuousLinearMap.inr ℝ ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))).IsInvertible)
    (hpos : C.fields.PositiveAt J hα (0,v₀)) :
    ∃ v : ℝ → (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b), ContDiffAt ℝ ∞ v 0 ∧ v 0 = v₀ ∧
      ∀ᶠ t in 𝓝 0, t ∈ I ∧ C.periodicOperator J hrp hα (t,v t) = 0 ∧
        C.fields.PositiveAt J hα (t,v t) := by
  let N : Set (ℝ × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) := {p | p.1 ∈ I ∧ C.fields.PositiveAt J hα p}
  have hN : N ∈ 𝓝 (0,v₀) := C.eventually_positive_hessianField J hK hr hrp hbounded hα hI h0 v₀ hpos
  obtain ⟨v,hv,hv0,hev⟩ := C.exists_implicit_curve_near J hr hrp hα hI h0 v₀ hzero hder hN
  refine ⟨v,hv,hv0,?_⟩
  filter_upwards [hev] with t ht
  exact ⟨ht.1.1,ht.2,ht.1.2⟩

end OAI.Analysis.PDE.Schauder
end
end WrapFile1784

noncomputable section WrapFile1793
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
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance baseDualGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance baseDualSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance baseSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance baseSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance baseEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance baseEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance baseMapGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance baseMapSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance baseC2Bounded : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance baseC2Continuous : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem DeformationFields.background_zero_eq
    (C : DeformationFields r α I Φ B₀ f) (h0 : 0 ∈ I)
    (hΦ : ∀ x, Φ (0,x) = x) (B : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α))
    (hB : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative B x = fderiv ℝ (fderiv ℝ B₀) x) :
    C.background 0 = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM B := by
  change C.background 0 = B.val.2.2
  exact C.background_zero_eq_field h0 hΦ B.val.2.2 hB

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem DeformationFields.background_add_second_eq
    (C : DeformationFields r α I Φ B₀ f) (J : LatticeJetLifts hΩK α e b)
    (h0 : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x) (B : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α))
    (hB : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative B x = fderiv ℝ (fderiv ℝ B₀) x)
    (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) : C.background 0 + J.second v = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM (B+v.val) := by
  have hb : C.background 0 = B.val.2.2 :=
    C.background_zero_eq_field h0 hΦ B.val.2.2 hB
  have hv : J.second v = v.val.val.2.2 :=
    OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective (J.second_value v)
  change C.background 0 + J.second v = B.val.2.2 + v.val.val.2.2
  exact congrArg₂ (· + ·) hb hv

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem DeformationFields.hessianField_zero
    (C : DeformationFields r α I Φ B₀ f) (J : LatticeJetLifts hΩK α e b)
    (h0 : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x) (hα : 0 ≤ α) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    C.hessianField hα J.first J.second (0,v) =
      OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots) (C.background 0+J.second v) := by
  exact C.hessianField_zero_general h0 hΦ hα J.first J.second v

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem DeformationFields.hessianField_zero_eq
    (C : DeformationFields r α I Φ B₀ f) (J : LatticeJetLifts hΩK α e b)
    (h0 : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x) (hα : 0 ≤ α) (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hbase : C.background 0+J.second v = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g) :
    C.hessianField hα J.first J.second (0,v) = OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots g := by
  have hb := congrArg (OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)) hbase
  exact (C.hessianField_zero J h0 hΦ hα v).trans hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicDeformationFields.periodicOperator_zero_of_equation
    (C : PeriodicDeformationFields r α I Φ B₀ f e b) (J : LatticeJetLifts hΩK α e b)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (h0 : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x)
    (hα : 0 ≤ α) (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hbase : C.fields.background 0+J.second v = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g)
    (heq : ∀ x : {x | r x ≤ 0},
      OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots g) x) = f x) :
    C.periodicOperator J hrp hα (0,v) = 0 := by
  apply Subtype.ext
  have heq' : ∀ x, OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value
      (OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots) g.val.2.2) x) = f x := heq
  have hz : C.fields.mooreOperator hα J.first J.second (0,v) = 0 := by
    exact C.fields.mooreOperator_zero_of_field h0 hΦ hα J.first J.second v
      g.val.2.2 hbase heq'
  exact (C.coe_periodicOperator J hrp hα (0,v) h0).trans hz

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem DeformationFields.positiveAt_zero_of_quadratic
    (C : DeformationFields r α I Φ B₀ f) (J : LatticeJetLifts hΩK α e b)
    (h0 : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x) (hα : 0 ≤ α) (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hbase : C.background 0+J.second v = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g)
    (hpos : ∀ x : {x | r x ≤ 0}, ∀ z ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
      0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots g) x) z).re) :
    C.PositiveAt J hα (0,v) := by
  unfold DeformationFields.PositiveAt
  rw [C.hessianField_zero_eq J h0 hΦ hα g v hbase]
  exact hpos

end OAI.Analysis.PDE.Schauder
end
end WrapFile1793

noncomputable section WrapFile1789
open Set Metric Filter Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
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

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicDeformationFields.exists_smooth_geometric_curve
    (hn : 1 ≤ n) (C : PeriodicDeformationFields r α I Φ B₀ f e b)
    (J : LatticeJetLifts hΩK α e b) {K : Set V} (hK : IsCompact K)
    (hr : ContDiff ℝ 2 r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hrpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hB : ContDiff ℝ 2 B₀) (hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b B₀)
    (ψ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (hψ : ContDiffOn ℝ 2 ψ {x | r x < 0})
    (hψc : ContinuousOn ψ {x | r x ≤ 0}) (hψp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b ψ)
    (hψpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (hψbd : ∀ x, r x = 0 → ψ x = B₀ x)
    (hψeq : ∀ x, r x < 0 → OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = f x)
    (hbij : ∀ t ∈ I, Function.Bijective (fun x => Φ (t,x)))
    (hi : ContDiffOn ℝ ∞ (fun p : ℝ × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) => OAI.Analysis.PDE.Dirichlet.inverseFamily Φ p.1 p.2) {p | p.1 ∈ I})
    (hper : ∀ t ∈ I, ∀ l : Submodule.span ℤ (Set.range b), ∀ x,
      Φ (t,x+e.symm ((l:P),0)) = Φ (t,x)+e.symm ((l:P),0))
    (hdom : ∀ t ∈ I, ∀ x, r (Φ (t,x)) < 0 ↔ r x < 0)
    (hclosed : ∀ t ∈ I, ∀ x, r (Φ (t,x)) ≤ 0 ↔ r x ≤ 0)
    (hα : 0 ≤ α) (hI : IsOpen I) (h0 : 0 ∈ I) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hzero : C.periodicOperator J hrp hα (0,v₀) = 0)
    (hder : ((fderiv ℝ (C.periodicOperator J hrp hα) (0,v₀)).comp
      (ContinuousLinearMap.inr ℝ ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))).IsInvertible)
    (hpos : ∀ x : {x | r x ≤ 0}, ∀ z ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
      0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.fields.hessianField hα J.first J.second (0,v₀)) x) z).re) :
    ∃ v : ℝ → (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b), ContDiffAt ℝ ∞ v 0 ∧ v 0 = v₀ ∧
      ∀ᶠ t in 𝓝 0, ∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.C2Holder.value (v t).val x = ψ (Φ (t,x))-B₀ (Φ (t,x)) := by
  obtain ⟨v,hv,hv0,he⟩ := C.exists_positive_implicit_curve J hK hr.continuous hrp
    hbounded hα hI h0 v₀ hzero hder hpos
  refine ⟨v,hv,hv0,?_⟩
  filter_upwards [he] with t ht
  have hit : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t) :=
    (contDiff_parameter_space_slice hi ht.1).of_le (by simp)
  have hipt := inverseFamily_preserves_domain (hbij t ht.1) (hdom t ht.1)
  have hipc := inverseFamily_preserves_closed_domain (hbij t ht.1) (hclosed t ht.1)
  have hiv : Function.LeftInverse (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t) (fun x => Φ (t,x)) :=
    Function.leftInverse_invFun (hbij t ht.1).injective
  apply physicalPushback_identified_of_domain hn e b hK hr hrp hbounded hrpos hB hBp
    hψ hψc hψp hψpos hψbd hit hiv
    (fun x hx => (hclosed t ht.1 x).mpr hx)
    (fun x hx => (hipt x).mpr hx) (fun x hx => (hipc x).mpr hx)
    (fun x hx => le_antisymm ((hipc x).mpr hx.le)
      (not_lt.mp (fun h => (ne_of_lt ((hipt x).mp h)) hx)))
    (fun l x => OAI.Analysis.PDE.Dirichlet.inverseFamily_equivariant t (hbij t ht.1) _ (hper t ht.1 l) x) (v t)
  · exact C.fields.pushback_positive_of_domain J hα hr.continuous hB ht.1 (hbij t ht.1) hit
      (hdom t ht.1) (v t) ht.2.2
  · intro y hy
    exact (C.pushback_equation_of_domain J hα hr.continuous hrp hB ht.1 (hbij t ht.1) hit
      (hdom t ht.1) (v t) ht.2.1 y hy).trans (hψeq y hy).symm

end OAI.Analysis.PDE.Schauder
end
end WrapFile1789
