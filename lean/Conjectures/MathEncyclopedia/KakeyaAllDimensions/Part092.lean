import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part077
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part078
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part080
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part081
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part083
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part084
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part085
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part086

noncomputable section WrapFile1765
noncomputable section
open Set Filter Module Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.SmoothExtension

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance geometricCurvesFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance geometricCurvesFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance geometricCurvesSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance geometricCurvesSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure PeriodicDomainDeformation (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r : E → ℝ) where
  map : ℝ × E → E
  radius : ℝ
  radius_pos : 0 < radius
  smooth : ContDiff ℝ ∞ map
  at_zero : ∀ x, map (0,x) = x
  bijective : ∀ t : ℝ, |t| < radius → Function.Bijective (fun x ↦ map (t,x))
  inverse_smooth : ContDiffOn ℝ ∞
    (fun p : ℝ × E ↦ inverseFamily map p.1 p.2) {p | |p.1| < radius}
  equivariant : ∀ t (l : Submodule.span ℤ (Set.range b)) x,
    map (t,x+e.symm ((l:P),0)) = map (t,x)+e.symm ((l:P),0)
  open_domain : ∀ t : ℝ, |t| < radius → ∀ x, r (map (t,x)) < 0 ↔ r x < 0
  closed_domain : ∀ t : ℝ, |t| < radius → ∀ x, r (map (t,x)) ≤ 0 ↔ r x ≤ 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def HasGeometricSolutionCurves
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r ψ B : E → ℝ)
    (hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}) (α : ℝ) : Prop :=
  ∀ D : PeriodicDomainDeformation e b r,
    ∃ U : ℝ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ContDiffAt ℝ 2 U 0 ∧
      ∀ᶠ t in 𝓝 0, ∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) x = ψ (D.map (t,x)) - B (D.map (t,x))

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeShiftHom_injective (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    Function.Injective (OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b) := by
  intro z w h
  apply Subtype.ext
  have he := congrArg (fun x : E ↦ (e x).1) h
  simpa only [OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    ContinuousLinearEquiv.apply_symm_apply] using he

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticePeriodic_add_shift {F : Type*}
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {f : E → F}
    (hf : LatticePeriodic e b f) (x : E) (z : Submodule.span ℤ (Set.range b)) :
    f (x + OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b z) = f x := by
  have hshift : x + OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b z = e.symm ((e x).1 + (z : P),(e x).2) := by
    change x + e.symm ((z : P),0) = _
    simpa only [add_comm] using (lattice_translate_eq e x (z : P)).symm
  rw [hshift,hf x z]

section Geometry
variable [FiniteDimensional ℝ E] [Nontrivial E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_interior_periodicDomainDeformation
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (r : E → ℝ) (hr : Continuous r) (hrp : LatticePeriodic e b r)
    {a : E} (ha : r a < 0) (v : E) :
    ∃ D : PeriodicDomainDeformation e b r,
      D.map =ᶠ[𝓝 (0,a)] (fun p ↦ p.2 + p.1 • v) := by
  obtain ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,hoff,hdom,hgerm⟩ :=
    exists_periodic_sublevel_interior_shift (OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b)
      (latticeShiftHom_injective e b) (OAI.Analysis.Calculus.SmoothExtension.finite_latticeShiftHom_norm e b)
      r hr (latticePeriodic_add_shift e b hrp) ha v
  exact ⟨⟨Φ,d,hd,hΦ,hzero,hbij,hi,(fun t l x ↦ hper t x l),
    (fun t ht x ↦ (hdom t ht x).1),(fun t ht x ↦ (hdom t ht x).2)⟩,hgerm⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_boundary_periodicDomainDeformation
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X ≃ₗᵢ[ℝ] E) (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (r : E → ℝ) (hrp : LatticePeriodic e b r)
    {G : X → E} {P' : E → X} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P')
    {a : E} (hG0 : G 0 = a)
    (hinv : (fun z ↦ P' (G z)) =ᶠ[𝓝 (0 : X)] id)
    (ℓ : X →L[ℝ] ℝ) (c : ℝ)
    (hlevel : ∀ z ∈ ball (0 : X) 1, r (G z) = c + ℓ z)
    (v : X) (hv : ℓ v = 0) :
    ∃ D : PeriodicDomainDeformation e b r,
      (fun p : ℝ × X ↦ D.map (p.1,G p.2)) =ᶠ[𝓝 (0,(0 : X))]
        (fun p ↦ G (p.2 + p.1 • v)) := by
  obtain ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,hlevel',hgerm⟩ :=
    exists_periodic_chart_shift_isometry j (OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b)
      (latticeShiftHom_injective e b) (OAI.Analysis.Calculus.SmoothExtension.finite_latticeShiftHom_norm e b)
      r (latticePeriodic_add_shift e b hrp) hG hP hG0 hinv ℓ c hlevel v hv
  refine ⟨⟨Φ,d,hd,hΦ,hzero,hbij,hi,(fun t l x ↦ hper t x l),?_,?_⟩,hgerm⟩
  · intro t ht x
    rw [hlevel' t ht x]
  · intro t ht x
    rw [hlevel' t ht x]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasGeometricSolutionCurves.contDiffAt_four_interior
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : E → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hc : HasGeometricSolutionCurves e b r ψ B hΩD α)
    (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hψ : ContDiff ℝ 2 ψ) (hB : ContDiff ℝ 4 B) {a : E} (ha : r a < 0) :
    ContDiffAt ℝ 4 ψ a := by
  apply contDiffAt_four_of_interior_geometric_curves (hΩK := hΩD) (α := α)
    (isOpen_lt hr continuous_const) ha hψ hB
  intro v
  obtain ⟨D,hD⟩ := exists_interior_periodicDomainDeformation e b r hr hrp ha v
  obtain ⟨U,hU,he⟩ := hc D
  obtain ⟨O,hO,haO,hgerm⟩ := translation_curve_germs
    (G := id) (S := {x | r x < 0}) (fun x hx ↦ hΩD hx) he hD
  exact ⟨O,hO,haO,U,hU,hgerm⟩

end Geometry
end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1765

noncomputable section WrapFile1795
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {m n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasGeometricSolutionCurves.exists_C4_chart_representative
    [Nontrivial (CoordinateSpace n 4)] (j : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (CoordinateSpace n 4))
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : (CoordinateSpace n 4) → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hc : HasGeometricSolutionCurves e b r ψ B hΩD α)
    (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e b r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hB : ContDiff ℝ ∞ B)
    (G : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4)) (P' : (CoordinateSpace n 4) → (EuclideanSpace ℝ (Fin m))) (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P')
    (load : (CoordinateSpace n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1) {R : ℝ} (hR : 0 < R)
    (hGS : MapsTo G ({x | 0 ≤ ℓ x} ∩ ball 0 R) {x | r x ≤ 0})
    (hPG : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ P' (G y)) =ᶠ[𝓝 x] id)
    (hGP : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ G (P' y)) =ᶠ[𝓝 (G x)] id)
    (c : ℝ) (hlevel : ∀ z ∈ ball (0 : (EuclideanSpace ℝ (Fin m))) 1, r (G z) = -c * ℓ z)
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x)) = load (G x)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧ ∃ g : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 4 g ∧
      EqOn g (ψ ∘ G) ({x | 0 ≤ ℓ x} ∩ closedBall 0 ρ) := by
  apply exists_C4_moore_chart_of_parameter_curves (hΩD := hΩD) (α := α) hr hreg hψ hB G P' hG hP load hl
    ℓ ν hν hR hGS hPG hGP _ hpos he
  intro v hv
  have hzero : (0 : (EuclideanSpace ℝ (Fin m))) ∈ {x | 0 ≤ ℓ x} ∩ ball 0 R := by
    simp only [mem_inter_iff,Set.mem_ofPred_eq,map_zero,le_refl,true_and,mem_ball,dist_self]
    exact hR
  obtain ⟨D,hD⟩ := exists_boundary_periodicDomainDeformation j e b r hrp hG hP rfl
    (hPG 0 hzero) ((-c) • ℓ) 0 (by
      intro z hz
      simpa only [zero_add,smul_apply,smul_eq_mul] using hlevel z hz) v
    (by simp only [smul_apply,hv,smul_zero])
  obtain ⟨U,hU,hvalue⟩ := hc D
  obtain ⟨O,hO,hzeroO,hgerm⟩ := translation_curve_germs hGS hvalue hD
  exact ⟨O,hO,hzeroO,U,hU,hgerm⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1795

noncomputable section WrapFile1796
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Elliptic

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasGeometricSolutionCurves.exists_C4_boundary_representative
    [Nontrivial (CoordinateSpace n 4)] (hn : 1 ≤ n)
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : (CoordinateSpace n 4) → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hc : HasGeometricSolutionCurves e b r ψ B hΩD α)
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hB : ContDiff ℝ ∞ B)
    (load : (CoordinateSpace n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (hpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (he : ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = load x)
    {a : (CoordinateSpace n 4)} (ha : r a = 0) :
    ∃ O : Set (CoordinateSpace n 4), IsOpen O ∧ a ∈ O ∧ ∃ g : (CoordinateSpace n 4) → ℝ, ContDiff ℝ 4 g ∧
      ∀ x ∈ O, r x ≤ 0 → g x = ψ x := by
  let j : (EuclideanSpace ℝ (Fin (n*4))) ≃ₗᵢ[ℝ] (CoordinateSpace n 4) := (flattenFourSlots n).symm
  let r' : (EuclideanSpace ℝ (Fin (n*4))) → ℝ := r ∘ j
  let a' : (EuclideanSpace ℝ (Fin (n*4))) := j.symm a
  let k : Fin (n*4) := ⟨0,by omega⟩
  have hr' : ContDiff ℝ ∞ r' := hr.comp j.toContinuousLinearEquiv.contDiff
  have ha' : r' a' = 0 := by simpa [r',a'] using ha
  have hreg' := regular_level_comp_equiv j.toContinuousLinearEquiv
    (hr.differentiable (by simp)) hreg
  obtain ⟨c,C,G₀,P₀,hcpos,hC,hG₀,hP₀,hGzero,hchart⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_smooth_bounded_coordinate_chart k hr' a' (hreg' a' ha') isOpen_univ (mem_univ a')
  have hinv := (hchart 0 (mem_closedBall_self (by norm_num))).2.1
  obtain ⟨hPa,RV,hRV,W,hW,haW,hballW,hGP₀,hPW⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_inverse_chart_neighborhood (hP₀.of_le (by simp)) (hG₀.of_le (by simp))
      hGzero hinv (show (0 : ℝ) < 1 by norm_num)
  have hpre : IsOpen (G₀ ⁻¹' W) := hW.preimage hG₀.continuous
  have hzero : (0 : (EuclideanSpace ℝ (Fin (n*4)))) ∈ G₀ ⁻¹' W := by simpa only [mem_preimage,hGzero] using haW
  obtain ⟨ε,hε,hεW⟩ := Metric.isOpen_iff.mp hpre 0 hzero
  let R : ℝ := min 1 ε
  have hR : 0 < R := lt_min zero_lt_one hε
  have hR1 : R ≤ 1 := min_le_left _ _
  have hRε : R ≤ ε := min_le_right _ _
  let G : (EuclideanSpace ℝ (Fin (n*4))) → (CoordinateSpace n 4) := j ∘ G₀
  let P' : (CoordinateSpace n 4) → (EuclideanSpace ℝ (Fin (n*4))) := P₀ ∘ j.symm
  have hG : ContDiff ℝ ∞ G := j.toContinuousLinearEquiv.contDiff.comp hG₀
  have hP : ContDiff ℝ ∞ P' := hP₀.comp j.symm.toContinuousLinearEquiv.contDiff
  have hG0 : G 0 = a := by simp [G,hGzero,a']
  have hlevel (z : (EuclideanSpace ℝ (Fin (n*4)))) (hz : z ∈ ball 0 1) : r (G z) = -c * z k := by
    have hb : z ∈ closedBall 0 2 := ball_subset_closedBall (ball_subset_ball (by norm_num) hz)
    have hh := (hchart z hb).2.2.1
    simpa only [ha',sub_zero,r',G,Function.comp_apply] using hh
  have hside (z : (EuclideanSpace ℝ (Fin (n*4)))) (hz : z ∈ ({z | 0 ≤ z k} ∩ ball 0 R)) : r (G z) ≤ 0 := by
    rw [hlevel z (ball_subset_ball hR1 hz.2)]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcpos.le) hz.1
  have hPG (z : (EuclideanSpace ℝ (Fin (n*4)))) (hz : z ∈ ({z | 0 ≤ z k} ∩ ball 0 R)) :
      (fun y ↦ P' (G y)) =ᶠ[𝓝 z] id := by
    have hb : z ∈ closedBall 0 2 :=
      ball_subset_closedBall (ball_subset_ball (hR1.trans (by norm_num)) hz.2)
    simpa only [G,P',Function.comp_apply,j.symm_apply_apply] using (hchart z hb).2.1
  have hGP (z : (EuclideanSpace ℝ (Fin (n*4)))) (hz : z ∈ ({z | 0 ≤ z k} ∩ ball 0 R)) :
      (fun y ↦ G (P' y)) =ᶠ[𝓝 (G z)] id := by
    have hzW : G₀ z ∈ W := hεW (ball_subset_ball hRε hz.2)
    have hw : G z ∈ j.symm ⁻¹' W := by simpa [G] using hzW
    filter_upwards [(hW.preimage j.symm.continuous).mem_nhds hw] with y hy
    change j (G₀ (P₀ (j.symm y))) = y
    rw [hGP₀ _ hy,j.apply_symm_apply]
  obtain ⟨ρ,hρ,hρR,g,hg,hgeq⟩ := hc.exists_C4_chart_representative j
    (hr.of_le (by simp)) hrp hreg hψ hB G P' hG hP load hl
    (EuclideanSpace.proj k) (EuclideanSpace.single k 1) (by simp) hR
    hside hPG hGP c hlevel (fun z hz ↦ hpos _ (hside z hz)) (fun z hz ↦ he _ (hside z hz))
  let O : Set (CoordinateSpace n 4) := (j.symm ⁻¹' W) ∩ P' ⁻¹' ball 0 ρ
  have hO : IsOpen O := (hW.preimage j.symm.continuous).inter (isOpen_ball.preimage hP.continuous)
  have haO : a ∈ O := by
    refine ⟨haW,?_⟩
    change dist (P₀ (j.symm a)) 0 < ρ
    rw [show P₀ (j.symm a) = 0 from hPa,dist_self]
    exact hρ
  refine ⟨O,hO,haO,fun x ↦ g (P' x),hg.comp (hP.of_le (by simp)),?_⟩
  intro x hx hxr
  have hGPx : G (P' x) = x := by
    change j (G₀ (P₀ (j.symm x))) = x
    rw [hGP₀ _ hx.1,j.apply_symm_apply]
  have hPx1 : P' x ∈ ball 0 1 := ball_subset_ball (hρR.trans hR1) hx.2
  have hsign : 0 ≤ (P' x) k := by
    have hh := hlevel (P' x) hPx1
    rw [hGPx] at hh
    nlinarith
  exact (hgeq ⟨hsign,ball_subset_closedBall hx.2⟩).trans (congrArg ψ hGPx)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1796

noncomputable section WrapFile1770
noncomputable section
open Set Module
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicDomainDeformation.nonempty_fields
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r : E → ℝ}
    (D : PeriodicDomainDeformation e b r) {K : Set V} (hK : IsCompact K)
    (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (B f : E → ℝ) (hB : ContDiff ℝ ∞ B) (hf : ContDiff ℝ ∞ f)
    (hBp : LatticePeriodic e b (fderiv ℝ (fderiv ℝ B))) (hfp : LatticePeriodic e b f) :
    Nonempty (OAI.Analysis.PDE.Schauder.PeriodicDeformationFields r α {t | |t| < D.radius} D.map B f e b) := by
  have hI : IsOpen {t : ℝ | |t| < D.radius} := isOpen_lt continuous_abs continuous_const
  obtain ⟨C⟩ := OAI.Analysis.PDE.Schauder.nonempty_deformationFields e b hK hr hrp hbounded hα hα1 hI
    D.map D.smooth D.inverse_smooth D.bijective (fun t ht l x ↦ D.equivariant t l x)
    B f hB hf hBp hfp
  exact ⟨C.toPeriodic e b hrp D.bijective (fun t ht l x ↦ D.equivariant t l x) hBp hfp⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1770

noncomputable section WrapFile1771
noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def HasSmoothGeometricSolutionCurves
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r ψ B : E → ℝ)
    (hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}) (α : ℝ) : Prop :=
  ∀ D : PeriodicDomainDeformation e b r,
    ∃ U : ℝ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ContDiffAt ℝ ∞ U 0 ∧
      ∀ᶠ t in 𝓝 0, ∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) x = ψ (D.map (t,x)) - B (D.map (t,x))

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasSmoothGeometricSolutionCurves.to_two
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : E → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (h : HasSmoothGeometricSolutionCurves e b r ψ B hΩD α) :
    HasGeometricSolutionCurves e b r ψ B hΩD α := by
  intro D
  obtain ⟨U,hU,he⟩ := h D
  exact ⟨U,hU.of_le (by simp),he⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1771

noncomputable section WrapFile0806
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory OAI.Analysis.Calculus.Current
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_packetBaseWave_le {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    ‖packetBaseWave κ cR cI v x y‖ ≤ ∑ i, ‖(⟨cR i, cI i⟩ : ℂ)‖ := by
  have h := norm_finiteWave_le (fun i => packetCycleFrequency (κ i) (v i))
    (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x) y
  simpa only [packetBaseWave, OAI.Analysis.Calculus.Current.phaseComplex_norm] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_packet_power {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ i, 0 ≤ κ i) {p : ℝ} (hp : 0 ≤ p) :
    Continuous (fun z : ℝ × OAI.Analysis.Calculus.Current.SpatialSpace d =>
      ‖packetBaseWave κ cR cI v (physicalNullTime d z.1) z.2‖ ^ p) :=
  (contDiff_packetBaseWave_time_space κ cR cI v hκ).continuous.norm.rpow_const
    (fun _ => Or.inr hp)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_power_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) {p : ℝ} (hp : 0 ≤ p)
    (t : ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    ‖‖packetBaseWave κ cR cI v (physicalNullTime d t) y‖ ^ p‖ ≤
      (∑ i, ‖(⟨cR i, cI i⟩ : ℂ)‖) ^ p := by
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_packetBaseWave_le κ cR cI v _ _) hp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_setIntegral_of_uniform_bound {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure E}
    {S : Set E} (hS : μ S ≠ ⊤) {f : ℝ × E → ℝ} (hf : Continuous f)
    (B : ℝ) (hB : ∀ t y, ‖f (t, y)‖ ≤ B) :
    Continuous (fun t => ∫ y in S, f (t, y) ∂μ) := by
  apply continuous_of_dominated (bound := fun _ => B)
  · intro t
    exact (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro t
    exact Filter.Eventually.of_forall (hB t)
  · exact integrableOn_const hS
  · exact Filter.Eventually.of_forall (fun y => hf.comp (continuous_id.prodMk continuous_const))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_packet_spatial_integral {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hκ : ∀ i, 0 ≤ κ i) {p : ℝ} (hp : 0 ≤ p) :
    Continuous (fun t => ∫ y in physicalSpatialCell R,
      ‖packetBaseWave κ cR cI v (physicalNullTime d t) y‖ ^ p) := by
  have hc := continuous_setIntegral_of_uniform_bound
    (μ := (volume : Measure (OAI.Analysis.Calculus.Current.SpatialSpace d)))
    (isCompact_closedPhysicalSpatialCell R).measure_lt_top.ne
    (continuous_packet_power κ cR cI v hκ hp)
    ((∑ i, ‖(⟨cR i, cI i⟩ : ℂ)‖) ^ p) (packet_power_bound κ cR cI v hp)
  simpa only [integral_closedPhysicalSpatialCell] using hc

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinder_integral_lower_of_time_bound {F : CylinderSpace → ℝ} {U : Set CylinderSpace}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hKU : cylinderShell 1 2 ρ ρ ⊆ U) {W : ℝ → ℝ} (hW : Continuous W) (d : ℝ)
    (hbound : ∀ t ∈ Icc (1 : ℝ) 2, ∀ θ, d * W t ≤ F (cylinderPoint t ρ θ)) :
    (2 * Real.pi) * d * (∫ t in (1 : ℝ)..2, W t) ≤
      ∫ t in (1 : ℝ)..2, ∫ θ in (0 : ℝ)..(2 * Real.pi), F (cylinderPoint t ρ θ) := by
  obtain ⟨G, hG, heG⟩ := exists_global_smooth_eq_near_closed
    (isCompact_cylinderShell 1 2 ρ ρ).isClosed hU hKU hF
  have he (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 2) (θ : ℝ) :
      G (cylinderPoint t ρ θ) = F (cylinderPoint t ρ θ) :=
    (heG _ (cylinderPoint_mem_shell ht ⟨le_rfl, le_rfl⟩ hρ)).eq_of_nhds
  have harg_t : Continuous (fun t : ℝ => (t, ρ)) := continuous_id.prodMk (continuous_const (y := ρ))
  have hGc0 := (contDiff_cylinderAngularAverage hG).continuous.comp harg_t
  have hGc : Continuous (fun t => cylinderAngularAverage G t ρ) := hGc0
  have hWc : Continuous (fun t => (2 * Real.pi) * (d * W t)) :=
    (continuous_const (y := 2 * Real.pi)).mul ((continuous_const (y := d)).mul hW)
  have hh := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 : ℝ) ≤ 2)
    (hWc.intervalIntegrable 1 2)
    (hGc.intervalIntegrable 1 2) (fun t ht => by
      have harg_θ : Continuous (fun θ : ℝ => (t, θ)) := (continuous_const (y := t)).prodMk continuous_id
      have hc0 := (contDiff_cylinder_time_angle hG ρ).continuous.comp harg_θ
      have hc : Continuous (fun θ => G (cylinderPoint t ρ θ)) := hc0
      have hi := intervalIntegral.integral_mono_on (μ := volume)
        (f := fun _ : ℝ => d * W t) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        (continuous_const.intervalIntegrable 0 (2 * Real.pi))
        (hc.intervalIntegrable 0 (2 * Real.pi)) (fun θ hθ => by rw [he t ht θ]; exact hbound t ht θ)
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, cylinderAngularAverage]
        using hi)
  have heint : (∫ t in (1 : ℝ)..2, cylinderAngularAverage G t ρ) =
      ∫ t in (1 : ℝ)..2, ∫ θ in (0 : ℝ)..(2 * Real.pi), F (cylinderPoint t ρ θ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    apply intervalIntegral.integral_congr
    intro θ hθ
    exact he t (by simpa using ht) θ
  rw [heint] at hh
  simpa only [intervalIntegral.integral_const_mul, mul_assoc] using hh

end OAI.Analysis.PDE.Concentration
end
end WrapFile0806

noncomputable section WrapFile1797
noncomputable section
open Set Module
open scoped ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

variable {m N : ℕ} {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_latticeDirichlet_classical_representative
    (hm : 0 < m) (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] E)
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {C : Set V} (hC : IsCompact C)
    (r : E → ℝ) (hr : ContDiff ℝ ∞ r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) (hU : U ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e b)
    (hN : 2 ≤ N)
    (hf : ContDiffOn ℝ N (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) {x | r x ≤ 0}) :
    ∃ g : E → ℝ, ContDiff ℝ N g ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g ∧
      (∀ x, r x = 0 → g x = 0) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = g x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ g x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x =
        fderiv ℝ (fderiv ℝ g) x) := by
  have hper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) := hU.2
  obtain ⟨g, hg, hgp, hgeq⟩ := exists_latticePeriodic_extension_regular_sublevel_equiv hm L
    e b hC r hr hrp hbounded hreg (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) hper hf
  have heq : ∀ x : {x | r x ≤ 0}, g x = OAI.Analysis.Normed.Function.Holder.C2Holder.value U x := by
    intro x
    simpa only [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ x.property] using hgeq x x.property
  have hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular r (hr.of_le (by simp)) hreg]
  obtain ⟨hfirst, hsecond⟩ := OAI.Analysis.Normed.Function.Holder.C2Holder.classical_extension_derivatives
    (isOpen_lt hr.continuous continuous_const) hclosure U g
    (hg.of_le (by exact_mod_cast hN)) heq
  refine ⟨g, hg, hgp, ?_, (fun x => (heq x).symm),
    (fun x => (hfirst x).symm), (fun x => (hsecond x).symm)⟩
  intro x hx
  rw [heq ⟨x, hx.le⟩]
  exact hU.1 ⟨x, hx.le⟩ (by simp only [Set.mem_ofPred_eq, hx, lt_self_iff_false, not_false_eq_true])

end OAI.Analysis.Calculus.SmoothExtension
end
end WrapFile1797

noncomputable section WrapFile1798
noncomputable section
open Set Module
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

omit [Nontrivial E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_latticeDirichlet_C2_representative
    (hm : 0 < m) (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] E)
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {C : Set V} (hC : IsCompact C)
    (r : E → ℝ) (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) (hU : U ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e b) :
    ∃ g : E → ℝ, ContDiff ℝ 2 g ∧ LatticePeriodic e b g ∧
      (∀ x, r x = 0 → g x = 0) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = g x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ g x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x =
        fderiv ℝ (fderiv ℝ g) x) := by
  exact OAI.Analysis.Calculus.SmoothExtension.exists_latticeDirichlet_classical_representative hm L e b hC
    r hr hrp hbounded hreg U hU (by norm_num)
    (c2Holder_contDiffOn_two_closed (hr.of_le (by simp)) hreg U)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1798

noncomputable section WrapFile1799
noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_representative_of_local_regularities
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {C : Set V} (hC : IsCompact C)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    {q : ℕ} (f : E → ℝ) (hfp : LatticePeriodic e b f)
    (hint : ∀ x, r x < 0 → ContDiffAt ℝ q f x)
    (hbd : ∀ a, r a = 0 → ∃ O : Set E, IsOpen O ∧ a ∈ O ∧
      ∃ g : E → ℝ, ContDiffOn ℝ q g O ∧ ∀ x ∈ O, r x ≤ 0 → g x = f x) :
    ∃ g : E → ℝ, ContDiff ℝ q g ∧ LatticePeriodic e b g ∧
      ∀ x, r x ≤ 0 → g x = f x := by
  apply OAI.Analysis.Calculus.SmoothExtension.exists_latticePeriodic_contDiff_sublevel_extension_on
    e b hC hr hrp hbounded q f hfp
  intro x hx
  by_cases hi : r x < 0
  · refine ⟨{x | r x < 0},isOpen_lt hr continuous_const,hi,f,?_,?_⟩
    · intro y hy
      exact (hint y hy).contDiffWithinAt
    · intro y hy hyr
      rfl
  · exact hbd x (le_antisymm hx (le_of_not_gt hi))

section Jets
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughGlobalFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughGlobalFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughGlobalSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughGlobalSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance

omit [FiniteDimensional ℝ E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem first_second_eqOn_of_eqOn_dense_interior
    {Ω D : Set E} (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D) (hDΩ : D ⊆ closure Ω)
    {f g : E → F} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (he : EqOn f g D) :
    EqOn (fderiv ℝ f) (fderiv ℝ g) D ∧
      EqOn (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ g)) D := by
  have hlocal (x : E) (hx : x ∈ Ω) : f =ᶠ[𝓝 x] g := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact he (hΩD hy)
  have hfirst : EqOn (fderiv ℝ f) (fderiv ℝ g) Ω := fun x hx ↦ (hlocal x hx).fderiv_eq
  have hsecond : EqOn (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ g)) Ω :=
    fun x hx ↦ (hlocal x hx).fderiv.fderiv_eq
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hg1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hf2 : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := hf1.fderiv_right (by norm_num)
  have hg2 : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ g)) := hg1.fderiv_right (by norm_num)
  exact ⟨hfirst.of_subset_closure hf1.continuous.continuousOn hg1.continuous.continuousOn hΩD hDΩ,
    hsecond.of_subset_closure hf2.continuous.continuousOn hg2.continuous.continuousOn hΩD hDΩ⟩

end Jets
end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1799

noncomputable section WrapFile1801
noncomputable section
open Set Module
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughC2RepDualGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughC2RepDualSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughC2RepSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughC2RepSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_full_potential_C2_representative [Nontrivial (CoordinateSpace n 4)]
    (hn : 1 ≤ n) {K : Set V} (hK : IsCompact K)
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (B₀ : (CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ 2 B₀) (hB₀p : LatticePeriodic e b B₀)
    (B : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α))
    (hB₀v : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value B x = B₀ x)
    (hB₁ : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative B x = fderiv ℝ B₀ x)
    (hB₂ : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative B x = fderiv ℝ (fderiv ℝ B₀) x)
    (u : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    ∃ ψ : (CoordinateSpace n 4) → ℝ, ContDiff ℝ 2 ψ ∧ LatticePeriodic e b ψ ∧
      (∀ x, r x = 0 → ψ x = B₀ x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value (B+u.val) x = ψ x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (B+u.val) x = fderiv ℝ ψ x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (B+u.val) x =
        fderiv ℝ (fderiv ℝ ψ) x) := by
  obtain ⟨v,hv,hvp,hvbd,hv₀,hv₁,hv₂⟩ := exists_latticeDirichlet_C2_representative
    (m := n*4) (by omega) (flattenFourSlots n).symm.toContinuousLinearEquiv e b hK
    r hr hrp hbounded hreg u.val u.property
  refine ⟨B₀+v,hB₀.add hv,hB₀p.add hvp,?_,?_,?_,?_⟩
  · intro x hx
    simp only [Pi.add_apply,hvbd x hx,add_zero]
  · intro x
    change OAI.Analysis.Normed.Function.Holder.C2Holder.value B x+OAI.Analysis.Normed.Function.Holder.C2Holder.value u.val x = B₀ x+v x
    rw [hB₀v,hv₀]
  · intro x
    change OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative B x+OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative u.val x = _
    rw [hB₁,hv₁,fderiv_add (hB₀.differentiable (by norm_num) x) (hv.differentiable (by norm_num) x)]
  · intro x
    change OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative B x+OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative u.val x = _
    rw [hB₂,hv₂]
    exact (second_fderiv_add hB₀ hv x).symm

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1801

noncomputable section WrapFile1800
noncomputable section
open Set Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasGeometricSolutionCurves.exists_periodic_C4_representative
    [Nontrivial (CoordinateSpace n 4)] (hn : 1 ≤ n)
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {b : Basis ι ℝ P} {K : Set V} (hK : IsCompact K)
    {r ψ B : (CoordinateSpace n 4) → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hc : HasGeometricSolutionCurves e b r ψ B hΩD α)
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hψp : LatticePeriodic e b ψ) (hB : ContDiff ℝ ∞ B)
    (load : (CoordinateSpace n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (hpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (he : ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = load x) :
    ∃ g : (CoordinateSpace n 4) → ℝ, ContDiff ℝ 4 g ∧ LatticePeriodic e b g ∧
      (∀ x, r x ≤ 0 → g x = ψ x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ g x = fderiv ℝ ψ x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ ψ) x) := by
  obtain ⟨g,hg,hgp,hgeq⟩ := exists_periodic_representative_of_local_regularities
    e b hK hr.continuous hrp hbounded ψ hψp
    (fun x hx ↦ hc.contDiffAt_four_interior hr.continuous hrp hψ (hB.of_le (by simp)) hx)
    (by
      intro a ha
      obtain ⟨O,hO,haO,v,hv,heq⟩ := hc.exists_C4_boundary_representative hn
        hr hrp hreg hψ hB load hl hpos he ha
      exact ⟨O,hO,haO,v,hv.contDiffOn,heq⟩)
  have hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular r (hr.of_le (by simp)) hreg]
  obtain ⟨hfirst,hsecond⟩ := first_second_eqOn_of_eqOn_dense_interior
    (isOpen_lt hr.continuous continuous_const) hΩD hclosure
    (hg.of_le (by norm_num)) hψ (fun x hx ↦ hgeq x hx)
  exact ⟨g,hg,hgp,hgeq,(fun x hx ↦ hfirst hx),(fun x hx ↦ hsecond hx)⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1800

noncomputable section WrapFile1956
noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_periodic_representative_of_local_regularities
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {C : Set V} (hC : IsCompact C)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (f : E → ℝ) (hfp : LatticePeriodic e b f)
    (hint : ∀ x, r x < 0 → ContDiffAt ℝ ∞ f x)
    (hbd : ∀ a, r a = 0 → ∃ O : Set E, IsOpen O ∧ a ∈ O ∧
      ∃ g : E → ℝ, ContDiffOn ℝ ∞ g O ∧ ∀ x ∈ O, r x ≤ 0 → g x = f x) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ LatticePeriodic e b g ∧
      ∀ x, r x ≤ 0 → g x = f x := by
  apply OAI.Analysis.Calculus.SmoothExtension.exists_latticePeriodic_smooth_sublevel_extension_on
    e b hC hr hrp hbounded f hfp
  intro x hx
  by_cases hi : r x < 0
  · refine ⟨{x | r x < 0},isOpen_lt hr continuous_const,hi,f,?_,?_⟩
    · intro y hy
      exact (hint y hy).contDiffWithinAt
    · intro y hy hyr
      rfl
  · exact hbd x (le_antisymm hx (le_of_not_gt hi))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_periodic_representative_with_jets
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {C : Set V} (hC : IsCompact C)
    {r : E → ℝ} (hr : ContDiff ℝ 1 r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (hfp : LatticePeriodic e b f)
    (hint : ∀ x, r x < 0 → ContDiffAt ℝ ∞ f x)
    (hbd : ∀ a, r a = 0 → ∃ O : Set E, IsOpen O ∧ a ∈ O ∧
      ∃ g : E → ℝ, ContDiffOn ℝ ∞ g O ∧ ∀ x ∈ O, r x ≤ 0 → g x = f x) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ LatticePeriodic e b g ∧
      (∀ x, r x ≤ 0 → g x = f x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ g x = fderiv ℝ f x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ f) x) := by
  obtain ⟨g,hg,hgp,hge⟩ := exists_smooth_periodic_representative_of_local_regularities
    e b hC hr.continuous hrp hbounded f hfp hint hbd
  have hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular r hr hreg]
  have hjet := first_second_eqOn_of_eqOn_dense_interior
    (isOpen_lt hr.continuous continuous_const)
    (show {x | r x < 0} ⊆ {x | r x ≤ 0} by
      intro x hx
      change r x < 0 at hx
      change r x ≤ 0
      exact hx.le)
    hclosure (hg.of_le (by simp)) hf (fun x hx => hge x hx)
  exact ⟨g,hg,hgp,hge,fun x hx => hjet.1 hx,fun x hx => hjet.2 hx⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1956

noncomputable section WrapFile1918
noncomputable section
open Set Filter Module Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

namespace ParameterDeformation

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.SmoothExtension

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance geometricCurvesFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance geometricCurvesFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance geometricCurvesSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance geometricCurvesSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure PeriodicDomainDeformation (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r : E → ℝ) where
  map : Z × E → E
  radius : ℝ
  radius_pos : 0 < radius
  smooth : ContDiff ℝ ∞ map
  at_zero : ∀ x, map (0,x) = x
  bijective : ∀ t : Z, ‖t‖ < radius → Function.Bijective (fun x ↦ map (t,x))
  inverse_smooth : ContDiffOn ℝ ∞
    (fun p : Z × E ↦ ParameterDeformation.inverseFamily map p.1 p.2) {p | ‖p.1‖ < radius}
  equivariant : ∀ t (l : Submodule.span ℤ (Set.range b)) x,
    map (t,x+e.symm ((l:P),0)) = map (t,x)+e.symm ((l:P),0)
  open_domain : ∀ t : Z, ‖t‖ < radius → ∀ x, r (map (t,x)) < 0 ↔ r x < 0
  closed_domain : ∀ t : Z, ‖t‖ < radius → ∀ x, r (map (t,x)) ≤ 0 ↔ r x ≤ 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def HasGeometricSolutionFamilies
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r ψ B : E → ℝ)
    (hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}) (α : ℝ) : Prop :=
  ∀ D : ParameterDeformation.PeriodicDomainDeformation (Z := Z) e b r,
    ∃ U : Z → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ContDiffAt ℝ ∞ U 0 ∧
      ∀ᶠ t in 𝓝 0, ∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) x = ψ (D.map (t,x)) - B (D.map (t,x))

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeShiftHom_injective (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    Function.Injective (OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b) := by
  intro z w h
  apply Subtype.ext
  have he := congrArg (fun x : E ↦ (e x).1) h
  simpa only [OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    ContinuousLinearEquiv.apply_symm_apply] using he

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticePeriodic_add_shift {F : Type*}
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {f : E → F}
    (hf : LatticePeriodic e b f) (x : E) (z : Submodule.span ℤ (Set.range b)) :
    f (x + OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b z) = f x := by
  have hshift : x + OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b z = e.symm ((e x).1 + (z : P),(e x).2) := by
    change x + e.symm ((z : P),0) = _
    simpa only [add_comm] using (lattice_translate_eq e x (z : P)).symm
  rw [hshift,hf x z]

section Geometry
variable [FiniteDimensional ℝ E] [Nontrivial E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_interior_periodicDomainDeformation
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (r : E → ℝ) (hr : Continuous r) (hrp : LatticePeriodic e b r)
    {a : E} (ha : r a < 0) (A : Z →L[ℝ] E) :
    ∃ D : ParameterDeformation.PeriodicDomainDeformation (Z := Z) e b r,
      D.map =ᶠ[𝓝 (0,a)] (fun p ↦ p.2 + A p.1) := by
  obtain ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,hoff,hdom,hgerm⟩ :=
    ParameterDeformation.exists_periodic_sublevel_interior_shift (OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b)
      (ParameterDeformation.latticeShiftHom_injective e b) (OAI.Analysis.Calculus.SmoothExtension.finite_latticeShiftHom_norm e b)
      r hr (ParameterDeformation.latticePeriodic_add_shift e b hrp) ha A
  exact ⟨⟨Φ,d,hd,hΦ,hzero,hbij,hi,(fun t l x ↦ hper t x l),
    (fun t ht x ↦ (hdom t ht x).1),(fun t ht x ↦ (hdom t ht x).2)⟩,hgerm⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_boundary_periodicDomainDeformation
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X ≃ₗᵢ[ℝ] E) (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (r : E → ℝ) (hrp : LatticePeriodic e b r)
    {G : X → E} {P' : E → X} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P')
    {a : E} (hG0 : G 0 = a)
    (hinv : (fun z ↦ P' (G z)) =ᶠ[𝓝 (0 : X)] id)
    (ℓ : X →L[ℝ] ℝ) (c : ℝ)
    (hlevel : ∀ z ∈ ball (0 : X) 1, r (G z) = c + ℓ z)
    (A : Z →L[ℝ] X) (hA : ∀ t, ℓ (A t) = 0) :
    ∃ D : ParameterDeformation.PeriodicDomainDeformation (Z := Z) e b r,
      (fun p : Z × X ↦ D.map (p.1,G p.2)) =ᶠ[𝓝 (0,(0 : X))]
        (fun p ↦ G (p.2 + A p.1)) := by
  obtain ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,hlevel',hgerm⟩ :=
    ParameterDeformation.exists_periodic_chart_shift_isometry j (OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b)
      (ParameterDeformation.latticeShiftHom_injective e b) (OAI.Analysis.Calculus.SmoothExtension.finite_latticeShiftHom_norm e b)
      r (ParameterDeformation.latticePeriodic_add_shift e b hrp) hG hP hG0 hinv ℓ c hlevel A hA
  refine ⟨⟨Φ,d,hd,hΦ,hzero,hbij,hi,(fun t l x ↦ hper t x l),?_,?_⟩,hgerm⟩
  · intro t ht x
    rw [hlevel' t ht x]
  · intro t ht x
    rw [hlevel' t ht x]

end Geometry
end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1918

noncomputable section WrapFile1936
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder

variable {Z X Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem iteratedFDeriv_clm_family (L : X →L[ℝ] Y) {U : Z → X} {t : Z}
    (hU : ContDiffAt ℝ ∞ U t) (N : ℕ) (v : Fin N → Z) :
    iteratedFDeriv ℝ N (fun s ↦ L (U s)) t v =
      L (iteratedFDeriv ℝ N U t v) := by
  exact congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ Z) Y ↦ A v)
    (L.iteratedFDeriv_comp_left hU (i := N) (by simp))

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {r : E → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance mixedParamFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance mixedParamFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance mixedParamSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance mixedParamSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

omit [FiniteDimensional ℝ E] [Nontrivial E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem value_iteratedFDeriv_family {U : Z → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α}
    {t : Z} (hU : ContDiffAt ℝ ∞ U t) (N : ℕ) (v : Fin N → Z)
    (x : {x | r x ≤ 0}) :
    OAI.Analysis.Normed.Function.Holder.C2Holder.value (iteratedFDeriv ℝ N U t v) x =
      iteratedFDeriv ℝ N (fun s ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U s) x) t v := by
  exact (ParameterDeformation.iteratedFDeriv_clm_family (jetValueEvaluation (F := ℝ) (hΩK := hΩD) (α := α) x) hU N v).symm

omit [FiniteDimensional ℝ E] [Nontrivial E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_mixed_tangent_jet_of_parameter_family
    {U : Z → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α} (hU : ContDiffAt ℝ ∞ U 0)
    {S : Set V} (G : V → E) (hG : MapsTo G S {x | r x ≤ 0})
    (f : V → ℝ) (A : Z →L[ℝ] V)
    (he : ∀ z (hz : z ∈ S),
      (fun t ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) ⟨G z,hG hz⟩) =ᶠ[𝓝 0] fun t ↦ f (z+A t))
    (N : ℕ) (v : Fin N → Z) :
    ∃ W : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ∀ z (hz : z ∈ S),
      OAI.Analysis.Normed.Function.Holder.C2Holder.value W ⟨G z,hG hz⟩ =
        iteratedFDeriv ℝ N (fun t : Z ↦ f (z+A t)) 0 v := by
  refine ⟨iteratedFDeriv ℝ N U 0 v,?_⟩
  intro z hz
  rw [ParameterDeformation.value_iteratedFDeriv_family hU]
  exact congrArg (fun B : ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ Z) ℝ ↦ B v)
    (((he z hz).iteratedFDeriv ℝ N).eq_of_nhds)

omit [Nontrivial E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mixed_tangent_contDiffOn_of_parameter_family
    (hr : ContDiff ℝ 3 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {U : Z → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α} (hU : ContDiffAt ℝ ∞ U 0)
    {S : Set V} {G : V → E} (hG : ContDiffOn ℝ 2 G S)
    (hGS : MapsTo G S {x | r x ≤ 0}) {f : V → ℝ} (A : Z →L[ℝ] V)
    (he : ∀ z (hz : z ∈ S),
      (fun t ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) ⟨G z,hGS hz⟩) =ᶠ[𝓝 0] fun t ↦ f (z+A t))
    (N : ℕ) (v : Fin N → Z) :
    ContDiffOn ℝ 2 (fun z ↦ iteratedFDeriv ℝ N (fun t : Z ↦ f (z+A t)) 0 v) S := by
  obtain ⟨W,hW⟩ := ParameterDeformation.exists_mixed_tangent_jet_of_parameter_family hU G hGS f A he N v
  exact closed_tangent_contDiffOn_of_jet hr hreg hG hGS W hW

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end WrapFile1936

noncomputable section WrapFile1919
noncomputable section
open Set Module
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

omit [CompleteSpace Z] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicDomainDeformation.exists_parameter_fields
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r : E → ℝ}
    (D : ParameterDeformation.PeriodicDomainDeformation (Z := Z) e b r) {K : Set V} (hK : IsCompact K)
    (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (B f : E → ℝ) (hB : ContDiff ℝ ∞ B) (hf : ContDiff ℝ ∞ f)
    (hBp : LatticePeriodic e b (fderiv ℝ (fderiv ℝ B))) (hfp : LatticePeriodic e b f) :
    ∃ C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α {t : Z | ‖t‖ < D.radius} e b,
      (∀ t, ‖t‖ < D.radius → ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian t) x =
        ParameterDeformation.inverseJacobian D.map (t,x)) ∧
      (∀ t, ‖t‖ < D.radius → ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature t) x =
        ParameterDeformation.inverseHessian D.map (t,x)) ∧
      (∀ t, ‖t‖ < D.radius → ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background t) x =
        fderiv ℝ (fderiv ℝ B) (D.map (t,x))) ∧
      (∀ t, ‖t‖ < D.radius → ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source t) x = f (D.map (t,x))) := by
  have hI : IsOpen {t : Z | ‖t‖ < D.radius} := isOpen_lt continuous_norm continuous_const
  have hJ := ParameterDeformation.contDiffOn_inverseJacobian hI D.smooth D.inverse_smooth
  have hT := ParameterDeformation.contDiffOn_inverseHessian hI D.smooth D.inverse_smooth
  have hpJ (t : Z) (ht : ‖t‖ < D.radius) :
      LatticePeriodic e b (fun x ↦ ParameterDeformation.inverseJacobian D.map (t,x)) := by
    intro x l
    rw [lattice_translate_eq,add_comm (e.symm ((l:P),0)) x]
    exact ParameterDeformation.inverseJacobian_periodic t (D.bijective t ht) _ (D.equivariant t l) x
  have hpT (t : Z) (ht : ‖t‖ < D.radius) :
      LatticePeriodic e b (fun x ↦ ParameterDeformation.inverseHessian D.map (t,x)) := by
    intro x l
    rw [lattice_translate_eq,add_comm (e.symm ((l:P),0)) x]
    exact ParameterDeformation.inverseHessian_periodic t (D.bijective t ht) _ (D.equivariant t l) x
  have hBB : ContDiff ℝ ∞ (fun p ↦ fderiv ℝ (fderiv ℝ B) (D.map p)) :=
    ((hB.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).comp D.smooth
  exact OAI.Analysis.PDE.Schauder.exists_parameterJetFields e b hK hr hrp hbounded hα hα1 hI
    (ParameterDeformation.inverseJacobian D.map) (ParameterDeformation.inverseHessian D.map)
    (fun p ↦ fderiv ℝ (fderiv ℝ B) (D.map p)) (fun p ↦ f (D.map p))
    hJ hT hBB.contDiffOn (hf.comp D.smooth).contDiffOn hpJ hpT
    (fun t _ ↦ OAI.Analysis.PDE.Schauder.latticePeriodic_comp_equivariant e b hBp _ (D.equivariant t))
    (fun t _ ↦ OAI.Analysis.PDE.Schauder.latticePeriodic_comp_equivariant e b hfp _ (D.equivariant t))

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end WrapFile1919

noncomputable section WrapFile2016
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open scoped ContDiff

variable {Z T E F : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def flowPullback (Φ : T × E → E) (f : Z × E → F) (p : (Z × T) × E) : F :=
  f (p.1.1, Φ (p.1.2,p.2))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def flowJacobian (Φ : T × E → E) (J : Z × E → E →L[ℝ] E)
    (p : (Z × T) × E) : E →L[ℝ] E :=
  (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian Φ (p.1.2,p.2)).comp (flowPullback Φ J p)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def flowCurvature (Φ : T × E → E) (J : Z × E → E →L[ℝ] E)
    (K : Z × E → E →L[ℝ] E →L[ℝ] E)
    (p : (Z × T) × E) : E →L[ℝ] E →L[ℝ] E :=
  composeInverseCurvature (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian Φ (p.1.2,p.2))
    (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseHessian Φ (p.1.2,p.2)) (flowPullback Φ J p) (flowPullback Φ K p)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_flowPullback {Φ : T × E → E} {f : Z × E → F}
    (hΦ : ContDiff ℝ ∞ Φ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (flowPullback Φ f) :=
  hf.comp ((contDiff_fst.fst).prodMk
    (hΦ.comp ((contDiff_fst.snd).prodMk contDiff_snd)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_flowJacobian {Φ : T × E → E} {I : Set T}
    (hI : IsOpen I) (hΦ : ContDiff ℝ ∞ Φ)
    (hi : ContDiffOn ℝ ∞ (fun p : T × E => OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily Φ p.1 p.2) {p | p.1 ∈ I})
    {J : Z × E → E →L[ℝ] E} (hJ : ContDiff ℝ ∞ J) :
    ContDiffOn ℝ ∞ (flowJacobian Φ J) {p : (Z × T) × E | p.1.2 ∈ I} := by
  have hA : ContDiffOn ℝ ∞ (fun p : (Z × T) × E => OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian Φ (p.1.2,p.2))
      {p : (Z × T) × E | p.1.2 ∈ I} :=
    (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.contDiffOn_inverseJacobian hI hΦ hi).comp
      ((contDiff_fst.snd).prodMk contDiff_snd).contDiffOn (fun _ hp => hp)
  exact hA.clm_comp (contDiff_flowPullback hΦ hJ).contDiffOn

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_flowCurvature {Φ : T × E → E} {I : Set T}
    (hI : IsOpen I) (hΦ : ContDiff ℝ ∞ Φ)
    (hi : ContDiffOn ℝ ∞ (fun p : T × E => OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily Φ p.1 p.2) {p | p.1 ∈ I})
    {J : Z × E → E →L[ℝ] E} (hJ : ContDiff ℝ ∞ J)
    {K : Z × E → E →L[ℝ] E →L[ℝ] E} (hK : ContDiff ℝ ∞ K) :
    ContDiffOn ℝ ∞ (flowCurvature Φ J K) {p : (Z × T) × E | p.1.2 ∈ I} := by
  apply contDiffOn_composeInverseCurvature
  · exact (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.contDiffOn_inverseJacobian hI hΦ hi).comp
      ((contDiff_fst.snd).prodMk contDiff_snd).contDiffOn (fun _ hp => hp)
  · exact (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.contDiffOn_inverseHessian hI hΦ hi).comp
      ((contDiff_fst.snd).prodMk contDiff_snd).contDiffOn (fun _ hp => hp)
  · exact (contDiff_flowPullback hΦ hJ).contDiffOn
  · exact (contDiff_flowPullback hΦ hK).contDiffOn

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℝ T] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem flowPullback_zero {Φ : T × E → E} (hΦ : ∀ x, Φ (0,x) = x)
    (f : Z × E → F) (z : Z) (x : E) : flowPullback Φ f ((z,0),x) = f (z,x) := by
  simp only [flowPullback,hΦ]

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℝ T] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem flowJacobian_zero {Φ : T × E → E} (hΦ : ∀ x, Φ (0,x) = x)
    (J : Z × E → E →L[ℝ] E) (z : Z) (x : E) :
    flowJacobian Φ J ((z,0),x) = J (z,x) := by
  simp only [flowJacobian,OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian_zero hΦ,flowPullback_zero hΦ,ContinuousLinearMap.id_comp]

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℝ T] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem flowCurvature_zero {Φ : T × E → E} (hΦ : ∀ x, Φ (0,x) = x)
    (J : Z × E → E →L[ℝ] E) (K : Z × E → E →L[ℝ] E →L[ℝ] E) (z : Z) (x : E) :
    flowCurvature Φ J K ((z,0),x) = K (z,x) := by
  ext v w
  simp only [flowCurvature,OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian_zero hΦ,OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseHessian_zero hΦ,
    flowPullback_zero hΦ,composeInverseCurvature_apply,zero_apply,
    ContinuousLinearMap.id_apply,zero_add]

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile2016

noncomputable section WrapFile1939
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder

variable {Z E X P V ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterRegularityFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterRegularityFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterRegularitySecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterRegularitySecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasGeometricSolutionFamilies.all_mixed_tangent_orders
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : E → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hc : ParameterDeformation.HasGeometricSolutionFamilies (Z := Z) e b r ψ B hΩD α)
    (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e b r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (j : X ≃ₗᵢ[ℝ] E) (G : X → E) (P' : E → X)
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P')
    (hinv : (fun z ↦ P' (G z)) =ᶠ[𝓝 (0 : X)] id)
    (ℓ : X →L[ℝ] ℝ) (c : ℝ)
    (hlevel : ∀ z ∈ ball (0 : X) 1, r (G z) = c+ℓ z)
    (A : Z →L[ℝ] X) (hA : ∀ t, ℓ (A t) = 0)
    {S : Set X} (hGS : MapsTo G S {x | r x ≤ 0}) :
    ∃ O : Set X, IsOpen O ∧ (0 : X) ∈ O ∧
      ∀ (N : ℕ) (v : Fin N → Z), ContDiffOn ℝ 2
        (fun z ↦ iteratedFDeriv ℝ N
          (fun t : Z ↦ ψ (G (z+A t))-B (G (z+A t))) 0 v) (S ∩ O) := by
  obtain ⟨D,hD⟩ := ParameterDeformation.exists_boundary_periodicDomainDeformation j e b r hrp hG hP rfl
    hinv ℓ c hlevel A hA
  obtain ⟨U,hU,he⟩ := hc D
  obtain ⟨O,hO,hzero,hgerm⟩ := ParameterDeformation.translation_curve_germs hGS A he hD
  refine ⟨O,hO,hzero,?_⟩
  intro N v
  exact ParameterDeformation.mixed_tangent_contDiffOn_of_parameter_family (S := S ∩ O) (G := G)
    (f := fun z ↦ ψ (G z)-B (G z)) hr hreg hU
    (hG.of_le (by simp)).contDiffOn (fun z hz ↦ hGS hz.1) A hgerm N v

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasGeometricSolutionFamilies.contDiffAt_interior
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : E → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hc : ParameterDeformation.HasGeometricSolutionFamilies (Z := E) e b r ψ B hΩD α)
    (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hB : ContDiff ℝ ∞ B) {a : E} (ha : r a < 0) :
    ContDiffAt ℝ ∞ ψ a := by
  obtain ⟨D,hD⟩ := ParameterDeformation.exists_interior_periodicDomainDeformation e b r hr hrp ha
    (ContinuousLinearMap.id ℝ E)
  obtain ⟨U,hU,hvalue⟩ := hc D
  have hgerm : (fun t : E ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) ⟨a,ha.le⟩) =ᶠ[𝓝 0]
      (fun t ↦ ψ (a+t)-B (a+t)) := by
    have ht : Tendsto (fun t : E ↦ (t,a)) (𝓝 0) (𝓝 (0,a)) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hvalue,ht.eventually hD] with t hv hd
    rw [hv ⟨a,ha.le⟩]
    change ψ (D.map (t,a))-B (D.map (t,a)) = _
    rw [hd]
    rfl
  let L : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α →L[ℝ] ℝ := jetValueEvaluation (F := ℝ) (hΩK := hΩD) (α := α) ⟨a,ha.le⟩
  have hs : ContDiffAt ℝ ∞ (fun t : E ↦ ψ (a+t)-B (a+t)) 0 :=
    (L.contDiff.contDiffAt.comp 0 hU).congr_of_eventuallyEq hgerm.symm
  have hsum : ContDiffAt ℝ ∞ (fun t : E ↦ ψ (a+t)) 0 := by
    have hb : ContDiffAt ℝ ∞ (fun t : E ↦ B (a+t)) 0 :=
      hB.contDiffAt.comp 0 (contDiffAt_const.add contDiffAt_id)
    simpa only [sub_add_cancel] using hs.add hb
  have hsuma : ContDiffAt ℝ ∞ (fun t : E ↦ ψ (a+t)) (a-a) := by
    simpa only [sub_self] using hsum
  have ht : ContDiffAt ℝ ∞ (fun x : E ↦ x-a) a := contDiffAt_id.sub contDiffAt_const
  convert hsuma.comp a (f := fun x : E ↦ x-a) ht using 1
  ext x
  congr 1
  simp only [← add_sub_assoc, add_sub_cancel_left]

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end WrapFile1939

noncomputable section WrapFile2026
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open scoped ContDiff

variable {Z T E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def flowInverse (Φ : T × E → E) (Ψ : E → E) (t : T) (y : E) : E :=
  OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily Φ t (Ψ y)

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup T] [NormedSpace ℝ T] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem flowJacobian_eq_fderiv
    (Φ : T × E → E) (Ψ : E → E) (J : Z × E → E →L[ℝ] E)
    (z : Z) (t : T) (x y : E) (hpoint : Ψ y = Φ (t,x))
    (hi : ContDiffAt ℝ 2 (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily Φ t) (Φ (t,x)))
    (hΨ : ContDiffAt ℝ 2 Ψ y) (hJ : J (z,Φ (t,x)) = fderiv ℝ Ψ y) :
    flowJacobian Φ J ((z,t),x) = fderiv ℝ (flowInverse Φ Ψ t) y := by
  have hi' : ContDiffAt ℝ 2 (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily Φ t) (Ψ y) := by
    rw [hpoint]
    exact hi
  unfold flowJacobian flowPullback OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian flowInverse
  rw [hJ]
  symm
  simpa only [hpoint] using fderiv_fun_comp y (hi'.differentiableAt (by norm_num))
    (hΨ.differentiableAt (by norm_num))

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup T] [NormedSpace ℝ T] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem flowCurvature_eq_second_fderiv
    (Φ : T × E → E) (Ψ : E → E) (J : Z × E → E →L[ℝ] E)
    (K : Z × E → E →L[ℝ] E →L[ℝ] E)
    (z : Z) (t : T) (x y : E) (hpoint : Ψ y = Φ (t,x))
    (hi : ContDiffAt ℝ 2 (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily Φ t) (Φ (t,x)))
    (hΨ : ContDiffAt ℝ 2 Ψ y) (hJ : J (z,Φ (t,x)) = fderiv ℝ Ψ y)
    (hK : K (z,Φ (t,x)) = fderiv ℝ (fderiv ℝ Ψ) y) :
    flowCurvature Φ J K ((z,t),x) = fderiv ℝ (fderiv ℝ (flowInverse Φ Ψ t)) y := by
  have hi' : ContDiffAt ℝ 2 (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily Φ t) (Ψ y) := by
    rw [hpoint]
    exact hi
  unfold flowCurvature flowPullback OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseHessian flowInverse
  rw [hJ,hK]
  symm
  simpa only [hpoint] using second_fderiv_comp_eq_composeInverseCurvature hi' hΨ

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile2026

noncomputable section WrapFile1996
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder

variable {Z T H : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def tensorEvaluation (N : ℕ) (v : Fin N → Z) :
    ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ Z) H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (∏ i, ‖v i‖) (fun A ↦ by
      change ‖A v‖ ≤ (∏ i, ‖v i‖) * ‖A‖
      simpa only [mul_comm] using A.le_opNorm v)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_mixed_derivative {W : Set Z} (hW : IsOpen W)
    {U : Z → H} (hU : ContDiffOn ℝ ∞ U W) (N : ℕ) (v : Fin N → Z) :
    ContDiffOn ℝ ∞ (fun z ↦ iteratedFDeriv ℝ N U z v) W := by
  intro z hz
  have hd : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ N U) z :=
    ((hU z hz).contDiffAt (hW.mem_nhds hz)).iteratedFDeriv_right (by simp)
  exact ((ParameterDeformation.tensorEvaluation N v).contDiff.contDiffAt.comp z hd).contDiffWithinAt

variable {E F : Type*} [FiniteDimensional ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_joint_mixed_parameter_value
    {S : Set Z} {W : Set (Z × T)} (hS : IsOpen S) (hW : IsOpen W)
    (hSW : ∀ z ∈ S, (z,(0:T)) ∈ W)
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ} (hΩ : IsOpen Ω)
    (U : Z × T → OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α) (hU : ContDiffOn ℝ ∞ U W)
    (N : ℕ) (v : Fin N → Z × T) :
    ContDiffOn ℝ 2 (fun p : Z × E ↦ OAI.Analysis.Normed.Function.Holder.boundedZeroExtension
      (OAI.Analysis.Normed.Function.Holder.C2Holder.value (iteratedFDeriv ℝ N U (p.1,0) v)) p.2) (S ×ˢ Ω) := by
  exact OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_joint_value_smooth hS hΩ
    (fun z ↦ iteratedFDeriv ℝ N U (z,0) v)
    ((ParameterDeformation.contDiffOn_mixed_derivative hW hU N v).comp
      (contDiffOn_id.prodMk contDiffOn_const) hSW)

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem value_mixed_parameter_eq_of_germ
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
    {U : Z × T → OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α} {z : Z}
    (hU : ContDiffAt ℝ ∞ U (z,0)) (x : K)
    (f : Z × T → F)
    (he : (fun s : Z × T ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U ((z,0)+s)) x) =ᶠ[𝓝 0] f)
    (N : ℕ) (v : Fin N → Z × T) :
    OAI.Analysis.Normed.Function.Holder.C2Holder.value (iteratedFDeriv ℝ N U (z,0) v) x =
      iteratedFDeriv ℝ N f 0 v := by
  have hlin := ParameterDeformation.iteratedFDeriv_clm_family
    (jetValueEvaluation (F := F) (hΩK := hΩK) (α := α) x) hU N v
  have hshift : iteratedFDeriv ℝ N
      (fun s : Z × T ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U ((z,0)+s)) x) 0 v =
      iteratedFDeriv ℝ N (fun s : Z × T ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U s) x) (z,0) v := by
    have ht := iteratedFDeriv_comp_add_left (𝕜 := ℝ)
      (f := fun s : Z × T ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U s) x) N (z,0) 0
    exact congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ Z × T) F ↦ A v)
      (by simpa only [add_zero] using ht)
  exact hlin.symm.trans (hshift.symm.trans
    (congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ Z × T) F ↦ A v)
      ((he.iteratedFDeriv ℝ N).eq_of_nhds)))

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_joint_of_translation_family
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
    {U : Z × E → OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α} {z₀ : Z} {x₀ : E}
    (hx₀ : x₀ ∈ K) (hU : ContDiffAt ℝ ∞ U (z₀,0))
    {f : Z × E → F}
    (he : (fun p : Z × E ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U p) ⟨x₀,hx₀⟩) =ᶠ[𝓝 (z₀,0)]
      fun p ↦ f (p.1,x₀+p.2)) :
    ContDiffAt ℝ ∞ f (z₀,x₀) := by
  have hs : ContDiffAt ℝ ∞ (fun p : Z × E ↦ f (p.1,x₀+p.2)) (z₀,0) :=
    ((jetValueEvaluation (F := F) (hΩK := hΩK) (α := α) ⟨x₀,hx₀⟩).contDiff.contDiffAt.comp
      (z₀,0) hU).congr_of_eventuallyEq he.symm
  have hm : ContDiffAt ℝ ∞ (fun p : Z × E ↦ (p.1,p.2-x₀)) (z₀,x₀) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const)
  have hs' : ContDiffAt ℝ ∞ (fun p : Z × E ↦ f (p.1,x₀+p.2))
      ((fun p : Z × E ↦ (p.1,p.2-x₀)) (z₀,x₀)) := by
    simpa only [sub_self] using hs
  simpa only [Function.comp_def,← add_sub_assoc,add_sub_cancel_left,Prod.mk.eta]
    using hs'.comp (z₀,x₀) hm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_mixed_chart_parameter
    {S : Set Z} {W : Set (Z × T)} (hS : IsOpen S) (hW : IsOpen W)
    (hSW : ∀ z ∈ S, (z,(0:T)) ∈ W)
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ} (hΩ : IsOpen Ω)
    (U : Z × T → OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α) (hU : ContDiffOn ℝ ∞ U W)
    {Q : Set X} (G : X → E) (hG : ContDiffOn ℝ 2 G Q) (hGQ : MapsTo G Q Ω)
    (f : Z × X → F) (A : T →L[ℝ] X)
    (he : ∀ z ∈ S, ∀ x (hx : x ∈ Q),
      (fun s : Z × T ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U ((z,0)+s))
        ⟨G x,hΩK (hGQ hx)⟩) =ᶠ[𝓝 0] fun s ↦ f (z+s.1,x+A s.2))
    (N : ℕ) (v : Fin N → Z × T) :
    ContDiffOn ℝ 2 (fun p : Z × X ↦ iteratedFDeriv ℝ N
      (fun s : Z × T ↦ f (p.1+s.1,p.2+A s.2)) 0 v) (S ×ˢ Q) := by
  have hmap : ContDiffOn ℝ 2 (fun p : Z × X ↦ (p.1,G p.2)) (S ×ˢ Q) :=
    contDiffOn_fst.prodMk (hG.comp contDiffOn_snd (fun _ hp ↦ hp.2))
  have hmaps : MapsTo (fun p : Z × X ↦ (p.1,G p.2)) (S ×ˢ Q) (S ×ˢ Ω) :=
    fun _ hp ↦ ⟨hp.1,hGQ hp.2⟩
  apply ((ParameterDeformation.contDiffOn_joint_mixed_parameter_value hS hW hSW hΩ U hU N v).comp hmap hmaps).congr
  intro p hp
  dsimp only [Function.comp_def]
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ (hΩK (hGQ hp.2))]
  exact (ParameterDeformation.value_mixed_parameter_eq_of_germ
    ((hU (p.1,0) (hSW p.1 hp.1)).contDiffAt (hW.mem_nhds (hSW p.1 hp.1)))
    ⟨G p.2,hΩK (hGQ hp.2)⟩ _ (he p.1 hp.1 p.2 hp.2) N v).symm

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end WrapFile1996

noncomputable section WrapFile2001
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder

variable {Z T E X F : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [Nontrivial E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_mixed_closed_chart_parameter
    {S : Set Z} {W : Set (Z × T)} (hS : IsOpen S) (hW : IsOpen W)
    (hSW : ∀ z ∈ S, (z,(0:T)) ∈ W)
    {r : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hr : ContDiff ℝ 3 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (U : Z × T → OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α) (hU : ContDiffOn ℝ ∞ U W)
    {Q : Set X} (G : X → E) (hG : ContDiffOn ℝ 2 G Q)
    (hGQ : MapsTo G Q {x | r x ≤ 0})
    (f : Z × X → F) (A : T →L[ℝ] X)
    (he : ∀ z ∈ S, ∀ x (hx : x ∈ Q),
      (fun s : Z × T ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U ((z,0)+s))
        ⟨G x,hGQ hx⟩) =ᶠ[𝓝 0] fun s ↦ f (z+s.1,x+A s.2))
    (N : ℕ) (v : Fin N → Z × T) :
    ContDiffOn ℝ 2 (fun p : Z × X ↦ iteratedFDeriv ℝ N
      (fun s : Z × T ↦ f (p.1+s.1,p.2+A s.2)) 0 v) (S ×ˢ Q) := by
  have hd : ContDiffOn ℝ ∞ (fun z ↦ iteratedFDeriv ℝ N U (z,0) v) S :=
    (ParameterDeformation.contDiffOn_mixed_derivative hW hU N v).comp
      (contDiffOn_id.prodMk contDiffOn_const) hSW
  apply (OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_joint_value_closed_chart hS hr hreg
    (fun z ↦ iteratedFDeriv ℝ N U (z,0) v) (hd.of_le (by simp)) G hG hGQ).congr
  intro p hp
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ (hGQ hp.2)]
  exact (ParameterDeformation.value_mixed_parameter_eq_of_germ
    ((hU (p.1,0) (hSW p.1 hp.1)).contDiffAt (hW.mem_nhds (hSW p.1 hp.1)))
    ⟨G p.2,hGQ hp.2⟩ _ (he p.1 hp.1 p.2 hp.2) N v).symm

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end WrapFile2001

noncomputable section WrapFile2003
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder

variable {Z T E X : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [Nontrivial E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem all_joint_mixed_tangent_orders
    {r : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hr : ContDiff ℝ 3 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {Φ : T × E → E} {G : X → E} {Q : Set X}
    (hG : ContDiffOn ℝ 2 G Q) (hGQ : MapsTo G Q {x | r x ≤ 0})
    {f : Z × E → ℝ} {U : Z × T → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α}
    {W : Set (Z × T)} (hW : IsOpen W) (hU : ContDiffOn ℝ ∞ U W)
    {p₀ : Z} {a : X} (hp₀ : (p₀,(0:T)) ∈ W) (A : T →L[ℝ] X)
    (hvalue : ∀ᶠ p in 𝓝 (p₀,(0:T)), ∀ x : {x | r x ≤ 0},
      OAI.Analysis.Normed.Function.Holder.C2Holder.value (U p) x = f (p.1,Φ (p.2,x)))
    (hflow : (fun p : T × X ↦ Φ (p.1,G p.2)) =ᶠ[𝓝 (0,a)]
      fun p ↦ G (p.2+A p.1)) :
    ∃ S : Set Z, IsOpen S ∧ p₀ ∈ S ∧
      ∃ O : Set X, IsOpen O ∧ a ∈ O ∧
        ∀ (N : ℕ) (v : Fin N → Z × T), ContDiffOn ℝ 2
          (fun p : Z × X ↦ iteratedFDeriv ℝ N
            (fun s : Z × T ↦ f (p.1+s.1,G (p.2+A s.2))) 0 v) (S ×ˢ (Q ∩ O)) := by
  obtain ⟨S₀,hS₀,hpS₀,O,hO,ha,hgerm⟩ := ParameterDeformation.mixed_translation_family_germs hGQ A hvalue hflow
  let S : Set Z := S₀ ∩ (fun p : Z ↦ (p,(0:T))) ⁻¹' W
  have hS : IsOpen S := hS₀.inter (hW.preimage (continuous_id.prodMk continuous_const))
  refine ⟨S,hS,⟨hpS₀,hp₀⟩,O,hO,ha,?_⟩
  intro N v
  exact ParameterDeformation.contDiffOn_mixed_closed_chart_parameter hS hW (fun _ hp ↦ hp.2) hr hreg U hU
    G (hG.mono inter_subset_left) (fun _ hx ↦ hGQ hx.1)
    (fun p : Z × X ↦ f (p.1,G p.2)) A
    (fun p hp x hx ↦ hgerm p hp.1 x hx) N v

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end WrapFile2003

noncomputable section WrapFile2004
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder

variable {Z E : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem joint_contDiffAt_of_interior_flow
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
    {U : Z × E → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α} {p₀ : Z} {x₀ : E}
    (hx₀ : x₀ ∈ K) (hU : ContDiffAt ℝ ∞ U (p₀,0))
    {Φ : E × E → E} {f : Z × E → ℝ}
    (hvalue : ∀ᶠ p in 𝓝 (p₀,(0:E)), ∀ x : K,
      OAI.Analysis.Normed.Function.Holder.C2Holder.value (U p) x = f (p.1,Φ (p.2,x)))
    (hflow : (fun q : E × E ↦ Φ q) =ᶠ[𝓝 (0,x₀)] fun q ↦ q.2+q.1) :
    ContDiffAt ℝ ∞ f (p₀,x₀) := by
  apply ParameterDeformation.contDiffAt_joint_of_translation_family hx₀ hU
  have ht : Tendsto (fun p : Z × E ↦ (p.2,x₀)) (𝓝 (p₀,0)) (𝓝 (0,x₀)) :=
    (continuous_snd.prodMk continuous_const).tendsto (p₀,0)
  filter_upwards [hvalue,ht.eventually hflow] with p hp hflowp
  rw [hp ⟨x₀,hx₀⟩]
  change f (p.1,Φ (p.2,x₀)) = f (p.1,x₀+p.2)
  rw [hflowp]

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end WrapFile2004

noncomputable section WrapFile2005
noncomputable section
open Set Filter Module Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder

variable {Z T E P V ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def HasJointGeometricSolutionFamiliesAt
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r : E → ℝ) (f : Z × E → ℝ)
    (hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}) (α : ℝ) (p₀ : Z) : Prop :=
  ∀ D : ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r,
    ∃ U : Z × T → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ∃ W : Set (Z × T),
      IsOpen W ∧ (p₀,(0:T)) ∈ W ∧ ContDiffOn ℝ ∞ U W ∧
      ∀ᶠ p in 𝓝 (p₀,(0:T)), ∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.C2Holder.value (U p) x = f (p.1,D.map (p.2,x))

variable [FiniteDimensional ℝ Z] [FiniteDimensional ℝ E] [Nontrivial E]
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r : E → ℝ} {f : Z × E → ℝ}
  {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ} {p₀ : Z}

omit [FiniteDimensional ℝ Z] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasJointGeometricSolutionFamiliesAt.joint_contDiffAt_interior
    (hc : ParameterDeformation.HasJointGeometricSolutionFamiliesAt (T := E) e b r f hΩD α p₀)
    (hr : Continuous r) (hrp : LatticePeriodic e b r)
    {a : E} (ha : r a < 0) : ContDiffAt ℝ ∞ f (p₀,a) := by
  obtain ⟨D,hD⟩ := ParameterDeformation.exists_interior_periodicDomainDeformation e b r hr hrp ha
    (ContinuousLinearMap.id ℝ E)
  obtain ⟨U,W,hW,hp,hU,hvalue⟩ := hc D
  exact ParameterDeformation.joint_contDiffAt_of_interior_flow (hΩD ha)
    ((hU (p₀,0) hp).contDiffAt (hW.mem_nhds hp)) hvalue hD

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasJointGeometricSolutionFamiliesAt.all_joint_mixed_chart_orders
    (hc : ParameterDeformation.HasJointGeometricSolutionFamiliesAt (T := T) e b r f hΩD α p₀)
    (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e b r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X ≃ₗᵢ[ℝ] E) (G : X → E) (P' : E → X)
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P')
    (hinv : (fun x ↦ P' (G x)) =ᶠ[𝓝 (0:X)] id)
    (ℓ : X →L[ℝ] ℝ) (c : ℝ)
    (hlevel : ∀ x ∈ ball (0:X) 1, r (G x) = c+ℓ x)
    (A : T →L[ℝ] X) (hA : ∀ t, ℓ (A t) = 0)
    {Q : Set X} (hGQ : MapsTo G Q {x | r x ≤ 0}) :
    ∃ S : Set Z, IsOpen S ∧ p₀ ∈ S ∧
      ∃ O : Set X, IsOpen O ∧ (0:X) ∈ O ∧
        ∀ (N : ℕ) (v : Fin N → Z × T), ContDiffOn ℝ 2
          (fun p : Z × X ↦ iteratedFDeriv ℝ N
            (fun s : Z × T ↦ f (p.1+s.1,G (p.2+A s.2))) 0 v) (S ×ˢ (Q ∩ O)) := by
  obtain ⟨D,hD⟩ := ParameterDeformation.exists_boundary_periodicDomainDeformation j e b r hrp hG hP rfl
    hinv ℓ c hlevel A hA
  obtain ⟨U,W,hW,hp,hU,hvalue⟩ := hc D
  exact ParameterDeformation.all_joint_mixed_tangent_orders hr hreg (hG.of_le (by simp)).contDiffOn hGQ
    hW hU hp A hvalue hD

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end WrapFile2005

noncomputable section WrapFile2008
noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder

variable {Z T E : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {r : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_joint_C2_extension_of_family
    (hr : ContDiff ℝ ∞ r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {Φ : T × E → E} (hΦ : ∀ x, Φ (0,x) = x)
    {f : Z × E → ℝ} {U : Z × T → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α}
    {W : Set (Z × T)} (hW : IsOpen W) (hU : ContDiffOn ℝ ∞ U W)
    {p₀ : Z} (hp₀ : (p₀,(0:T)) ∈ W)
    (hvalue : ∀ᶠ p in 𝓝 (p₀,(0:T)), ∀ x : {x | r x ≤ 0},
      OAI.Analysis.Normed.Function.Holder.C2Holder.value (U p) x = f (p.1,Φ (p.2,x))) :
    ∃ S : Set Z, IsOpen S ∧ p₀ ∈ S ∧
      ∃ g : Z × E → ℝ, ContDiff ℝ 2 g ∧
        ∀ p ∈ S, ∀ x, r x ≤ 0 → g (p,x) = f (p,x) := by
  have hc : Continuous (fun p : Z => (p,(0:T))) := continuous_id.prodMk continuous_const
  have hv : ∀ᶠ p in 𝓝 p₀, ∀ x : {x | r x ≤ 0},
      OAI.Analysis.Normed.Function.Holder.C2Holder.value (U (p,0)) x = f (p,x) := by
    filter_upwards [(hc.tendsto p₀).eventually hvalue] with p hp
    intro x
    simpa only [hΦ] using hp x
  obtain ⟨S₀,hS₀,hS₀open,hpS₀⟩ := mem_nhds_iff.mp hv
  let S : Set Z := S₀ ∩ (fun p : Z => (p,(0:T))) ⁻¹' W
  have hS : IsOpen S := hS₀open.inter (hW.preimage hc)
  have hpS : p₀ ∈ S := ⟨hpS₀,hp₀⟩
  have hcurve : ContDiffOn ℝ 2 (fun p : Z => U (p,0)) S :=
    (hU.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun p hp => hp.2)
  obtain ⟨V,hV,hpV,hVS,g,hg,hge⟩ :=
    OAI.Analysis.Normed.Function.Holder.C2Holder.exists_joint_C2_extension_near_parameter hS hr hreg
      (fun p : Z => U (p,0)) hcurve p₀ hpS
  refine ⟨V,hV,hpV,g,hg,?_⟩
  intro p hp x hx
  rw [hge p hp x hx,OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (x := x) _ hx]
  exact hS₀ (hVS hp).1 ⟨x,hx⟩

section Geometric
variable [CompleteSpace T] {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def stationaryDomainDeformation (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (r : E → ℝ) : ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r where
  map := Prod.snd
  radius := 1
  radius_pos := zero_lt_one
  smooth := contDiff_snd
  at_zero := fun _ => rfl
  bijective := fun _ _ => Function.bijective_id
  inverse_smooth := by
    have he : (fun p : T × E => ParameterDeformation.inverseFamily Prod.snd p.1 p.2) = Prod.snd := by
      funext p
      exact Function.leftInverse_invFun Function.injective_id p.2
    rw [he]
    exact contDiff_snd.contDiffOn
  equivariant := fun _ _ _ => rfl
  open_domain := fun _ _ _ => Iff.rfl
  closed_domain := fun _ _ _ => Iff.rfl

omit [CompleteSpace T] [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasJointGeometricSolutionFamiliesAt.exists_joint_C2_extension
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {f : Z × E → ℝ} {p₀ : Z}
    (hc : ParameterDeformation.HasJointGeometricSolutionFamiliesAt (T := T) e b r f hΩK α p₀)
    (hr : ContDiff ℝ ∞ r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) :
    ∃ S : Set Z, IsOpen S ∧ p₀ ∈ S ∧
      ∃ g : Z × E → ℝ, ContDiff ℝ 2 g ∧
        ∀ p ∈ S, ∀ x, r x ≤ 0 → g (p,x) = f (p,x) := by
  let D : ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r := ParameterDeformation.stationaryDomainDeformation e b r
  obtain ⟨U,W,hW,hp,hU,hvalue⟩ := hc D
  exact ParameterDeformation.exists_joint_C2_extension_of_family hr hreg D.at_zero hW hU hp hvalue

end Geometric
end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end WrapFile2008

noncomputable section WrapFile0528
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Fourier.WavePackets

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicPacketCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicPacketCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicPacketCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mFourier_reindex {D E : Type*} [Fintype D] [Fintype E]
    (e : D ≃ E) (m : E → ℤ) (x : UnitAddTorus D) :
    UnitAddTorus.mFourier (fun i => m (e i)) x =
      UnitAddTorus.mFourier m (fun i => x (e.symm i)) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  simpa only [Equiv.symm_apply_apply] using
    e.prod_comp (fun i => fourier (m i) (x (e.symm i)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_frequency_of_isometric_quantization {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (ω : OAI.Analysis.Calculus.Current.SpatialSpace d)
    (m : Option (Fin d) → ℤ)
    (hm : ∀ i, inner ℝ ω (R (EuclideanSpace.single i 1)) =
      (m i : ℝ) * (2 * Real.pi) / 100) :
    ‖ω‖ = ‖OAI.Analysis.Fourier.WavePackets.periodicFrequency (fun i => m (finSuccEquiv d i))‖ := by
  have hc (i : Option (Fin d)) : R.symm ω i = (m i : ℝ) * (2 * Real.pi) / 100 := by
    have hi := R.inner_map_map (R.symm ω) (EuclideanSpace.single i 1)
    rw [R.apply_symm_apply, hm] at hi
    simpa only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul] using hi.symm
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← R.symm.norm_map ω, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rw [← (finSuccEquiv d).sum_comp (fun i => ‖R.symm ω i‖ ^ 2)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hc]
  congr 2
  change (m (finSuccEquiv d i) : ℝ) * (2 * Real.pi) / 100 =
    (2 * Real.pi / 100) * (m (finSuccEquiv d i) : ℝ)
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicHalfWave_eq_packet {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (hinj : Function.Injective m) (hκ : ∀ i, 0 ≤ κ i)
    (hm : ∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
      (m j i : ℝ) * (2 * Real.pi) / 100)
    (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (h t : ℝ)
    (hφ : ∀ j, φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency (fun i => m j (finSuccEquiv d i))) = 1)
    (x : UnitAddTorus (Fin (d + 1))) :
    OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h t
      (torusIndexedWave (fun j i => m j (finSuccEquiv d i)) (fun j => cR j + cI j * Complex.I)) x =
      torusPacket κ cR cI v m (physicalNullTime d t)
        (fun i => x ((finSuccEquiv d).symm i)) := by
  have hm' : Function.Injective (fun j i => m j (finSuccEquiv d i)) := by
    intro i j hij
    apply hinj
    funext k
    have hh := congrFun hij ((finSuccEquiv d).symm k)
    simpa only [Equiv.apply_symm_apply] using hh
  rw [OAI.Analysis.Fourier.WavePackets.periodicHalfWave_torusIndexedWave φ h t _ hm']
  simp only [torusPacket, torusIndexedWave, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [OAI.Analysis.Fourier.WavePackets.periodicSymbol, hφ, mul_one, mFourier_reindex,
    phaseComplex_eq_exp, phaseArgument_physicalNullTime (hκ j),
    norm_frequency_of_isometric_quantization R _ (m j) (hm j)]
  push_cast
  congr 1
  rw [mul_comm]
  congr 1
  congr 1
  ring

end OAI.Analysis.PDE.Concentration
end
end WrapFile0528

noncomputable section WrapFile0529
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.Fourier.WavePackets

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def realGaussianVelocity {d : ℕ} (η : OAI.Analysis.Calculus.Current.SpatialSpace d) (i : Fin d) : ℝ :=
  η (some i) / gaussianFrequencyK η

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_frequency_parameters {d : ℕ} (η : OAI.Analysis.Calculus.Current.SpatialSpace d)
    (hk : 0 < gaussianFrequencyK η) :
    packetSpatialFrequency (gaussianFrequencyK η) (realGaussianVelocity η) = η := by
  let k := gaussianFrequencyK η
  have hk0 : k ≠ 0 := hk.ne'
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hks : k * Real.sqrt 2 = η none + ‖η‖ := by
    dsimp [k, gaussianFrequencyK]
    exact div_mul_cancel₀ _ hs0
  have hnorm : ‖η‖ ^ 2 = η none ^ 2 + ∑ i : Fin d, η (some i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
    simp only [Real.norm_eq_abs, sq_abs]
  have hk2 : 2 * k ^ 2 = (η none + ‖η‖) ^ 2 := by
    calc
      _ = (k * Real.sqrt 2) ^ 2 := by rw [mul_pow, hs2]; ring
      _ = _ := by rw [hks]
  have hrel : (∑ i : Fin d, η (some i) ^ 2) =
      2 * k ^ 2 - 2 * Real.sqrt 2 * k * η none := by
    have he := congrArg (fun z : ℝ => 2 * z * η none) hks
    nlinarith [he]
  have hv : (∑ i, realGaussianVelocity η i * realGaussianVelocity η i) =
      (∑ i : Fin d, η (some i) ^ 2) / k ^ 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [realGaussianVelocity, k]
    ring
  ext i
  cases i with
  | none =>
    change k * (1 - (∑ i, realGaussianVelocity η i * realGaussianVelocity η i) / 2) /
      Real.sqrt 2 = η none
    rw [hv, hrel]
    field_simp
    ring
  | some i =>
    change k * (η (some i) / k) = η (some i)
    field_simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialFinIsometry (d : ℕ) : OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSuccEquiv d).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatialFinIsometry_apply {d : ℕ} (η : OAI.Analysis.Calculus.Current.SpatialSpace d) (i : Fin (d + 1)) :
    spatialFinIsometry d η i = η (finSuccEquiv d i) := by
  simp [spatialFinIsometry, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatialFinIsometry_symm_apply {d : ℕ} (η : EuclideanSpace ℝ (Fin (d + 1)))
    (i : Option (Fin d)) :
    (spatialFinIsometry d).symm η i = η ((finSuccEquiv d).symm i) := by
  simp [spatialFinIsometry, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def orientedPeriodicFrequency {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (m : Fin (d + 1) → ℤ) : OAI.Analysis.Calculus.Current.SpatialSpace d :=
  R ((spatialFinIsometry d).symm (OAI.Analysis.Fourier.WavePackets.periodicFrequency m))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem orientedPeriodicFrequency_quantized {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (m : Fin (d + 1) → ℤ)
    (i : Option (Fin d)) :
    inner ℝ (orientedPeriodicFrequency R m) (R (EuclideanSpace.single i 1)) =
      (m ((finSuccEquiv d).symm i) : ℝ) * (2 * Real.pi) / 100 := by
  rw [orientedPeriodicFrequency, R.inner_map_map, EuclideanSpace.inner_single_right]
  simp only [starRingEnd_apply, star_trivial, one_mul, spatialFinIsometry_symm_apply]
  change (2 * Real.pi / 100) * (m ((finSuccEquiv d).symm i) : ℝ) = _
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_orientedPeriodicFrequency {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (m : Fin (d + 1) → ℤ) :
    ‖orientedPeriodicFrequency R m‖ = ‖OAI.Analysis.Fourier.WavePackets.periodicFrequency m‖ := by
  rw [orientedPeriodicFrequency, R.norm_map, (spatialFinIsometry d).symm.norm_map]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0529

noncomputable section WrapFile2012
noncomputable section
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion

variable {n : ℕ} {E X Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreChartMatrix_change_chart
    {u : E → ℝ} {G : X → E} {P : E → X} {x : X}
    (hu : ContDiffAt ℝ 2 u (G x)) (hG : ContDiffAt ℝ 2 G x)
    (hP : ContDiffAt ℝ 2 P (G x)) (hPG : P (G x) = x)
    (hGP : (fun y => G (P y)) =ᶠ[𝓝 (G x)] id)
    (Bg : (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) (J : (CoordinateSpace n 4) →L[ℝ] E) (K : (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E) :
    mooreChartMatrix Bg ((fderiv ℝ P (G x)).comp J)
      (composeChartCurvature (fderiv ℝ P (G x)) (fderiv ℝ (fderiv ℝ P) (G x)) J K)
      (fderiv ℝ (u ∘ G) x) (fderiv ℝ (fderiv ℝ (u ∘ G)) x) =
    mooreChartMatrix Bg J K (fderiv ℝ u (G x)) (fderiv ℝ (fderiv ℝ u) (G x)) := by
  unfold mooreChartMatrix
  congr 1
  funext i j
  exact congrArg (fun t => Bg (coordinateVector i) (coordinateVector j) + t)
    (scalar_secondJet_chart_identity hu hG hP hPG hGP J K
      (coordinateVector i) (coordinateVector j))

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreChartMatrix_jointChart
    (Bg : Z × E → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) (J : Z × E → (CoordinateSpace n 4) →L[ℝ] E)
    (K : Z × E → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E)
    {u : E → ℝ} {G : X → E} {P : E → X} {q : Z × X}
    (hu : ContDiffAt ℝ 2 u (G q.2)) (hG : ContDiffAt ℝ 2 G q.2)
    (hP : ContDiffAt ℝ 2 P (G q.2)) (hPG : P (G q.2) = q.2)
    (hGP : (fun y => G (P y)) =ᶠ[𝓝 (G q.2)] id) :
    mooreChartMatrix (jointChartBackground G Bg q) (jointChartJacobian P G J q)
      (jointChartCurvature P G J K q) (fderiv ℝ (u ∘ G) q.2)
      (fderiv ℝ (fderiv ℝ (u ∘ G)) q.2) =
    mooreChartMatrix (Bg (q.1,G q.2)) (J (q.1,G q.2)) (K (q.1,G q.2))
      (fderiv ℝ u (G q.2)) (fderiv ℝ (fderiv ℝ u) (G q.2)) :=
  mooreChartMatrix_change_chart hu hG hP hPG hGP _ _ _

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile2012
