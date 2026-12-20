import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part050
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part051
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part054

noncomputable section WrapFile0483
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Green
open scoped Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalFullDefining_eq_null (d : ℕ) (a : ℝ) :
    OAI.Analysis.PDE.Green.physicalFullDefining d a =
      fun x => OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a (physicalToNullCurrentPoint d x).2 := by
  funext x
  rw [physicalToNullCurrentPoint_imaginary]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalFullDefining_hessian (d : ℕ) (a : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x =
      physicalMatrix (OAI.Analysis.Calculus.Current.fiberHessian (1 / 10) a (physicalToNullCurrentPoint d x).2) := by
  rw [physicalFullDefining_eq_null]
  have hU : IsOpen {z : OAI.Analysis.Calculus.Current.Index d → ℂ | z none ≠ 0} :=
    isOpen_ne.preimage (continuous_apply none)
  have hf : ContDiffOn ℝ 2 (OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a) {z : OAI.Analysis.Calculus.Current.Index d → ℂ | z none ≠ 0} := by
    intro z hz
    exact ((OAI.Analysis.Calculus.Current.contDiffAt_fiberDefining (1 / 10) a z hz).of_le (by norm_num)).contDiffWithinAt
  exact quaternionHessian_physical_null hU hf x hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalFullDefining_gradient (d : ℕ) (a : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x =
      physicalVector (OAI.Analysis.Calculus.Current.fiberGradient (1 / 10) a (physicalToNullCurrentPoint d x).2) := by
  rw [physicalFullDefining_eq_null]
  exact quaternionGradient_physical_null x
    ((OAI.Analysis.Calculus.Current.contDiffAt_fiberDefining (1 / 10) a _ hx).differentiableAt (by norm_num))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalFullDefining_common_kernel (d : ℕ) (a : ℝ) (ha : a ≠ 0)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    ∃ w : Fin (d + 2) → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x *ᵥ w = 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) ⬝ᵥ w = 0 := by
  let z := (physicalToNullCurrentPoint d x).2
  let v : OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ := fun b => OAI.Analysis.Calculus.Current.complexK (OAI.Analysis.Calculus.Current.fiberKernelVector z b)
  have hv : v ≠ 0 := by
    intro he
    have hn := congrFun he none
    norm_num [v, OAI.Analysis.Calculus.Current.fiberKernelVector, OAI.Analysis.Calculus.Current.complexK] at hn
    have hr := congrArg (fun q : Quaternion ℝ => q.re) hn
    norm_num at hr
  have hH : OAI.Analysis.Calculus.Current.fiberHessian (1 / 10) a z *ᵥ v = 0 := OAI.Analysis.Calculus.Current.fiberHessian_kernel _ _ _ hx
  refine ⟨physicalVector v, ?_, ?_, ?_, ?_⟩
  · intro he
    exact hv ((physicalVector_injective d) (he.trans (physicalVector_zero d).symm))
  · rw [physicalFullDefining_hessian d a x hx, physicalMatrix_mulVec, hH, physicalVector_zero]
  · rw [physicalBackground_hessian d x hx, physicalMatrix_mulVec,
      OAI.Analysis.Calculus.Current.fiberHessian_kernel_background (1 / 10) a z v ha hx hH, physicalVector_zero]
  · rw [physicalFullDefining_gradient d a x hx, physicalVector_dot]
    exact OAI.Analysis.Calculus.Current.fiberHessian_kernel_orthogonal_gradient (1 / 10) a z hx v hH

end OAI.Analysis.PDE.Concentration
end
end WrapFile0483

noncomputable section WrapFile0485
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Green
open scoped Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem fin_cases_one_f485 {d : ℕ} {β : Sort*} (a : β) (f : Fin (d + 1) → β) :
    Fin.cases a f (1 : Fin (d + 2)) = f 0 := by
  rw [← Fin.succ_zero_eq_one]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nullRotation_column_abs_le (d : ℕ) (i : Fin (d + 2)) :
    ∑ j, |nullRotation d j i| ≤ 2 := by
  have hs : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hq := inv_le_one_of_one_le₀ hs
  have hq0 : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  all_goals simp [nullRotation, Fin.sum_univ_succ, fin_cases_one_f485, abs_of_nonneg hq0, apply_ite]
  all_goals linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_physicalVector_le {d : ℕ} (v : OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) :
    ‖physicalVector v‖ ≤ 2 * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖∑ j, star (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d) j i) * v (nullIndexEquiv d j)‖ ≤ _
  calc
    _ ≤ ∑ j, ‖star (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d) j i) * v (nullIndexEquiv d j)‖ := norm_sum_le _ _
    _ = ∑ j, |nullRotation d j i| * ‖v (nullIndexEquiv d j)‖ := by
      simp [OAI.Analysis.PDE.Dirichlet.realLift_apply, norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j, |nullRotation d j i| * ‖v‖ := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v _) (abs_nonneg _)
    _ = (∑ j, |nullRotation d j i|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * ‖v‖ := mul_le_mul_of_nonneg_right (nullRotation_column_abs_le d i) (norm_nonneg _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalMatrix_normal_row_bound {d : ℕ}
    {M : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)} (hM : M.IsHermitian)
    (g : OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) :
    ‖star (physicalVector g) ᵥ* physicalMatrix M‖ ≤ 2 * ‖star g ᵥ* M‖ := by
  have hP : (physicalMatrix M).IsHermitian :=
    matrixConjugationCLM_isHermitian _ (nullMatrixReindex_isHermitian hM)
  rw [← hP, ← Matrix.star_mulVec, norm_star, physicalMatrix_mulVec]
  have h := norm_physicalVector_le (M *ᵥ g)
  rwa [← norm_star (M *ᵥ g), Matrix.star_mulVec, hM] at h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalPacketCurrent_normal_flux_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) ᵥ*
      physicalPacketCurrent h a κ cR cI v x‖ ≤
        2 * ‖star (OAI.Analysis.Calculus.Current.fiberGradient (1 / 10) a (physicalToNullCurrentPoint d x).2) ᵥ*
          OAI.Analysis.Calculus.Current.sourceRegularizedCurrent h a κ cR cI v
            (physicalToNullCurrentPoint d x).1 (physicalToNullCurrentPoint d x).2‖ := by
  rw [physicalFullDefining_gradient d a x hx, physicalPacketCurrent_eq_physicalMatrix]
  exact physicalMatrix_normal_row_bound
    (OAI.Analysis.Calculus.Current.sourceRegularizedCurrent_isHermitian h a hh κ cR cI v _ _ hx) _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalPacketCurrent_lateral_power_flux_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (h a R C k b M : ℝ) (hh : 0 < h) (hha : h ≤ a)
    (hR0 : 0 ≤ R) (hC0 : 0 ≤ C) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hκ : ∀ j, 0 < κ j) (hk : ∀ j, k ≤ κ j)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hay : a ≤ ‖(physicalToNullCurrentPoint d x).2 none‖)
    (hR : ∀ j, κ j / ‖(physicalToNullCurrentPoint d x).2 none‖ ≤ R)
    (hC : ∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C)
    (hv : ∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600)
    (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x = 0)
    (hpoly : (Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      (R ^ ((d : ℝ) / 2) * C) ≤ h ^ (-b))
    (hlog : (b + M / 2) * Real.log h⁻¹ ≤ k * ‖(physicalToNullCurrentPoint d x).2 none‖ / 3200) :
    ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) ᵥ*
      physicalPacketCurrent h a κ cR cI v x‖ ≤
        (40 * ((d : ℝ) + 2) * ((d : ℝ) + 1) ^ 2) * h ^ (M - 1) := by
  have hY : (physicalToNullCurrentPoint d x).2 none ≠ 0 :=
    norm_pos_iff.mp ((hh.trans_le hha).trans_le hay)
  have hr' : OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a (physicalToNullCurrentPoint d x).2 = 0 :=
    (congrFun (physicalFullDefining_eq_null d a) x).symm.trans hr
  have hb := OAI.Analysis.Calculus.Current.sourceRegularizedCurrent_lateral_power_flux_bound h a R C k b M hh hha hR0 hC0
    κ cR cI v hκ hk (physicalToNullCurrentPoint d x).1 (physicalToNullCurrentPoint d x).2
    hay hR hC hv hr' hpoly hlog
  calc
    _ ≤ 2 * ‖star (OAI.Analysis.Calculus.Current.fiberGradient (1 / 10) a (physicalToNullCurrentPoint d x).2) ᵥ*
        OAI.Analysis.Calculus.Current.sourceRegularizedCurrent h a κ cR cI v
          (physicalToNullCurrentPoint d x).1 (physicalToNullCurrentPoint d x).2‖ :=
      physicalPacketCurrent_normal_flux_bound h a hh κ cR cI v x hY
    _ ≤ 2 * ((20 * ((d : ℝ) + 2) * ((d : ℝ) + 1) ^ 2) * h ^ (M - 1)) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

end OAI.Analysis.PDE.Concentration
end
end WrapFile0485

noncomputable section WrapFile0487
noncomputable section
open scoped ContDiff
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Matrix ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance {ι : Type*} [Fintype ι] : NormedAddCommGroup (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Quaternion ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance {ι : Type*} [Fintype ι] : NormedSpace ℝ (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedSpace ℝ (ι → ι → Quaternion ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalLatticeCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ) :=
  rotatedCurrent (nullRotation d) (nullIndexedCurrent
    (fun q => latticeRegularizedCurrent R h a κ cR cI v q.1 q.2))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalLatticeCurrent_eq_physicalMatrix {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    physicalLatticeCurrent R h a κ cR cI v x = physicalMatrix
      (latticeRegularizedCurrent R h a κ cR cI v
        (physicalToNullCurrentPoint d x).1 (physicalToNullCurrentPoint d x).2) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_physicalLatticeCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : physicalToNullCurrentPoint d x ∈ OAI.Analysis.Calculus.Current.currentNonzeroDomain d) :
    ContDiffAt ℝ ∞ (physicalLatticeCurrent R h a κ cR cI v) x := by
  apply contDiffAt_rotatedCurrent
  apply contDiffAt_nullIndexedCurrent
  exact latticeRegularizedCurrent_contDiffAt R h a hh κ cR cI v _ hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalLatticeCurrent_strongDivergence_zero {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : physicalToNullCurrentPoint d x ∈ OAI.Analysis.Calculus.Current.currentNonzeroDomain d) (b : Fin (d + 2)) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots
      (fun p => fderiv ℝ (physicalLatticeCurrent R h a κ cR cI v) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0 := by
  have hA : ContDiffAt ℝ ∞ (fun q : OAI.Analysis.Calculus.Current.CurrentSpace d =>
      (latticeRegularizedCurrent R h a κ cR cI v q.1 q.2 : OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ))
      (physicalToNullCurrentPoint d x) :=
    latticeRegularizedCurrent_contDiffAt R h a hh κ cR cI v _ hx
  apply rotatedCurrent_strongDivergence_zero OAI.Analysis.Calculus.Quaternion.threeSlots (nullRotation_orthogonal d)
    ((contDiffAt_nullIndexedCurrent hA).differentiableAt (by simp))
  intro j
  apply nullIndexedCurrent_strongDivergence_zero OAI.Analysis.Calculus.Quaternion.threeSlots (hA.differentiableAt (by simp))
  intro k
  exact latticeRegularizedCurrent_divergence_zero R h a hh κ cR cI v _ hx k

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalLatticeCurrent_isHermitian {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    Matrix.IsHermitian (physicalLatticeCurrent R h a κ cR cI v x) := by
  apply matrixConjugationCLM_isHermitian
  apply nullMatrixReindex_isHermitian
  exact latticeRegularizedCurrent_isHermitian R h a hh κ cR cI v _ _ hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalLatticeCurrent_posSemidef {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    (OAI.OLinearAlgebra.Moore.complexify (physicalLatticeCurrent R h a κ cR cI v x)).PosSemidef := by
  apply matrixConjugationCLM_posSemidef
  apply nullMatrixReindex_posSemidef
  exact latticeRegularizedCurrent_posSemidef R h a hh κ cR cI v _ _ hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalLatticeCurrent_time_entry {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    (physicalLatticeCurrent R h a κ cR cI v x 0 0).re =
      OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h a κ cR cI v
        (physicalToNullCurrentPoint d x).1 (physicalToNullCurrentPoint d x).2) :=
  nullRotation_time_entry _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalLatticeCurrent_time_pos {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (ha : a ≠ 0) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0)
    (hr : OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a (physicalToNullCurrentPoint d x).2 ≤ 0) :
    0 < (physicalLatticeCurrent R h a κ cR cI v x 0 0).re := by
  rw [physicalLatticeCurrent_time_entry]
  exact latticeRegularizedCurrent_time_pos R h a hh ha κ cR cI v _ _ hx hr

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalBackground_mul_latticeCurrent_zero {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (ha : a ≠ 0) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x *
      physicalLatticeCurrent R h a κ cR cI v x = 0 := by
  rw [physicalBackground_hessian d x hx, physicalLatticeCurrent_eq_physicalMatrix]
  apply physicalMatrix_mul_zero
  exact latticeRegularizedCurrent_background_mul R h a hh ha κ cR cI v _ _ hx

end OAI.Analysis.PDE.Concentration
end
end WrapFile0487

noncomputable section WrapFile0488
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalSpatialTranslate {d : ℕ} (y : OAI.Analysis.Calculus.Current.SpatialSpace d) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d + 2) × Fin 3 => ℝ)).symm
    (fun p => if p.2 = 0 then Fin.cases 0 (fun j => -y (finSuccEquiv d j)) p.1 else 0)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem physicalSpatialTranslate_time {d : ℕ} (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    physicalSpatialTranslate y (0, 0) = 0 := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem physicalSpatialTranslate_spatial {d : ℕ}
    (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (j : Fin (d + 1)) :
    physicalSpatialTranslate y (j.succ, 0) = -y (finSuccEquiv d j) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem physicalSpatialTranslate_imaginary {d : ℕ}
    (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (i : Fin (d + 2)) (α : Fin 3) (hα : α ≠ 0) :
    physicalSpatialTranslate y (i, α) = 0 := by
  change (if α = 0 then _ else 0) = 0
  simp [hα]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalToNullCurrentPoint_add {d : ℕ} (x y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    physicalToNullCurrentPoint d (x + y) = physicalToNullCurrentPoint d x +
      physicalToNullCurrentPoint d y := by
  simp only [physicalToNullCurrentPoint, map_add]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalToNullCurrentPoint_spatialTranslate {d : ℕ} (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    physicalToNullCurrentPoint d (physicalSpatialTranslate y) = (nullSpatialShift y, 0) := by
  apply Prod.ext
  · funext i
    change (nullCoordinateProjection d
      (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) (physicalSpatialTranslate y))).1 i = _
    rw [nullCoordinateProjection_real]
    cases i with
    | none =>
      rw [nullIndexEquiv_symm_none, nullRotation_action_time]
      change (0 + -y none) / Real.sqrt 2 = -y none / Real.sqrt 2
      rw [zero_add]
    | some i =>
      cases i with
      | none =>
        rw [nullIndexEquiv_symm_some_none, nullRotation_action_longitudinal]
        change (-y none - 0) / Real.sqrt 2 = -y none / Real.sqrt 2
        rw [sub_zero]
      | some i =>
        rw [nullIndexEquiv_symm_some_some, nullRotation_action_transverse]
        simp [physicalSpatialTranslate, nullSpatialShift]
  · funext i
    change (nullCoordinateProjection d
      (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) (physicalSpatialTranslate y))).2 i = 0
    rw [nullCoordinateProjection_imaginary]
    cases i with
    | none => simp [nullRotation_action_time]
    | some i => cases i <;> simp [nullRotation_action_longitudinal, nullRotation_action_transverse]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalLatticeCurrent_periodic {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d)
    (hy : ∀ j, ∃ k : ℤ, OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector (κ j) (v j)) (nullSpatialShift y) =
      (k : ℝ) * (2 * Real.pi)) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    physicalLatticeCurrent R h a κ cR cI v (x + physicalSpatialTranslate y) =
      physicalLatticeCurrent R h a κ cR cI v x := by
  simp only [physicalLatticeCurrent_eq_physicalMatrix, physicalToNullCurrentPoint_add,
    physicalToNullCurrentPoint_spatialTranslate, Prod.fst_add, Prod.snd_add, add_zero]
  rw [latticeRegularizedCurrent_periodic R h a κ cR cI v _ hy]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0488

noncomputable section WrapFile0489
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetSpatialFrequency {d : ℕ} (κ : ℝ) (v : Fin d → ℝ) : OAI.Analysis.Calculus.Current.SpatialSpace d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).symm
    (fun i => Option.casesOn i (κ * (1 - (∑ j, v j * v j) / 2) / Real.sqrt 2)
      (fun j => κ * v j))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetSpatialFrequency_phase {d : ℕ} (κ : ℝ) (v : Fin d → ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector κ v) (nullSpatialShift y) =
      -inner ℝ (packetSpatialFrequency κ v) y := by
  have hi : inner ℝ (packetSpatialFrequency κ v) y =
      y none * (κ * (1 - (∑ j, v j * v j) / 2) / Real.sqrt 2) +
        ∑ j, y (some j) * (κ * v j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (∑ i, y i * packetSpatialFrequency κ v i) = _
    rw [Fintype.sum_option]
    rfl
  rw [hi]
  simp only [OAI.Analysis.Calculus.Current.phaseArgument, OAI.Analysis.Calculus.Current.modeCovector, Fintype.sum_option, nullSpatialShift, OAI.Analysis.Calculus.Current.realPhaseRow]
  have hs : (∑ i, κ * v i * -y (some i)) = -(∑ i, y (some i) * (κ * v i)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalLatticeCurrent_periodic_of_dual_lattice {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (i : Option (Fin d))
    (hfreq : ∀ j, ∃ k : ℤ, inner ℝ (packetSpatialFrequency (κ j) (v j))
      (R (EuclideanSpace.single i 1)) = (k : ℝ) * (2 * Real.pi) / 100)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    physicalLatticeCurrent R h a κ cR cI v
      (x + physicalSpatialTranslate ((100 : ℝ) • R (EuclideanSpace.single i 1))) =
        physicalLatticeCurrent R h a κ cR cI v x := by
  apply physicalLatticeCurrent_periodic
  intro j
  obtain ⟨k, hk⟩ := hfreq j
  refine ⟨-k, ?_⟩
  rw [packetSpatialFrequency_phase, inner_smul_right, hk]
  push_cast
  ring

end OAI.Analysis.PDE.Concentration
end
end WrapFile0489

noncomputable section WrapFile0507
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_packetSpatialFrequency {d : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (v : Fin d → ℝ) :
    ‖packetSpatialFrequency κ v‖ = κ * (1 + (∑ j, v j * v j) / 2) / Real.sqrt 2 := by
  have hs : 0 ≤ ∑ j, v j * v j := Finset.sum_nonneg (fun j _ => mul_self_nonneg _)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsum : (∑ j, (κ * v j) ^ 2) = κ ^ 2 * (∑ j, v j * v j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
  change ‖κ * (1 - (∑ j, v j * v j) / 2) / Real.sqrt 2‖ ^ 2 +
    (∑ j, ‖κ * v j‖ ^ 2) = _
  simp only [Real.norm_eq_abs, sq_abs]
  rw [hsum, div_pow, div_pow, hsq]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianFrequencyK_packet {d : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (v : Fin d → ℝ) :
    gaussianFrequencyK (packetSpatialFrequency κ v) = κ := by
  rw [gaussianFrequencyK, norm_packetSpatialFrequency hκ]
  change (κ * (1 - (∑ j, v j * v j) / 2) / Real.sqrt 2 +
    κ * (1 + (∑ j, v j * v j) / 2) / Real.sqrt 2) / Real.sqrt 2 = κ
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianFrequencyK_smul {d : ℕ} {h : ℝ} (hh : 0 ≤ h) (η : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    gaussianFrequencyK (h • η) = h * gaussianFrequencyK η := by
  simp only [gaussianFrequencyK, PiLp.smul_apply, smul_eq_mul,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianVelocity_smul {d : ℕ} {h : ℝ} (hh : h ≠ 0) (hh' : 0 ≤ h)
    (η : OAI.Analysis.Calculus.Current.SpatialSpace d) : gaussianVelocity (h • η) = gaussianVelocity η := by
  rw [gaussianVelocity, gaussianFrequencyK_smul hh', map_smul, mul_inv_rev,
    mul_smul, inv_smul_smul₀ hh]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianVelocity_packet {d : ℕ} {κ : ℝ} (hκ : 0 < κ) (v : Fin d → ℝ) :
    gaussianVelocity (packetSpatialFrequency κ v) =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℂ)).symm (fun i => (v i : ℂ)) := by
  unfold gaussianVelocity
  rw [gaussianFrequencyK_packet hκ.le]
  ext i
  simp [transverseFrequency, packetSpatialFrequency, Complex.real_smul, hκ.ne']

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianVelocity_packet_apply {d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (v : Fin d → ℝ) (i : Fin d) : gaussianVelocity (packetSpatialFrequency κ v) i = (v i : ℂ) := by
  rw [gaussianVelocity_packet hκ]
  rfl

end OAI.Analysis.PDE.Concentration
end
end WrapFile0507

noncomputable section WrapFile0490
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetCycleFrequency {d : ℕ} (κ : ℝ) (v : Fin d → ℝ) : OAI.Analysis.Calculus.Current.SpatialSpace d :=
  (2 * Real.pi)⁻¹ • packetSpatialFrequency κ v

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phaseComplex_eq_exp {d : ℕ} (cR cI : ℝ) (L x : OAI.Analysis.Calculus.Current.Index d → ℝ) :
    OAI.Analysis.Calculus.Current.phaseComplex cR cI L x = (cR + cI * Complex.I) *
      Complex.exp ((OAI.Analysis.Calculus.Current.phaseArgument L x : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I]
  apply Complex.ext <;> simp [OAI.Analysis.Calculus.Current.phaseComplex, OAI.Analysis.Calculus.Current.phaseF, OAI.Analysis.Calculus.Current.phaseG, Complex.mul_re, Complex.mul_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phaseComplex_translate_packet {d : ℕ} (κ cR cI : ℝ) (v : Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.Calculus.Current.phaseComplex cR cI (OAI.Analysis.Calculus.Current.modeCovector κ v) (x - nullSpatialShift y) =
      OAI.Analysis.Calculus.Current.phaseComplex cR cI (OAI.Analysis.Calculus.Current.modeCovector κ v) x * planeWave (packetCycleFrequency κ v) y := by
  have ha : OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector κ v) (x - nullSpatialShift y) =
      OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector κ v) x + inner ℝ y (packetSpatialFrequency κ v) := by
    simp only [OAI.Analysis.Calculus.Current.phaseArgument, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    change OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector κ v) x -
      OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector κ v) (nullSpatialShift y) = _
    rw [packetSpatialFrequency_phase, real_inner_comm]
    unfold OAI.Analysis.Calculus.Current.phaseArgument
    ring
  have hb : 2 * Real.pi * inner ℝ y (packetCycleFrequency κ v) =
      inner ℝ y (packetSpatialFrequency κ v) := by
    rw [packetCycleFrequency, inner_smul_right]
    field_simp
  rw [phaseComplex_eq_exp, ha, Complex.ofReal_add, phaseComplex_eq_exp, planeWave, hb]
  simp only [add_mul, Complex.exp_add]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem scaled_packetCycleFrequency {d : ℕ} (h κ : ℝ) (v : Fin d → ℝ) :
    (2 * Real.pi * h) • packetCycleFrequency κ v = h • packetSpatialFrequency κ v := by
  rw [packetCycleFrequency, smul_smul]
  congr 1
  field_simp

end OAI.Analysis.PDE.Concentration
end
end WrapFile0490

noncomputable section WrapFile0506
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianVelocity_apply {d : ℕ} (η : OAI.Analysis.Calculus.Current.SpatialSpace d) (i : Fin d) :
    gaussianVelocity η i = ((gaussianFrequencyK η)⁻¹ * η (some i) : ℝ) := by
  simp [gaussianVelocity, transverseFrequency, Complex.real_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianVelocity_im {d : ℕ} (η : OAI.Analysis.Calculus.Current.SpatialSpace d) (i : Fin d) :
    (gaussianVelocity η i).im = 0 := by
  rw [gaussianVelocity_apply]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianB0_eq_timeFactor {d : ℕ} (W : TransverseSpace d) (η : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    gaussianB0 (W, η) = (currentTimeFactor W (gaussianVelocity η)).re := by
  have hi : inner ℝ (gaussianVelocity η) W =
      ∑ i, (W i * gaussianVelocity η i).re := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [gaussianVelocity_apply, real_inner_eq_re_inner (𝕜 := ℂ)]
    simp [RCLike.inner_apply]
  simp [gaussianB0, currentTimeFactor, hi, Complex.div_ofReal_re]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianB1_eq_timeFactor {d : ℕ} (W : TransverseSpace d) (η : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    gaussianB1 (W, η) = (currentTimeFactor W (gaussianVelocity η)).im := by
  have hi : inner ℝ (Complex.I • gaussianVelocity η) W =
      ∑ i, (W i * gaussianVelocity η i).im := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_eq_re_inner (𝕜 := ℂ)]
    simp [RCLike.inner_apply, gaussianVelocity_apply, Complex.mul_re, Complex.mul_im]
  simp [gaussianB1, currentTimeFactor, hi, Complex.div_ofReal_im]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussian_squaredDistance {d : ℕ} (W : TransverseSpace d) (η : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    ‖W - gaussianVelocity η‖ ^ 2 =
      OAI.Analysis.Calculus.Current.squaredDistance W (fun i => (gaussianFrequencyK η)⁻¹ * η (some i)) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [OAI.Analysis.Calculus.Current.squaredDistance]
  apply Finset.sum_congr rfl
  intro i _
  simp [gaussianVelocity_apply]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0506

noncomputable section WrapFile0492
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem planeWave_periodic_integer {d : ℕ} (ξ w : OAI.Analysis.Calculus.Current.SpatialSpace d) (k : ℤ)
    (hw : inner ℝ w ξ = (k : ℝ)) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    planeWave ξ (x + w) = planeWave ξ x := by
  have he : Complex.exp (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I k using 1 ; push_cast ; ring_nf
  unfold planeWave
  rw [inner_add_left, hw, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add, he, mul_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finiteWave_periodic_integer {d : ℕ} {ι : Type*} [Fintype ι]
    (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ι → ℂ) (w : OAI.Analysis.Calculus.Current.SpatialSpace d)
    (hw : ∀ i, ∃ k : ℤ, inner ℝ w (ξ i) = (k : ℝ)) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    finiteWave ξ a (x + w) = finiteWave ξ a x := by
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨k, hk⟩ := hw i
  rw [planeWave_periodic_integer (ξ i) w k hk]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeIntegerVector_eq_sum {d : ℕ} (k : Option (Fin d) → ℤ) :
    latticeIntegerVector k = ∑ i, (k i : ℝ) • EuclideanSpace.single i 1 := by
  ext j
  cases j with
  | none => simp [latticeIntegerVector]
  | some j => simp [latticeIntegerVector, Pi.single_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inner_lattice_integer {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (ξ : OAI.Analysis.Calculus.Current.SpatialSpace d)
    (m : Option (Fin d) → ℤ)
    (hm : ∀ i, inner ℝ ξ (R (EuclideanSpace.single i 1)) = (m i : ℝ) * (2 * Real.pi) / 100)
    (k : Option (Fin d) → ℤ) :
    inner ℝ ξ ((100 : ℝ) • R (latticeIntegerVector k)) =
      ((∑ i, k i * m i : ℤ) : ℝ) * (2 * Real.pi) := by
  rw [inner_smul_right, latticeIntegerVector_eq_sum, map_sum, inner_sum]
  simp only [map_smul, inner_smul_right, hm]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetCycleFrequency_lattice_integer {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (κ : ℝ) (v : Fin d → ℝ)
    (m : Option (Fin d) → ℤ)
    (hm : ∀ i, inner ℝ (packetSpatialFrequency κ v) (R (EuclideanSpace.single i 1)) =
      (m i : ℝ) * (2 * Real.pi) / 100)
    (k : Option (Fin d) → ℤ) :
    inner ℝ ((100 : ℝ) • R (latticeIntegerVector k)) (packetCycleFrequency κ v) =
      ((∑ i, k i * m i : ℤ) : ℝ) := by
  rw [packetCycleFrequency, inner_smul_right, real_inner_comm,
    inner_lattice_integer R _ m hm k]
  field_simp

end OAI.Analysis.PDE.Concentration
end
end WrapFile0492

noncomputable section WrapFile0508
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def transverseRatio {d : ℕ} (z : OAI.Analysis.Calculus.Current.Index d → ℂ) : TransverseSpace d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℂ)).symm (OAI.Analysis.Calculus.Current.ratio z)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def currentScalarPart {d : ℕ} (j : Fin 2) (W v : Fin d → ℂ) : ℝ :=
  if j = 0 then (currentTimeFactor W v).re else (currentTimeFactor W v).im

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianB_eq_currentScalarPart {d : ℕ} (j : Fin 2) (W : TransverseSpace d)
    (η : OAI.Analysis.Calculus.Current.SpatialSpace d) : gaussianB j (W, η) = currentScalarPart j W (gaussianVelocity η) := by
  unfold gaussianB currentScalarPart
  split
  · exact gaussianB0_eq_timeFactor W η
  · exact gaussianB1_eq_timeFactor W η

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_gaussian_distance {d : ℕ} {κ : ℝ} (hκ : 0 < κ) (v : Fin d → ℝ)
    (z : OAI.Analysis.Calculus.Current.Index d → ℂ) :
    ‖transverseRatio z - gaussianVelocity (packetSpatialFrequency κ v)‖ ^ 2 =
      OAI.Analysis.Calculus.Current.squaredDistance (OAI.Analysis.Calculus.Current.ratio z) v := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  simp [gaussianVelocity_packet_apply hκ, transverseRatio]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianForwardSymbol_packet {d : ℕ} (j : Fin 2)
    (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ)
    {h L κ : ℝ} (hh : 0 < h) (hL : 0 < L) (hκ : 0 < κ)
    (v : Fin d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hz : ‖z none‖ = h * L)
    (hcut : radialAngularCutoff ρ χ (Real.sqrt L) (h • packetSpatialFrequency κ v) = 1) :
    gaussianForwardSymbol j ρ χ h L (transverseRatio z) (h • packetSpatialFrequency κ v) =
      (currentScalarPart j (OAI.Analysis.Calculus.Current.ratio z) (fun i => (v i : ℂ)) : ℂ) *
        ((κ / ‖z none‖) ^ ((d : ℝ) / 2) : ℝ) *
        (Real.exp (-κ * ‖z none‖ / 2 * OAI.Analysis.Calculus.Current.squaredDistance (OAI.Analysis.Calculus.Current.ratio z) v) : ℝ) := by
  have hk : gaussianFrequencyK (h • packetSpatialFrequency κ v) = h * κ := by
    rw [gaussianFrequencyK_smul hh.le, gaussianFrequencyK_packet hκ.le]
  have hv : gaussianVelocity (h • packetSpatialFrequency κ v) =
      gaussianVelocity (packetSpatialFrequency κ v) := gaussianVelocity_smul hh.ne' hh.le _
  have hb : gaussianB j (transverseRatio z, h • packetSpatialFrequency κ v) =
      currentScalarPart j (OAI.Analysis.Calculus.Current.ratio z) (fun i => (v i : ℂ)) := by
    rw [gaussianB_eq_currentScalarPart, hv]
    congr 1
    funext i
    exact gaussianVelocity_packet_apply hκ v i
  rw [gaussianForwardSymbol_eq_source j ρ χ hh hL _ _ (by rw [hk]; positivity),
    hcut, one_mul, hb, hk, hv, packet_gaussian_distance hκ, hz]
  have hdiv : h * κ / (h * (h * L)) = κ / (h * L) := by field_simp
  rw [hdiv, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetScalarCurrent {d : ℕ} {ι : Type*} [Fintype ι] (j : Fin 2)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) : ℂ :=
  ∑ i, (currentScalarPart j (OAI.Analysis.Calculus.Current.ratio z) (fun k => (v i k : ℂ)) : ℂ) *
    currentModeScalar (κ i) (cR i) (cI i) (v i) x z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianWaveOutput_eq_packetScalarCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (j : Fin 2) (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ)
    {h L : ℝ} (hh : 0 < h) (hL : 0 < L)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ i, 0 < κ i)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hz : ‖z none‖ = h * L)
    (hcut : ∀ i, radialAngularCutoff ρ χ (Real.sqrt L) (h • packetSpatialFrequency (κ i) (v i)) = 1)
    (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    gaussianWaveOutput j ρ χ h L (transverseRatio z)
      (fun i => packetCycleFrequency (κ i) (v i))
      (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x) y =
    packetScalarCurrent j κ cR cI v (x - nullSpatialShift y) z := by
  unfold gaussianWaveOutput finiteWave packetScalarCurrent
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [scaled_packetCycleFrequency,
    gaussianForwardSymbol_packet j ρ χ hh hL (hκ i) (v i) z hz (hcut i)]
  unfold currentModeScalar
  rw [phaseComplex_translate_packet]
  push_cast
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem waveCurrent_timeComponent_gaussian {d : ℕ} {ι : Type*} [Fintype ι]
    (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ)
    {h L : ℝ} (hh : 0 < h) (hL : 0 < L)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ i, 0 < κ i)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hz : ‖z none‖ = h * L)
    (hcut : ∀ i, radialAngularCutoff ρ χ (Real.sqrt L) (h • packetSpatialFrequency (κ i) (v i)) = 1)
    (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.Calculus.Current.timeComponent (OAI.Analysis.Calculus.Current.waveCurrent κ cR cI v (x - nullSpatialShift y) z) =
      ‖gaussianWaveOutput 0 ρ χ h L (transverseRatio z)
        (fun i => packetCycleFrequency (κ i) (v i))
        (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x) y‖ ^ 2 +
      ‖gaussianWaveOutput 1 ρ χ h L (transverseRatio z)
        (fun i => packetCycleFrequency (κ i) (v i))
        (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x) y‖ ^ 2 := by
  have hY : z none ≠ 0 := by
    intro he
    rw [he, norm_zero] at hz
    exact (mul_pos hh hL).ne' hz.symm
  rw [gaussianWaveOutput_eq_packetScalarCurrent 0 ρ χ hh hL κ cR cI v hκ x z hz hcut,
    gaussianWaveOutput_eq_packetScalarCurrent 1 ρ χ hh hL κ cR cI v hκ x z hz hcut]
  simpa [packetScalarCurrent, currentScalarPart] using
    waveCurrent_timeComponent_eq κ cR cI v hκ (x - nullSpatialShift y) z hY

end OAI.Analysis.PDE.Concentration
end
end WrapFile0508

noncomputable section WrapFile0510
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance {ι : Type*} [Fintype ι] : NormedAddCommGroup (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Quaternion ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance {ι : Type*} [Fintype ι] : NormedSpace ℝ (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedSpace ℝ (ι → ι → Quaternion ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance {ι : Type*} [Fintype ι] : ContinuousENorm (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousENorm (ι → ι → Quaternion ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def timeComponentCLM (d : ℕ) : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • OAI.Analysis.Calculus.Quaternion.currentQuadraticCLM (OAI.Analysis.Calculus.Current.timeVector d)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem timeComponentCLM_apply {d : ℕ} (A : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)) :
    timeComponentCLM d A = OAI.Analysis.Calculus.Current.timeComponent A := by
  rw [OAI.Analysis.Calculus.Current.timeComponent_eq_quadratic]
  change (1 / 2 : ℝ) * (star (OAI.Analysis.Calculus.Current.timeVector d) ⬝ᵥ (A *ᵥ OAI.Analysis.Calculus.Current.timeVector d)).re = _
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem timeComponent_integral {d : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A : α → Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)}
    (hA : Integrable A μ) : OAI.Analysis.Calculus.Current.timeComponent (∫ x, A x ∂μ) = ∫ x, OAI.Analysis.Calculus.Current.timeComponent (A x) ∂μ := by
  calc
    _ = timeComponentCLM d (∫ x, A x ∂μ) := (timeComponentCLM_apply _).symm
    _ = ∫ x, timeComponentCLM d (A x) ∂μ := ((timeComponentCLM d).integral_comp_comm hA).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun x => timeComponentCLM_apply (A x))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nullSpatialShift_sub {d : ℕ} (x y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    nullSpatialShift (x - y) = nullSpatialShift x - nullSpatialShift y := by
  funext i
  cases i with
  | none => simp [nullSpatialShift, sub_div] ; ring
  | some i => cases i <;> simp [nullSpatialShift, sub_div] <;> ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetGaussianField {d : ℕ} {ι : Type*} [Fintype ι]
    (j : Fin 2) (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ)
    (h L : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ :=
  gaussianWaveOutput j ρ χ h L (transverseRatio z)
    (fun i => packetCycleFrequency (κ i) (v i))
    (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_packetGaussianField {d : ℕ} {ι : Type*} [Fintype ι]
    (j : Fin 2) (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ)
    (h L : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) :
    Continuous (packetGaussianField j ρ χ h L κ cR cI v x z) := continuous_finiteWave _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetGaussianField_periodic_of_dual {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (j : Fin 2) (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ)
    (h L : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hfreq : ∀ i l, ∃ m : ℤ, inner ℝ (packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single l 1)) = (m : ℝ) * (2 * Real.pi) / 100)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (k : Option (Fin d) → ℤ) :
    packetGaussianField j ρ χ h L κ cR cI v x z (y + (100 : ℝ) • R (latticeIntegerVector k)) =
      packetGaussianField j ρ χ h L κ cR cI v x z y := by
  apply finiteWave_periodic_integer
  intro i
  choose m hm using hfreq i
  exact ⟨∑ l, k l * m l, packetCycleFrequency_lattice_integer R (κ i) (v i) m hm k⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeRegularizedCurrent_time_gaussian {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ)
    {h L : ℝ} (hh : 0 < h) (hL : 0 < L) (a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ i, 0 < κ i)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hz : ‖z none‖ = h * L)
    (hcut : ∀ i, radialAngularCutoff ρ χ (Real.sqrt L) (h • packetSpatialFrequency (κ i) (v i)) = 1)
    (hfreq : ∀ i l, ∃ m : ℤ, inner ℝ (packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single l 1)) = (m : ℝ) * (2 * Real.pi) / 100)
    (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h a κ cR cI v (x - nullSpatialShift y) z) =
      OAI.Analysis.Calculus.Current.phaseCutoff (OAI.Analysis.Calculus.Current.phi z / (a : ℂ)) *
        (smoothedSquare h (packetGaussianField 0 ρ χ h L κ cR cI v x z) y +
         smoothedSquare h (packetGaussianField 1 ρ χ h L κ cR cI v x z) y) +
      h ^ (50 * (d + 1)) * OAI.Analysis.Calculus.Current.timeComponent (OAI.Analysis.Calculus.Current.fiberCofactor (1 / 10) a z) := by
  let := latticeKernelMeasure_isProbability R h hh
  have hp := fun j => packetGaussianField_periodic_of_dual R j ρ χ h L κ cR cI v hfreq x z
  have hY : z none ≠ 0 := by
    intro he
    rw [he, norm_zero] at hz
    exact (mul_pos hh hL).ne' hz.symm
  have hA := integrable_latticeWave_translates R h hh κ cR cI v (x - nullSpatialShift y) z hY
  have hi (j : Fin 2) : Integrable (fun t =>
      ‖packetGaussianField j ρ χ h L κ cR cI v x z (y - R (spatialCubeVector t))‖ ^ 2)
      (latticeKernelMeasure R h) := by
    have hc : Continuous (fun t => packetGaussianField j ρ χ h L κ cR cI v x z
        (y - R (spatialCubeVector t))) :=
      (continuous_packetGaussianField j ρ χ h L κ cR cI v x z).comp
        (continuous_const.sub (R.continuous.comp (continuous_spatialCubeVector d)))
    exact (hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [latticeRegularizedCurrent, OAI.Analysis.Calculus.Current.regularizedCurrent, OAI.Analysis.Calculus.Current.timeComponent_add, OAI.Analysis.Calculus.Current.timeComponent_smul,
    OAI.Analysis.Calculus.Current.cutoffCurrent, OAI.Analysis.Calculus.Current.timeComponent_smul, OAI.Analysis.Calculus.Current.averagedWaveCurrent, timeComponent_integral hA]
  congr 2
  calc
    _ = ∫ t, (‖packetGaussianField 0 ρ χ h L κ cR cI v x z (y - R (spatialCubeVector t))‖ ^ 2 +
        ‖packetGaussianField 1 ρ χ h L κ cR cI v x z (y - R (spatialCubeVector t))‖ ^ 2)
        ∂latticeKernelMeasure R h := by
      apply integral_congr_ae
      filter_upwards [] with t
      have he : x - nullSpatialShift y + latticeCubeShift R t =
          x - nullSpatialShift (y - R (spatialCubeVector t)) := by
        rw [nullSpatialShift_sub]
        unfold latticeCubeShift
        abel
      rw [he]
      exact waveCurrent_timeComponent_gaussian ρ χ hh hL κ cR cI v hκ x z hz hcut _
    _ = _ := by
      rw [integral_add (hi 0) (hi 1),
        integral_latticeKernel_square R hh _ (continuous_packetGaussianField 0 ρ χ h L κ cR cI v x z) (hp 0),
        integral_latticeKernel_square R hh _ (continuous_packetGaussianField 1 ρ χ h L κ cR cI v x z) (hp 1)]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0510

noncomputable section WrapFile0493
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current MeasureTheory Set
open scoped ComplexConjugate

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def torusIndexedWave {D ι : Type*} [Fintype D] [Fintype ι]
    (m : ι → D → ℤ) (a : ι → ℂ) : C(UnitAddTorus D, ℂ) :=
  ∑ i, a i • UnitAddTorus.mFourier (m i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_sq_torusIndexedWave {D ι : Type*} [Fintype D] [Fintype ι]
    (m : ι → D → ℤ) (hm : Function.Injective m) (a : ι → ℂ) :
    (∫ x, ‖torusIndexedWave m a x‖ ^ 2) = ∑ i, ‖a i‖ ^ 2 := by
  let f := torusIndexedWave m a
  have hf : Integrable (fun x => f x * conj (f x)) :=
    (f.continuous.mul f.continuous.star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : inner ℂ (ContinuousMap.toLp 2 volume ℂ f) (ContinuousMap.toLp 2 volume ℂ f) =
      ∑ i, conj (a i) * a i := by
    have ho := UnitAddTorus.orthonormal_mFourier.comp m hm
    simpa only [f, torusIndexedWave, map_sum, map_smul, Function.comp_apply] using!
      ho.inner_sum a a Finset.univ
  rw [ContinuousMap.inner_toLp] at he
  have hr := congrArg (RCLike.re : ℂ → ℝ) he
  rw [← integral_re hf] at hr
  have hre (z : ℂ) : (conj z * z).re = ‖z‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simpa only [Complex.mul_conj, Complex.ofReal_re, RCLike.re_to_complex, map_sum,
    Complex.normSq_eq_norm_sq, hre] using hr

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mFourier_coe_eq_exp {D : Type*} [Fintype D] (m : D → ℤ) (x : D → ℝ) :
    UnitAddTorus.mFourier m (fun i => (x i : UnitAddCircle)) =
      Complex.exp (((2 * Real.pi * ∑ i, (m i : ℝ) * x i : ℝ) : ℂ) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply,
    Complex.ofReal_one, div_one]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialFromCoordinates {d : ℕ} (x : Option (Fin d) → ℝ) : OAI.Analysis.Calculus.Current.SpatialSpace d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).symm x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatialFromCoordinates_eq_sum {d : ℕ} (x : Option (Fin d) → ℝ) :
    spatialFromCoordinates x = ∑ i, x i • EuclideanSpace.single i 1 := by
  ext j
  cases j with
  | none => simp [spatialFromCoordinates]
  | some j => simp [spatialFromCoordinates, Pi.single_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem planeWave_spatialCoordinates {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (ξ : OAI.Analysis.Calculus.Current.SpatialSpace d) (m : Option (Fin d) → ℤ)
    (hm : ∀ i, inner ℝ ξ (R (EuclideanSpace.single i 1)) = (m i : ℝ) / 100)
    (x : Option (Fin d) → ℝ) :
    planeWave ξ ((100 : ℝ) • R (spatialFromCoordinates x)) =
      UnitAddTorus.mFourier m (fun i => (x i : UnitAddCircle)) := by
  have hi : inner ℝ ((100 : ℝ) • R (spatialFromCoordinates x)) ξ = ∑ i, (m i : ℝ) * x i := by
    rw [real_inner_comm, inner_smul_right, spatialFromCoordinates_eq_sum, map_sum, inner_sum]
    simp only [map_smul, inner_smul_right, hm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [planeWave, hi, mFourier_coe_eq_exp]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finiteWave_spatialCoordinates {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d)
    (m : ι → Option (Fin d) → ℤ) (a : ι → ℂ)
    (hm : ∀ j i, inner ℝ (ξ j) (R (EuclideanSpace.single i 1)) = (m j i : ℝ) / 100)
    (x : Option (Fin d) → ℝ) :
    finiteWave ξ a ((100 : ℝ) • R (spatialFromCoordinates x)) =
      torusIndexedWave m a (fun i => (x i : UnitAddCircle)) := by
  simp only [finiteWave, torusIndexedWave, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [planeWave_spatialCoordinates R (ξ j) (m j) (hm j)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_sq_spatialCoordinates {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d)
    (m : ι → Option (Fin d) → ℤ) (hinj : Function.Injective m) (a : ι → ℂ)
    (hm : ∀ j i, inner ℝ (ξ j) (R (EuclideanSpace.single i 1)) = (m j i : ℝ) / 100) :
    (∫ x in {x : Option (Fin d) → ℝ | ∀ i, x i ∈ Ioc 0 1},
      ‖finiteWave ξ a ((100 : ℝ) • R (spatialFromCoordinates x))‖ ^ 2) = ∑ i, ‖a i‖ ^ 2 := by
  rw [← integral_sq_torusIndexedWave m hinj a,
    UnitAddTorus.integral_preimage (fun x => ‖torusIndexedWave m a x‖ ^ 2) (fun _ => 0)]
  simp only [zero_add]
  apply setIntegral_congr_fun (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc)
  intro x _
  dsimp only
  rw [finiteWave_spatialCoordinates R ξ m a hm]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0493

noncomputable section WrapFile0511
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory OAI.Analysis.Calculus.Current Set
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetBaseWave {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.Calculus.Current.Index d → ℝ) : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ :=
  finiteWave (fun i => packetCycleFrequency (κ i) (v i))
    (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothedSquare_le_of_sq_le {d : ℕ} {h : ℝ} (hh : 0 < h)
    {f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} {B : ℝ} (hf : ∀ y, ‖f y‖ ^ 2 ≤ B) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    smoothedSquare h f x ≤ B := by
  have hB : 0 ≤ B := (sq_nonneg ‖f 0‖).trans (hf 0)
  have hJ := (OAI.Analysis.Calculus.Current.integrable_smoothingKernel d h hh.ne').comp_sub_left x
  have hb := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun y => mul_nonneg (OAI.Analysis.Calculus.Current.smoothingKernel_pos d h hh _).le (sq_nonneg ‖f y‖))
    (hJ.mul_const B) (Filter.Eventually.of_forall fun y =>
      mul_le_mul_of_nonneg_left (hf y) (OAI.Analysis.Calculus.Current.smoothingKernel_pos d h hh _).le)
  simpa only [smoothedSquare, integral_mul_const, integral_sub_left_eq_self,
    OAI.Analysis.Calculus.Current.integral_smoothingKernel d h hh, one_mul] using hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothed_gaussian_zero_le_density {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ)
    {h L : ℝ} (hh : 0 < h) (hL : 0 < L) (a : ℝ) (ha : a ≠ 0)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ i, 0 < κ i)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hz : ‖z none‖ = h * L)
    (hcut : ∀ i, radialAngularCutoff ρ χ (Real.sqrt L) (h • packetSpatialFrequency (κ i) (v i)) = 1)
    (hfreq : ∀ i l, ∃ m : ℤ, inner ℝ (packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single l 1)) = (m : ℝ) * (2 * Real.pi) / 100)
    (hr : OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a z ≤ 0) (hpatch : ‖OAI.Analysis.Calculus.Current.phi z / (a : ℂ)‖ ≤ 1 / 100)
    (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    smoothedSquare h (packetGaussianField 0 ρ χ h L κ cR cI v x z) y ≤
      OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h a κ cR cI v (x - nullSpatialShift y) z) := by
  have hY : z none ≠ 0 := by
    intro he
    rw [he, norm_zero] at hz
    exact (mul_pos hh hL).ne' hz.symm
  rw [latticeRegularizedCurrent_time_gaussian R ρ χ hh hL a κ cR cI v hκ x z hz hcut hfreq,
    OAI.Analysis.Calculus.Current.phaseCutoff_eq_one _ hpatch, one_mul]
  have h0 := smoothedSquare_nonneg hh (packetGaussianField 1 ρ χ h L κ cR cI v x z) y
  have h1 := mul_nonneg (pow_nonneg hh.le (50 * (d + 1)))
    (OAI.Analysis.Calculus.Current.fiberTimeComponent_pos_on_fiber a z ha hY hr).le
  change 0 ≤ h ^ (50 * (d + 1)) * OAI.Analysis.Calculus.Current.timeComponent (OAI.Analysis.Calculus.Current.fiberCofactor (1 / 10) a z) at h1
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_density_recovery {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η)
    (hv : ∀ η ∈ tsupport ρ, ‖gaussianVelocity η‖ ≤ 1)
    (Rχ RW : ℝ) (hsupp : tsupport χ ⊆ Metric.closedBall 0 Rχ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
      (h L a : ℝ), 0 < h → 1 ≤ L → a ≠ 0 → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ), (∀ i, 0 < κ i) →
      ∀ (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ), ‖z none‖ = h * L →
      ‖transverseRatio z‖ ≤ 1 → Real.sqrt L * ‖transverseRatio z‖ ≤ RW →
      (∀ i, radialAngularCutoff ρ χ (Real.sqrt L) (h • packetSpatialFrequency (κ i) (v i)) = 1) →
      (∀ i l, ∃ m : ℤ, inner ℝ (packetSpatialFrequency (κ i) (v i))
        (R (EuclideanSpace.single l 1)) = (m : ℝ) * (2 * Real.pi) / 100) →
      OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a z ≤ 0 → ‖OAI.Analysis.Calculus.Current.phi z / (a : ℂ)‖ ≤ 1 / 100 →
      ∀ y y' : OAI.Analysis.Calculus.Current.SpatialSpace d, ‖y - y'‖ ≤ h →
      ‖packetBaseWave κ cR cI v x y‖ ^ 2 ≤
        (C * h ^ d * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 + d / 2)) ^ 2 *
          3 ^ (d + 3) * OAI.Analysis.Calculus.Current.timeComponent
            (latticeRegularizedCurrent R h a κ cR cI v (x - nullSpatialShift y') z) := by
  obtain ⟨C, hC, hc⟩ := gaussianWaveOutput_inverse_sq_bound hρ hcρ hχ hcχ hpos hv Rχ RW hsupp
  refine ⟨C, hC, ?_⟩
  intro R h L a hh hL ha ι _ κ cR cI v hκ x z hz hW hRW hcut hfreq hr hpatch y y' hdist
  have hcut' : ∀ i, radialAngularCutoff ρ χ (Real.sqrt L)
      ((2 * Real.pi * h) • packetCycleFrequency (κ i) (v i)) = 1 := by
    intro i
    rw [scaled_packetCycleFrequency]
    exact hcut i
  have hb := hc (transverseRatio z) hW h hh L hL hRW
    (fun i => packetCycleFrequency (κ i) (v i))
    (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x) hcut' y y' hdist
  exact hb.trans (mul_le_mul_of_nonneg_left
    (smoothed_gaussian_zero_le_density R ρ χ hh (by linarith) a ha κ cR cI v hκ x z hz hcut hfreq hr hpatch y')
    (by positivity))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetGaussianField_smoothed_upper {d : ℕ} (j : Fin 2)
    {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} {χ : TransverseSpace d → ℂ}
    (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) (w₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h L : ℝ), 0 < h → 1 ≤ L →
      ∀ {ι : Type} [Fintype ι] (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
        (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ), ‖transverseRatio z‖ ≤ w₀ →
      ∀ B : ℝ, (∀ y, ‖packetBaseWave κ cR cI v x y‖ ≤ B) → ∀ y,
      smoothedSquare h (packetGaussianField j ρ χ h L κ cR cI v x z) y ≤
        (C * (h ^ d)⁻¹ * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 - d / 2)) ^ 2 * B ^ 2 := by
  obtain ⟨C, hC, hc⟩ := gaussianWaveOutput_sq_bound j hρ hcρ hχ hcχ hpos w₀
  refine ⟨C, hC, ?_⟩
  intro h L hh hL ι _ κ cR cI v x z hW B hB y
  apply smoothedSquare_le_of_sq_le hh
  intro y'
  have hb := hc (transverseRatio z) hW h hh L hL
    (fun i => packetCycleFrequency (κ i) (v i))
    (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x) y'
  exact hb.trans (mul_le_mul_of_nonneg_left
    (smoothedSquare_le_of_sq_le hh (fun y => pow_le_pow_left₀ (norm_nonneg _) (hB y) 2) y')
    (sq_nonneg _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_density_upper {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) (w₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
      (h L a : ℝ), 0 < h → 1 ≤ L → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ), (∀ i, 0 < κ i) →
      ∀ (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ), ‖z none‖ = h * L →
      ‖transverseRatio z‖ ≤ w₀ →
      (∀ i, radialAngularCutoff ρ χ (Real.sqrt L) (h • packetSpatialFrequency (κ i) (v i)) = 1) →
      (∀ i l, ∃ m : ℤ, inner ℝ (packetSpatialFrequency (κ i) (v i))
        (R (EuclideanSpace.single l 1)) = (m : ℝ) * (2 * Real.pi) / 100) →
      ∀ B : ℝ, (∀ y, ‖packetBaseWave κ cR cI v x y‖ ≤ B) → ∀ y,
      OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h a κ cR cI v (x - nullSpatialShift y) z) ≤
        C * ((h ^ d)⁻¹ * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 - d / 2)) ^ 2 * B ^ 2 +
        h ^ (50 * (d + 1)) * OAI.Analysis.Calculus.Current.timeComponent (OAI.Analysis.Calculus.Current.fiberCofactor (1 / 10) a z) := by
  obtain ⟨C₀, hC₀, hc₀⟩ := packetGaussianField_smoothed_upper 0 hρ hcρ hχ hcχ hpos w₀
  obtain ⟨C₁, hC₁, hc₁⟩ := packetGaussianField_smoothed_upper 1 hρ hcρ hχ hcχ hpos w₀
  refine ⟨C₀ ^ 2 + C₁ ^ 2, by positivity, ?_⟩
  intro R h L a hh hL ι _ κ cR cI v hκ x z hz hW hcut hfreq B hB y
  rw [latticeRegularizedCurrent_time_gaussian R ρ χ hh (by linarith) a κ cR cI v hκ x z hz hcut hfreq]
  apply add_le_add _ le_rfl
  have hn := add_nonneg
    (smoothedSquare_nonneg hh (packetGaussianField 0 ρ χ h L κ cR cI v x z) y)
    (smoothedSquare_nonneg hh (packetGaussianField 1 ρ χ h L κ cR cI v x z) y)
  have hp := mul_le_of_le_one_left hn (OAI.Analysis.Calculus.Current.phaseCutoff_le_one (OAI.Analysis.Calculus.Current.phi z / (a : ℂ)))
  apply hp.trans
  have hb := add_le_add (hc₀ h L hh hL κ cR cI v x z hW B hB y)
    (hc₁ h L hh hL κ cR cI v x z hW B hB y)
  convert hb using 1 ; ring

end OAI.Analysis.PDE.Concentration
end
end WrapFile0511

noncomputable section WrapFile0494
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current MeasureTheory Set

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialUnitCell (d : ℕ) : Set (OAI.Analysis.Calculus.Current.SpatialSpace d) := {x | ∀ i, x i ∈ Ioc 0 1}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialCellMap {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.Calculus.Current.SpatialSpace d →L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d := (100 : ℝ) • R.toContinuousLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalSpatialCell {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) : Set (OAI.Analysis.Calculus.Current.SpatialSpace d) :=
  spatialCellMap R '' spatialUnitCell d

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_spatialUnitCell {d : ℕ} (f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℝ) :
    (∫ x in spatialUnitCell d, f x) =
      ∫ q in {q : Option (Fin d) → ℝ | ∀ i, q i ∈ Ioc 0 1}, f (spatialFromCoordinates q) := by
  have hp := (PiLp.volume_preserving_ofLp (Option (Fin d))).setIntegral_preimage_emb
    (PiLp.homeomorph 2 (fun _ : Option (Fin d) => ℝ)).measurableEmbedding
    (fun q => f (spatialFromCoordinates q)) {q : Option (Fin d) → ℝ | ∀ i, q i ∈ Ioc 0 1}
  have hx (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : spatialFromCoordinates x.ofLp = x := rfl
  simpa only [spatialUnitCell, hx] using! hp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_physicalSpatialCell {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℝ) :
    (∫ x in physicalSpatialCell R, f x) =
      |LinearMap.det (spatialCellMap R).toLinearMap| *
        ∫ q in {q : Option (Fin d) → ℝ | ∀ i, q i ∈ Ioc 0 1},
          f ((100 : ℝ) • R (spatialFromCoordinates q)) := by
  have hi : Function.Injective (spatialCellMap R) := by
    intro x y he
    apply R.injective
    have hh := congrArg (fun z : OAI.Analysis.Calculus.Current.SpatialSpace d => (100 : ℝ)⁻¹ • z) he
    simpa [spatialCellMap, smul_smul] using hh
  have hs : MeasurableSet (spatialUnitCell d) := by
    unfold spatialUnitCell
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i : Option (Fin d) =>
      (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1)).preimage
        (EuclideanSpace.proj i : OAI.Analysis.Calculus.Current.SpatialSpace d →L[ℝ] ℝ).continuous.measurable
  have hJ := integral_image_eq_integral_abs_det_fderiv_smul volume
    (f := spatialCellMap R) (f' := fun _ => spatialCellMap R) (s := spatialUnitCell d)
    hs (fun x _ => (spatialCellMap R).hasFDerivAt.hasFDerivWithinAt) hi.injOn f
  rw [physicalSpatialCell, hJ]
  simp only [smul_eq_mul]
  rw [integral_const_mul, integral_spatialUnitCell]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_sq_physicalSpatialCell {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d)
    (m : ι → Option (Fin d) → ℤ) (hinj : Function.Injective m) (a : ι → ℂ)
    (hm : ∀ j i, inner ℝ (ξ j) (R (EuclideanSpace.single i 1)) = (m j i : ℝ) / 100) :
    (∫ x in physicalSpatialCell R, ‖finiteWave ξ a x‖ ^ 2) =
      |LinearMap.det (spatialCellMap R).toLinearMap| * ∑ i, ‖a i‖ ^ 2 := by
  rw [integral_physicalSpatialCell, integral_sq_spatialCoordinates R ξ m hinj a hm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalSpatialCell_multiplier_L2 {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d)
    (m : ι → Option (Fin d) → ℤ) (hinj : Function.Injective m) (a b : ι → ℂ)
    (hm : ∀ j i, inner ℝ (ξ j) (R (EuclideanSpace.single i 1)) = (m j i : ℝ) / 100)
    {B : ℝ} (hb : ∀ i, ‖b i‖ ≤ B) :
    (∫ x in physicalSpatialCell R, ‖finiteWave ξ (fun i => b i * a i) x‖ ^ 2) ≤
      B ^ 2 * ∫ x in physicalSpatialCell R, ‖finiteWave ξ a x‖ ^ 2 := by
  rw [integral_sq_physicalSpatialCell R ξ m hinj _ hm,
    integral_sq_physicalSpatialCell R ξ m hinj a hm]
  have hs : (∑ i, ‖b i * a i‖ ^ 2) ≤ B ^ 2 * ∑ i, ‖a i‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb i) 2) (sq_nonneg _)
  simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hs
    (abs_nonneg (LinearMap.det (spatialCellMap R).toLinearMap))

end OAI.Analysis.PDE.Concentration
end
end WrapFile0494

noncomputable section WrapFile0512
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current MeasureTheory
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetCycleFrequency_basis {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (κ : ℝ) (v : Fin d → ℝ)
    (m : Option (Fin d) → ℤ)
    (hm : ∀ i, inner ℝ (packetSpatialFrequency κ v) (R (EuclideanSpace.single i 1)) =
      (m i : ℝ) * (2 * Real.pi) / 100) (i : Option (Fin d)) :
    inner ℝ (packetCycleFrequency κ v) (R (EuclideanSpace.single i 1)) = (m i : ℝ) / 100 := by
  rw [packetCycleFrequency, inner_smul_left, hm]
  simp only [starRingEnd_apply, star_trivial]
  field_simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_sq_packetBaseWave {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (hinj : Function.Injective m)
    (hm : ∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
      (m j i : ℝ) * (2 * Real.pi) / 100) (x : OAI.Analysis.Calculus.Current.Index d → ℝ) :
    (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v x y‖ ^ 2) =
      |LinearMap.det (spatialCellMap R).toLinearMap| * ∑ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ^ 2 := by
  unfold packetBaseWave
  rw [integral_sq_physicalSpatialCell R _ m hinj _
    (fun j => packetCycleFrequency_basis R (κ j) (v j) (m j) (hm j))]
  simp only [OAI.Analysis.Calculus.Current.phaseComplex_norm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetGaussianField_L2 {d : ℕ} (j : Fin 2)
    {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} {χ : TransverseSpace d → ℂ}
    (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) (w₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
      (h L : ℝ), 0 < h → 1 ≤ L → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ),
      Function.Injective m →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k)) (R (EuclideanSpace.single i 1)) =
        (m k i : ℝ) * (2 * Real.pi) / 100) →
      ∀ (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ), ‖transverseRatio z‖ ≤ w₀ →
      (∫ y in physicalSpatialCell R, ‖packetGaussianField j ρ χ h L κ cR cI v x z y‖ ^ 2) ≤
        (C * (h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2)) ^ 2 *
          ∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v x y‖ ^ 2 := by
  obtain ⟨C, hC, hc⟩ := gaussianForwardSymbol_sup j hρ hcρ hχ hcχ hpos w₀
  refine ⟨C, hC, ?_⟩
  intro R h L hh hL ι _ κ cR cI v m hinj hm x z hW
  apply physicalSpatialCell_multiplier_L2 R _ m hinj _ _
    (fun k => packetCycleFrequency_basis R (κ k) (v k) (m k) (hm k))
  intro k
  exact hc (transverseRatio z) hW h hh L hL _

end OAI.Analysis.PDE.Concentration
end
end WrapFile0512

noncomputable section WrapFile0569
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory OAI.Analysis.Calculus.Current Set

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothedSquare_eq_sourceIntegral {d : ℕ} {h : ℝ} (hh : 0 < h)
    (f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    smoothedSquare h f x = ∫ y, ‖f (x - y)‖ ^ 2 ∂OAI.Analysis.Calculus.Current.sourceKernelMeasure d h := by
  rw [integral_sourceKernelMeasure h hh]
  change (∫ y, OAI.Analysis.Calculus.Current.smoothingKernel d h (x - y) * ‖f y‖ ^ 2) =
    ∫ y, OAI.Analysis.Calculus.Current.smoothingKernel d h y * ‖f (x - y)‖ ^ 2
  simpa only [sub_sub_cancel] using
    integral_sub_left_eq_self (fun y => OAI.Analysis.Calculus.Current.smoothingKernel d h y * ‖f (x - y)‖ ^ 2) volume x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_smoothedSquare_eq_of_translate {d : ℕ} {h : ℝ} (hh : 0 < h)
    (f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (hf : Continuous f) {A : ℝ} (hA : ∀ x, ‖f x‖ ≤ A)
    {S : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)} (hS : volume S ≠ ⊤) {M : ℝ}
    (htranslate : ∀ y, (∫ x in S, ‖f (x - y)‖ ^ 2) = M) :
    (∫ x in S, smoothedSquare h f x) = M := by
  let := OAI.Analysis.Calculus.Current.sourceKernelMeasure_isProbability d h hh
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS
  have hc : Continuous (fun p : OAI.Analysis.Calculus.Current.SpatialSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d => ‖f (p.2 - p.1)‖ ^ 2) := by fun_prop
  have hi : Integrable (fun p : OAI.Analysis.Calculus.Current.SpatialSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d => ‖f (p.2 - p.1)‖ ^ 2)
      ((OAI.Analysis.Calculus.Current.sourceKernelMeasure d h).prod (volume.restrict S)) := by
    apply Integrable.of_bound hc.aestronglyMeasurable (A ^ 2)
    filter_upwards [] with p
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖f (p.2 - p.1)‖)] using
      pow_le_pow_left₀ (norm_nonneg _) (hA (p.2 - p.1)) 2
  simp_rw [smoothedSquare_eq_sourceIntegral hh f]
  rw [← integral_integral_swap hi]
  simp_rw [htranslate]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrableOn_smoothedSquare {d : ℕ} {h : ℝ} (hh : 0 < h)
    (f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (hf : Continuous f) {A : ℝ} (hA : ∀ x, ‖f x‖ ≤ A)
    {S : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)} (hS : volume S ≠ ⊤) :
    IntegrableOn (smoothedSquare h f) S := by
  let := OAI.Analysis.Calculus.Current.sourceKernelMeasure_isProbability d h hh
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS
  have hc : Continuous (fun p : OAI.Analysis.Calculus.Current.SpatialSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d => ‖f (p.2 - p.1)‖ ^ 2) := by fun_prop
  have hi : Integrable (fun p : OAI.Analysis.Calculus.Current.SpatialSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d => ‖f (p.2 - p.1)‖ ^ 2)
      ((OAI.Analysis.Calculus.Current.sourceKernelMeasure d h).prod (volume.restrict S)) := by
    apply Integrable.of_bound hc.aestronglyMeasurable (A ^ 2)
    filter_upwards [] with p
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖f (p.2 - p.1)‖)] using
      pow_le_pow_left₀ (norm_nonneg _) (hA (p.2 - p.1)) 2
  have he : smoothedSquare h f = fun x => ∫ y, ‖f (x - y)‖ ^ 2 ∂OAI.Analysis.Calculus.Current.sourceKernelMeasure d h :=
    funext (smoothedSquare_eq_sourceIntegral hh f)
  rw [IntegrableOn, he]
  exact hi.integral_prod_right

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finiteWave_translate {d : ℕ} {ι : Type*} [Fintype ι]
    (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ι → ℂ) (x y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    finiteWave ξ a (x - y) = finiteWave ξ (fun i => a i * planeWave (ξ i) (-y)) x := by
  unfold finiteWave
  apply Finset.sum_congr rfl
  intro i _
  rw [planeWave_sub]
  have he : Complex.exp (((-2 * Real.pi * inner ℝ y (ξ i) : ℝ) : ℂ) * Complex.I) =
      planeWave (ξ i) (-y) := by
    unfold planeWave
    rw [inner_neg_left]
    congr 2
    ring_nf
  rw [he]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalSpatialCell_finite {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    volume (physicalSpatialCell R) ≠ ⊤ := by
  let K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d) := (fun q => spatialCellMap R (spatialFromCoordinates q)) ''
    Icc (0 : Option (Fin d) → ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image ((spatialCellMap R).continuous.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).symm.continuous)
  have hs : physicalSpatialCell R ⊆ K := by
    rintro x ⟨y, hy, rfl⟩
    exact ⟨y.ofLp, ⟨fun i => (hy i).1.le, fun i => (hy i).2⟩, rfl⟩
  exact ne_top_of_le_ne_top hK.measure_ne_top (measure_mono hs)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_smoothed_finiteWave {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d)
    (m : ι → Option (Fin d) → ℤ) (hinj : Function.Injective m) (a : ι → ℂ)
    (hm : ∀ j i, inner ℝ (ξ j) (R (EuclideanSpace.single i 1)) = (m j i : ℝ) / 100)
    {h : ℝ} (hh : 0 < h) :
    (∫ x in physicalSpatialCell R, smoothedSquare h (finiteWave ξ a) x) =
      ∫ x in physicalSpatialCell R, ‖finiteWave ξ a x‖ ^ 2 := by
  apply integral_smoothedSquare_eq_of_translate hh _ (continuous_finiteWave ξ a)
    (norm_finiteWave_le ξ a) (physicalSpatialCell_finite R)
  intro y
  simp_rw [finiteWave_translate ξ a]
  rw [integral_sq_physicalSpatialCell R ξ m hinj _ hm,
    integral_sq_physicalSpatialCell R ξ m hinj a hm]
  simp

end OAI.Analysis.PDE.Concentration
end
end WrapFile0569

noncomputable section WrapFile0573
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem transverseRatio_norm_le_one {d : ℕ} (a : ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ)
    (hr : OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a z ≤ 0) : ‖transverseRatio z‖ ≤ 1 := by
  have hb := OAI.Analysis.Calculus.Current.fiber_ratio_bound (1 / 10) a z (by norm_num) hr
  have he : ‖transverseRatio z‖ ^ 2 = ∑ i, ‖OAI.Analysis.Calculus.Current.ratio z i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  nlinarith [norm_nonneg (transverseRatio z)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_input_height {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4 * a)
    (hr : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) :
    a ≤ ‖OAI.Analysis.Calculus.Current.physicalEmbedding τ q none‖ ∧ ‖OAI.Analysis.Calculus.Current.physicalEmbedding τ q none‖ ≤ 12 * a := by
  have h := OAI.Analysis.Calculus.Current.fiber_collar_height_bounds a (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) ha
    (by simpa only [OAI.Analysis.Calculus.Current.imaginaryTime_physicalEmbedding] using ht) (hr.trans (by norm_num))
  rw [OAI.Analysis.Calculus.Current.imaginaryTime_physicalEmbedding] at h
  exact ⟨h.1, h.2.trans (by linarith)⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem timeComponent_fiberCofactor_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ), 0 < a → a ≤ ‖z none‖ →
      OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a z ≤ 0 →
      OAI.Analysis.Calculus.Current.timeComponent (OAI.Analysis.Calculus.Current.fiberCofactor (1 / 10) a z) ≤ C / a ^ (2 * (d + 1)) := by
  obtain ⟨C, hC, hb⟩ := OAI.Analysis.Calculus.Current.fiberCofactor_norm_bound d
  refine ⟨2 * C, by positivity, ?_⟩
  intro a z ha hay hr
  have hre (q : Quaternion ℝ) : |q.re| ≤ ‖q‖ := by
    have he := Quaternion.normSq_eq_norm_mul_self q
    rw [Quaternion.normSq_def'] at he
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK, norm_nonneg q]
  have he (i j : OAI.Analysis.Calculus.Current.Index d) : |(OAI.Analysis.Calculus.Current.fiberCofactor (1 / 10) a z i j).re| ≤ C / a ^ (2 * (d + 1)) :=
    (hre _).trans (((norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)).trans (hb a z ha hay hr))
  have h00 := abs_le.mp (he none none)
  have h01 := abs_le.mp (he none (some none))
  have h10 := abs_le.mp (he (some none) none)
  have h11 := abs_le.mp (he (some none) (some none))
  simp only [OAI.Analysis.Calculus.Current.timeComponent, Quaternion.re_add, Quaternion.re_sub]
  rw [mul_div_assoc]
  linarith [h00.2, h01.1, h10.1, h11.2]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0573

noncomputable section WrapFile0570
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory OAI.Analysis.Calculus.Current
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_smoothed_packetGaussianField {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (j : Fin 2)
    (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ)
    {h : ℝ} (hh : 0 < h) (L : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (hinj : Function.Injective m)
    (hm : ∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k)) (R (EuclideanSpace.single i 1)) =
      (m k i : ℝ) * (2 * Real.pi) / 100) (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) :
    (∫ y in physicalSpatialCell R, smoothedSquare h (packetGaussianField j ρ χ h L κ cR cI v x z) y) =
      ∫ y in physicalSpatialCell R, ‖packetGaussianField j ρ χ h L κ cR cI v x z y‖ ^ 2 :=
  integral_smoothed_finiteWave R _ m hinj _
    (fun k => packetCycleFrequency_basis R (κ k) (v k) (m k) (hm k)) hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_spatial_density_upper {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) (w₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
      (h L a : ℝ), 0 < h → 1 ≤ L → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ),
      Function.Injective m → (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k)) (R (EuclideanSpace.single i 1)) =
        (m k i : ℝ) * (2 * Real.pi) / 100) →
      ∀ (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ), ‖z none‖ = h * L → ‖transverseRatio z‖ ≤ w₀ →
      (∀ i, radialAngularCutoff ρ χ (Real.sqrt L) (h • packetSpatialFrequency (κ i) (v i)) = 1) →
      (∫ y in physicalSpatialCell R,
        OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h a κ cR cI v (x - nullSpatialShift y) z)) ≤
        C * ((h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2)) ^ 2 *
          (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v x y‖ ^ 2) +
        volume.real (physicalSpatialCell R) *
          (h ^ (50 * (d + 1)) * OAI.Analysis.Calculus.Current.timeComponent (OAI.Analysis.Calculus.Current.fiberCofactor (1 / 10) a z)) := by
  obtain ⟨C₀, hC₀, hc₀⟩ := packetGaussianField_L2 0 hρ hcρ hχ hcχ hpos w₀
  obtain ⟨C₁, hC₁, hc₁⟩ := packetGaussianField_L2 1 hρ hcρ hχ hcχ hpos w₀
  refine ⟨C₀ ^ 2 + C₁ ^ 2, by positivity, ?_⟩
  intro R h L a hh hL ι _ κ cR cI v m hinj hκ hm x z hz hW hcut
  let : IsFiniteMeasure (volume.restrict (physicalSpatialCell R)) :=
    isFiniteMeasure_restrict.mpr (physicalSpatialCell_finite R)
  have hi (j : Fin 2) : IntegrableOn
      (smoothedSquare h (packetGaussianField j ρ χ h L κ cR cI v x z)) (physicalSpatialCell R) :=
    integrableOn_smoothedSquare hh _ (continuous_packetGaussianField j ρ χ h L κ cR cI v x z)
      (norm_finiteWave_le _ _) (physicalSpatialCell_finite R)
  have he := fun y => latticeRegularizedCurrent_time_gaussian R ρ χ hh
    (show 0 < L by linarith) a κ cR cI v hκ x z hz hcut (fun k i => ⟨m k i, hm k i⟩) y
  simp_rw [he]
  have hsplit := integral_add (((hi 0).add (hi 1)).const_mul (OAI.Analysis.Calculus.Current.phaseCutoff (OAI.Analysis.Calculus.Current.phi z / (a : ℂ))))
    (integrable_const (h ^ (50 * (d + 1)) * OAI.Analysis.Calculus.Current.timeComponent (OAI.Analysis.Calculus.Current.fiberCofactor (1 / 10) a z)))
  have hsum := integral_add (hi 0) (hi 1)
  simp only [Pi.add_apply] at hsplit hsum
  rw [hsplit, integral_const_mul, hsum, integral_const]
  simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
  rw [integral_smoothed_packetGaussianField R 0 ρ χ hh L κ cR cI v m hinj hm x z,
    integral_smoothed_packetGaussianField R 1 ρ χ hh L κ cR cI v m hinj hm x z]
  apply add_le_add _ le_rfl
  have hn : 0 ≤ (∫ y in physicalSpatialCell R, ‖packetGaussianField 0 ρ χ h L κ cR cI v x z y‖ ^ 2) +
      ∫ y in physicalSpatialCell R, ‖packetGaussianField 1 ρ χ h L κ cR cI v x z y‖ ^ 2 := add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  apply (mul_le_of_le_one_left hn (OAI.Analysis.Calculus.Current.phaseCutoff_le_one _)).trans
  have hb := add_le_add (hc₀ R h L hh hL κ cR cI v m hinj hm x z hW)
    (hc₁ R h L hh hL κ cR cI v m hinj hm x z hW)
  convert hb using 1 ; ring

end OAI.Analysis.PDE.Concentration
end
end WrapFile0570

noncomputable section WrapFile0575
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_input_density_integral {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
      (h L : ℝ), 0 < h → 1 ≤ L → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ),
      Function.Injective m → (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k)) (R (EuclideanSpace.single i 1)) =
        (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ ℓ : ℝ, L ≤ ℓ → ℓ ≤ 12 * L → ∀ i,
        radialAngularCutoff ρ χ (Real.sqrt ℓ) (h • packetSpatialFrequency (κ i) (v i)) = 1) →
      ∀ (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (τ : ℂ), h * L ≤ ‖τ‖ → ‖τ‖ ≤ 4 * (h * L) →
      (∫ q in {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) τ q < 0},
        ∫ y in physicalSpatialCell R,
          OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h (h * L) κ cR cI v
            (x - nullSpatialShift y) (OAI.Analysis.Calculus.Current.physicalEmbedding τ q))) ≤
        C * (h ^ 2 * L ^ (d + 2) * (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v x y‖ ^ 2) +
          volume.real (physicalSpatialCell R) * h ^ (50 * (d + 1))) := by
  obtain ⟨Cs, hCs, hsp⟩ := packet_spatial_density_upper hρ hcρ hχ hcχ hpos 1
  obtain ⟨Co, hCo, hco⟩ := timeComponent_fiberCofactor_bound d
  obtain ⟨Cv, hCv, hvol⟩ := physical_imaginary_fiber_volume_upper d
  refine ⟨Cv * (Cs + Co), mul_pos hCv (add_pos_of_nonneg_of_pos hCs hCo), ?_⟩
  intro R h L hh hL ι _ κ cR cI v m hinj hκ hm hcut x τ ht ht'
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have ha : 0 < h * L := mul_pos hh hL0
  let S := {q : Option (Fin d) → ℂ | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) τ q < 0}
  let E := ∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v x y‖ ^ 2
  let V := volume.real (physicalSpatialCell R)
  let Q := (h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2)
  let B := Cs * Q ^ 2 * E + V * h ^ (50 * (d + 1)) * (Co / (h * L) ^ (2 * (d + 1)))
  have hE : 0 ≤ E := integral_nonneg (fun _ => sq_nonneg _)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr (physical_imaginary_fiber_finite (h * L) τ ha ht)
  have hS : MeasurableSet S := (OAI.Analysis.PDE.Green.isOpen_physical_fiber (h * L) τ ha ht).measurableSet
  have hbound (q) (hq : q ∈ S) :
      (∫ y in physicalSpatialCell R,
        OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h (h * L) κ cR cI v
          (x - nullSpatialShift y) (OAI.Analysis.Calculus.Current.physicalEmbedding τ q))) ≤ B := by
    have hr : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) τ q ≤ 0 := hq.le
    obtain ⟨hyl, hyu⟩ := physical_input_height (h * L) τ q ha ht ht' hr
    let ℓ := ‖OAI.Analysis.Calculus.Current.physicalEmbedding τ q none‖ / h
    have hl : L ≤ ℓ := (le_div_iff₀ hh).mpr (by nlinarith)
    have hu : ℓ ≤ 12 * L := (div_le_iff₀ hh).mpr (by nlinarith)
    have he : ‖OAI.Analysis.Calculus.Current.physicalEmbedding τ q none‖ = h * ℓ := by dsimp [ℓ]; field_simp
    have hb := hsp R h ℓ (h * L) hh (hL.trans hl) κ cR cI v m hinj hκ hm x
      (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) he (transverseRatio_norm_le_one (h * L) _ hr) (hcut ℓ hl hu)
    apply hb.trans
    apply add_le_add
    · have hp := Real.rpow_le_rpow_of_nonpos hL0 hl
        (show -(d : ℝ) / 2 ≤ 0 by have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
      have hq' : (h ^ d)⁻¹ * ℓ ^ (-(d : ℝ) / 2) ≤ Q :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq' 2) hCs) hE
    · have hc := hco (h * L) (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) ha hyl hr
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hc
        (show 0 ≤ V * h ^ (50 * (d + 1)) by positivity)
  have hn (q) (hq : q ∈ S) : 0 ≤
      ∫ y in physicalSpatialCell R,
        OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h (h * L) κ cR cI v
          (x - nullSpatialShift y) (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)) := by
    have hr : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) τ q ≤ 0 := hq.le
    have hy := (physical_input_height (h * L) τ q ha ht ht' hr).1
    exact integral_nonneg fun y => (latticeRegularizedCurrent_time_pos R h (h * L) hh ha.ne'
      κ cR cI v _ _ (norm_ne_zero_iff.mp (ha.trans_le hy).ne') hr).le
  have hi : (∫ q in S, ∫ y in physicalSpatialCell R,
        OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h (h * L) κ cR cI v
          (x - nullSpatialShift y) (OAI.Analysis.Calculus.Current.physicalEmbedding τ q))) ≤ volume.real S * B := by
    have he := integral_mono_of_nonneg
      ((ae_restrict_mem hS).mono fun q hq => hn q hq)
      (integrable_const B : Integrable (fun _ : Option (Fin d) → ℂ => B) (volume.restrict S))
      ((ae_restrict_mem hS).mono fun q hq => hbound q hq)
    simpa only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ] using he
  have hv := hvol (h * L) τ ha ht ht'
  calc
    _ ≤ volume.real S * B := hi
    _ ≤ (Cv * (h * L) ^ (2 * (d + 1))) * B := mul_le_mul_of_nonneg_right hv hB
    _ = Cv * Cs * ((h * L) ^ (2 * (d + 1)) * Q ^ 2) * E +
        Cv * Co * (V * h ^ (50 * (d + 1))) := by
      dsimp only [B]
      field_simp
    _ = Cv * Cs * (h ^ 2 * L ^ (d + 2) * E) + Cv * Co * (V * h ^ (50 * (d + 1))) := by
      rw [show (h * L) ^ (2 * (d + 1)) * Q ^ 2 = h ^ 2 * L ^ (d + 2) from input_density_scaling d hh hL0]
      ring
    _ ≤ _ := by
      have hmain : 0 ≤ h ^ 2 * L ^ (d + 2) * E := by positivity
      have herr : 0 ≤ V * h ^ (50 * (d + 1)) := by positivity
      nlinarith [mul_nonneg (mul_nonneg hCv.le hCs) herr,
        mul_nonneg (mul_nonneg hCv.le hCo.le) hmain]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0575

noncomputable section WrapFile0772
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set OAI.Analysis.Calculus.Current
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_sector_input_density {d : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
      (h L : ℝ), 0 < h → 1 ≤ L → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ),
      Function.Injective m → (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k)) (R (EuclideanSpace.single i 1)) =
        (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      ∀ (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (τ : ℂ), h * L ≤ ‖τ‖ → ‖τ‖ ≤ 4 * (h * L) →
      (∫ q in {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) τ q < 0},
        ∫ y in physicalSpatialCell R,
          OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h (h * L) κ cR cI v
            (x - nullSpatialShift y) (OAI.Analysis.Calculus.Current.physicalEmbedding τ q))) ≤
        C * (h ^ 2 * L ^ (d + 2) * (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v x y‖ ^ 2) +
          volume.real (physicalSpatialCell R) * h ^ (50 * (d + 1))) := by
  obtain ⟨ρ, χ, hρ, hcρ, hχ, hcχ, hpρ, heρ, heχ⟩ := exists_sector_cutoffs hK hpos A hA
  obtain ⟨C, hC, hb⟩ := packet_input_density_integral hρ hcρ hχ hcχ hpρ
  refine ⟨C, hC, ?_⟩
  intro R h L hh hL ι _ κ cR cI v m hinj hκ hm hfreq hsector x τ ht ht'
  apply hb R h L hh hL κ cR cI v m hinj hκ hm _ x τ ht ht'
  intro ℓ hl hu k
  exact scaled_sector_cutoff_eq_one hA (by linarith) (by linarith) hu heχ
    (heρ _ (hfreq k)) (hsector k)

end OAI.Analysis.PDE.Concentration
end
end WrapFile0772
