import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part054
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part055
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part057
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part058
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part059
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part060
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part061
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part064

noncomputable section WrapFile0517
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped ContDiff Matrix ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalSpatialProjection_coordinateVector (d : ℕ) (i : Fin (d + 1)) (α : Fin 3) :
    OAI.Analysis.PDE.Green.physicalSpatialProjection d (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, α)) = OAI.Analysis.Calculus.Quaternion.imaginaryDirection (finSuccEquiv d i) α := by
  ext j
  have hj : (finSuccEquiv d).symm j = i ↔ j = finSuccEquiv d i := by
    rw [Equiv.symm_apply_eq]
  have hi : i = (finSuccEquiv d).symm j ↔ j = finSuccEquiv d i := by
    rw [eq_comm, Equiv.symm_apply_eq]
  fin_cases α <;>
    simp [OAI.Analysis.PDE.Green.physicalSpatialProjection_apply, OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply,
      OAI.Analysis.Calculus.Quaternion.imaginaryDirection, OAI.Analysis.Calculus.Quaternion.imaginarySlot, Pi.single_apply, hj]
  all_goals split_ifs <;> simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_spatialProjection {d : ℕ} {f : (Option (Fin d) → ℂ) → ℝ}
    {U : Set (Option (Fin d) → ℂ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (hx : OAI.Analysis.PDE.Green.physicalSpatialProjection d x ∈ U) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (f ∘ OAI.Analysis.PDE.Green.physicalSpatialProjection d) x =
      (OAI.Analysis.Calculus.Quaternion.imaginaryHessian f (OAI.Analysis.PDE.Green.physicalSpatialProjection d x)).submatrix (finSuccEquiv d) (finSuccEquiv d) := by
  apply Matrix.ext
  intro a b
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionHessian, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.Calculus.Quaternion.hessianMap, OAI.Analysis.Calculus.Quaternion.imaginaryHessian, Matrix.submatrix_apply]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  rw [second_fderiv_comp_linear_on (OAI.Analysis.PDE.Green.physicalSpatialProjection d) hU hf hx,
    physicalSpatialProjection_coordinateVector, physicalSpatialProjection_coordinateVector]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialDefiningFunction (d : ℕ) (a : ℝ) (τ : ℂ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ :=
  OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ ∘ OAI.Analysis.PDE.Green.physicalSpatialProjection d

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialBackgroundFunction (d : ℕ) (τ : ℂ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ :=
  (fun q => ‖OAI.Analysis.Calculus.Current.phi (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)‖ ^ 2) ∘ OAI.Analysis.PDE.Green.physicalSpatialProjection d

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_spatialDefiningFunction (d : ℕ) (a : ℝ) (τ : ℂ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (hx : OAI.Analysis.PDE.Green.physicalSpatialProjection d x ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain τ) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (spatialDefiningFunction d a τ) x =
      spatialDefiningMatrix d a τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) :=
  quaternionHessian_spatialProjection (OAI.Analysis.Calculus.Current.isOpen_physicalRegularDomain τ)
    ((OAI.Analysis.Calculus.Current.contDiffOn_physicalFiberDefining (1 / 10) a τ).of_le (by norm_num)) x hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_spatialBackgroundFunction (d : ℕ) (τ : ℂ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (hx : OAI.Analysis.Calculus.Current.physicalEmbedding τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) none ≠ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (spatialBackgroundFunction d τ) x =
      spatialBackgroundMatrix d τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) := by
  let U := {q : Option (Fin d) → ℂ | OAI.Analysis.Calculus.Current.physicalEmbedding τ q none ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage
    ((continuous_apply none).comp (OAI.Analysis.Calculus.Current.contDiff_physicalEmbedding τ).continuous)
  have hf : ContDiffOn ℝ 2 (fun q : Option (Fin d) → ℂ => ‖OAI.Analysis.Calculus.Current.phi (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)‖ ^ 2) U := by
    intro q hq
    exact ((((OAI.Analysis.Calculus.Current.contDiffAt_phi_real _ hq).comp q (OAI.Analysis.Calculus.Current.contDiff_physicalEmbedding τ).contDiffAt).norm_sq ℂ).of_le
      (by norm_num)).contDiffWithinAt
  exact quaternionHessian_spatialProjection hU hf x hx

end OAI.Analysis.PDE.Concentration
end
end WrapFile0517

noncomputable section WrapFile0520
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalSpatialSplit (d : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 ≃L[ℝ]
    ((Fin (d + 1) → ℝ) × (Option (Fin d) → ℂ)) :=
  LinearEquiv.toContinuousLinearEquiv {
    toEquiv := (OAI.Analysis.PDE.Green.physicalSpatialEquiv d).toEquiv
    map_add' := by
      intro x y
      change OAI.Analysis.PDE.Green.physicalSpatialEquiv d (x + y) = OAI.Analysis.PDE.Green.physicalSpatialEquiv d x + OAI.Analysis.PDE.Green.physicalSpatialEquiv d y
      apply Prod.ext
      · ext i
        simp only [Prod.fst_add, Pi.add_apply, OAI.Analysis.PDE.Green.physicalSpatialEquiv_fst, PiLp.add_apply]
      · simp only [Prod.snd_add, ← OAI.Analysis.PDE.Green.physicalSpatialProjection_eq, map_add]
    map_smul' := by
      intro c x
      change OAI.Analysis.PDE.Green.physicalSpatialEquiv d (c • x) = c • OAI.Analysis.PDE.Green.physicalSpatialEquiv d x
      apply Prod.ext
      · ext i
        change (OAI.Analysis.PDE.Green.physicalSpatialEquiv d (c • x)).1 i = c * (OAI.Analysis.PDE.Green.physicalSpatialEquiv d x).1 i
        simp only [OAI.Analysis.PDE.Green.physicalSpatialEquiv_fst, PiLp.smul_apply, smul_eq_mul]
      · change (OAI.Analysis.PDE.Green.physicalSpatialEquiv d (c • x)).2 = c • (OAI.Analysis.PDE.Green.physicalSpatialEquiv d x).2
        simp only [← OAI.Analysis.PDE.Green.physicalSpatialProjection_eq, map_smul]
  }

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalSpatialSplit_apply (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    physicalSpatialSplit d x = OAI.Analysis.PDE.Green.physicalSpatialEquiv d x := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalSpatialSplit_snd (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    (physicalSpatialSplit d x).2 = OAI.Analysis.PDE.Green.physicalSpatialProjection d x :=
  (OAI.Analysis.PDE.Green.physicalSpatialProjection_eq d x).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalSpatialSplit_symm (d : ℕ) (x : Fin (d + 1) → ℝ)
    (q : Option (Fin d) → ℂ) :
    (physicalSpatialSplit d).symm (x, q) = OAI.Analysis.PDE.Green.physicalSpatialEmbedding d x q := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem transverse_latticePeriodic {d : ℕ} {W : Type*}
    (b : Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ))
    (f : (Option (Fin d) → ℂ) → W) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit d) b (fun x => f (OAI.Analysis.PDE.Green.physicalSpatialProjection d x)) := by
  intro x l
  simp only [physicalSpatialSplit_symm, OAI.Analysis.PDE.Green.physicalSpatialProjection_embedding,
    physicalSpatialSplit_snd]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0520

noncomputable section WrapFile0769
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped Topology ContDiff Matrix ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_linear_combination_at {n s : ℕ} (slots : Fin s → Quaternion ℝ)
    {f g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (a b : ℝ) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian slots (fun y => a * f y + b * g y) x =
      a • OAI.Analysis.PDE.Dirichlet.quaternionHessian slots f x + b • OAI.Analysis.PDE.Dirichlet.quaternionHessian slots g x := by
  obtain ⟨f', hf', hfeq⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hf
  obtain ⟨g', hg', hgeq⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hg
  have heq : (fun y => a * f' y + b * g' y) =ᶠ[𝓝 x] (fun y => a * f y + b * g y) := by
    filter_upwards [hfeq, hgeq] with y hy hz
    rw [hy, hz]
  rw [← OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ slots heq]
  simp only [← smul_eq_mul]
  rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_add_smul slots (hf'.const_smul a) hg',
    OAI.Analysis.PDE.Dirichlet.quaternionHessian_smul slots hf', OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ slots hfeq,
    OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ slots hgeq]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatial_functions_contDiffAt (d : ℕ) (a : ℝ) (τ : ℂ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3)
    (hx : OAI.Analysis.PDE.Green.physicalSpatialProjection d x ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain τ) :
    ContDiffAt ℝ 2 (spatialDefiningFunction d a τ) x ∧
      ContDiffAt ℝ 2 (spatialBackgroundFunction d τ) x := by
  constructor
  · exact (((OAI.Analysis.Calculus.Current.contDiffOn_physicalFiberDefining (1 / 10) a τ).of_le (by norm_num)).contDiffAt
      ((OAI.Analysis.Calculus.Current.isOpen_physicalRegularDomain τ).mem_nhds hx)).comp x (OAI.Analysis.PDE.Green.physicalSpatialProjection d).contDiff.contDiffAt
  · have hp := (OAI.Analysis.Calculus.Current.contDiffAt_phi_real _ hx.1).comp (OAI.Analysis.PDE.Green.physicalSpatialProjection d x)
      (OAI.Analysis.Calculus.Current.contDiff_physicalEmbedding τ).contDiffAt
    exact ((hp.norm_sq ℂ).of_le (by norm_num)).comp x (OAI.Analysis.PDE.Green.physicalSpatialProjection d).contDiff.contDiffAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatial_input_barrier_determinant (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (τ : ℂ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 * a → spatialDefiningFunction (n + 1) a τ x ≤ 0 →
      ∀ (b lam : ℝ), 0 < b → 0 ≤ lam →
      lam * (b * (c / a ^ 2)) ^ (n + 1) ≤ OAI.OLinearAlgebra.Moore.mooreDet (n + 2)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => lam * spatialBackgroundFunction (n + 1) τ y +
          b * spatialDefiningFunction (n + 1) a τ y) x) := by
  obtain ⟨c, hc, hb⟩ := physical_input_barrier_determinant n
  refine ⟨c, hc, ?_⟩
  intro a τ x ha ht ht' hr b lam hbp hlam
  have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
    (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) x) ≤ 1
      from hr.trans (by norm_num))
  obtain ⟨hrc, hBc⟩ := spatial_functions_contDiffAt (n + 1) a τ x hreg
  rw [quaternionHessian_linear_combination_at OAI.Analysis.Calculus.Quaternion.threeSlots hBc hrc,
    quaternionHessian_spatialBackgroundFunction (n + 1) τ x hreg.1,
    quaternionHessian_spatialDefiningFunction (n + 1) a τ x hreg]
  exact hb a τ (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) x) ha ht ht' hr b lam hbp hlam

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatial_defining_matrix_posDef (d : ℕ) (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4 * a)
    (hr : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) :
    (OAI.OLinearAlgebra.Moore.complexify (spatialDefiningMatrix d a τ q)).PosDef := by
  obtain ⟨c, hc, hb⟩ := physical_defining_matrix_lower d
  have hs := spatial_defining_shift d a τ q (c / a ^ 2) (hb a τ q ha ht ht' hr)
  have hp := OAI.OLinearAlgebra.Moore.complexify_add_pos_identity _ hs (show 0 < c / a ^ 2 by positivity)
  simpa only [sub_add_cancel] using hp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatial_input_barrier_posDef (d : ℕ) (a : ℝ) (τ : ℂ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4 * a)
    (hr : spatialDefiningFunction d a τ x ≤ 0) {b lam : ℝ} (hb : 0 < b) (hlam : 0 ≤ lam) :
    (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
      (fun y => lam * spatialBackgroundFunction d τ y + b * spatialDefiningFunction d a τ y) x)).PosDef := by
  have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
    (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) ≤ 1
      from hr.trans (by norm_num))
  obtain ⟨hrc, hBc⟩ := spatial_functions_contDiffAt d a τ x hreg
  rw [quaternionHessian_linear_combination_at OAI.Analysis.Calculus.Quaternion.threeSlots hBc hrc,
    quaternionHessian_spatialBackgroundFunction d τ x hreg.1,
    quaternionHessian_spatialDefiningFunction d a τ x hreg]
  apply OAI.Analysis.PDE.Dirichlet.moore_barrier_matrix_posDef _ _ _ (spatial_defining_matrix_posDef d a τ _ ha ht ht' hr) hb
  obtain ⟨v, hv⟩ := spatial_background_outer d τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) hreg.1
  rw [hv, OAI.OLinearAlgebra.Moore.complexify_real_smul]
  exact (OAI.OLinearAlgebra.Moore.complexify_outer_posSemidef v).smul hlam

end OAI.Analysis.PDE.Concentration
end
end WrapFile0769

noncomputable section WrapFile0792
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem density_root_mul (n : ℕ) {m : ℝ} (hm : 0 ≤ m) :
    m ^ (1 / ((n : ℝ) + 1)) * m = m ^ (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
  by_cases hz : m = 0
  · subst m
    rw [Real.zero_rpow (by positivity), zero_mul, Real.zero_rpow (by positivity)]
  · have hpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hz)
    calc
      _ = m ^ (1 / ((n : ℝ) + 1)) * m ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = m ^ (1 / ((n : ℝ) + 1) + 1) := (Real.rpow_add hpos _ _).symm
      _ = _ := by congr 1; field_simp; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_ball_energy_lower (n : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3) (h lam m : ℝ),
      0 < h → 0 < lam → 0 ≤ m → m ≤ lam ^ (n + 1) →
      ∀ (B u μ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ),
      ContDiffOn ℝ 2 B (Metric.ball x₀ h) → ContDiffOn ℝ 2 u (Metric.ball x₀ h) →
      ContinuousOn B (Metric.closedBall x₀ h) → ContinuousOn u (Metric.closedBall x₀ h) →
      (∀ x ∈ Metric.ball x₀ h, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => B y + u y) x)).PosDef) →
      (∀ x ∈ Metric.ball x₀ h, ∃ v : Fin (n + 2) → Quaternion ℝ,
        OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B x = lam • OAI.Analysis.Calculus.Quaternion.outer v ∧ (∑ i, (OAI.Analysis.Calculus.Quaternion.outer v i i).re) ≤ C) →
      (∀ x ∈ Metric.ball x₀ h, OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => B y + u y) x) = lam * μ x) →
      (∀ x ∈ Metric.ball x₀ h, m ≤ μ x) →
      (∀ x, ‖x - x₀‖ = h → u x ≤ 0) →
      c * h ^ 2 * m ^ (((n : ℝ) + 2) / ((n : ℝ) + 1)) ≤ (-u x₀) * μ x₀ := by
  obtain ⟨c, hc, hc1, hcoef⟩ := exists_quadratic_barrier_coefficient n hC
  refine ⟨c, hc, ?_⟩
  intro x₀ h lam m hh hlam hm hml B u μ hB hu hBc huc hpos hrank hPDE hμ hbd
  let α := c * m ^ (1 / ((n : ℝ) + 1))
  have hα : 0 ≤ α := mul_nonneg hc.le (Real.rpow_nonneg hm _)
  have hcoef' := (hcoef lam m hlam hm hml).2
  have hdet (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3) (hx : x ∈ Metric.ball x₀ h) :
      OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => B y + α * (‖y - x₀‖ ^ 2 - h ^ 2)) x) ≤
      OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => B y + u y) x) := by
    obtain ⟨v, hv, ht⟩ := hrank x hx
    have hb : ContDiffAt ℝ 2 B x := hB.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
    have hr : ContDiffAt ℝ 2 (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 => ‖y - x₀‖ ^ 2 - h ^ 2) x :=
      (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const).contDiffAt
    have he := quaternionHessian_linear_combination_at OAI.Analysis.Calculus.Quaternion.threeSlots hb hr 1 α
    simp only [one_mul, quaternionHessian_three_ball, smul_smul, hv] at he
    rw [he, hPDE x hx]
    have hd := hcoef' v ht
    have hf : α * 6 = 6 * α := mul_comm _ _
    rw [hf]
    exact hd.trans (by nlinarith [mul_le_mul_of_nonneg_left (hμ x hx) hlam.le])
  have hb := ball_barrier_comparison (by omega) x₀ h α hh hB hu hBc huc hpos hdet hbd
  have hx₀ : x₀ ∈ Metric.ball x₀ h := Metric.mem_ball_self hh
  have hu₀ := hb x₀ (Metric.closedBall_subset_closedBall (le_refl h) (Metric.ball_subset_closedBall hx₀))
  simp only [sub_self, norm_zero, zero_pow (by omega : 2 ≠ 0), zero_sub] at hu₀
  have hneg : α * h ^ 2 ≤ -u x₀ := by nlinarith
  have hμ₀ : m ≤ μ x₀ := hμ x₀ hx₀
  calc
    c * h ^ 2 * m ^ (((n : ℝ) + 2) / ((n : ℝ) + 1)) = α * h ^ 2 * m := by
      rw [← density_root_mul n hm]
      dsimp only [α]
      ring
    _ ≤ α * h ^ 2 * μ x₀ := mul_le_mul_of_nonneg_left hμ₀ (by positivity)
    _ ≤ (-u x₀) * μ x₀ := mul_le_mul_of_nonneg_right hneg (hm.trans hμ₀)

end OAI.Analysis.PDE.Concentration
end
end WrapFile0792

noncomputable section WrapFile0770
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped Topology ContDiff Matrix ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_spatial_comparison (d : ℕ) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4 * a)
    (b : Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ))
    {f g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ}
    (hf : ContDiffOn ℝ 2 f {x | spatialDefiningFunction d a τ x < 0})
    (hg : ContDiffOn ℝ 2 g {x | spatialDefiningFunction d a τ x < 0})
    (hfc : ContinuousOn f {x | spatialDefiningFunction d a τ x ≤ 0})
    (hgc : ContinuousOn g {x | spatialDefiningFunction d a τ x ≤ 0})
    (hfper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit d) b f)
    (hgper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit d) b g)
    (hfpos : ∀ x, spatialDefiningFunction d a τ x < 0 →
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots f x)).PosDef)
    (hdet : ∀ x, spatialDefiningFunction d a τ x < 0 →
      OAI.OLinearAlgebra.Moore.mooreDet (d + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots g x) ≤
        OAI.OLinearAlgebra.Moore.mooreDet (d + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots f x))
    (hbd : ∀ x, spatialDefiningFunction d a τ x = 0 → f x ≤ g x) :
    ∀ x, spatialDefiningFunction d a τ x ≤ 0 → f x ≤ g x := by
  obtain ⟨R, V, hR, _, heq, hneg, hle⟩ := OAI.Analysis.PDE.Green.exists_physical_global_extensions (d := d) a τ ha ht
  let r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ := fun x => R (OAI.Analysis.PDE.Green.physicalSpatialProjection d x)
  have hr : ContDiff ℝ 2 r := (hR.of_le (by norm_num)).comp (OAI.Analysis.PDE.Green.physicalSpatialProjection d).contDiff
  have hD : {x | r x < 0} = {x | spatialDefiningFunction d a τ x < 0} := by
    ext x
    exact hneg _
  have hDc : {x | r x ≤ 0} = {x | spatialDefiningFunction d a τ x ≤ 0} := by
    ext x
    exact hle _
  have hreg (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (hx : r x ≤ 0) :
      OAI.Analysis.PDE.Green.physicalSpatialProjection d x ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain τ :=
    OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
      (((hle _).mp hx).trans (show (0 : ℝ) ≤ 1 by norm_num))
  have hgerm (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (hx : r x ≤ 0) :
      r =ᶠ[𝓝 x] spatialDefiningFunction d a τ :=
    ((heq _ ((hle _).mp hx)).1).comp_tendsto (OAI.Analysis.PDE.Green.physicalSpatialProjection d).continuous.continuousAt
  have hzero (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (hx : r x = 0) :
      spatialDefiningFunction d a τ x = 0 := by
    rw [← (hgerm x hx.le).self_of_nhds]
    exact hx
  have hresult := slots_dirichlet_comparison_lattice (by omega : 1 ≤ d + 1) OAI.Analysis.Calculus.Quaternion.threeSlots
    (physicalSpatialSplit d) b
    (OAI.Analysis.Calculus.Current.isCompact_physical_fiber_sublevel (d := d) a τ ha ht (0 : ℝ) (by norm_num))
    (hD.symm ▸ hf) (hD.symm ▸ hg) hr (hDc.symm ▸ hfc) (hDc.symm ▸ hgc)
    (fun x hx => by simpa only [physicalSpatialSplit_snd, Set.mem_ofPred_eq] using (hle _).mp hx)
    (transverse_latticePeriodic b R) hfper hgper
    (fun x hx => by
      rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.threeSlots (hgerm x hx.le),
        quaternionHessian_spatialDefiningFunction d a τ x (hreg x hx.le)]
      exact spatial_defining_matrix_posDef d a τ _ ha ht ht' ((hle _).mp hx.le))
    (fun x hx => hfpos x ((hneg _).mp hx))
    (fun x hx => hdet x ((hneg _).mp hx))
    (fun x hx => hbd x (hzero x hx))
  intro x hx
  exact hresult x ((hle _).mpr hx)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_input_solution_bound (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (τ : ℂ),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 * a →
      ∀ (basis : Basis (Fin (n + 2)) ℝ (Fin (n + 2) → ℝ))
        (u μ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ) (b lam : ℝ),
      0 < b → 0 ≤ lam →
      ContDiffOn ℝ 2 u {x | spatialDefiningFunction (n + 1) a τ x < 0} →
      ContinuousOn u {x | spatialDefiningFunction (n + 1) a τ x ≤ 0} →
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit (n + 1)) basis u →
      (∀ x, spatialDefiningFunction (n + 1) a τ x = 0 → u x = 0) →
      (∀ x, spatialDefiningFunction (n + 1) a τ x < 0 →
        OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
          (fun y => lam * spatialBackgroundFunction (n + 1) τ y + u y) x) = lam * μ x) →
      (∀ x, spatialDefiningFunction (n + 1) a τ x < 0 → μ x ≤ (b * (c / a ^ 2)) ^ (n + 1)) →
      ∀ x, spatialDefiningFunction (n + 1) a τ x ≤ 0 →
        b * spatialDefiningFunction (n + 1) a τ x ≤ u x ∧ -u x ≤ b := by
  obtain ⟨c, hc, hbar⟩ := spatial_input_barrier_determinant n
  refine ⟨c, hc, ?_⟩
  intro a τ ha ht ht' basis u μ b lam hb hlam hu huc huper hubd hPDE hμ
  have hc2 (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hx : spatialDefiningFunction (n + 1) a τ x ≤ 0) :=
    spatial_functions_contDiffAt (n + 1) a τ x
      (OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
        (hx.trans (show (0 : ℝ) ≤ 1 by norm_num)))
  have hr2 : ContDiffOn ℝ 2 (spatialDefiningFunction (n + 1) a τ)
      {x | spatialDefiningFunction (n + 1) a τ x < 0} :=
    fun x hx => (hc2 x hx.le).1.contDiffWithinAt
  have hB2 : ContDiffOn ℝ 2 (spatialBackgroundFunction (n + 1) τ)
      {x | spatialDefiningFunction (n + 1) a τ x < 0} :=
    fun x hx => (hc2 x hx.le).2.contDiffWithinAt
  have hrc : ContinuousOn (spatialDefiningFunction (n + 1) a τ)
      {x | spatialDefiningFunction (n + 1) a τ x ≤ 0} :=
    fun x hx => (hc2 x hx).1.continuousAt.continuousWithinAt
  have hBc : ContinuousOn (spatialBackgroundFunction (n + 1) τ)
      {x | spatialDefiningFunction (n + 1) a τ x ≤ 0} :=
    fun x hx => (hc2 x hx).2.continuousAt.continuousWithinAt
  have hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit (n + 1)) basis
      (spatialBackgroundFunction (n + 1) τ) :=
    transverse_latticePeriodic basis (fun q => ‖OAI.Analysis.Calculus.Current.phi (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)‖ ^ 2)
  have hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit (n + 1)) basis
      (spatialDefiningFunction (n + 1) a τ) :=
    transverse_latticePeriodic basis (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ)
  have hcmp := physical_spatial_comparison (n + 1) a τ ha ht ht' basis
    (f := fun y => lam * spatialBackgroundFunction (n + 1) τ y + b * spatialDefiningFunction (n + 1) a τ y)
    (g := fun y => lam * spatialBackgroundFunction (n + 1) τ y + u y)
    ((contDiffOn_const.mul hB2).add (contDiffOn_const.mul hr2))
    ((contDiffOn_const.mul hB2).add hu)
    ((hBc.const_mul lam).add (hrc.const_mul b)) ((hBc.const_mul lam).add huc)
    (fun x l => by simp only [hBp x l, hrp x l])
    (fun x l => by simp only [hBp x l, huper x l])
    (fun x hx => spatial_input_barrier_posDef (n + 1) a τ x ha ht ht' hx.le hb hlam)
    (fun x hx => by
      rw [hPDE x hx]
      exact (mul_le_mul_of_nonneg_left (hμ x hx) hlam).trans
        (hbar a τ x ha ht ht' hx.le b lam hb hlam))
    (fun x hx => by rw [hx, hubd x hx]; simp)
  intro x hx
  have hbnd : b * spatialDefiningFunction (n + 1) a τ x ≤ u x := by
    have := hcmp x hx
    linarith
  refine ⟨hbnd, ?_⟩
  have hrbound := OAI.Analysis.Calculus.Current.physicalFiberDefining_ge_neg_one (1 / 10) a τ
    (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) x)
  change -1 ≤ spatialDefiningFunction (n + 1) a τ x at hrbound
  nlinarith

end OAI.Analysis.PDE.Concentration
end
end WrapFile0770

noncomputable section WrapFile0809
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Module Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped Topology ContDiff MatrixOrder ComplexOrder Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_defining_matrix_uniform_lower (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 → OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.Calculus.Current.physicalFiberHessian (1 / 10) a τ q - c • 1)).PosSemidef := by
  obtain ⟨c, hc, hb⟩ := OAI.Analysis.Calculus.Current.physicalFiberHessian_uniform_lower d
  refine ⟨c / (d + 1), by positivity, ?_⟩
  intro a τ q ha ht ht' hr
  have hy := (OAI.Analysis.Calculus.Current.fiber_collar_height_bounds a (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) ha
    (by simpa only [OAI.Analysis.Calculus.Current.imaginaryTime_physicalEmbedding] using ht) (hr.trans (by norm_num))).1
  have hY : OAI.Analysis.Calculus.Current.physicalEmbedding τ q none ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hy).ne'
  have hH : (OAI.Analysis.Calculus.Current.physicalFiberHessian (1 / 10) a τ q).IsHermitian := by
    rw [OAI.Analysis.Calculus.Current.physicalFiberHessian_factorization _ _ _ _ hY]
    change ((4 : ℝ) • _)ᴴ = _
    simp [Matrix.conjTranspose_mul]
  simpa only [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
    complexify_shift_of_sup_norm_lower _ hH hc.le (hb a τ q ha ht ht' hr)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatial_defining_matrix_uniform_posDef (d : ℕ) (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4)
    (hr : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) :
    (OAI.OLinearAlgebra.Moore.complexify (spatialDefiningMatrix d a τ q)).PosDef := by
  obtain ⟨c, hc, hb⟩ := physical_defining_matrix_uniform_lower d
  have hs := spatial_defining_shift d a τ q c (hb a τ q ha ht ht' hr)
  simpa only [sub_add_cancel] using OAI.OLinearAlgebra.Moore.complexify_add_pos_identity _ hs hc

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatial_uniform_barrier_posDef (d : ℕ) (a : ℝ) (τ : ℂ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4)
    (hr : spatialDefiningFunction d a τ x ≤ 0) {b lam : ℝ} (hb : 0 < b) (hlam : 0 ≤ lam) :
    (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
      (fun y => lam * spatialBackgroundFunction d τ y + b * spatialDefiningFunction d a τ y) x)).PosDef := by
  have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
    (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) ≤ 1
      from hr.trans (by norm_num))
  obtain ⟨hrc, hBc⟩ := spatial_functions_contDiffAt d a τ x hreg
  rw [quaternionHessian_linear_combination_at OAI.Analysis.Calculus.Quaternion.threeSlots hBc hrc,
    quaternionHessian_spatialBackgroundFunction d τ x hreg.1,
    quaternionHessian_spatialDefiningFunction d a τ x hreg]
  apply OAI.Analysis.PDE.Dirichlet.moore_barrier_matrix_posDef _ _ _
    (spatial_defining_matrix_uniform_posDef d a τ _ ha ht ht' hr) hb
  obtain ⟨v, hv⟩ := spatial_background_outer d τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) hreg.1
  rw [hv, OAI.OLinearAlgebra.Moore.complexify_real_smul]
  exact (OAI.OLinearAlgebra.Moore.complexify_outer_posSemidef v).smul hlam

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatial_uniform_barrier_determinant (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (τ : ℂ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 → spatialDefiningFunction (n + 1) a τ x ≤ 0 →
      ∀ (b lam : ℝ), 0 < b → 0 ≤ lam →
      lam * (b * c) ^ (n + 1) ≤ OAI.OLinearAlgebra.Moore.mooreDet (n + 2)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => lam * spatialBackgroundFunction (n + 1) τ y +
          b * spatialDefiningFunction (n + 1) a τ y) x) := by
  obtain ⟨c, hc, hb⟩ := physical_defining_matrix_uniform_lower (n + 1)
  refine ⟨c, hc, ?_⟩
  intro a τ x ha ht ht' hr b lam hbp hlam
  have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
    (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) x) ≤ 1
      from hr.trans (by norm_num))
  obtain ⟨hrc, hBc⟩ := spatial_functions_contDiffAt (n + 1) a τ x hreg
  rw [quaternionHessian_linear_combination_at OAI.Analysis.Calculus.Quaternion.threeSlots hBc hrc,
    quaternionHessian_spatialBackgroundFunction (n + 1) τ x hreg.1,
    quaternionHessian_spatialDefiningFunction (n + 1) a τ x hreg]
  simpa only [mul_one] using rank_one_barrier_determinant_lower n
    (spatialBackgroundMatrix (n + 1) τ (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) x))
    (spatialDefiningMatrix (n + 1) a τ (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) x))
    (spatial_background_outer _ τ _ hreg.1) hc hbp hlam
    (spatial_defining_shift _ a τ _ c (hb a τ _ ha ht ht' hr))
    (spatial_background_trace_lower _ a τ _ hreg.1 hr)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_spatial_uniform_comparison (d : ℕ) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4)
    (b : Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ))
    {f g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ}
    (hf : ContDiffOn ℝ 2 f {x | spatialDefiningFunction d a τ x < 0})
    (hg : ContDiffOn ℝ 2 g {x | spatialDefiningFunction d a τ x < 0})
    (hfc : ContinuousOn f {x | spatialDefiningFunction d a τ x ≤ 0})
    (hgc : ContinuousOn g {x | spatialDefiningFunction d a τ x ≤ 0})
    (hfper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit d) b f)
    (hgper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit d) b g)
    (hfpos : ∀ x, spatialDefiningFunction d a τ x < 0 →
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots f x)).PosDef)
    (hdet : ∀ x, spatialDefiningFunction d a τ x < 0 →
      OAI.OLinearAlgebra.Moore.mooreDet (d + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots g x) ≤
        OAI.OLinearAlgebra.Moore.mooreDet (d + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots f x))
    (hbd : ∀ x, spatialDefiningFunction d a τ x = 0 → f x ≤ g x) :
    ∀ x, spatialDefiningFunction d a τ x ≤ 0 → f x ≤ g x := by
  obtain ⟨R, V, hR, _, heq, hneg, hle⟩ := OAI.Analysis.PDE.Green.exists_physical_global_extensions (d := d) a τ ha ht
  let r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ := fun x => R (OAI.Analysis.PDE.Green.physicalSpatialProjection d x)
  have hr : ContDiff ℝ 2 r := (hR.of_le (by norm_num)).comp (OAI.Analysis.PDE.Green.physicalSpatialProjection d).contDiff
  have hD : {x | r x < 0} = {x | spatialDefiningFunction d a τ x < 0} := by
    ext x; exact hneg _
  have hDc : {x | r x ≤ 0} = {x | spatialDefiningFunction d a τ x ≤ 0} := by
    ext x; exact hle _
  have hreg (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (hx : r x ≤ 0) :
      OAI.Analysis.PDE.Green.physicalSpatialProjection d x ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain τ :=
    OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
      (((hle _).mp hx).trans (show (0 : ℝ) ≤ 1 by norm_num))
  have hgerm (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (hx : r x ≤ 0) :
      r =ᶠ[𝓝 x] spatialDefiningFunction d a τ :=
    ((heq _ ((hle _).mp hx)).1).comp_tendsto (OAI.Analysis.PDE.Green.physicalSpatialProjection d).continuous.continuousAt
  have hzero (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (hx : r x = 0) :
      spatialDefiningFunction d a τ x = 0 := by
    rw [← (hgerm x hx.le).self_of_nhds]; exact hx
  have hresult := slots_dirichlet_comparison_lattice (by omega : 1 ≤ d + 1) OAI.Analysis.Calculus.Quaternion.threeSlots
    (physicalSpatialSplit d) b
    (OAI.Analysis.Calculus.Current.isCompact_physical_fiber_sublevel (d := d) a τ ha ht (0 : ℝ) (by norm_num))
    (hD.symm ▸ hf) (hD.symm ▸ hg) hr (hDc.symm ▸ hfc) (hDc.symm ▸ hgc)
    (fun x hx => by simpa only [physicalSpatialSplit_snd, Set.mem_ofPred_eq] using (hle _).mp hx)
    (transverse_latticePeriodic b R) hfper hgper
    (fun x hx => by
      rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.threeSlots (hgerm x hx.le),
        quaternionHessian_spatialDefiningFunction d a τ x (hreg x hx.le)]
      exact spatial_defining_matrix_uniform_posDef d a τ _ ha ht ht' ((hle _).mp hx.le))
    (fun x hx => hfpos x ((hneg _).mp hx))
    (fun x hx => hdet x ((hneg _).mp hx))
    (fun x hx => hbd x (hzero x hx))
  intro x hx
  exact hresult x ((hle _).mpr hx)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_uniform_solution_bound (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (τ : ℂ),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 →
      ∀ (basis : Basis (Fin (n + 2)) ℝ (Fin (n + 2) → ℝ))
        (u μ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ) (b lam : ℝ),
      0 < b → 0 ≤ lam →
      ContDiffOn ℝ 2 u {x | spatialDefiningFunction (n + 1) a τ x < 0} →
      ContinuousOn u {x | spatialDefiningFunction (n + 1) a τ x ≤ 0} →
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit (n + 1)) basis u →
      (∀ x, spatialDefiningFunction (n + 1) a τ x = 0 → u x = 0) →
      (∀ x, spatialDefiningFunction (n + 1) a τ x < 0 →
        OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
          (fun y => lam * spatialBackgroundFunction (n + 1) τ y + u y) x) = lam * μ x) →
      (∀ x, spatialDefiningFunction (n + 1) a τ x < 0 → μ x ≤ (b * c) ^ (n + 1)) →
      ∀ x, spatialDefiningFunction (n + 1) a τ x ≤ 0 →
        b * spatialDefiningFunction (n + 1) a τ x ≤ u x ∧ -u x ≤ b := by
  obtain ⟨c, hc, hbar⟩ := spatial_uniform_barrier_determinant n
  refine ⟨c, hc, ?_⟩
  intro a τ ha ht ht' basis u μ b lam hb hlam hu huc huper hubd hPDE hμ
  have hc2 (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hx : spatialDefiningFunction (n + 1) a τ x ≤ 0) :=
    spatial_functions_contDiffAt (n + 1) a τ x
      (OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
        (hx.trans (show (0 : ℝ) ≤ 1 by norm_num)))
  have hr2 : ContDiffOn ℝ 2 (spatialDefiningFunction (n + 1) a τ)
      {x | spatialDefiningFunction (n + 1) a τ x < 0} :=
    fun x hx => (hc2 x hx.le).1.contDiffWithinAt
  have hB2 : ContDiffOn ℝ 2 (spatialBackgroundFunction (n + 1) τ)
      {x | spatialDefiningFunction (n + 1) a τ x < 0} :=
    fun x hx => (hc2 x hx.le).2.contDiffWithinAt
  have hrc : ContinuousOn (spatialDefiningFunction (n + 1) a τ)
      {x | spatialDefiningFunction (n + 1) a τ x ≤ 0} :=
    fun x hx => (hc2 x hx).1.continuousAt.continuousWithinAt
  have hBc : ContinuousOn (spatialBackgroundFunction (n + 1) τ)
      {x | spatialDefiningFunction (n + 1) a τ x ≤ 0} :=
    fun x hx => (hc2 x hx).2.continuousAt.continuousWithinAt
  have hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit (n + 1)) basis
      (spatialBackgroundFunction (n + 1) τ) :=
    transverse_latticePeriodic basis (fun q => ‖OAI.Analysis.Calculus.Current.phi (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)‖ ^ 2)
  have hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit (n + 1)) basis
      (spatialDefiningFunction (n + 1) a τ) :=
    transverse_latticePeriodic basis (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ)
  have hcmp := physical_spatial_uniform_comparison (n + 1) a τ ha ht ht' basis
    (f := fun y => lam * spatialBackgroundFunction (n + 1) τ y + b * spatialDefiningFunction (n + 1) a τ y)
    (g := fun y => lam * spatialBackgroundFunction (n + 1) τ y + u y)
    ((contDiffOn_const.mul hB2).add (contDiffOn_const.mul hr2))
    ((contDiffOn_const.mul hB2).add hu)
    ((hBc.const_mul lam).add (hrc.const_mul b)) ((hBc.const_mul lam).add huc)
    (fun x l => by simp only [hBp x l, hrp x l])
    (fun x l => by simp only [hBp x l, huper x l])
    (fun x hx => spatial_uniform_barrier_posDef (n + 1) a τ x ha ht ht' hx.le hb hlam)
    (fun x hx => by
      rw [hPDE x hx]
      exact (mul_le_mul_of_nonneg_left (hμ x hx) hlam).trans
        (hbar a τ x ha ht ht' hx.le b lam hb hlam))
    (fun x hx => by rw [hx, hubd x hx]; simp)
  intro x hx
  have hbnd : b * spatialDefiningFunction (n + 1) a τ x ≤ u x := by
    have := hcmp x hx; linarith
  refine ⟨hbnd, ?_⟩
  have hrbound := OAI.Analysis.Calculus.Current.physicalFiberDefining_ge_neg_one (1 / 10) a τ
    (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) x)
  change -1 ≤ spatialDefiningFunction (n + 1) a τ x at hrbound
  nlinarith

end OAI.Analysis.PDE.Concentration
end
end WrapFile0809

noncomputable section WrapFile1535
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_hessian_bound_lattice {n : ℕ}
    (e : CoordinateSpace (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF : ContDiff ℝ 2 F)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hFper : LatticePeriodic e lat F)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hFpos : ∀ x, r x ≤ 0 → 0 < F x) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hbase : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 4 u →
      LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x < 0 →
        (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 → OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ C := by
  have hn : 1 ≤ n + 1 := by omega
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  have hB2 : ContDiff ℝ 2 B₀ := hB₀.of_le (by norm_num)
  have hR : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef := by
    intro x hx
    have hu : (OAI.OLinearAlgebra.Moore.complexify (r₀ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosDef := by
      rw [OAI.OLinearAlgebra.Moore.complexify_real_smul, OAI.OLinearAlgebra.Moore.complexify_one]
      exact Matrix.PosDef.one.smul hr₀
    simpa only [← OAI.OLinearAlgebra.Moore.complexify_add, sub_add_cancel] using
      Matrix.PosDef.posSemidef_add (hconvex x hx) hu
  obtain ⟨b, B, hb, hbB, hbar⟩ := uniform_dirichlet_solution_barriers_lattice hn e lat hK hne
    hB2 hr2 F hF.continuous hbounded hBper hrper hFper hbase hR hdet hFpos
  obtain ⟨D, hD, hbnd⟩ := uniform_boundary_hessian_bound_from_barriers_lattice e lat hK hr
    (hB₀.of_le (by norm_num)) (hF.of_le (by norm_num)) hrper hBper hFper hbounded hne
    hreg hFpos hb hbB hr₀ (fun x hx ↦ hbase x hx.le) hconvex
  obtain ⟨m, hm, hmin⟩ := exists_lattice_positive_lower e lat hK hr.continuous
    hrper hbounded hne hF.continuous.continuousOn hFper hFpos
  obtain ⟨M, hM, hFM⟩ := exists_lattice_norm_bound e lat hK hr.continuous
    hrper hbounded hF.continuous.continuousOn hFper
  obtain ⟨L, hL, hlog⟩ := exists_log_second_directional_bound_lattice e lat hK hr.continuous
    hrper hbounded hF hFper hFpos
  obtain ⟨R, hRpos, hrR⟩ := exists_lattice_norm_bound e lat hK hr.continuous
    hrper hbounded hr.continuous.continuousOn hrper
  let c := (L * M) / (r₀ * (m / (2 * (M ^ 2 + 1))))
  let d : ℝ := Fintype.card (Fin (n + 1) × Fin 4)
  let H := d ^ 2 * ((d + 2) * (D + c * R))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨D + H + 1, by positivity, ?_⟩
  intro u hu huper huz hup hueq x hx
  have hψ : ContDiff ℝ 4 (fun y ↦ B₀ y + u y) := hB₀.add hu
  have heqD : ∀ z, r z ≤ 0 →
      OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) z) = F z :=
    equality_on_regular_sublevel_of_interior (hr.of_le (by norm_num)) hreg
      (continuous_mooreHessian OAI.Analysis.Calculus.Quaternion.fourSlots (hψ.of_le (by norm_num)))
      hF.continuous (fun z hz ↦ hueq z (neg_of_mem_interior_regular_sublevel hreg hz))
  have hub := hbar u (hu.of_le (by norm_num)) huper hup hueq huz
  have hboundary := hbnd u (hu.of_le (by norm_num)) huper huz hub hup heqD
  by_cases hx0 : r x = 0
  · exact (hboundary x hx0).trans (by linarith)
  have hxneg : r x < 0 := lt_of_le_of_ne hx hx0
  have hrx : -r x ≤ R := (neg_le_abs _).trans
    (by simpa only [Real.norm_eq_abs] using hrR x hx)
  have hinner : D - c * r x ≤ D + c * R := by
    nlinarith [mul_le_mul_of_nonneg_left hrx hc]
  have hnorm : ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ H := by
    apply hessian_norm_le_of_quaternion_and_upper (hψ.of_le (by norm_num)).contDiffAt
      (hup x hxneg).posSemidef (show 0 ≤ D + c * R by positivity)
    intro v
    have hbdir (z) (hz : r z = 0) :
        directionalDerivative (directionalDerivative (fun y ↦ B₀ y + u y) v) v z ≤ D * ‖v‖ ^ 2 := by
      rw [directionalDerivative_twice (hψ.of_le (by norm_num))]
      calc
        _ ≤ |fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) z v v| := le_abs_self _
        _ ≤ ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) z‖ * ‖v‖ * ‖v‖ := bilinear_abs_le _ _ _
        _ ≤ D * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hboundary z hz) (norm_nonneg v)) (norm_nonneg v)
        _ = _ := by ring
    have hv := quaternionic_second_directional_estimate_lattice hn e lat hK hψ hr2 hrper
      (hBper.add huper) hbounded hup hueq v hm hM.le hr₀ (mul_nonneg hL.le (sq_nonneg ‖v‖))
      (fun z hz ↦ ⟨hmin z hz.le, (le_abs_self _).trans
        (by simpa only [Real.norm_eq_abs] using hFM z hz.le)⟩)
      (fun z hz ↦ hconvex z hz.le)
      (fun z hz ↦ by simpa only [neg_mul] using hlog z hz.le v) hbdir x hx
    rw [directionalDerivative_twice (hψ.of_le (by norm_num))] at hv
    have hv' : fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x v v ≤ (D - c * r x) * ‖v‖ ^ 2 := by
      convert hv using 1 ; dsimp [c] ; ring
    exact hv'.trans (mul_le_mul_of_nonneg_right hinner (sq_nonneg _))
  exact hnorm.trans (by linarith)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1535

noncomputable section WrapFile1308
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Variational

open OAI.Analysis.PDE.Weak

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoff_periodicH1Pair_mem_H1Zero_domain
    (a b : CellCoordinates m) (hab : a≤b) (Ω P : Set (CellCoordinates m))
    (k : Fin (m+1))
    (hface : ∀ y∈Icc (a∘k.succAbove) (b∘k.succAbove), k.insertNth (b k) y∉Ω)
    (η : CellCoordinates m→ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hcell : tsupport η⊆Icc a b)
    {M K : ℝ} (hM : ∀x,|η x|≤M) (hK : ∀x,‖cellGradient η x‖≤K)
    (u : PeriodicH10 a b Ω P) :
    OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by simp)) hM hK (periodicH1Pair a b Ω P u)∈OAI.Analysis.PDE.Weak.H1Zero Ω := by
  have hclosed : IsClosed {v : PeriodicH10 a b Ω P |
      OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by simp)) hM hK (periodicH1Pair a b Ω P v)∈OAI.Analysis.PDE.Weak.H1Zero Ω} :=
    isClosed_closure.preimage ((OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by simp)) hM hK).continuous.comp
      (periodicH1Pair a b Ω P).continuous)
  apply closure_minimal (s:=range (periodicTestEmbedding a b Ω P)) ?_ hclosed
    (denseRange_periodicTestEmbedding a b Ω P u)
  rintro v ⟨t,rfl⟩
  change OAI.Analysis.PDE.Weak.cutoffH1Pair η _ hM hK (periodicH1Pair a b Ω P (periodicTestEmbedding a b Ω P t))∈OAI.Analysis.PDE.Weak.H1Zero Ω
  rw [cutoff_periodicH1Pair_test a b hab Ω P k hface η hη hc hcell hM hK t]
  apply smooth_zero_extension_mem_H1Zero
  intro x hx
  rw [t.property.2.1 x hx,mul_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicRepresentative_boundary_H1_equation
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (hab : a≤b)
    (hL : ∀ i∈J, a i<b i) (Ω : Set (CellCoordinates m))
    (hΩ : ∀ z x, x+coordinatePeriodShift J (b-a) z∈Ω → x∈Ω)
    (k : Fin (m+1)) (hk : k∉J)
    (hface : ∀ y∈Icc (a∘k.succAbove) (b∘k.succAbove), k.insertNth (b k) y∉Ω)
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)))
    (A : CellCoordinates m→CellVectors m→L[ℝ] CellVectors m)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (hweak : OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω
      (fun y ↦ A y (periodicRepresentative J a b u.val y)) (periodicRepresentative J a b f))
    (x : CellCoordinates m) (hx : x∈transverseInterior J a b) :
    ∃ (U : Set (CellCoordinates m)) (q : OAI.Analysis.PDE.Weak.H1Pair m)
      (F : Lp ℝ 2 (volume : Measure (CellCoordinates m))),
      IsOpen U ∧ x∈U ∧ q∈OAI.Analysis.PDE.Weak.H1Zero Ω ∧
      OAI.Analysis.PDE.Weak.WeakDivergenceEquation (Ω∩U) (fun y ↦ A y (q.2 y)) F ∧
      ∀ᵐ y ∂volume, y∈U →
        q.1 y=periodicRepresentative J a b (periodicValue a b Ω _ u) y ∧
        q.2 y=periodicRepresentative J a b u.val y ∧
        F y=periodicRepresentative J a b f y := by
  obtain ⟨c,d,hcd,hlen,ha,hb,hxc⟩ := exists_centered_periodic_cell J a b hab hL x hx
  have hface' := face_condition_shifted_cell J a b c d hab hL ha hb Ω hΩ k hk hface
  obtain ⟨η,U,hU,hxU,hsub,hη,hc,hs,hbounds,hone⟩ :=
    OAI.Analysis.PDE.Weak.exists_cutoff_with_open_plateau (isOpen_cellInterior c d) hxc
  have hM : ∀ y, |η y|≤1 := fun y ↦ by rw [abs_of_nonneg (hbounds y).1]; exact (hbounds y).2
  obtain ⟨K,hK⟩ := ((OAI.Analysis.PDE.Weak.hasCompactSupport_cellGradient hc).isCompact_range
    (continuous_cellGradient (hη.of_le (by simp)))).isBounded.exists_norm_le
  let v := periodicCellIsometry J a b c d hL hlen ha hb Ω u
  let p := periodicH1Pair c d Ω (coordinatePeriodSet J (b-a)) v
  let q := OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by simp)) hM (fun y ↦ hK _ ⟨y,rfl⟩) p
  let F := cellZeroExtensionL2 c d (periodicCellPullback J a b c d hL hlen ha hb f)
  have hq : q∈OAI.Analysis.PDE.Weak.H1Zero Ω := cutoff_periodicH1Pair_mem_H1Zero_domain c d hcd Ω _ k hface' η hη hc
    (hs.trans (cellInterior_subset_Icc c d)) hM (fun y ↦ hK _ ⟨y,rfl⟩) v
  have hqe : ∀ᵐ y ∂volume, y∈U →
      q.1 y=periodicRepresentative J a b (periodicValue a b Ω _ u) y ∧
      q.2 y=periodicRepresentative J a b u.val y := by
    filter_upwards [cutoffH1Pair_eq_on U hU η (hη.of_le (by simp)) hM
      (fun y ↦ hK _ ⟨y,rfl⟩) hone p,
      periodicH1Pair_shifted_ae J a b c d hab hcd hL hlen ha hb Ω k hface hface' u] with y hy hz
    intro hyU
    exact ⟨(hy hyU).1.trans (hz (cellInterior_subset_Icc c d (hsub hyU))).1,
      (hy hyU).2.trans (hz (cellInterior_subset_Icc c d (hsub hyU))).2⟩
  have hFe : ∀ᵐ y ∂volume, y∈U → F y=periodicRepresentative J a b f y := by
    filter_upwards [periodicCellL2Extension_ae J a b c d hL hlen ha hb f] with y hy
    exact fun hyU ↦ hy (cellInterior_subset_Icc c d (hsub hyU))
  refine ⟨U,q,F,hU,hxU,hq,?_,?_⟩
  · apply weakEquation_congr_on hweak inter_subset_left
    · filter_upwards [hqe] with y hy
      exact fun hyU ↦ congrArg (A y) (hy hyU.2).2
    · filter_upwards [hFe] with y hy
      exact fun hyU ↦ hy hyU.2
  · filter_upwards [hqe,hFe] with y hy hz
    exact fun hyU ↦ ⟨(hy hyU).1,(hy hyU).2,hz hyU⟩

end OAI.Analysis.PDE.Variational
end
end WrapFile1308

noncomputable section WrapFile1592
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {α : ℝ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorLocalCutoffMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorLocalCutoffMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullspace_localized_hessian_interpolation (hm : 3 ≤ m) (k : Fin m)
    {R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ P > 0, ∀ (χ : (EuclideanSpace ℝ (Fin m)) → ℝ) (_ : ContDiff ℝ 3 χ) (_ : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ N ε : ℝ, 0 ≤ N → 0 < ε → ∃ D > 0,
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2 →
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B‖ ≤ N →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 u → HasCompactSupport u →
      ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
      (∀ x, |u x| ≤ M) →
      (∀ x, ∀ y,
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      (∀ x, χ x ≠ 0 →
        nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) →
      ∀ x, ∀ y,
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖ ^ α := by
  obtain ⟨P, hP, hlocal⟩ := fullspace_cutoff_schauder hm k hα hα1 hR.le
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR N ε hN hε
  obtain ⟨D, hD, hinterp⟩ := fullspace_cutoff_forcing_interpolation k hα hα1.le
    χ hχ hχc hN (div_pos hε (show 0 < 2 * P by positivity))
  refine ⟨2 * P * D, by positivity, ?_⟩
  intro B hsmall hBN u hu huc F H M hH hM hbound hh heq
  let A := OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B
  obtain ⟨U, V, hU, hV, hG⟩ := hinterp u (hu.of_le (by norm_num)) huc H M
    hH hM hbound hh A hBN F
  have hloc := hlocal χ hχ hχc hχR B hsmall u hu F U V hU hV heq
  intro x y
  have hmul := mul_le_mul_of_nonneg_left hG (show 0 ≤ 2 * P by positivity)
  have hscale : 2 * P * (ε / (2 * P) * H + D * (‖F‖ + M)) =
      ε * H + (2 * P * D) * (‖F‖ + M) := by
    field_simp

  rw [hscale] at hmul
  exact (hloc x y).trans
    (mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Schauder
end
end WrapFile1592

noncomputable section WrapFile1442
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_boundary_normalized_holder_field {m : ℕ} {α ell Λ N : ℝ}
    (hα : 0 ≤ α) (hell : 0 < ell) (hΛ : 0 ≤ Λ) (_ : 0 ≤ N)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hAn : ‖A‖ ≤ N) (x₀ : EuclideanSpace ℝ (Fin m)) (k : Fin m)
    (hA : (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀).PosDef)
    (hlower : ∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖ ^ 2 ≤
      inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x))
    (hupper : ∀ x : EuclideanSpace ℝ (Fin m),
      inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x) ≤ Λ * ‖x‖ ^ 2) :
    ∃ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
      (Q : Matrix (Fin m) (Fin m) ℝ) (c : ℝ),
      0 < c ∧ (∀ x, L x k = c * x k) ∧
      ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
      ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (normalizedHolderCoefficient hα A x₀ L.toContinuousLinearMap Q) 0 = 1 ∧
      ‖normalizedHolderCoefficient hα A x₀ L.toContinuousLinearMap Q‖ ≤
        ((m : ℝ)^2 * ((Real.sqrt ell)⁻¹)^2 * (1 + (Real.sqrt Λ)^α)) * N ∧
      (∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → ∀ x,
        nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value (normalizedHolderCoefficient hα A x₀ L.toContinuousLinearMap Q))
          (fun y => u (x₀ + L y)) x = nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u (x₀ + L x)) := by
  obtain ⟨L, P, Q, c, hc, hnormal, hP, hQ, hPQ, hQP, hQA, hLn, hLin, hQn⟩ :=
    exists_boundary_normalization_matrices (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) hA k hell hΛ hlower hupper
  refine ⟨L, Q, c, hc, hnormal, hLn, hLin, ?_, ?_, ?_⟩
  · simpa only [normalizedHolderCoefficient_value, map_zero, add_zero] using hQA
  · apply (norm_normalizedHolderCoefficient_le hα A x₀ L.toContinuousLinearMap Q).trans
    gcongr
  · intro u hu x
    have heq := nondivergence_conjugated_affine (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u hu P Q hPQ x₀ x
    have hLfun : (fun y => x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P y) = (fun y => x₀ + L y) := by
      rw [hP]
      rfl
    change nondivergenceOperator (fun y => Q * OAI.Analysis.Normed.Function.Holder.HolderMap.value A (x₀ + L y) * Q.transpose)
      (fun y => u (x₀ + L y)) x = _
    simpa only [hLfun, hP, ContinuousLinearEquiv.coe_coe, normalizedHolderCoefficient_value] using heq

end OAI.Analysis.PDE.Schauder
end
end WrapFile1442

noncomputable section WrapFile1445
noncomputable section
open Set Metric Matrix
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nondivergenceOperator_congr_at {m : ℕ}
    (A B : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x) (h : A x = B x) :
    nondivergenceOperator A u x = nondivergenceOperator B u x := by
  simp only [nondivergenceOperator, h]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure BoundaryFrozenData {m : ℕ} {α : ℝ}
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (x₀ : EuclideanSpace ℝ (Fin m)) (k : Fin m) (r P ell Λ : ℝ) where
  L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)
  B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α
  c : ℝ
  c_pos : 0 < c
  normal : ∀ x, L x k = c * x k
  norm_L : ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ
  norm_inv : ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹
  norm_B : ‖B‖ ≤ 1
  small_B : P * (m : ℝ) * m * ‖B‖ * (1 + (3 : ℝ)^α) ≤ 1 / 2
  support_B : ∀ x, x ∉ closedBall 0 2 → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0
  equation : ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u →
    ∀ x, ‖x‖ ≤ 1 →
      nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y)
        (fun y => u (x₀ + L (r • y))) x =
      r^2 * nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u (x₀ + L (r • x))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_boundary_frozen_data {m : ℕ} {α ell Λ N P ρ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hN : 0 ≤ N) (hP : 0 ≤ P) (hρ : 0 < ρ) :
    ∃ r > 0, r < ρ ∧
      ∀ (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α),
      ‖A‖ ≤ N → ∀ (x₀ : EuclideanSpace ℝ (Fin m)) (k : Fin m),
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀).PosDef →
      (∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖^2 ≤
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x)) →
      (∀ x : EuclideanSpace ℝ (Fin m),
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x) ≤ Λ * ‖x‖^2) →
      Nonempty (BoundaryFrozenData A x₀ k r P ell Λ) := by
  let N' := ((m : ℝ)^2 * ((Real.sqrt ell)⁻¹)^2 * (1 + (Real.sqrt Λ)^α)) * N
  have hN' : 0 ≤ N' := by dsimp only [N']; positivity
  obtain ⟨r, hr, hrρ, hfreeze⟩ := exists_uniform_absorbable_halfspace_freezing
    (m := m) hα hα1 hN' hP hρ
  refine ⟨r, hr, hrρ, ?_⟩
  intro A hAn x₀ k hA hlower hupper
  obtain ⟨L, Q, c, hc, hnormal, hLn, hLin, hzero, hnorm, heq⟩ :=
    exists_boundary_normalized_holder_field hα.le hell hΛ hN A hAn x₀ k hA hlower hupper
  let A' := normalizedHolderCoefficient hα.le A x₀ L.toContinuousLinearMap Q
  obtain ⟨B, hBn, hBsmall, hBval, hBs⟩ := hfreeze A' hnorm hzero
  refine ⟨⟨L, B, c, hc, hnormal, hLn, hLin, hBn, hBsmall, hBs, ?_⟩⟩
  intro u hu x hx
  let w := fun y => u (x₀ + L y)
  have hw : ContDiff ℝ 2 w := hu.comp (contDiff_const.add L.contDiff)
  have hd := nondivergence_dilate (OAI.Analysis.Normed.Function.Holder.HolderMap.value A') w hw 0 x r
  simp only [zero_add] at hd
  calc
    _ = nondivergenceOperator (fun y => OAI.Analysis.Normed.Function.Holder.HolderMap.value A' (r • y)) (fun y => w (r • y)) x :=
      nondivergenceOperator_congr_at _ _ _ x (hBval x hx)
    _ = r^2 * nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A') w (r • x) := hd
    _ = _ := by rw [heq u hu]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1445

noncomputable section WrapFile0661
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter MeasureTheory
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem regular_boundary_eventual_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r q : E → ℝ} {x : E} {B : ℝ}
    (hr : ContDiff ℝ 1 r) (hq : ContDiff ℝ 1 q)
    (hrne : fderiv ℝ r x ≠ 0) (hrx : r x = 0)
    (hz : ∀ᶠ y in 𝓝 x, r y = 0 → ‖q y‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ‖q y‖ ≤ B + C * ‖r y‖ := by
  let r' := fderiv ℝ r x
  let hsurj := OAI.Analysis.PDE.Dirichlet.real_linear_form_range_top r' hrne
  let φ := (hr.hasStrictFDerivAt (by norm_num) (x := x)).implicitFunctionDataOfComplemented
    r r' hsurj r'.ker_closedComplemented_of_finiteDimensional_range
  have hzero : ∀ᶠ y in 𝓝 φ.pt, φ.leftFun y = φ.leftFun φ.pt → ‖q y‖ ≤ B := by
    change ∀ᶠ y in 𝓝 x, r y = r x → ‖q y‖ ≤ B
    exact hz.mono (fun y hy hyr => hy (hyr.trans hrx))
  simpa only [φ, HasStrictFDerivAt.implicitFunctionDataOfComplemented, hrx, sub_zero]
    using implicit_boundary_local_bound φ (hq.hasStrictFDerivAt (by norm_num)) hzero

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_offset_local_bound
    {E : Type*} [TopologicalSpace E] {K : Set E} (hK : IsCompact K) {q r g : E → ℝ}
    (hlocal : ∀ x ∈ K, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ y in 𝓝 x, ‖q y‖ ≤ g y + C * ‖r y‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ‖q y‖ ≤ g y + C * ‖r y‖ := by
  classical
  choose C hC hloc using hlocal
  let U (x : E) (hx : x ∈ K) : Set E := {y | ‖q y‖ ≤ g y + C x hx * ‖r y‖}
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' U hloc
  refine ⟨∑ x ∈ t, C x x.property, Finset.sum_nonneg (fun x _ => hC x x.property), ?_⟩
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (ht hy)
  have hle : C x x.property ≤ ∑ z ∈ t, C z z.property :=
    Finset.single_le_sum (f := fun z : K => C z z.property) (fun z _ => hC z z.property) hx
  exact hxy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (norm_nonneg _)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localized_product_boundary_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : IsCompact K) {r q₀ q₁ v : E → ℝ}
    (hr : ContDiff ℝ 1 r) (hq₀ : ContDiff ℝ 1 q₀) (hq₁ : ContDiff ℝ 1 q₁)
    (hv : Continuous v) {ε : ℝ} (hε : 0 ≤ ε)
    (hloc : ∀ x ∈ K, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ (∀ᶠ y in 𝓝 x, r y = 0 → ‖q₀ y‖ ≤ ε) ∧
        (∀ᶠ y in 𝓝 x, r y = 0 → q₁ y = 0)) ∨
      (v =ᶠ[𝓝 x] (fun _ => 0)) ∧ (q₁ =ᶠ[𝓝 x] (fun _ => 0))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K,
      ‖v x * q₀ x + q₁ x‖ ≤ ε * ‖v x‖ + C * ‖r x‖ := by
  apply compact_offset_local_bound hK
  intro x hx
  by_cases hrx : r x = 0
  · rcases hloc x hx hrx with ⟨hreg, hzero, hone⟩ | ⟨hzero, hone⟩
    · obtain ⟨C₀, hC₀, hc₀⟩ := regular_boundary_eventual_bound hr hq₀ hreg hrx hzero
      have hone' : ∀ᶠ y in 𝓝 x, r y = 0 → ‖q₁ y‖ ≤ 0 := by
        filter_upwards [hone] with y hy hyr
        simp only [hy hyr, norm_zero, le_refl]
      obtain ⟨C₁, hC₁, hc₁⟩ := regular_boundary_eventual_bound hr hq₁ hreg hrx hone'
      have hV : ∀ᶠ y in 𝓝 x, ‖v y‖ < ‖v x‖ + 1 :=
        hv.norm.continuousAt.eventually (gt_mem_nhds (by linarith))
      refine ⟨C₀ * (‖v x‖ + 1) + C₁, by positivity, ?_⟩
      filter_upwards [hc₀, hc₁, hV] with y hy₀ hy₁ hyV
      calc
        ‖v y * q₀ y + q₁ y‖ ≤ ‖v y‖ * ‖q₀ y‖ + ‖q₁ y‖ := by
          simpa only [norm_mul] using norm_add_le (v y * q₀ y) (q₁ y)
        _ ≤ ‖v y‖ * (ε + C₀ * ‖r y‖) + (0 + C₁ * ‖r y‖) := add_le_add (mul_le_mul_of_nonneg_left hy₀ (norm_nonneg _)) hy₁
        _ ≤ _ := by
          nlinarith [mul_le_mul_of_nonneg_right hyV.le (mul_nonneg hC₀ (norm_nonneg (r y)))]
    · refine ⟨0, le_rfl, ?_⟩
      filter_upwards [hzero, hone] with y hyv hyq
      simp only [hyv, hyq, zero_mul, add_zero, norm_zero, mul_zero, le_refl]
  · obtain ⟨C, hC, hc⟩ := nonzero_local_bound hr.continuous
      ((hv.mul hq₀.continuous).add hq₁.continuous) hrx
    refine ⟨C, hC, hc.mono (fun y hy => ?_)⟩
    exact hy.trans (le_add_of_nonneg_left (mul_nonneg hε (norm_nonneg _)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weighted_small_divergence_of_normal_bound {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r v : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 1 r) (hv : Continuous v)
    {ε W C : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ k : ℕ, (∫ x in Icc a b, normalCutoffWeight (r x) k * ‖v x‖) ≤ W)
    (hbound : ∀ x ∈ Icc a b, ‖∑ i, fderiv ℝ r x (Pi.single i 1) * F i x‖ ≤
      ε * ‖v x‖ + C * ‖r x‖)
    (hface : CompatibleBoxFaces a b r F) :
    ‖∫ x in (Icc a b) ∩ {x | r x < 0}, ∑ i, fderiv ℝ (F i) x (Pi.single i 1)‖ ≤ ε * W := by
  let q := fun x => ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x
  let divF := fun x => ∑ i, fderiv ℝ (F i) x (Pi.single i 1)
  have hdc : Continuous divF := continuous_finsetSum _
    (fun i _ => continuous_directional (hF i) (Pi.single i 1))
  have ht := integral_boundaryCutoff_inter_tendsto (μ := volume) (K := Icc a b)
    hr.continuous hdc hdc.integrableOn_Icc
  have hnorm : Tendsto (fun k : ℕ => ‖∫ x in Icc a b, normalCutoffWeight (r x) k * q x‖)
      atTop (𝓝 ‖∫ x in (Icc a b) ∩ {x | r x < 0}, divF x‖) := by
    simpa only [divF, cutoff_divergence_formula a b hab F hF hr hface] using ht.norm
  have hres := integral_transitionSlope_tendsto_zero (μ := volume) (S := Icc a b)
    hr.continuous (continuous_const : Continuous (fun _ : Fin (m + 1) → ℝ => C)).integrableOn_Icc
  have hright : Tendsto (fun k : ℕ => ε * W +
      ∫ x in Icc a b, transitionSlope (-((k : ℝ) + 1) * r x) * C)
      atTop (𝓝 (ε * W)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hres
  exact le_of_tendsto_of_tendsto' hnorm hright
    (fun k => normalCutoffWeight_weighted_flux_bound a b hr.continuous hv hε hbound hW k)

end OAI.Analysis.PDE.Green
end
end WrapFile0661

noncomputable section WrapFile0663
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter MeasureTheory

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coordinate_weighted_divergence_of_normal_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] {m : ℕ}
    (e : E ≃L[ℝ] (Fin (m + 1) → ℝ)) (he : MeasurePreserving e)
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → E → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r v : E → ℝ} (hr : ContDiff ℝ 1 r) (hv : Continuous v)
    {ε W C : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ k : ℕ, (∫ x in e ⁻¹' Icc a b, normalCutoffWeight (r x) k * ‖v x‖) ≤ W)
    (hbound : ∀ x ∈ e ⁻¹' Icc a b,
      ‖∑ i, fderiv ℝ r x (e.symm (Pi.single i 1)) * F i x‖ ≤ ε * ‖v x‖ + C * ‖r x‖)
    (hface : CompatibleBoxFaces a b (fun y => r (e.symm y)) (fun i y => F i (e.symm y))) :
    ‖∫ x in (e ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (e.symm (Pi.single i 1))‖ ≤ ε * W := by
  have hc : ContDiff ℝ 1 (fun y => r (e.symm y)) := hr.comp e.symm.contDiff
  have hfc : ∀ i, ContDiff ℝ 1 (fun y => F i (e.symm y)) :=
    fun i => (hF i).comp e.symm.contDiff
  have hdr (y w : Fin (m + 1) → ℝ) :
      fderiv ℝ (fun z => r (e.symm z)) y w = fderiv ℝ r (e.symm y) (e.symm w) := by
    simpa only using! fderiv_comp_linear_apply e.symm.toContinuousLinearMap hr y w
  have hdf (i) (y w : Fin (m + 1) → ℝ) :
      fderiv ℝ (fun z => F i (e.symm z)) y w = fderiv ℝ (F i) (e.symm y) (e.symm w) := by
    simpa only using! fderiv_comp_linear_apply e.symm.toContinuousLinearMap (hF i) y w
  have hweight (k : ℕ) : (∫ y in Icc a b,
      normalCutoffWeight (r (e.symm y)) k * ‖v (e.symm y)‖) ≤ W := by
    have hm := he.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
      (fun y => normalCutoffWeight (r (e.symm y)) k * ‖v (e.symm y)‖) (Icc a b)
    rw [← hm]
    simpa only [e.symm_apply_apply] using hW k
  have hbound' (y : Fin (m + 1) → ℝ) (hy : y ∈ Icc a b) :
      ‖∑ i, fderiv ℝ (fun z => r (e.symm z)) y (Pi.single i 1) * F i (e.symm y)‖ ≤
        ε * ‖v (e.symm y)‖ + C * ‖r (e.symm y)‖ := by
    simpa only [hdr] using hbound (e.symm y) (by simpa using hy)
  have hz := weighted_small_divergence_of_normal_bound a b hab
    (fun i y => F i (e.symm y)) hfc hc (hv.comp e.symm.continuous) hε hweight hbound' hface
  simp_rw [hdf] at hz
  have hm := he.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun y => ∑ i, fderiv ℝ (F i) (e.symm y) (e.symm (Pi.single i 1)))
    (Icc a b ∩ {y | r (e.symm y) < 0})
  have hEq : (∫ x in (e ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (e.symm (Pi.single i 1))) =
      ∫ y in Icc a b ∩ {y | r (e.symm y) < 0},
        ∑ i, fderiv ℝ (F i) (e.symm y) (e.symm (Pi.single i 1)) := by
    simpa only [Set.preimage_inter, Set.preimage_ofPred_eq, e.symm_apply_apply] using hm
  rw [hEq]
  exact hz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem euclidean_weighted_divergence_of_normal_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : ι → EuclideanSpace ℝ ι → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r v : EuclideanSpace ℝ ι → ℝ} (hr : ContDiff ℝ 1 r) (hv : Continuous v)
    {ε W C : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ k : ℕ, (∫ x in euclideanCoordinates c ⁻¹' Icc a b,
      normalCutoffWeight (r x) k * ‖v x‖) ≤ W)
    (hbound : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b,
      ‖∑ i, fderiv ℝ r x (EuclideanSpace.single i 1) * F i x‖ ≤ ε * ‖v x‖ + C * ‖r x‖)
    (hface : CompatibleCellFaces c a b r F) :
    ‖∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1)‖ ≤ ε * W := by
  have hbound' (x : EuclideanSpace ℝ ι) (hx : x ∈ euclideanCoordinates c ⁻¹' Icc a b) :
      ‖∑ i, fderiv ℝ r x ((euclideanCoordinates c).symm (Pi.single i 1)) * F (c.symm i) x‖ ≤
        ε * ‖v x‖ + C * ‖r x‖ := by
    simp only [euclideanCoordinates_symm_single]
    rw [c.symm.sum_comp (fun j => fderiv ℝ r x (EuclideanSpace.single j 1) * F j x)]
    exact hbound x hx
  have hz := coordinate_weighted_divergence_of_normal_bound (euclideanCoordinates c)
    (measurePreserving_euclideanCoordinates c) a b hab (fun i => F (c.symm i))
    (fun i => hF (c.symm i)) hr hv hε hW hbound' hface
  have hsum (x : EuclideanSpace ℝ ι) :=
    c.symm.sum_comp (fun j => fderiv ℝ (F j) x (EuclideanSpace.single j 1))
  simpa only [euclideanCoordinates_symm_single, hsum] using hz

end OAI.Analysis.PDE.Green
end
end WrapFile0663

noncomputable section WrapFile0665
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter MeasureTheory
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realFlux_divergence_at
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (d : I → E) (K : I → I → E → ℝ) {v : E → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j)) (hv : ContDiff ℝ 2 v) (x : E)
    (hdiv : ∀ j, ∑ i, fderiv ℝ (K i j) x (d i) = 0) :
    (∑ i, fderiv ℝ (realFlux d K v i) x (d i)) =
      ∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x (d i) (d j) := by
  simp_rw [fderiv_realFlux d K hK hv, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => fderiv ℝ (K i j) x (d i) * fderiv ℝ v x (d j))]
  simp only [← Finset.sum_mul, hdiv, zero_mul, Finset.sum_const_zero, zero_add]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem real_operator_second_green_localized_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (K : ι → ι → EuclideanSpace ℝ ι → ℝ) {r u v : EuclideanSpace ℝ ι → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hKs : ∀ i j x, K i j x = K j i x)
    (hdiv : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      (∀ j, ∑ i, fderiv ℝ (K i j) x (EuclideanSpace.single i 1) = 0) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    {ε W : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ k : ℕ, (∫ x in euclideanCoordinates c ⁻¹' Icc a b,
      normalCutoffWeight (r x) k * ‖v x‖) ≤ W)
    (hboundary : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖normalRealFlux (fun i => EuclideanSpace.single i 1) K r u y‖ ≤ ε) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    (hface : CompatibleCellFaces c a b r
      (secondGreenFlux (fun i => EuclideanSpace.single i 1) K u v)) :
    ‖(∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, u x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) -
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, v x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))‖ ≤ ε * W := by
  let d : ι → EuclideanSpace ℝ ι := fun i => EuclideanSpace.single i 1
  have hq₀ : ContDiff ℝ 1 (fun x => -normalRealFlux d K r u x) :=
    (contDiff_normalRealFlux d K hK hr hu).neg
  have hq₁ : ContDiff ℝ 1 (fun x => u x * normalRealFlux d K r v x) :=
    (hu.of_le (by norm_num)).mul (contDiff_normalRealFlux d K hK hr hv)
  have hloc : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧
        (∀ᶠ y in 𝓝 x, r y = 0 → ‖-normalRealFlux d K r u y‖ ≤ ε) ∧
        (∀ᶠ y in 𝓝 x, r y = 0 → u y * normalRealFlux d K r v y = 0)) ∨
      (v =ᶠ[𝓝 x] (fun _ => 0)) ∧
      ((fun y => u y * normalRealFlux d K r v y) =ᶠ[𝓝 x] (fun _ => 0)) := by
    intro x hx hrx
    rcases hboundary x hx hrx with ⟨hreg, hlocal⟩ | hz
    · refine Or.inl ⟨hreg, ?_, ?_⟩
      · filter_upwards [hlocal] with y hy hyr
        simpa only [norm_neg] using (hy hyr).2
      · filter_upwards [hlocal] with y hy hyr
        simp only [(hy hyr).1, zero_mul]
    · refine Or.inr ⟨hz, ?_⟩
      filter_upwards [hz, secondGreenFlux_eventually_zero d K u v x hz] with y hyv hyF
      have hh := secondGreenFlux_normal_decomposition d K r u v y
      simp only [hyF, mul_zero, Finset.sum_const_zero, hyv, zero_mul, zero_add] at hh
      exact hh.symm
  have hcompact : IsCompact (euclideanCoordinates c ⁻¹' Icc a b) :=
    (euclideanCoordinates c).toHomeomorph.isCompact_preimage.mpr isCompact_Icc
  obtain ⟨C, hC, hbound⟩ := localized_product_boundary_bound hcompact
    (hr.of_le (by norm_num)) hq₀ hq₁ hv.continuous hε hloc
  have he := euclidean_weighted_divergence_of_normal_bound c a b hab
    (secondGreenFlux d K u v) (contDiff_secondGreenFlux d K hK hu hv)
    (hr.of_le (by norm_num)) hv.continuous hε hW
    (fun x hx => by
      rw [secondGreenFlux_normal_decomposition]
      exact hbound x hx) hface
  have hb := (isBounded_euclidean_cell c a b).subset
    (inter_subset_left : ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) ⊆ _)
  have hvi : IntegrableOn (fun x => u x * ∑ i, fderiv ℝ (realFlux d K v i) x (d i))
      ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hu.continuous.mul
      (continuous_finsetSum _ (fun i _ => continuous_directional (contDiff_realFlux d K hK hv i) (d i))))
  have hui : IntegrableOn (fun x => v x * ∑ i, fderiv ℝ (realFlux d K u i) x (d i))
      ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hv.continuous.mul
      (continuous_finsetSum _ (fun i _ => continuous_directional (contDiff_realFlux d K hK hu i) (d i))))
  change ‖∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
    ∑ i, fderiv ℝ (secondGreenFlux d K u v i) x (d i)‖ ≤ ε * W at he
  simp_rw [secondGreenFlux_divergence d K hK hu hv hKs] at he
  rw [integral_sub hvi hui] at he
  have hS : MeasurableSet ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) :=
    (isClosed_Icc.preimage (euclideanCoordinates c).continuous).measurableSet.inter
      (isOpen_lt hr.continuous continuous_const).measurableSet
  have hvEq : (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      u x * ∑ i, fderiv ℝ (realFlux d K v i) x (d i)) =
      ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
        u x * ∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x (d i) (d j) := by
    apply setIntegral_congr_fun hS
    intro x hx
    rcases hdiv x hx with hd | hz
    · exact congrArg (fun t : ℝ => u x * t) (realFlux_divergence_at d K hK hv x hd)
    · have hfirst : fderiv ℝ v x = 0 := by simpa using hz.fderiv_eq (𝕜 := ℝ)
      have hsecond : fderiv ℝ (fderiv ℝ v) x = 0 := by
        simpa using (hz.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
      simp [fderiv_realFlux d K hK hv, hfirst, hsecond]
  have huEq : (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      v x * ∑ i, fderiv ℝ (realFlux d K u i) x (d i)) =
      ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
        v x * ∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ u) x (d i) (d j) := by
    apply setIntegral_congr_fun hS
    intro x hx
    rcases hdiv x hx with hd | hz
    · exact congrArg (fun t : ℝ => v x * t) (realFlux_divergence_at d K hK hu x hd)
    · simp only [hz.eq_of_nhds, zero_mul]
  rw [hvEq, huEq] at he
  exact he

end OAI.Analysis.PDE.Green
end
end WrapFile0665

noncomputable section WrapFile0667
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternion_current_second_green_localized_bound {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    {r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hdiv : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      (∀ j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    {ε G W : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hW : ∀ k : ℕ, (∫ x in euclideanCoordinates c ⁻¹' Icc a b,
      normalCutoffWeight (r x) k * ‖v x‖) ≤ W)
    (hboundary : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r y) ᵥ* A y‖ ≤ ε ∧ ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u y‖ ≤ G) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    (hface : CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u v)) :
    ‖(∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      u x * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) -
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      v x * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)‖ ≤ (n : ℝ) * ε * G * W := by
  have hK (p q : Fin n × Fin s) :
      ContDiff ℝ 1 (fun x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) :=
    (realCoefficientCLM e p q).contDiff.comp hA
  have hKs (p q : Fin n × Fin s) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q = OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) q p :=
    (congrFun (congrFun (OAI.Analysis.Calculus.Quaternion.realCoefficients_isSymm e (A x) (hAh x)) p) q).symm
  have hd : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      (∀ q, (∑ p, fderiv ℝ (fun y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0) ∨
      v =ᶠ[𝓝 x] (fun _ => 0) := by
    intro x hx
    rcases hdiv x hx with h | h
    · apply Or.inl
      intro q
      simp_rw [fderiv_realCoefficient e _ _ (hA.differentiable (by norm_num) x)]
      exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero e _ h q
    · exact Or.inr h
  have hlocal : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖normalRealFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) r u y‖ ≤
          (n : ℝ) * ε * G) ∨ v =ᶠ[𝓝 x] (fun _ => 0) := by
    intro x hx hrx
    rcases hboundary x hx hrx with ⟨hreg, hlocal⟩ | hz
    · refine Or.inl ⟨hreg, ?_⟩
      filter_upwards [hlocal] with y hy hyr
      exact ⟨(hy hyr).1, normalRealFlux_bound e A r u y (hy hyr).2.1 (hy hyr).2.2⟩
    · exact Or.inr hz
  have h := real_operator_second_green_localized_bound c a b hab
    (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hr hKs hd
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hε) hG) hW hlocal hface
  have hform (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (hf : ContDiff ℝ 2 f) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian f x p q :=
    realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian f x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hf.contDiffAt)
  simpa only [hform u hu, hform v hv, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.PDE.Dirichlet.coordinateVector] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem current_time_test_localized_bound {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (c : (Fin (n + 1) × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    {r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hdiv : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      (∀ j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0) ∨
      (fun y => η (timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hu : ContDiff ℝ 2 u) (hη : ContDiff ℝ 2 η) (hr : ContDiff ℝ 2 r)
    {ε G W : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hW : ∀ k : ℕ, (∫ x in euclideanCoordinates c ⁻¹' Icc a b,
      normalCutoffWeight (r x) k * ‖η (timeProjection n s x)‖) ≤ W)
    (hboundary : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r y) ᵥ* A y‖ ≤ ε ∧ ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u y‖ ≤ G) ∨
      (fun y => η (timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hface : CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u (fun x => η (timeProjection n s x)))) :
    ‖(∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      Laplacian.laplacian η (timeProjection n s x) * (u x * (A x 0 0).re)) -
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      η (timeProjection n s x) * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)‖ ≤
        (n + 1 : ℕ) * ε * G * W := by
  have h := quaternion_current_second_green_localized_bound e c a b hab hA hAh hdiv hu
    (hη.comp (timeProjection n s).contDiff) hr hε hG hW hboundary hface
  have hid (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
      u x * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => η (timeProjection n s y)) x) =
        Laplacian.laplacian η (timeProjection n s x) * (u x * (A x 0 0).re) := by
    rw [realTrace_mul_time_test e he hη]
    ring
  simpa only [Function.comp_def, hid] using h

end OAI.Analysis.PDE.Green
end
end WrapFile0667

noncomputable section WrapFile0710
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_linear_image {m : ℕ}
    (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ)) {S : Set (Fin m → ℝ)}
    (hS : MeasurableSet S) (f : (Fin m → ℝ) → ℝ) :
    (∫ x in L '' S, f x) = |L.toLinearEquiv.toLinearMap.det| * ∫ y in S, f (L y) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    (f := fun x => L x) (f' := fun _ => L.toContinuousLinearMap) (s := S) hS
    (fun x hx => L.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt)
    L.injective.injOn f
  rw [h]
  simp only [smul_eq_mul, integral_const_mul]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weighted_parallelepiped_divergence_bound {m : ℕ}
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)) (hF : ContDiff ℝ 1 F)
    {r v : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 1 r) (hv : Continuous v)
    {ε W C : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ k : ℕ, (∫ x in Icc a b, OAI.Analysis.PDE.Green.normalCutoffWeight (r (L x)) k * ‖v (L x)‖) ≤ W)
    (hbound : ∀ x ∈ L '' Icc a b, ‖fderiv ℝ r x (F x)‖ ≤ ε * ‖v x‖ + C * ‖r x‖)
    (hface : OAI.Analysis.PDE.Green.CompatibleBoxFaces a b (r ∘ L) (fun i x => linearPiola L F x i)) :
    ‖∫ x in L '' Icc a b ∩ {x | r x < 0}, coordinateDivergence F x‖ ≤
      |L.toLinearEquiv.toLinearMap.det| * (ε * W) := by
  let G := linearPiola L F
  have hG := contDiff_linearPiola L hF
  have hG' (i) : ContDiff ℝ 1 (fun x => G x i) :=
    (ContinuousLinearMap.proj i : (Fin (m + 1) → ℝ) →L[ℝ] ℝ).contDiff.comp hG
  have hbound' (x : Fin (m + 1) → ℝ) (hx : x ∈ Icc a b) :
      ‖∑ i, fderiv ℝ (r ∘ L) x (Pi.single i 1) * G x i‖ ≤
        ε * ‖v (L x)‖ + C * ‖r (L x)‖ := by
    rw [sum_fderiv_coordinate_mul]
    rw [fderiv_linearPiola_normal L F (hr.differentiable (by norm_num) _)]
    exact hbound _ (mem_image_of_mem L hx)
  have hz := OAI.Analysis.PDE.Green.weighted_small_divergence_of_normal_bound a b hab
    (fun i x => G x i) hG' (hr.comp L.contDiff) (hv.comp L.continuous) hε hW hbound' hface
  have hd (x : Fin (m + 1) → ℝ) :
      (∑ i, fderiv ℝ (fun y => G y i) x (Pi.single i 1)) = coordinateDivergence F (L x) := by
    rw [← coordinateDivergence_eq_components (hG.differentiable (by norm_num) x)]
    exact coordinateDivergence_linearPiola L (hF.differentiable (by norm_num) _)
  simp_rw [hd] at hz
  have hset : L '' (Icc a b ∩ {x | r (L x) < 0}) = L '' Icc a b ∩ {x | r x < 0} := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hrx⟩, rfl⟩
      exact ⟨mem_image_of_mem L hx, hrx⟩
    · rintro ⟨⟨x, hx, rfl⟩, hrx⟩
      exact ⟨x, ⟨hx, hrx⟩, rfl⟩
  have hS : MeasurableSet (Icc a b ∩ {x | r (L x) < 0}) :=
    measurableSet_Icc.inter ((isOpen_lt (hr.continuous.comp L.continuous) continuous_const).measurableSet)
  have hJ := integral_linear_image L hS (coordinateDivergence F)
  rw [← hset, hJ]
  rw [norm_mul, Real.norm_eq_abs, abs_abs]
  exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weighted_euclidean_lattice_divergence_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : ι → EuclideanSpace ℝ ι → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r v : EuclideanSpace ℝ ι → ℝ} (hr : ContDiff ℝ 1 r) (hv : Continuous v)
    {ε W C : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ k : ℕ, (∫ x in Icc a b,
      OAI.Analysis.PDE.Green.normalCutoffWeight (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x))) k *
        ‖v ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x))‖) ≤ W)
    (hbound : ∀ x ∈ euclideanLatticeCell c L a b,
      ‖∑ i, fderiv ℝ r x (EuclideanSpace.single i 1) * F i x‖ ≤ ε * ‖v x‖ + C * ‖r x‖)
    (hface : CompatibleLatticeFaces c L a b r F) :
    ‖∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1)‖ ≤
        |L.toLinearEquiv.toLinearMap.det| * (ε * W) := by
  let e := OAI.Analysis.PDE.Green.euclideanCoordinates c
  let G := latticeCoordinateField c F
  have hG : ContDiff ℝ 1 G := contDiff_pi.mpr (fun i => (hF (c.symm i)).comp e.symm.contDiff)
  have hdr (y w : Fin (m + 1) → ℝ) :
      fderiv ℝ (r ∘ e.symm) y w = fderiv ℝ r (e.symm y) (e.symm w) :=
    OAI.Analysis.PDE.Green.fderiv_comp_linear_apply e.symm.toContinuousLinearMap hr y w
  have hs (i) : e.symm (Pi.single i 1) = EuclideanSpace.single (c.symm i) 1 :=
    OAI.Analysis.PDE.Green.euclideanCoordinates_symm_single c i
  have hb (y : Fin (m + 1) → ℝ) (hy : y ∈ L '' Icc a b) :
      ‖fderiv ℝ (r ∘ e.symm) y (G y)‖ ≤ ε * ‖v (e.symm y)‖ + C * ‖r (e.symm y)‖ := by
    rw [← sum_fderiv_coordinate_mul]
    simp_rw [hdr, hs]
    change ‖∑ i, fderiv ℝ r (e.symm y) (EuclideanSpace.single (c.symm i) 1) *
      F (c.symm i) (e.symm y)‖ ≤ _
    rw [c.symm.sum_comp (fun i => fderiv ℝ r (e.symm y) (EuclideanSpace.single i 1) * F i (e.symm y))]
    exact hbound _ (by simpa [euclideanLatticeCell, e] using hy)
  have hz := weighted_parallelepiped_divergence_bound L a b hab G hG
    (hr.comp e.symm.contDiff) (hv.comp e.symm.continuous) hε hW hb hface
  have hd (y : Fin (m + 1) → ℝ) : coordinateDivergence G y =
      ∑ i, fderiv ℝ (F i) (e.symm y) (EuclideanSpace.single i 1) := by
    rw [coordinateDivergence_eq_components (hG.differentiable (by norm_num) y)]
    have hi (i : Fin (m + 1)) : fderiv ℝ (fun z => G z i) y (Pi.single i 1) =
        fderiv ℝ (F (c.symm i)) (e.symm y) (EuclideanSpace.single (c.symm i) 1) := by
      have heq : fderiv ℝ (fun z => F (c.symm i) (e.symm z)) y (Pi.single i 1) =
          fderiv ℝ (F (c.symm i)) (e.symm y) (e.symm (Pi.single i 1)) :=
        OAI.Analysis.PDE.Green.fderiv_comp_linear_apply e.symm.toContinuousLinearMap (hF (c.symm i)) y _
      exact heq.trans (congrArg (fderiv ℝ (F (c.symm i)) (e.symm y)) (hs i))
    simp_rw [hi]
    exact c.symm.sum_comp (fun i => fderiv ℝ (F i) (e.symm y) (EuclideanSpace.single i 1))
  simp_rw [hd] at hz
  have hme : MeasurePreserving e := OAI.Analysis.PDE.Green.measurePreserving_euclideanCoordinates c
  have hm := hme.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun y => ∑ i, fderiv ℝ (F i) (e.symm y) (EuclideanSpace.single i 1))
    (L '' Icc a b ∩ {y | r (e.symm y) < 0})
  have hEq : (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1)) =
      ∫ y in L '' Icc a b ∩ {y | r (e.symm y) < 0},
        ∑ i, fderiv ℝ (F i) (e.symm y) (EuclideanSpace.single i 1) := by
    simpa only [euclideanLatticeCell, Set.preimage_inter, Set.preimage_ofPred_eq, e.symm_apply_apply] using hm
  rw [hEq]
  exact hz

end OAI.Analysis.PDE.Concentration
end
end WrapFile0710

noncomputable section WrapFile0713
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter MeasureTheory OAI.Analysis.PDE.Green
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_divergence_euclidean_lattice_localized
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : ι → EuclideanSpace ℝ ι → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : EuclideanSpace ℝ ι → ℝ} (hr : ContDiff ℝ 2 r)
    (hreg : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ ∀ᶠ y in 𝓝 x, ∀ i, F i y = 0)
    (hzero : ∀ x, r x = 0 →
      ∑ i, fderiv ℝ r x (EuclideanSpace.single i 1) * F i x = 0)
    (hface : CompatibleLatticeFaces c L a b r F) :
    (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1)) = 0 := by
  let q := fun x => ∑ i, fderiv ℝ r x (EuclideanSpace.single i 1) * F i x
  have hq : ContDiff ℝ 1 q := ContDiff.sum (fun i _ =>
    ((hr.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).mul (hF i))
  have hregq : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ q =ᶠ[𝓝 x] (fun _ => 0) := by
    intro x hx hz
    rcases hreg x hx hz with h | h
    · exact Or.inl h
    · apply Or.inr
      filter_upwards [h] with y hy
      simp only [q, hy, mul_zero, Finset.sum_const_zero]
  have hcompact : IsCompact (euclideanLatticeCell c L a b) :=
    (OAI.Analysis.PDE.Green.euclideanCoordinates c).toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.image L.continuous)
  obtain ⟨C, hC0, hC⟩ := OAI.Analysis.PDE.Green.regular_or_locally_zero_compact_bound hcompact
    (hr.of_le (by norm_num)) hq hregq hzero
  have hh := weighted_euclidean_lattice_divergence_bound c L a b hab F hF
    (hr.of_le (by norm_num)) (continuous_const : Continuous (fun _ : EuclideanSpace ℝ ι => (0 : ℝ)))
    (ε := 0) (W := 0) (C := C) le_rfl (by intro k; simp)
    (by intro x hx; simpa only [norm_zero, mul_zero, zero_add] using hC x hx) hface
  apply norm_le_zero_iff.mp
  simpa only [zero_mul, mul_zero] using hh

end OAI.Analysis.PDE.Concentration
end
end WrapFile0713

noncomputable section WrapFile0975
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {P E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_parametric_invFun
    (F : P × E → E) {a : P} {y : E} {q : ℕ∞ω} (hq : q ≠ 0)
    (hbij : ∀ᶠ t in 𝓝 a, Function.Bijective (fun x ↦ F (t, x)))
    (hF : ContDiffAt ℝ q F (a, Function.invFun (fun x ↦ F (a, x)) y))
    (hD : (fderiv ℝ (fun x ↦ F (a, x))
      (Function.invFun (fun x ↦ F (a, x)) y)).IsInvertible) :
    ContDiffAt ℝ q (fun ty : P × E ↦ Function.invFun (fun x ↦ F (ty.1, x)) ty.2) (a, y) := by
  let x := Function.invFun (fun x ↦ F (a, x)) y
  have hx : F (a, x) = y := Function.invFun_eq ((hbij.self_of_nhds).surjective y)
  let Q : (P × E) × E → E := fun p ↦ F (p.1.1, p.2) - p.1.2
  have hQ : ContDiffAt ℝ q Q ((a, y), x) :=
    (hF.comp ((a, y), x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  have hdQ : DifferentiableAt ℝ Q ((a, y), x) := hQ.differentiableAt hq
  have hslice : DifferentiableAt ℝ (fun z ↦ F (a, z)) x :=
    (hF.comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt hq
  have hpart : ((fderiv ℝ Q ((a, y), x)).comp
      (ContinuousLinearMap.inr ℝ (P × E) E)) = fderiv ℝ (fun z ↦ F (a, z)) x := by
    have hi : HasFDerivAt (fun z : E ↦ ((a, y), z))
        (ContinuousLinearMap.inr ℝ (P × E) E) x := by
      change HasFDerivAt (fun z : E ↦ ((a, y), z))
        ((0 : E →L[ℝ] P × E).prod (ContinuousLinearMap.id ℝ E)) x
      simpa only [id_eq] using
        (hasFDerivAt_const (a, y) x).prodMk (hasFDerivAt_id x)
    exact ((hdQ.hasFDerivAt.comp x hi).fderiv).symm.trans (hslice.hasFDerivAt.sub_const y).fderiv
  apply contDiffAt_of_implicit_global_uniqueness Q hQ hq (hpart ▸ hD) _
    (S := univ) univ_mem
  have ht : ∀ᶠ p : P × E in 𝓝 (a, y), Function.Bijective (fun z ↦ F (p.1, z)) :=
    (continuous_fst.tendsto (a, y)).eventually hbij
  filter_upwards [ht] with p hp z hz heq
  have he : F (p.1, z) = p.2 := by
    change F (p.1, z) - p.2 = F (a, x) - y at heq
    rw [hx, sub_self] at heq
    exact sub_eq_zero.mp heq
  exact hp.injective (he.trans (Function.invFun_eq (hp.surjective p.2)).symm)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0975
