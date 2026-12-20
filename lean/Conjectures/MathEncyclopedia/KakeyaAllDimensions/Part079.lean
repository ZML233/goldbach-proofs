import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part053
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part068
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part070
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part071
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part072
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part073
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part075

noncomputable section WrapFile0560
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialPiCoordinates (d : ℕ) : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] (Fin (d + 1) → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).trans
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (d + 1) => ℝ) (finSuccEquiv d).symm)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem spatialPiCoordinates_apply {d : ℕ} (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (i : Fin (d + 1)) :
    spatialPiCoordinates d y i = y (finSuccEquiv d i) := by
  simp [spatialPiCoordinates, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialFramePi {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ) :=
  (spatialPiCoordinates d).symm.trans (R.trans (spatialPiCoordinates d))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem spatialFramePi_apply {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (y : OAI.Analysis.Calculus.Current.SpatialSpace d) : spatialFramePi R (spatialPiCoordinates d y) = spatialPiCoordinates d (R y) := by
  simp [spatialFramePi]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalLatticeEquiv_timeProjection {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 (physicalLatticeEquiv L x) = OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x := by
  ext ⟨i, α⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change physicalLatticeEquiv L x (0, α) = x (0, α)
  rw [physicalLatticeEquiv_apply]
  by_cases hα : α = 0
  · subst α
    exact spatialRealChange_time L _
  · exact spatialRealChange_other L _ _ _ hα

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalCellLatticeMap {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
  (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm.trans
    ((physicalLatticeEquiv (sideHundredLattice (spatialFramePi R))).trans (OAI.Analysis.PDE.Green.euclideanCoordinates c))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem physicalCellLatticeMap_apply {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (x : Fin (m + 1) → ℝ) :
    (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (physicalCellLatticeMap c R x) =
      physicalLatticeEquiv (sideHundredLattice (spatialFramePi R)) ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm x) := by
  simp [physicalCellLatticeMap]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalCellLatticeMap_fullProjection {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (x : Fin (m + 1) → ℝ) :
    OAI.Analysis.PDE.Green.fullPhysicalProjection d ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (physicalCellLatticeMap c R x)) =
      OAI.Analysis.PDE.Green.fullPhysicalProjection d ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm x) := by
  rw [physicalCellLatticeMap_apply, fullPhysicalProjection_latticeEquiv]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalCellLatticeMap_timeProjection {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (x : Fin (m + 1) → ℝ) :
    OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (physicalCellLatticeMap c R x)) =
      OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm x) := by
  rw [physicalCellLatticeMap_apply, physicalLatticeEquiv_timeProjection]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalCellLatticeMap_cutoff_weight {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (r : (ℂ × (Option (Fin d) → ℂ)) → ℝ)
    (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ) (k : ℕ) (x : Fin (m + 1) → ℝ) :
    OAI.Analysis.PDE.Green.normalCutoffWeight (r (OAI.Analysis.PDE.Green.fullPhysicalProjection d
      ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (physicalCellLatticeMap c R x)))) k *
        ‖η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (physicalCellLatticeMap c R x)))‖ =
    OAI.Analysis.PDE.Green.normalCutoffWeight (r (OAI.Analysis.PDE.Green.fullPhysicalProjection d ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm x))) k *
        ‖η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm x))‖ := by
  rw [physicalCellLatticeMap_fullProjection, physicalCellLatticeMap_timeProjection]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0560

noncomputable section WrapFile0566
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberEmbedding_timeSpace {n s : ℕ} (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
    OAI.Analysis.PDE.Green.fiberEmbedding n s (OAI.Analysis.PDE.Green.timeProjection n s x) (OAI.Analysis.PDE.Green.timeSpaceEquiv n s x).2 = x := by
  rw [← OAI.Analysis.PDE.Green.timeSpaceEquiv_fst, ← OAI.Analysis.PDE.Green.timeSpaceEquiv_symm_apply]
  exact (OAI.Analysis.PDE.Green.timeSpaceEquiv n s).symm_apply_apply x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiber_image_congr {n s : ℕ}
    (L : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s ≃L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)
    (hL : ∀ x, OAI.Analysis.PDE.Green.timeProjection n s (L x) = OAI.Analysis.PDE.Green.timeProjection n s x)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) {S T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)}
    (hST : (OAI.Analysis.PDE.Green.fiberEmbedding n s z) ⁻¹' S = (OAI.Analysis.PDE.Green.fiberEmbedding n s z) ⁻¹' T) :
    (OAI.Analysis.PDE.Green.fiberEmbedding n s z) ⁻¹' (L '' S) = (OAI.Analysis.PDE.Green.fiberEmbedding n s z) ⁻¹' (L '' T) := by
  have hm (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) (hx : OAI.Analysis.PDE.Green.timeProjection n s x = z) :
      x ∈ S ↔ x ∈ T := by
    have hh := Set.ext_iff.mp hST (OAI.Analysis.PDE.Green.timeSpaceEquiv n s x).2
    simpa only [Set.mem_preimage, ← hx, fiberEmbedding_timeSpace] using hh
  ext y
  have ht : OAI.Analysis.PDE.Green.timeProjection n s (L.symm (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)) = z := by
    rw [← hL, ContinuousLinearEquiv.apply_symm_apply, OAI.Analysis.PDE.Green.timeProjection_fiberEmbedding]
  have him (V : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)) :
      OAI.Analysis.PDE.Green.fiberEmbedding n s z y ∈ L '' V ↔ L.symm (OAI.Analysis.PDE.Green.fiberEmbedding n s z y) ∈ V := by
    constructor
    · rintro ⟨x, hx, heq⟩
      rw [← heq, ContinuousLinearEquiv.symm_apply_apply]
      exact hx
    · intro hx
      exact ⟨_, hx, L.apply_symm_apply _⟩
  exact (him S).trans ((hm _ ht).trans (him T).symm)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalLatticeEnergyCell {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) :
    Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :=
  physicalLatticeEquiv (sideHundredLattice (spatialFramePi R)) '' OAI.Analysis.PDE.Green.physicalEnergyCell d a

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalLattice_sublevel_image {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (lo hi : Fin (m + 1) → ℝ)
    (r : (ℂ × (Option (Fin d) → ℂ)) → ℝ) :
    euclideanLatticeCell c (physicalCellLatticeMap c R) lo hi ∩
        {x | r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x) < 0} =
      physicalLatticeEquiv (sideHundredLattice (spatialFramePi R)) ''
        ((OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc lo hi) ∩ {x | r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x) < 0}) := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, heq⟩, hr⟩
    refine ⟨(OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y, ⟨?_, ?_⟩, ?_⟩
    · simpa only [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hy
    · have hx : physicalLatticeEquiv (sideHundredLattice (spatialFramePi R))
          ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y) = x := by
        rw [← physicalCellLatticeMap_apply, heq, ContinuousLinearEquiv.symm_apply_apply]
      change r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x) < 0 at hr
      rw [← hx, fullPhysicalProjection_latticeEquiv] at hr
      exact hr
    · rw [← physicalCellLatticeMap_apply, heq, ContinuousLinearEquiv.symm_apply_apply]
  · rintro ⟨y, ⟨hy, hr⟩, rfl⟩
    refine ⟨⟨OAI.Analysis.PDE.Green.euclideanCoordinates c y, hy, ?_⟩, ?_⟩
    · apply (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm.injective
      rw [physicalCellLatticeMap_apply, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearEquiv.symm_apply_apply]
    · simpa only [Set.mem_ofPred_eq, fullPhysicalProjection_latticeEquiv] using hr

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalLatticeTimeBox_weak_energy_eq {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (H a : ℝ) (ha : 0 < a)
    (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ)
    (ht : ∀ z ∈ tsupport η, a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4)
    (hz : ∀ z ∈ tsupport η, ∀ j : Fin 3, -H ≤ z (0, j) ∧ z (0, j) ≤ H)
    (r : (ℂ × (Option (Fin d) → ℂ)) → ℝ)
    (hneg : ∀ z ∈ tsupport η, ∀ q, r (OAI.Analysis.PDE.Green.energyComplexTime z, q) < 0 ↔
      OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z) q < 0)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ))
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ) :
    (∫ z, Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam
      (euclideanLatticeCell c (physicalCellLatticeMap c R)
        (OAI.Analysis.PDE.Green.physicalTimeBoxLower c H) (OAI.Analysis.PDE.Green.physicalTimeBoxUpper c H) ∩
        {x | r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x) < 0}) A B u z) =
      ∫ z, Laplacian.laplacian η z *
        OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u z := by
  rw [physicalLattice_sublevel_image]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  by_cases hΔ : Laplacian.laplacian η z = 0
  · simp only [hΔ, zero_mul]
  · have hzs := OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hΔ
    have hs := OAI.Analysis.PDE.Green.physicalTimeBox_sublevel_fiber_eq c b H a ha z
      (ht z hzs).1 (ht z hzs).2 (hz z hzs) r (hneg z hzs)
    have heq := fiber_image_congr (physicalLatticeEquiv (sideHundredLattice (spatialFramePi R)))
      (physicalLatticeEquiv_timeProjection _) z (hs.trans (OAI.Analysis.PDE.Green.physicalEnergyCell_fiber d a z).symm)
    simp only [OAI.Analysis.PDE.Green.setFiberCombinedEnergy, physicalLatticeEnergyCell, heq]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0566

noncomputable section WrapFile0567
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialFiberChange {n : ℕ} (L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))
    (y : Fin n × Fin 3 → ℝ) (p : Fin n × Fin 3) : ℝ :=
  if p.2 = 0 then L (fun i => y (i, 0)) p.1 else y p

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialFiberLinearEquiv {n : ℕ} (L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) :
    (Fin n × Fin 3 → ℝ) ≃ₗ[ℝ] (Fin n × Fin 3 → ℝ) where
  toFun := spatialFiberChange L
  invFun := spatialFiberChange L.symm
  left_inv y := by
    funext ⟨i, α⟩
    by_cases hα : α = 0 <;> simp [spatialFiberChange, hα]
  right_inv y := by
    funext ⟨i, α⟩
    by_cases hα : α = 0 <;> simp [spatialFiberChange, hα]
  map_add' y z := by
    funext ⟨i, α⟩
    by_cases hα : α = 0
    · subst α
      exact congrFun (L.map_add (fun k => y (k, 0)) (fun k => z (k, 0))) i
    · simp [spatialFiberChange, hα]
  map_smul' r y := by
    funext ⟨i, α⟩
    by_cases hα : α = 0
    · subst α
      exact congrFun (L.map_smul r (fun k => y (k, 0))) i
    · simp [spatialFiberChange, hα]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialFiberEquiv {n : ℕ} (L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3 ≃L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n × Fin 3 => ℝ)).trans
    ((spatialFiberLinearEquiv L).toContinuousLinearEquiv.trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n × Fin 3 => ℝ)).symm)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatialFiberEquiv_apply {n : ℕ} (L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3) (p : Fin n × Fin 3) :
    spatialFiberEquiv L y p = spatialFiberChange L (fun q => y q) p := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalLatticeEquiv_fiberEmbedding {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    physicalLatticeEquiv L (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) =
      OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (spatialFiberEquiv L y) := by
  ext ⟨i, α⟩
  rw [physicalLatticeEquiv_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · by_cases hα : α = 0 <;> simp [spatialRealChange, hα, OAI.Analysis.PDE.Green.fiberEmbedding_apply_zero]
  · by_cases hα : α = 0 <;>
      simp [spatialRealChange, spatialFiberEquiv_apply, spatialFiberChange, hα,
        OAI.Analysis.PDE.Green.fiberEmbedding_apply_succ]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalLatticeEnergyCell_fiber {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
    (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z) ⁻¹' physicalLatticeEnergyCell R a =
      spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber d a (OAI.Analysis.PDE.Green.energyComplexTime z) := by
  let L := sideHundredLattice (spatialFramePi R)
  have hs : ∀ y, OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y ∈ OAI.Analysis.PDE.Green.physicalEnergyCell d a ↔
      y ∈ OAI.Analysis.PDE.Green.physicalSpatialFiber d a (OAI.Analysis.PDE.Green.energyComplexTime z) := by
    intro y
    exact Set.ext_iff.mp (OAI.Analysis.PDE.Green.physicalEnergyCell_fiber d a z) y
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    have ht : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x = z := by
      rw [← physicalLatticeEquiv_timeProjection L, hxy, OAI.Analysis.PDE.Green.timeProjection_fiberEmbedding]
    have hx' : OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (OAI.Analysis.PDE.Green.timeSpaceEquiv (d + 1) 3 x).2 = x := by
      rw [← ht, fiberEmbedding_timeSpace]
    have hmem : OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (OAI.Analysis.PDE.Green.timeSpaceEquiv (d + 1) 3 x).2 ∈
        OAI.Analysis.PDE.Green.physicalEnergyCell d a := by
      rw [hx']
      exact hx
    refine ⟨(OAI.Analysis.PDE.Green.timeSpaceEquiv (d + 1) 3 x).2, (hs _).mp hmem, ?_⟩
    have he : OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (spatialFiberEquiv L (OAI.Analysis.PDE.Green.timeSpaceEquiv (d + 1) 3 x).2) =
        OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y := by
      rw [← physicalLatticeEquiv_fiberEmbedding, hx']
      exact hxy
    have hp := congrArg (OAI.Analysis.PDE.Green.timeSpaceEquiv (d + 1) 3) he
    simpa only [← OAI.Analysis.PDE.Green.timeSpaceEquiv_symm_apply, MeasurableEquiv.apply_symm_apply, Prod.mk.injEq,
      true_and] using hp
  · rintro ⟨y, hy, rfl⟩
    refine ⟨OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y, (hs y).mpr hy, ?_⟩
    exact physicalLatticeEquiv_fiberEmbedding L z y

end OAI.Analysis.PDE.Concentration
end
end WrapFile0567

noncomputable section WrapFile0581
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalSpatialProjection_fiberEquiv {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    OAI.Analysis.PDE.Green.physicalSpatialProjection d (spatialFiberEquiv L y) = OAI.Analysis.PDE.Green.physicalSpatialProjection d y := by
  ext i
  simp only [OAI.Analysis.PDE.Green.physicalSpatialProjection_apply, spatialFiberEquiv_apply, spatialFiberChange]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialCellLatticeMap {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) :
    (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
  (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm.trans ((spatialFiberEquiv L).trans (OAI.Analysis.PDE.Green.euclideanCoordinates c))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem spatialCellLatticeMap_apply {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (y : Fin (m + 1) → ℝ) :
    (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (spatialCellLatticeMap c L y) =
      spatialFiberEquiv L ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y) := by
  simp [spatialCellLatticeMap]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatialLattice_sublevel_image {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (lo hi : Fin (m + 1) → ℝ)
    (r : (Option (Fin d) → ℂ) → ℝ) :
    euclideanLatticeCell c (spatialCellLatticeMap c L) lo hi ∩
        {x | r (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) < 0} =
      spatialFiberEquiv L ''
        ((OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc lo hi) ∩ {x | r (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) < 0}) := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, heq⟩, hr⟩
    have hx : spatialFiberEquiv L ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y) = x := by
      rw [← spatialCellLatticeMap_apply, heq, ContinuousLinearEquiv.symm_apply_apply]
    refine ⟨(OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y, ⟨?_, ?_⟩, hx⟩
    · simpa only [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hy
    · change r (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) < 0 at hr
      rw [← hx, physicalSpatialProjection_fiberEquiv] at hr
      exact hr
  · rintro ⟨y, ⟨hy, hr⟩, rfl⟩
    refine ⟨⟨OAI.Analysis.PDE.Green.euclideanCoordinates c y, hy, ?_⟩, ?_⟩
    · apply (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm.injective
      rw [spatialCellLatticeMap_apply, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearEquiv.symm_apply_apply]
    · simpa only [Set.mem_ofPred_eq, physicalSpatialProjection_fiberEquiv] using hr

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_spatial_lattice_faces {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (r : (Option (Fin d) → ℂ) → ℝ)
    (hbounded : ∀ q, r q ≤ 0 → ‖q‖ ≤ 28)
    (F : (Fin (d + 1) × Fin 3) → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ)
    (hperiod : ∀ p j y, F p (y + spatialFiberEquiv L (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0))) = F p y) :
    CompatibleLatticeFaces c (spatialCellLatticeMap c L)
      (OAI.Analysis.PDE.Green.physicalBoxLower (OAI.Analysis.PDE.Green.physicalOptionCoordinates c))
      (OAI.Analysis.PDE.Green.physicalBoxUpper (OAI.Analysis.PDE.Green.physicalOptionCoordinates c))
      (fun y => r (OAI.Analysis.PDE.Green.physicalSpatialProjection d y)) F := by
  apply (compatibleLatticeFaces_iff_pullback _ _ _ _ _ _).mpr
  have hr : (fun y => r (OAI.Analysis.PDE.Green.physicalSpatialProjection d ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm
      (spatialCellLatticeMap c L (OAI.Analysis.PDE.Green.euclideanCoordinates c y))))) =
      (fun y => r (OAI.Analysis.PDE.Green.physicalSpatialProjection d y)) := by
    funext y
    rw [spatialCellLatticeMap_apply, ContinuousLinearEquiv.symm_apply_apply,
      physicalSpatialProjection_fiberEquiv]
  rw [hr]
  apply OAI.Analysis.PDE.Green.physical_cell_compatible_faces c r hbounded
  intro p j y
  apply pulledLatticeFlux_periodic
  intro q x
  simpa only [spatialCellLatticeMap_apply, ContinuousLinearEquiv.symm_apply_apply] using hperiod q j x

end OAI.Analysis.PDE.Concentration
end
end WrapFile0581

noncomputable section WrapFile0658
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
  OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalCellPeriod {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (j : Fin (d + 1)) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 :=
  (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm
    (physicalCellLatticeMap c R (OAI.Analysis.PDE.Green.euclideanCoordinates c (OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0))))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem timeProjection_physicalCellPeriod {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (j : Fin (d + 1)) :
    OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 (physicalCellPeriod c R j) = 0 := by
  rw [physicalCellPeriod, physicalCellLatticeMap_timeProjection,
    ContinuousLinearEquiv.symm_apply_apply, OAI.Analysis.PDE.Green.timeProjection_coordinate_succ]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_lattice_time_test_periodic {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ)
    (j : Fin (d + 1)) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 (x + physicalCellPeriod c R j)) =
      η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x) := by
  rw [map_add, timeProjection_physicalCellPeriod, add_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_lattice_compatible_faces {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (H : ℝ)
    (r : (ℂ × (Option (Fin d) → ℂ)) → ℝ) (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ)
    (hH : ∀ z ∈ tsupport η, ∀ s, -H < z (0, s) ∧ z (0, s) < H)
    (hbounded : ∀ x, OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η →
      r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x) ≤ 0 → ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2‖ ≤ 28)
    (F : (Fin (d + 2) × Fin 3) → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    (hperiod : ∀ p (j : Fin (d + 1)) x, F p (x + physicalCellPeriod c R j) = F p x)
    (hzero : ∀ x, OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∉ tsupport η → ∀ p, F p x = 0) :
    CompatibleLatticeFaces c (physicalCellLatticeMap c R)
      (OAI.Analysis.PDE.Green.physicalTimeBoxLower c H) (OAI.Analysis.PDE.Green.physicalTimeBoxUpper c H)
      (fun x => r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x)) F := by
  apply (compatibleLatticeFaces_iff_pullback _ _ _ _ _ _).mpr
  have hr : (fun x => r (OAI.Analysis.PDE.Green.fullPhysicalProjection d ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm
      (physicalCellLatticeMap c R (OAI.Analysis.PDE.Green.euclideanCoordinates c x))))) =
      (fun x => r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x)) := by
    funext x
    rw [physicalCellLatticeMap_fullProjection, ContinuousLinearEquiv.symm_apply_apply]
  rw [hr]
  apply OAI.Analysis.PDE.Green.physical_time_box_compatible_faces c H r η hH hbounded
  · intro p j x
    exact pulledLatticeFlux_periodic c (physicalCellLatticeMap c R) F
      (OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0)) (fun p x => hperiod p j x) p x
  · intro x hx p
    apply pulledLatticeFlux_zero
    intro q
    apply hzero _ _ q
    simpa only [physicalCellLatticeMap_timeProjection,
      ContinuousLinearEquiv.symm_apply_apply] using hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_lattice_secondGreen_faces {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (H : ℝ)
    (r : (ℂ × (Option (Fin d) → ℂ)) → ℝ) (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ)
    (hH : ∀ z ∈ tsupport η, ∀ s, -H < z (0, s) ∧ z (0, s) < H)
    (hbounded : ∀ x, OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η →
      r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x) ≤ 0 → ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2‖ ≤ 28)
    (K : (Fin (d + 2) × Fin 3) → (Fin (d + 2) × Fin 3) → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    (hK : ∀ p q j x, K p q (x + physicalCellPeriod c R j) = K p q x)
    (hu : ∀ j x, u (x + physicalCellPeriod c R j) = u x) :
    CompatibleLatticeFaces c (physicalCellLatticeMap c R)
      (OAI.Analysis.PDE.Green.physicalTimeBoxLower c H) (OAI.Analysis.PDE.Green.physicalTimeBoxUpper c H)
      (fun x => r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x))
      (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector K u (fun x => η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x))) := by
  apply physical_lattice_compatible_faces c R H r η hH hbounded
  · intro p j x
    exact OAI.Analysis.PDE.Green.secondGreenFlux_periodic_add OAI.Analysis.PDE.Dirichlet.coordinateVector K u _ (physicalCellPeriod c R j)
      (fun p q => hK p q j) (hu j) (physical_lattice_time_test_periodic c R η j) p x
  · intro x hx p
    exact (OAI.Analysis.PDE.Green.secondGreenFlux_eventually_zero OAI.Analysis.PDE.Dirichlet.coordinateVector K u _ x
      (OAI.Analysis.PDE.Green.time_test_zero_off_tsupport hx)).self_of_nhds p

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_lattice_cofactor_faces {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (H : ℝ)
    (r : (ℂ × (Option (Fin d) → ℂ)) → ℝ) (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ)
    (hH : ∀ z ∈ tsupport η, ∀ s, -H < z (0, s) ∧ z (0, s) < H)
    (hbounded : ∀ x, OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η →
      r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x) ≤ 0 → ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2‖ ≤ 28)
    (e : Fin 3 → Quaternion ℝ) (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    (hB : ∀ j x, B (x + physicalCellPeriod c R j) = B x)
    (hu : ∀ j x, u (x + physicalCellPeriod c R j) = u x) (t : ℝ) :
    CompatibleLatticeFaces c (physicalCellLatticeMap c R)
      (OAI.Analysis.PDE.Green.physicalTimeBoxLower c H) (OAI.Analysis.PDE.Green.physicalTimeBoxUpper c H)
      (fun x => r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x))
      (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
        (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor (d + 2)
          (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q)
        u (fun x => η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x))) := by
  apply physical_lattice_secondGreen_faces c R H r η hH hbounded _ u _ hu
  intro p q j x
  rw [OAI.Analysis.PDE.Green.quaternionHessian_periodic_add e (fun y => B y + t * u y)
    (physicalCellPeriod c R j) (fun y => by rw [hB j y, hu j y])]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0658

noncomputable section WrapFile0568
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_continuousLinearEquiv_image
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    (L : E ≃L[ℝ] E) {S : Set E} (hS : MeasurableSet S) (f : E → ℝ) :
    (∫ x in L '' S, f x) = |L.toLinearEquiv.toLinearMap.det| * ∫ y in S, f (L y) := by
  have hh := integral_image_eq_integral_abs_det_fderiv_smul volume
    (f := fun x => L x) (f' := fun _ => L.toContinuousLinearMap) (s := S) hS
    (fun x hx => L.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt)
    L.injective.injOn f
  rw [hh]
  simp only [smul_eq_mul, integral_const_mul]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalLatticeEnergy_integral {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (ha : 0 < a)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ))
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) :
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u z =
      |(spatialFiberEquiv (sideHundredLattice (spatialFramePi R))).toLinearEquiv.toLinearMap.det| *
        ∫ y in OAI.Analysis.PDE.Green.physicalSpatialFiber d a (OAI.Analysis.PDE.Green.energyComplexTime z),
          OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A B u (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z
            (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) y)) := by
  have hs : MeasurableSet (OAI.Analysis.PDE.Green.physicalSpatialFiber d a (OAI.Analysis.PDE.Green.energyComplexTime z)) :=
    (measurableSet_Icc.prod (OAI.Analysis.PDE.Green.isOpen_physical_fiber a (OAI.Analysis.PDE.Green.energyComplexTime z) ha hz).measurableSet).preimage
      (OAI.Analysis.PDE.Green.physicalSpatialEquiv d).measurable
  unfold OAI.Analysis.PDE.Green.setFiberCombinedEnergy
  rw [physicalLatticeEnergyCell_fiber]
  exact integral_continuousLinearEquiv_image _ hs _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_physicalLatticeCombinedEnergy {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (ha : 0 < a)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ)}
    (hA : ContDiff ℝ ∞ A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hB : ContDiff ℝ ∞ B) (hu : ContDiff ℝ ∞ u) :
    ContDiffOn ℝ ∞ (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u)
      {z | a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖} := by
  let L := spatialFiberEquiv (sideHundredLattice (spatialFramePi R))
  have hf : ContDiff ℝ ∞ (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 =>
      OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A B u (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 p.1 (L p.2))) := by
    exact (OAI.Analysis.PDE.Green.contDiff_combinedEnergyDensity e lam hA hB hu).comp
      ((OAI.Analysis.PDE.Green.contDiff_fiberEmbedding (d + 1) 3 ∞).comp
        (contDiff_fst.prodMk (L.contDiff.comp contDiff_snd)))
  have hh := OAI.Analysis.PDE.Green.contDiffOn_real_physical_fiber_integral a ha OAI.Analysis.PDE.Green.energyComplexTime
    (OAI.Analysis.PDE.Green.contDiff_energyComplexTime ∞) _ hf
  apply (contDiffOn_const.mul hh).congr
  intro z hz
  exact physicalLatticeEnergy_integral R a ha e lam A B u z hz.le

end OAI.Analysis.PDE.Concentration
end
end WrapFile0568

noncomputable section WrapFile0688
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Matrix MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder MatrixOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_lattice_combined_energy_comparison {n : ℕ}
    (R₀ : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ) (hlam : 0 < lam)
    (a : ℝ) (ha : 0 < a) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (ht' : ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → Matrix (Fin (n + 3)) (Fin (n + 3)) (Quaternion ℝ)}
    (hA : Continuous A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hBperiod : ∀ j y, B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z (y + spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)))) =
      B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
    (huperiod : ∀ j y, u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z (y + spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)))) =
      u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
    (huz : ∀ y, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z)
        (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) y) = 0 → u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) = 0)
    (hu0 : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) ≤ 0)
    (hpos : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y =>
        B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y)).PosSemidef)
    (hrank : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      ∃ w : Fin (n + 2) → Quaternion ℝ,
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y = OAI.Analysis.Calculus.Quaternion.outer w)
    (heq : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y =>
        B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y) =
          lam * (A (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) :
    let X₀ := ∫ y in (spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      (-u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) * (A (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re
    let F := OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R₀ a) A B u z
    0 ≤ F ∧ ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ F ∧ F ≤ X₀ := by
  let c : (Fin (n + 2) × Fin 3) ≃ Fin ((n * 3 + 5) + 1) :=
    finProdFinEquiv.trans (finCongr (by omega))
  obtain ⟨R, hR, hneg, hzero, hbound, hreg⟩ :=
    OAI.Analysis.PDE.Green.exists_physical_spatial_defining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht ht'
  let L := sideHundredLattice (spatialFramePi R₀)
  let M := spatialCellLatticeMap c L
  let r := fun y => R (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) y)
  let cp := OAI.Analysis.PDE.Green.physicalOptionCoordinates c
  let lo := OAI.Analysis.PDE.Green.physicalBoxLower cp
  let hi := OAI.Analysis.PDE.Green.physicalBoxUpper cp
  have hcell : (spatialFiberEquiv L '' OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)) =
      euclideanLatticeCell c M lo hi ∩ {y | r y < 0} := by
    rw [OAI.Analysis.PDE.Green.physicalSpatialFiber_eq_cell c a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht ht' hneg]
    exact (spatialLattice_sublevel_image c L lo hi R).symm
  have hfiber : (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z) ⁻¹' physicalLatticeEnergyCell R₀ a =
      euclideanLatticeCell c M lo hi ∩ {y | r y < 0} :=
    (physicalLatticeEnergyCell_fiber R₀ a z).trans hcell
  have hface : CompatibleLatticeFaces c M lo hi r (fun p y => u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) *
      OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e
        (OAI.OLinearAlgebra.Moore.mooreCofactor (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
          (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y)) p q)
        (fun y => u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) p y) := by
    apply physical_spatial_lattice_faces c L R hbound
    intro p j y
    exact OAI.Analysis.PDE.Green.cofactor_firstFlux_periodic_add e
      (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
      (fun y => u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) (spatialFiberEquiv L (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)))
      (fun x => by rw [hBperiod j x, huperiod j x]) (huperiod j) p y
  have h := setFiberCombinedEnergy_comparison_lattice e lam hlam c M lo hi
    (OAI.Analysis.PDE.Green.physicalBoxLower_le_upper cp) z
    ((hR.of_le (by norm_num)).comp (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1)).contDiff) hfiber
    hA hB hu (fun y _ => hreg y)
    (fun y hy => huz y ((hzero _).mp hy)) hface
    (fun y hy => hu0 y (hcell.symm ▸ hy))
    (fun y hy => hpos y (hcell.symm ▸ hy))
    (fun y hy => hrank y (hcell.symm ▸ hy))
    (fun y hy => heq y (hcell.symm ▸ hy))
  dsimp only at h ⊢
  rw [physicalLatticeEnergyCell_fiber] at h
  refine ⟨?_, h⟩
  apply le_trans (mul_nonneg (by positivity) ?_) h.1
  have hS : MeasurableSet (spatialFiberEquiv L ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)) := by
    rw [hcell]
    exact (measurableSet_euclideanLatticeCell c M lo hi).inter
      (isOpen_lt ((hR.of_le (by norm_num : (0 : ℕ∞ω) ≤ 3)).continuous.comp
        (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1)).continuous) continuous_const).measurableSet
  apply setIntegral_nonneg hS
  intro y hy
  have hd := OAI.OLinearAlgebra.Moore.mooreDet_nonneg_of_complexify_posSemidef _ (hpos y hy)
  rw [heq y hy] at hd
  exact mul_nonneg (neg_nonneg.mpr (hu0 y hy)) ((mul_nonneg_iff_of_pos_left hlam).mp hd)

end OAI.Analysis.PDE.Concentration
end
end WrapFile0688

noncomputable section WrapFile0689
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Energy OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore OAI.Analysis.Calculus.Current
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder MatrixOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem setFiberCombinedEnergy_eq_spatial_integrable {n s : ℕ}
    (e : Fin s → Quaternion ℝ) (lam : ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)} {V : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)}
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) (hV : Bornology.IsBounded V)
    (hfiber : (OAI.Analysis.PDE.Green.fiberEmbedding n s z) ⁻¹' S = V)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hm : IntegrableOn (fun y => (-u (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)) *
      (A (OAI.Analysis.PDE.Green.fiberEmbedding n s z y) 0 0).re) V) :
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam S A B u z =
      (∫ y in V, (-u (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)) * (A (OAI.Analysis.PDE.Green.fiberEmbedding n s z y) 0 0).re) +
      OAI.Analysis.PDE.Energy.determinantSegmentEnergy e V
        (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)) (fun y => u (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)) / lam := by
  have hf : Continuous (OAI.Analysis.PDE.Green.fiberEmbedding n s z) :=
    (OAI.Analysis.PDE.Green.continuous_fiberEmbedding n s).comp (continuous_const.prodMk continuous_id)
  have he : IntegrableOn (fun y =>
      OAI.Analysis.PDE.Green.spatialPencilEnergyDensity e B u (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)) V :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hV
      ((OAI.Analysis.PDE.Green.continuous_spatialPencilEnergyDensity e hB hu).comp hf)
  unfold OAI.Analysis.PDE.Green.setFiberCombinedEnergy OAI.Analysis.PDE.Green.combinedEnergyDensity
  rw [hfiber, integral_add hm (he.const_mul _), integral_const_mul,
    OAI.Analysis.PDE.Green.determinantSegmentEnergy_fiber_eq e V (hB.of_le (by norm_num)) (hu.of_le (by norm_num)) z]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem setFiberCombinedEnergy_comparison_lattice_integrable {n s m : ℕ}
    (e : Fin s → Quaternion ℝ) (lam : ℝ) (hlam : 0 < lam)
    (c : (Fin (n + 2) × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) s)}
    {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s → ℝ} (hr : ContDiff ℝ 2 r)
    (hfiber : (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z) ⁻¹' S =
      (euclideanLatticeCell c L a b) ∩ {y | r y < 0})
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) s → Matrix (Fin (n + 3)) (Fin (n + 3)) (Quaternion ℝ))
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) s → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hm : IntegrableOn (fun y => (-u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) *
      (A (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) 0 0).re) ((euclideanLatticeCell c L a b) ∩ {y | r y < 0}))
    (hrne : ∀ y ∈ euclideanLatticeCell c L a b, r y = 0 → fderiv ℝ r y ≠ 0)
    (huz : ∀ y, r y = 0 → u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) = 0)
    (hface : CompatibleLatticeFaces c L a b r (fun p y => u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) *
      OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e
        (OAI.OLinearAlgebra.Moore.mooreCofactor (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
          (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) y)) p q)
        (fun y => u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) p y))
    (hu0 : ∀ y ∈ (euclideanLatticeCell c L a b) ∩ {y | r y < 0},
      u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) ≤ 0)
    (hpos : ∀ y ∈ (euclideanLatticeCell c L a b) ∩ {y | r y < 0},
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
        (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) y)).PosSemidef)
    (hrank : ∀ y ∈ (euclideanLatticeCell c L a b) ∩ {y | r y < 0},
      ∃ w : Fin (n + 2) → Quaternion ℝ,
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) y = OAI.Analysis.Calculus.Quaternion.outer w)
    (heq : ∀ y ∈ (euclideanLatticeCell c L a b) ∩ {y | r y < 0},
      OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
        (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) y) =
          lam * (A (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) 0 0).re) :
    let X₀ := ∫ y in (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z) ⁻¹' S,
      (-u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) * (A (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) 0 0).re
    ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam S A B u z ∧
      OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam S A B u z ≤ X₀ := by
  have hb := (isBounded_euclideanLatticeCell c L a b).subset
    (inter_subset_left : ((euclideanLatticeCell c L a b) ∩ {y | r y < 0}) ⊆ _)
  have h := normalized_determinant_energy_comparison_lattice e c L a b hab
    (OAI.Analysis.PDE.Green.contDiff_fiberSection hB z) (OAI.Analysis.PDE.Green.contDiff_fiberSection hu z) hr hrne huz hface hu0 hpos hrank
    hlam heq
  dsimp only at h ⊢
  rw [hfiber, setFiberCombinedEnergy_eq_spatial_integrable e lam z hb hfiber A hB hu hm]
  exact h

end OAI.Analysis.PDE.Concentration
end
end WrapFile0689

noncomputable section WrapFile0659
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatialPiCoordinates_single {d : ℕ} (j : Fin (d + 1)) :
    spatialPiCoordinates d (EuclideanSpace.single (finSuccEquiv d j) 1) = Pi.single j 1 := by
  ext i
  simp [Pi.single_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalCellPeriod_eq {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (j : Fin (d + 1)) :
    physicalCellPeriod c R j =
      -physicalSpatialTranslate ((100 : ℝ) • R (EuclideanSpace.single (finSuccEquiv d j) 1)) := by
  have hv : (fun i : Fin (d + 1) =>
      (OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, (0 : Fin 3)) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (i.succ, 0)) =
      Pi.single j 1 := by
    ext i
    simp [OAI.Analysis.PDE.Dirichlet.coordinateVector, Pi.single_apply, eq_comm]
  have hs : sideHundredLattice (spatialFramePi R) (Pi.single j 1) =
      spatialPiCoordinates d ((100 : ℝ) • R (EuclideanSpace.single (finSuccEquiv d j) 1)) := by
    rw [← spatialPiCoordinates_single, sideHundredLattice_apply, spatialFramePi_apply, map_smul]
  ext ⟨i, α⟩
  rw [physicalCellPeriod, physicalCellLatticeMap_apply, ContinuousLinearEquiv.symm_apply_apply,
    physicalLatticeEquiv_apply]
  by_cases hα : α = 0
  · subst α
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [OAI.Analysis.PDE.Dirichlet.coordinateVector, Fin.succ_ne_zero, eq_comm]
    · rw [spatialRealChange_spatial, hv, hs, spatialPiCoordinates_apply]
      simp
  · rw [spatialRealChange_other _ _ _ _ hα]
    simp [OAI.Analysis.PDE.Dirichlet.coordinateVector, physicalSpatialTranslate_imaginary _ _ _ hα, hα]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalLatticeCurrent_physicalCellPeriod {d m : ℕ} {ι : Type*} [Fintype ι]
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (j : Fin (d + 1))
    (hfreq : ∀ k, ∃ l : ℤ, inner ℝ (packetSpatialFrequency (κ k) (v k))
      (R (EuclideanSpace.single (finSuccEquiv d j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    physicalLatticeCurrent R h a κ cR cI v (x + physicalCellPeriod c R j) =
      physicalLatticeCurrent R h a κ cR cI v x := by
  rw [physicalCellPeriod_eq]
  have hp := physicalLatticeCurrent_periodic_of_dual_lattice R h a κ cR cI v
    (finSuccEquiv d j) hfreq
    (x - physicalSpatialTranslate ((100 : ℝ) • R (EuclideanSpace.single (finSuccEquiv d j) 1)))
  exact hp.symm.trans (congrArg (physicalLatticeCurrent R h a κ cR cI v) (sub_add_cancel x _))

end OAI.Analysis.PDE.Concentration
end
end WrapFile0659

noncomputable section WrapFile0757
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open Laplacian Set
open scoped ContDiff Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeEnergy_laplacian_le {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (ha : 0 < a)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ)}
    (hA : ContDiff ℝ ∞ A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hB : ContDiff ℝ ∞ B) (hu : ContDiff ℝ ∞ u) {δ : ℝ}
    (hweak : ∀ η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ physicalEnergyAnnulus a → (∀ z, 0 ≤ η z) →
      (∫ z, Δ η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u z) ≤
        δ * ∫ z, η z)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : z ∈ physicalEnergyAnnulus a) :
    Δ (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u) z ≤ δ := by
  have hF : ContDiffOn ℝ 2 (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u)
      (physicalEnergyAnnulus a) :=
    ((contDiffOn_physicalLatticeCombinedEnergy R a ha e lam hA hB hu).of_le (by simp)).mono
      (fun z hz => hz.1)
  exact laplacian_le_of_weak_inequality_on (isOpen_physicalEnergyAnnulus a) hF hweak z hz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem corrected_latticeEnergy_superharmonic {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (ha : 0 < a)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ)}
    (hA : ContDiff ℝ ∞ A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hB : ContDiff ℝ ∞ B) (hu : ContDiff ℝ ∞ u) {δ : ℝ} (hδ : 0 ≤ δ)
    (hweak : ∀ η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ physicalEnergyAnnulus a → (∀ z, 0 ≤ η z) →
      (∫ z, Δ η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u z) ≤
        δ * ∫ z, η z)
    (hnonneg : ∀ z ∈ physicalEnergyAnnulus a,
      0 ≤ OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u z)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : z ∈ physicalEnergyAnnulus a) :
    0 ≤ OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u z +
      (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ^ 2) ∧
    Δ ((fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 =>
      OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u y +
      (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime y‖ ^ 2)) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ) z ≤ 0 := by
  have hF : ContDiffOn ℝ 2 (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u)
      (physicalEnergyAnnulus a) :=
    ((contDiffOn_physicalLatticeCombinedEnergy R a ha e lam hA hB hu).of_le (by simp)).mono
      (fun z hz => hz.1)
  have he (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
      16 - ‖OAI.Analysis.PDE.Green.energyComplexTime y‖ ^ 2 = coordinateCylinderCorrection (0, 1) (0, 2) y := by
    rw [energyComplexTime_norm_sq]
    unfold coordinateCylinderCorrection
    ring
  simp_rw [he]
  apply corrected_energy_of_weak_bound (0, 1) (0, 2) (isOpen_physicalEnergyAnnulus a)
    hF hδ hweak hz (hnonneg z hz)
  rw [← energyComplexTime_norm_sq]
  have hn := norm_nonneg (OAI.Analysis.PDE.Green.energyComplexTime z)
  have ht := hz.2
  nlinarith

end OAI.Analysis.PDE.Concentration
end WrapFile0757

noncomputable section WrapFile0759
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open Laplacian InnerProductSpace Set
open scoped ContDiff Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_latticeEnergy_cylinder_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ), 0 < a → 4 * a ≤ 1 →
    ∀ (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
      (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ)),
    ContDiff ℝ ∞ A → ∀ B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ,
    ContDiff ℝ ∞ B → ContDiff ℝ ∞ u → ∀ δ : ℝ, 0 ≤ δ →
    (∀ η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ physicalEnergyAnnulus a → (∀ z, 0 ≤ η z) →
      (∫ z, Δ η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u z) ≤
        δ * ∫ z, η z) →
    (∀ z ∈ physicalEnergyAnnulus a,
      0 ≤ OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u z) → ∀ θ : ℝ,
    (∫ t in (1 : ℝ)..2, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u
        (cylinderEnergyEquiv (cylinderPoint t (2 * a) φ))) ≤
      C * (1 + |Real.log (2 * a)|) ^ 3 *
        (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u
          (cylinderEnergyEquiv (cylinderPoint 0 (4 * a) θ)) + 4 * δ) := by
  obtain ⟨C, hC, hcylinder⟩ := exists_source_cylinder_concentration_constant
  refine ⟨C, hC, ?_⟩
  intro d R a ha ha4 e lam A hA B u hB hu δ hδ hweak hn θ
  let F := OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u
  let G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ := fun z => F z + (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ^ 2)
  have hF : ContDiffOn ℝ ∞ F (physicalEnergyAnnulus a) :=
    (contDiffOn_physicalLatticeCombinedEnergy R a ha e lam hA hB hu).mono (fun z hz => hz.1)
  have hQ : ContDiff ℝ ∞ (fun z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 =>
      (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ^ 2)) := by
    simp_rw [energyComplexTime_norm_sq]
    fun_prop
  have hG : ContDiffOn ℝ ∞ G (physicalEnergyAnnulus a) := hF.add hQ.contDiffOn
  have hmem {x : CylinderSpace} (hx : x ∈ cylinderAnnulus a) :
      cylinderEnergyEquiv x ∈ physicalEnergyAnnulus a := by
    change x ∈ cylinderEnergyEquiv ⁻¹' physicalEnergyAnnulus a
    rwa [cylinderEnergyEquiv_preimage_annulus]
  have hGF {x : CylinderSpace} (hx : x ∈ cylinderAnnulus a) :
      F (cylinderEnergyEquiv x) ≤ G (cylinderEnergyEquiv x) := by
    have hz := hmem hx
    have hnorm := norm_nonneg (OAI.Analysis.PDE.Green.energyComplexTime (cylinderEnergyEquiv x))
    have hbound := hz.2
    have hnonneg : 0 ≤ (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime (cylinderEnergyEquiv x)‖ ^ 2) :=
      mul_nonneg (by positivity) (by nlinarith)
    dsimp [G]
    linarith
  have hnonneg : ∀ x ∈ cylinderAnnulus a, 0 ≤ (G ∘ cylinderEnergyEquiv) x := by
    intro x hx
    exact (hn _ (hmem hx)).trans (hGF hx)
  have hsuper : ∀ x ∈ cylinderAnnulus a, Δ (G ∘ cylinderEnergyEquiv) x ≤ 0 := by
    intro x hx
    rw [laplacian_comp_cylinderEnergyEquiv]
    exact (corrected_latticeEnergy_superharmonic R a ha e lam hA hB hu hδ hweak hn
      _ (hmem hx)).2
  have hbound := hcylinder a ha ha4 (G ∘ cylinderEnergyEquiv)
    (contDiffOn_comp_cylinderEnergyEquiv hG) hnonneg hsuper θ
  have hKU : cylinderShell 1 2 (2 * a) (2 * a) ⊆ cylinderAnnulus a := by
    intro x hx
    exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hmono := cylinderTimeTrace_mono_on (isOpen_cylinderAnnulus a)
    (contDiffOn_comp_cylinderEnergyEquiv hF) (contDiffOn_comp_cylinderEnergyEquiv hG)
    (by positivity : 0 ≤ 2 * a) hKU (fun x hx => hGF (hKU hx))
  have hinitial : G (cylinderEnergyEquiv (cylinderPoint 0 (4 * a) θ)) ≤
      F (cylinderEnergyEquiv (cylinderPoint 0 (4 * a) θ)) + 4 * δ := by
    have hq := mul_nonneg (div_nonneg hδ (by norm_num : (0 : ℝ) ≤ 4))
      (sq_nonneg ‖OAI.Analysis.PDE.Green.energyComplexTime (cylinderEnergyEquiv (cylinderPoint 0 (4 * a) θ))‖)
    dsimp [G]
    nlinarith
  have hlast := mul_le_mul_of_nonneg_left hinitial
    (show 0 ≤ C * (1 + |Real.log (2 * a)|) ^ 3 by positivity)
  simp only [cylinderAngularAverage, Function.comp_apply] at hmono hbound
  exact hmono.trans (hbound.trans hlast)

end OAI.Analysis.PDE.Concentration
end WrapFile0759

noncomputable section WrapFile1539
open Set Module
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_solution_ellipticity_lattice {n : ℕ}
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
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ u : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 4 u →
      LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x < 0 →
        (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 →
        OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x ≤ 0 → ∀ v : CoordinateSpace (n + 1) 4,
        c * ‖v‖ ^ 2 ≤ logPrincipalSymbol (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) v ∧
        logPrincipalSymbol (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) v ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨B, hB, hnorm⟩ := uniform_hessian_bound_lattice e lat hK hr hB₀ hF
    hrper hBper hFper hbounded hne hreg hFpos hr₀ hbase hdet hconvex
  obtain ⟨m, hm, hmin⟩ := exists_lattice_positive_lower e lat hK hr.continuous
    hrper hbounded hne hF.continuous.continuousOn hFper hFpos
  let R := hessianMapBound (n := n + 1) OAI.Analysis.Calculus.Quaternion.fourSlots * B
  obtain ⟨c, C, hc, hC, hell⟩ := logPrincipalSymbol_uniform_of_bounded_data
    (by omega : 1 ≤ n + 1) R m hm
  refine ⟨c, C, hc, hC, ?_⟩
  intro u hu huper huz hup hueq x hx v
  have hψ : ContDiff ℝ 2 (fun y ↦ B₀ y + u y) := (hB₀.add hu).of_le (by norm_num)
  have hr1 : ContDiff ℝ 1 r := hr.of_le (by norm_num)
  have heq := equality_on_regular_sublevel_of_interior hr1 hreg
    (continuous_mooreHessian OAI.Analysis.Calculus.Quaternion.fourSlots hψ) hF.continuous
    (fun z hz ↦ hueq z (neg_of_mem_interior_regular_sublevel hreg hz))
  have hpsd := quaternionHessian_posSemidef_on_regular_sublevel hr1 hreg hψ
    (fun z hz ↦ hup z (neg_of_mem_interior_regular_sublevel hreg hz)) x hx
  have hbound : ‖quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x‖ ≤ R :=
    (quaternionHessian_norm_le_second_derivative OAI.Analysis.Calculus.Quaternion.fourSlots _ x).trans
      (mul_le_mul_of_nonneg_left (hnorm u hu huper huz hup hueq x hx) (hessianMapBound_nonneg OAI.Analysis.Calculus.Quaternion.fourSlots))
  apply hell _ ⟨hbound, quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hψ.contDiffAt,
    (OAI.OLinearAlgebra.Moore.complexify_posSemidef_iff (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hψ.contDiffAt)).mp hpsd, ?_⟩ v
  rw [heq x hx]
  exact hmin x hx

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1539

noncomputable section WrapFile1540
open Set Module
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_ellipticity_densityPath_lattice {n : ℕ}
    (e : CoordinateSpace (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hbase : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 4 u →
      LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x < 0 →
        (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 →
        OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = densityPath F₀ F₁ t x) →
      ∀ x, r x ≤ 0 → ∀ v : CoordinateSpace (n + 1) 4,
        c * ‖v‖ ^ 2 ≤ logPrincipalSymbol (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) v ∧
        logPrincipalSymbol (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) v ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨B, hB, hnorm⟩ := uniform_hessian_bound_densityPath_lattice e lat hK hr hB₀ hF₀ hF₁
    hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  obtain ⟨m, U, L, hm, _, _, hmin⟩ := densityPath_uniform_bounds_lattice e lat hK
    hr.continuous hrper hbounded hne hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  let R := hessianMapBound (n := n + 1) OAI.Analysis.Calculus.Quaternion.fourSlots * B
  obtain ⟨c, C, hc, hC, hell⟩ := logPrincipalSymbol_uniform_of_bounded_data
    (by omega : 1 ≤ n + 1) R m hm
  refine ⟨c, C, hc, hC, ?_⟩
  intro t ht u hu huper huz hup hueq x hx v
  have hψ : ContDiff ℝ 2 (fun y ↦ B₀ y + u y) := (hB₀.add hu).of_le (by norm_num)
  have hr1 : ContDiff ℝ 1 r := hr.of_le (by norm_num)
  have heq := equality_on_regular_sublevel_of_interior hr1 hreg
    (continuous_mooreHessian OAI.Analysis.Calculus.Quaternion.fourSlots hψ) (contDiff_densityPath hF₀ hF₁ t).continuous
    (fun z hz ↦ hueq z (neg_of_mem_interior_regular_sublevel hreg hz))
  have hpsd := quaternionHessian_posSemidef_on_regular_sublevel hr1 hreg hψ
    (fun z hz ↦ hup z (neg_of_mem_interior_regular_sublevel hreg hz)) x hx
  have hbound : ‖quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x‖ ≤ R :=
    (quaternionHessian_norm_le_second_derivative OAI.Analysis.Calculus.Quaternion.fourSlots _ x).trans
      (mul_le_mul_of_nonneg_left (hnorm t ht u hu huper huz hup hueq x hx) (hessianMapBound_nonneg OAI.Analysis.Calculus.Quaternion.fourSlots))
  apply hell _ ⟨hbound, quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hψ.contDiffAt,
    (OAI.OLinearAlgebra.Moore.complexify_posSemidef_iff (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hψ.contDiffAt)).mp hpsd, ?_⟩ v
  rw [heq x hx]
  exact (hmin t ht x hx).1

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1540

noncomputable section WrapFile1577
open Set Module Metric InnerProductSpace
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_closed_holder_densityPath_lattice {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hbase : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef)
    {K' : Set (CoordinateSpace (n + 1) 4)} (hK' : IsCompact K')
    (hK'closed : K' ⊆ {x | r x ≤ 0}) :
    ∃ α D : ℝ, 0 < α ∧ α < 1 ∧ 0 < D ∧
      ∀ s : SmoothPathSolution e lat r B₀ F₀ F₁, ∀ x ∈ K', ∀ y ∈ K',
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ B₀ z + s.u z)) x -
          fderiv ℝ (fderiv ℝ (fun z ↦ B₀ z + s.u z)) y‖ ≤ D * (dist x y) ^ α := by
  obtain ⟨A₀, G, hA₀, hG, hgrad⟩ := uniform_value_gradient_densityPath_lattice e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  obtain ⟨M, hM, hhess⟩ := uniform_hessian_bound_densityPath_lattice e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  obtain ⟨c, C, hc, hC, hell⟩ := uniform_ellipticity_densityPath_lattice e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  obtain ⟨m, U₀, L, hm, hU₀, hL, hdata⟩ := densityPath_uniform_bounds_lattice e lat hK
    hr.continuous hrper hbounded hne hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  obtain ⟨L₂, hL₂, hlog₂⟩ := densityPath_uniform_log_second_lattice e lat hK
    hr.continuous hrper hbounded hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  obtain ⟨R, hR, hRK⟩ := exists_compact_norm_bound
    (continuous_id : Continuous (fun x : CoordinateSpace (n + 1) 4 ↦ x)) hK'
  let U := ball (0 : CoordinateSpace (n + 1) 4) (R + 1)
  let S := closedBall (0 : CoordinateSpace (n + 1) 4) (R + 1) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (isCompact_closedBall _ _).inter_right (isClosed_le hr.continuous continuous_const)
  have hKU : K' ⊆ U := by
    intro x hx
    change dist x 0 < R + 1
    rw [dist_zero_right]
    exact lt_of_le_of_lt (show ‖x‖ ≤ R from hRK x hx) (by linarith)
  have hUS : ∀ x ∈ U, r x ≤ 0 → x ∈ S := fun x hx hrx ↦ ⟨ball_subset_closedBall hx, hrx⟩
  obtain ⟨L₁, hL₁, hlog⟩ := densityPath_uniform_log_lipschitz_compact hS hF₀ hF₁
    (fun x hx ↦ hpos₀ x hx.2) (fun x hx ↦ hpos₁ x hx.2)
  let W := 1 + G + M + C + c + L / m
  have hLm : 0 ≤ L / m := div_nonneg hL.le hm.le
  have hW : 0 < W := by dsimp [W]; linarith
  have hGW : G ≤ W := by dsimp [W]; linarith
  have hMW : M ≤ W := by dsimp [W]; linarith
  have hCW : C ≤ W := by dsimp [W]; linarith
  have hcW : c ≤ W := by dsimp [W]; linarith
  have hLW : L / m ≤ W := by dsimp [W]; linarith
  let ψ := fun s : SmoothPathSolution e lat r B₀ F₀ F₁ ↦ fun x ↦ B₀ x + s.u x
  let f := fun s : SmoothPathSolution e lat r B₀ F₀ F₁ ↦ densityPath F₀ F₁ s.t
  have hψ (s) : ContDiff ℝ 4 (ψ s) := hB₀.add s.smooth
  have hψ₂ (s) : ContDiff ℝ 2 (ψ s) := (hψ s).of_le (by norm_num)
  have hfs (s) : ContDiff ℝ 2 (f s) := contDiff_densityPath hF₀ hF₁ s.t
  have hpc (s) : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (ψ s) x)).PosDef :=
    quaternionHessian_posDef_on_regular_sublevel (hr.of_le (by norm_num)) hreg (hψ₂ s)
      (hfs s).continuous (fun x hx ↦ densityPath_pos (hpos₀ x hx) (hpos₁ x hx) s.parameter)
      s.positive s.equation
  have hsell (s : SmoothPathSolution e lat r B₀ F₀ F₁) (x) (hx : r x ≤ 0) :=
    hell s.t s.parameter s.u s.smooth s.periodic s.zero s.positive s.equation x hx
  obtain ⟨α, D, hα, hα1, hD, hholder⟩ := OAI.Analysis.PDE.Elliptic.closed_hessian_holder_on_compact
    hr (hB₀.of_le (by norm_num)) (show IsOpen U from isOpen_ball) hK' hKU
    (fun x hx ↦ hK'closed hx) (fun x _ hx ↦ hreg x hx) hc hW hcW hL₁.le hL₂.le ψ f
    hψ (fun s ↦ (hfs s).continuous)
    (fun s x _ hx ↦ ((hgrad s.t s.parameter s.u s.smooth s.periodic s.zero s.positive
      s.equation x hx).2).trans hGW)
    (by
      intro s x _ hx
      rw [OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient (hψ₂ s)]
      exact (hhess s.t s.parameter s.u s.smooth s.periodic s.zero s.positive s.equation x hx).trans hMW)
    (fun s x _ hx ↦ hpc s x hx)
    (fun s x _ hx ↦ (logRealOperator_norm_le_of_symbol _ hc.le hC.le (hsell s x hx)).trans hCW)
    (by intro s x _ hx w; rw [logRealOperator_symbol]; exact (hsell s x hx w).1)
    (fun s x _ _ ↦ (hfs s).differentiable (by norm_num) x)
    (fun s x _ hx ↦ (densityPath_pos (hpos₀ x hx) (hpos₁ x hx) s.parameter).ne')
    (by
      intro s x _ hx
      have hd := hdata s.t s.parameter x hx
      have hp := densityPath_pos (hpos₀ x hx) (hpos₁ x hx) s.parameter
      change ‖fderiv ℝ (densityPath F₀ F₁ s.t) x‖ / |densityPath F₀ F₁ s.t x| ≤ W
      rw [abs_of_pos hp]
      exact (div_le_div₀ hL.le hd.2.2 hm hd.1).trans hLW)
    (fun s x _ hx ↦ s.equation x hx)
    (fun s x hx y hy ↦ hlog s.t s.parameter x (hUS x hx.1 hx.2.le) y (hUS y hy.1 hy.2.le))
    (fun s x hx w ↦ hlog₂ s.t s.parameter x hx.2.le w)
    (by intro s x _ hx; change B₀ x + s.u x = B₀ x; rw [s.zero x hx, add_zero])
  refine ⟨α, D, hα, hα1, hD, ?_⟩
  intro s x hx y hy
  have hh := hholder s x hx y hy
  rw [OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient_sub (hψ₂ s)] at hh
  simpa only [ψ, dist_eq_norm] using hh

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1577

noncomputable section WrapFile1578
open Set Module Metric
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_global_holder_densityPath_lattice {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hbase : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ α D : ℝ, 0 < α ∧ α < 1 ∧ 0 < D ∧
      ∀ s : SmoothPathSolution e lat r B₀ F₀ F₁, ∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ B₀ z + s.u z)) x -
          fderiv ℝ (fderiv ℝ (fun z ↦ B₀ z + s.u z)) y‖ ≤ D * (dist x y) ^ α := by
  let S := cthickening 1 (latticeSublevelCell e lat K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (isCompact_latticeSublevelCell e lat hK hr.continuous).cthickening.inter_right
      (isClosed_le hr.continuous continuous_const)
  obtain ⟨α, D, hα, hα1, hD, hholder⟩ := uniform_closed_holder_densityPath_lattice e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
    hS inter_subset_right
  obtain ⟨M, hM, hhess⟩ := uniform_hessian_bound_densityPath_lattice e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  refine ⟨α, D + 2 * M, hα, hα1, by positivity, ?_⟩
  exact lattice_holder_of_thickened_cell e lat hrper hbounded
    (fun s : SmoothPathSolution e lat r B₀ F₀ F₁ ↦ fderiv ℝ (fderiv ℝ (fun z ↦ B₀ z + s.u z)))
    (fun s ↦ (hBper.add s.periodic).fderiv.fderiv) hα.le hD.le hM.le
    (fun s x hx ↦ hhess s.t s.parameter s.u s.smooth s.periodic s.zero s.positive s.equation x hx)
    hholder

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1578

noncomputable section WrapFile1579
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_banach_bound_densityPath_lattice {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hbase : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef)
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} :
    ∃ α N : ℝ, 0 < α ∧ α < 1 ∧ 0 < N ∧
      ∃ Φ : SmoothPathSolution e lat r B₀ F₀ F₁ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      ∀ s, ‖Φ s‖ ≤ N ∧
        (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ s) x = B₀ x + s.u x) ∧
        (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (Φ s) x =
          fderiv ℝ (fun z ↦ B₀ z + s.u z) x) ∧
        (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Φ s) x =
          fderiv ℝ (fderiv ℝ (fun z ↦ B₀ z + s.u z)) x) ∧
        LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ s))) := by
  obtain ⟨α, H, hα, hα1, hH, hholder⟩ := uniform_global_holder_densityPath_lattice e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  obtain ⟨A, B, hA, hB, hgrad⟩ := uniform_value_gradient_densityPath_lattice e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  obtain ⟨M, hM, hhess⟩ := uniform_hessian_bound_densityPath_lattice e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  let N := 1 + A + B + M + H
  have hN : 0 < N := by dsimp [N]; linarith
  have hAN : A ≤ N := by dsimp [N]; linarith
  have hBN : B ≤ N := by dsimp [N]; linarith
  have hMN : M ≤ N := by dsimp [N]; linarith
  have hHN : H ≤ N := by dsimp [N]; linarith
  obtain ⟨Φ, hΦ⟩ := OAI.Analysis.Normed.Function.Holder.exists_uniform_C2Holder (isOpen_lt hr.continuous continuous_const)
    hΩK hα.le hN.le (fun s : SmoothPathSolution e lat r B₀ F₀ F₁ ↦ fun z ↦ B₀ z + s.u z)
    (fun s ↦ (hB₀.add s.smooth).of_le (by norm_num))
    (fun s x hx ↦ ((hgrad s.t s.parameter s.u s.smooth s.periodic s.zero s.positive
      s.equation x hx).1).trans hAN)
    (fun s x hx ↦ ((hgrad s.t s.parameter s.u s.smooth s.periodic s.zero s.positive
      s.equation x hx).2).trans hBN)
    (fun s x hx ↦ (hhess s.t s.parameter s.u s.smooth s.periodic s.zero s.positive
      s.equation x hx).trans hMN)
    (fun s x hx y hy ↦ (hholder s x hx y hy).trans
      (mul_le_mul_of_nonneg_right hHN (Real.rpow_nonneg dist_nonneg _)))
  refine ⟨α, N, hα, hα1, hN, Φ, ?_⟩
  intro s
  obtain ⟨hn, hv, hD, hD₂⟩ := hΦ s
  refine ⟨hn, hv, hD, hD₂, ?_⟩
  exact OAI.Analysis.Normed.Function.Holder.latticePeriodic_of_value_eq (hrper.comp (fun t ↦ t ≤ 0)) (Φ s)
    (fun z ↦ B₀ z + s.u z) (hBper.add s.periodic) hv

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1579

noncomputable section WrapFile1580
noncomputable section
open Set Module
open scoped Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathDataFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathDataFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathDataSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathDataSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure InteriorThirdPathData (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}) where
  exponent : ℝ
  exponent_pos : 0 < exponent
  exponent_lt_one : exponent < 1
  normBound : ℝ
  normBound_pos : 0 < normBound
  lower : ℝ
  lower_pos : 0 < lower
  upper : ℝ
  upper_nonneg : 0 ≤ upper
  densityBound : ℝ
  densityBound_nonneg : 0 ≤ densityBound
  jets : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK exponent
  jet_norm : ∀ s, ‖jets s‖ ≤ normBound
  jet_value : ∀ s (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.value (jets s) x = B₀ x+s.u x
  jet_first : ∀ s (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (jets s) x =
    fderiv ℝ (fun y => B₀ y+s.u y) x
  jet_second : ∀ s (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (jets s) x =
    fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y)) x
  coefficient_bounds : ∀ (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) (x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)), r x < 0 → ∀ v : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4),
    lower*‖v‖^2 ≤ inner ℝ v
      (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) v) ∧
    inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) v) ≤ upper*‖v‖^2
  density_norm : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, r x ≤ 0 →
    ‖fderiv ℝ (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ t) x‖ ≤ densityBound
  density_holder : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
    ‖fderiv ℝ (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ t) x-fderiv ℝ (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ t) y‖ ≤
      densityBound*dist x y^exponent

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nonempty_interiorThirdPathData
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hbase : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet (n+1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x-r₀ •
        (1 : Matrix (Fin (n+1)) (Fin (n+1)) (Quaternion ℝ)))).PosSemidef)
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} :
    Nonempty (InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) := by
  obtain ⟨α,R,hα,hα1,hR,Φ,hΦ⟩ := OAI.Analysis.PDE.Dirichlet.uniform_banach_bound_densityPath_lattice (hΩK := hΩK)
    e lat hK hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  obtain ⟨c,C,hc,hC,hlog⟩ := OAI.Analysis.PDE.Dirichlet.uniform_ellipticity_densityPath_lattice e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  obtain ⟨a,A,L,ha,hA,hL,hden⟩ := OAI.Analysis.PDE.Dirichlet.densityPath_uniform_bounds_lattice e lat hK
    hr.continuous hrper hbounded hne hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  obtain ⟨B,hB,hgrad⟩ := densityPath_uniform_gradient_holder_lattice e lat hK
    hr.continuous hrper hbounded F₀ F₁ hF₀ hF₁ hp₀ hp₁ hα.le hα1.le
  refine ⟨{
    exponent := α, exponent_pos := hα, exponent_lt_one := hα1
    normBound := R, normBound_pos := hR
    lower := a*c, lower_pos := mul_pos ha hc
    upper := A*C, upper_nonneg := (mul_pos hA hC).le
    densityBound := B, densityBound_nonneg := hB.le
    jets := Φ
    jet_norm := fun s => (hΦ s).1
    jet_value := fun s => (hΦ s).2.1
    jet_first := fun s => (hΦ s).2.2.1
    jet_second := fun s => (hΦ s).2.2.2.1
    coefficient_bounds := ?_
    density_norm := fun t ht => (hgrad t ht).1
    density_holder := fun t ht => (hgrad t ht).2 }⟩
  intro s x hx v
  apply OAI.Analysis.PDE.Dirichlet.detRealOperator_elliptic_bounds _ (s.positive x hx) ha.le hc.le hC.le
  · rw [s.equation x hx]
    exact ⟨(hden s.t s.parameter x hx.le).1,(hden s.t s.parameter x hx.le).2.1⟩
  · exact hlog s.t s.parameter s.u s.smooth s.periodic s.zero s.positive s.equation x hx.le

end OAI.Analysis.PDE.Schauder
end
end WrapFile1580

noncomputable section WrapFile1582
noncomputable section
open Set Module InnerProductSpace
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.closed_coefficient_bounds
    {e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 4 B₀) (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁)
    (x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hx : r x ≤ 0) (v : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) :
    d.lower*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) v) ∧
    inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) v) ≤ d.upper*‖v‖^2 := by
  let f := fun x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) => inner ℝ v
    (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) v)
  have hcA : Continuous (fun x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) => OAI.Analysis.PDE.Dirichlet.detRealOperator
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x)) :=
    (OAI.Analysis.PDE.Dirichlet.contDiff_detRealOperator n 1).continuous.comp
      (OAI.Analysis.PDE.Dirichlet.continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ((hB₀.add s.smooth).of_le (by norm_num)))
  have hcf : Continuous f := continuous_const.inner (hcA.clm_apply continuous_const)
  have hi : interior {x | r x ≤ 0} ⊆ {x | d.lower*‖v‖^2 ≤ f x} ∩ {x | f x ≤ d.upper*‖v‖^2} := by
    intro y hy
    exact d.coefficient_bounds s y (OAI.Analysis.PDE.Dirichlet.neg_of_mem_interior_regular_sublevel hreg hy) v
  exact closure_minimal hi
    ((isClosed_le (continuous_const : Continuous fun _ => d.lower*‖v‖^2) hcf).inter
      (isClosed_le hcf (continuous_const : Continuous fun _ => d.upper*‖v‖^2)))
    (OAI.Analysis.PDE.Dirichlet.sublevel_subset_closure_interior hr hreg hx)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem path_equation_on_closed_sublevel
    {e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) :
    ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) =
      OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ s.t x := by
  exact OAI.Analysis.PDE.Dirichlet.equality_on_regular_sublevel_of_interior hr hreg
    (OAI.Analysis.PDE.Dirichlet.continuous_mooreHessian OAI.Analysis.Calculus.Quaternion.fourSlots ((hB₀.add s.smooth).of_le (by norm_num)))
    (OAI.Analysis.PDE.Dirichlet.contDiff_densityPath hF₀ hF₁ s.t).continuous
    (fun x hx => s.equation x (OAI.Analysis.PDE.Dirichlet.neg_of_mem_interior_regular_sublevel hreg hx))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem log_bounds_of_determinant_bounds
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {a b c C : ℝ} (ha : 0 < a) (_ : 0 < b) (hc : 0 ≤ c) (_ : 0 ≤ C)
    (hdet : a ≤ OAI.OLinearAlgebra.Moore.mooreDet n A ∧ OAI.OLinearAlgebra.Moore.mooreDet n A ≤ b)
    (hcoeff : ∀ v : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), c*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator A v) ∧
      inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator A v) ≤ C*‖v‖^2) (v : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) :
    (c/b)*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator A v) ∧
    inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator A v) ≤ (C/a)*‖v‖^2 := by
  have hd : 0 < OAI.OLinearAlgebra.Moore.mooreDet n A := ha.trans_le hdet.1
  rw [OAI.Analysis.PDE.Dirichlet.logRealOperator_eq_smul_detRealOperator,smul_apply,real_inner_smul_right]
  constructor
  · calc
      (c/b)*‖v‖^2 = b⁻¹*(c*‖v‖^2) := by ring
      _ ≤ (OAI.OLinearAlgebra.Moore.mooreDet n A)⁻¹*inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator A v) :=
        mul_le_mul (inv_anti₀ hd hdet.2) (hcoeff v).1 (by positivity) (by positivity)
  · calc
      (OAI.OLinearAlgebra.Moore.mooreDet n A)⁻¹*inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator A v) ≤ a⁻¹*(C*‖v‖^2) :=
        mul_le_mul (inv_anti₀ ha hdet.1) (hcoeff v).2
          (le_trans (by positivity) (hcoeff v).1) (by positivity)
      _ = (C/a)*‖v‖^2 := by ring

end OAI.Analysis.PDE.Schauder
end
end WrapFile1582

noncomputable section WrapFile1807
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nonempty_initialPathData
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ ∞ B₀) (hF : ContDiff ℝ ∞ F)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hFp : LatticePeriodic e lat F)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hbase : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet (n+1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hpos : ∀ x, r x ≤ 0 → 0 < F x) :
    Nonempty (OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ (initialDensity B₀ r) F hΩK) := by
  have hF₀ := contDiff_initialDensity_infty hB₀ hr
  have hp₀ := initialDensity_periodic e lat hBp hrp
  have hpos₀ : ∀ x, r x ≤ 0 → 0 < initialDensity B₀ r x := fun x hx =>
    initialDensity_pos (hB₀.of_le (by simp)) (hr.of_le (by simp)) (hbase x hx) (hrpos x hx)
  obtain ⟨r₀,hr₀,hshift⟩ := uniform_defining_hessian_shift (by omega) e lat hK
    (hr.of_le (by simp)) hrp hbounded hne hrpos
  exact OAI.Analysis.PDE.Schauder.nonempty_interiorThirdPathData e lat hK
    (hr.of_le (by simp)) (hB₀.of_le (by simp)) (hF₀.of_le (by simp)) (hF.of_le (by simp))
    hrp hBp hp₀ hFp hbounded hne hreg hr₀ hpos₀ hpos hbase hdet hshift

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1807
