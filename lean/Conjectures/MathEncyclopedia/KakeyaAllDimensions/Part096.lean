import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part087
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part088
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part089
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part090

noncomputable section WrapFile0761
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix MeasureTheory OAI.Analysis.PDE.Energy OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_lattice_combined_energy_weak_bound {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1))
    (R₀ : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (e : Fin 3 → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (a : ℝ) (ha : 0 < a)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    (hAp : ∀ (j : Fin (d + 1)) x, A (x + physicalCellPeriod c R₀ j) = A x)
    (hdiv : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a, ∀ j,
      OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hBp : ∀ (j : Fin (d + 1)) x, B (x + physicalCellPeriod c R₀ j) = B x)
    (hup : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R₀ j) = u x)
    (hcommon : ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4) →
      OAI.Analysis.PDE.Green.physicalFullDefining d a x = 0 → ∃ w : Fin (d + 2) → Quaternion ℝ, w ≠ 0 ∧
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e (OAI.Analysis.PDE.Green.physicalFullDefining d a) x *ᵥ w = 0 ∧
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
        star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) ⬝ᵥ w = 0)
    {lam : ℝ} (hlam : 0 < lam)
    (hApos : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a, (OAI.OLinearAlgebra.Moore.complexify (A x)).PosSemidef)
    (hBpos : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a,
      (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x).submatrix Fin.succ Fin.succ)).PosSemidef)
    (hDpos : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a,
      (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix Fin.succ Fin.succ)).PosDef)
    (hequation : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a,
      OAI.OLinearAlgebra.Moore.mooreDet (d + 1) ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix Fin.succ Fin.succ) =
        lam * (A x 0 0).re)
    (hann : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a, OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0)
    (hBdet : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a, OAI.OLinearAlgebra.Moore.mooreDet (d + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0)
    {ε G : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hboundary : ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4) →
      OAI.Analysis.PDE.Green.physicalFullDefining d a x = 0 → u x = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) ᵥ* A x‖ ≤ ε ∧
        ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x‖ ≤ G)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ} (hη : ContDiff ℝ 3 η) (hηs : HasCompactSupport η)
    (hηpos : ∀ z, 0 ≤ η z)
    (hηann : ∀ z ∈ tsupport η, a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ < 4) :
    (∫ z, Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R₀ a) A B u z) ≤
      |(physicalCellLatticeMap c R₀).toLinearEquiv.toLinearMap.det| *
        ((d + 2 : ℕ) * ε * G * OAI.Analysis.PDE.Green.physicalCutoffConstant b * ∫ z, η z) := by
  let T := OAI.Analysis.PDE.Green.energyComplexTime '' tsupport η
  have hT : IsCompact T := hηs.image (by unfold OAI.Analysis.PDE.Green.energyComplexTime; fun_prop)
  have hTann : ∀ τ ∈ T, a < ‖τ‖ ∧ ‖τ‖ < 4 := by
    rintro τ ⟨z, hz, rfl⟩
    exact hηann z hz
  obtain ⟨R, hR, hReq, hRneg, hRnonpos, hRreg⟩ :=
    OAI.Analysis.PDE.Green.exists_physical_joint_regular_extension (d := d) a ha hT (fun τ hτ => (hTann τ hτ).1.le)
  obtain ⟨L, hL, hLs⟩ := OAI.Analysis.PDE.Green.exists_time_test_box hηs
  let lo := OAI.Analysis.PDE.Green.physicalTimeBoxLower c L
  let hi := OAI.Analysis.PDE.Green.physicalTimeBoxUpper c L
  let r := fun x => R (OAI.Analysis.PDE.Green.fullPhysicalProjection d x)
  let S := euclideanLatticeCell c (physicalCellLatticeMap c R₀) lo hi ∩ {x | r x < 0}
  have hr : ContDiff ℝ 2 r := (hR.of_le (by norm_num)).comp (OAI.Analysis.PDE.Green.fullPhysicalProjection d).contDiff
  have hbox : MeasurableSet (OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc lo hi) :=
    (isClosed_Icc.preimage (OAI.Analysis.PDE.Green.euclideanCoordinates c).continuous).measurableSet
  have hTmem (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (hx : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η) : (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1 ∈ T := by
    rw [OAI.Analysis.PDE.Green.fullPhysicalProjection_fst]
    exact mem_image_of_mem OAI.Analysis.PDE.Green.energyComplexTime hx
  have hactive (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ S)
      (hz : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η) : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a := by
    exact ⟨hTann _ (hTmem x hz), (hRneg _ (hTmem x hz) _).mp hx.2⟩
  have hbound (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (hz : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η) (hx : r x ≤ 0) :
      ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2‖ ≤ 28 := by
    have ht := hTann _ (hTmem x hz)
    have hraw := (hRnonpos _ (hTmem x hz) _).mp hx
    have hh := OAI.Analysis.Calculus.Current.physical_fiber_collar_norm_bound a (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1
      (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2 ha ht.1.le (hraw.trans (by norm_num))
    linarith
  have hboundary' (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (hxT : (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1 ∈ T) (hx : r x = 0) :
      ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r y) ᵥ* A y‖ ≤ ε ∧ ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u y‖ ≤ G :=
    OAI.Analysis.PDE.Green.physical_extension_local_boundary_data a R hReq hRnonpos hTann e A u ε G hboundary hxT hx
  have hreg (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : r x = 0) :
      fderiv ℝ r x ≠ 0 ∨ (fun y => η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 y)) =ᶠ[𝓝 x] (fun _ => 0) :=
    OAI.Analysis.PDE.Green.fullPhysical_extension_regular_or_test_zero (hR.of_le (by norm_num)) (Subset.refl T) hRreg x hx
  have hcommon' (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : r x = 0) :
      ((∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) ∧
        ∃ w : Fin (d + 2) → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 y)) =ᶠ[𝓝 x] (fun _ => 0) := by
    by_cases hxT : (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1 ∈ T
    · refine Or.inl ⟨(hboundary' x hxT hx).mono (fun y hy hy0 => (hy hy0).1), ?_⟩
      apply OAI.Analysis.PDE.Green.physical_extension_common_kernel a R hReq hRnonpos e B hxT hx
      exact hcommon x (hTann _ hxT)
        ((OAI.Analysis.PDE.Green.physical_extension_boundary_germ a R hReq hRnonpos hxT hx).eq_of_nhds.symm.trans hx)
    · exact Or.inr (OAI.Analysis.PDE.Green.time_test_eventually_zero_of_notMem (Subset.refl T) hxT)
  have hdiv' (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ S) :
      (∀ j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 y)) =ᶠ[𝓝 x] (fun _ => 0) := by
    by_cases hz : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η
    · exact Or.inl (hdiv x (hactive x hx hz))
    · exact Or.inr (OAI.Analysis.PDE.Green.time_test_zero_off_tsupport hz)
  have hWbase : ∀ j : ℕ, (∫ x in OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc lo hi,
      OAI.Analysis.PDE.Green.normalCutoffWeight (r x) j * ‖η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x)‖) ≤
      OAI.Analysis.PDE.Green.physicalCutoffConstant b * ∫ z, ‖η z‖ :=
    (Classical.choose_spec (OAI.Analysis.PDE.Green.exists_uniform_physical_weighted_cutoff_bound b)).2
      a ha T (fun τ hτ => ⟨(hTann τ hτ).1.le, (hTann τ hτ).2.le⟩)
      R hR.continuous hReq hRneg _ hbox (OAI.Analysis.PDE.Green.isBounded_euclidean_cell c lo hi)
      (OAI.Analysis.PDE.Green.physicalTimeBox_fiber_subset c b L) η hη.continuous
      (hη.continuous.integrable_of_hasCompactSupport hηs) (Subset.refl T)
  have hW : ∀ j : ℕ, (∫ x in Icc lo hi,
      OAI.Analysis.PDE.Green.normalCutoffWeight (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (physicalCellLatticeMap c R₀ x))) j *
        ‖η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (physicalCellLatticeMap c R₀ x)))‖) ≤
      OAI.Analysis.PDE.Green.physicalCutoffConstant b * ∫ z, ‖η z‖ := by
    intro j
    simp_rw [r, physicalCellLatticeMap_cutoff_weight]
    have heq := (OAI.Analysis.PDE.Green.measurePreserving_euclideanCoordinates c).setIntegral_preimage_emb
      (OAI.Analysis.PDE.Green.euclideanCoordinates c).toHomeomorph.measurableEmbedding
      (fun y => OAI.Analysis.PDE.Green.normalCutoffWeight (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y)) j *
        ‖η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y))‖) (Icc lo hi)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at heq
    rw [← heq]
    exact hWbase j
  have hfaceA : CompatibleLatticeFaces c (physicalCellLatticeMap c R₀) lo hi r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u (fun x => η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x))) := by
    apply physical_lattice_secondGreen_faces c R₀ L R η hLs hbound _ u _ hup
    intro p q j x
    rw [hAp j x]
  have hfaceC := physical_lattice_cofactor_faces c R₀ L R η hLs hbound e B u hBp hup
  have hweak := combined_fiber_energy_lattice_weak_bound e he c (physicalCellLatticeMap c R₀) lo hi
    (OAI.Analysis.PDE.Green.physicalTimeBoxLower_le_upper c hL.le) hA hAh hdiv' hr hB hu hη hηpos
    (fun x _ hx => hreg x hx) hcommon' hlam
    (fun x hx hz => hApos x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => hDpos x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => hequation x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => hann x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => hBdet x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz t ht => OAI.Analysis.PDE.Green.spatial_hessian_segment_posSemidef e
      (hB.of_le (by norm_num)) (hu.of_le (by norm_num)) x
      (hBpos x (hactive x hx (OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz)))
      (hDpos x (hactive x hx (OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz))).posSemidef ht)
    hε hG hW
    (fun x _ hx => by
      by_cases hxT : (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1 ∈ T
      · exact Or.inl ⟨OAI.Analysis.PDE.Green.fullPhysical_extension_regular (hR.of_le (by norm_num))
          (hRreg _ hxT _ hx), hboundary' x hxT hx⟩
      · exact Or.inr (OAI.Analysis.PDE.Green.time_test_eventually_zero_of_notMem (Subset.refl T) hxT))
    hfaceA hfaceC
  have heq := physicalLatticeTimeBox_weak_energy_eq c b R₀ L a ha η
    (fun z hz => ⟨(hηann z hz).1.le, (hηann z hz).2.le⟩)
    (fun z hz j => ⟨(hLs z hz j).1.le, (hLs z hz j).2.le⟩) R
    (fun z hz q => hRneg _ (mem_image_of_mem OAI.Analysis.PDE.Green.energyComplexTime hz) q) e lam A B u
  change (∫ z, Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam
    (euclideanLatticeCell c (physicalCellLatticeMap c R₀) lo hi ∩ {x | r x < 0}) A B u z) ≤
      |(physicalCellLatticeMap c R₀).toLinearEquiv.toLinearMap.det| *
        ((d + 2 : ℕ) * ε * G * (OAI.Analysis.PDE.Green.physicalCutoffConstant b * ∫ z, ‖η z‖)) at hweak
  rw [heq] at hweak
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hηpos _), mul_assoc] using hweak

end OAI.Analysis.PDE.Concentration
end
end WrapFile0761

noncomputable section WrapFile0762
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_combined_energy_weak_bound {d m k : ℕ} {ι : Type*} [Fintype ι]
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv d j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    {lam : ℝ} (hlam : 0 < lam) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hu : ContDiff ℝ 3 u)
    (hup : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R j) = u x)
    (hDpos : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a,
      (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * physicalBackground d y + u y) x).submatrix Fin.succ Fin.succ)).PosDef)
    (hequation : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a,
      OAI.OLinearAlgebra.Moore.mooreDet (d + 1) ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * physicalBackground d y + u y) x).submatrix Fin.succ Fin.succ) =
          lam * (physicalLatticeCurrent R h a κ cR cI v x 0 0).re)
    {ε G : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hboundary : ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧
        ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4) → OAI.Analysis.PDE.Green.physicalFullDefining d a x = 0 →
      u x = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) ᵥ*
          physicalLatticeCurrent R h a κ cR cI v x‖ ≤ ε ∧
        ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots u x‖ ≤ G)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ} (hη : ContDiff ℝ 3 η) (hηs : HasCompactSupport η)
    (hηpos : ∀ z, 0 ≤ η z)
    (hηann : ∀ z ∈ tsupport η, a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ < 4) :
    (∫ z, Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy OAI.Analysis.Calculus.Quaternion.threeSlots lam
      (physicalLatticeEnergyCell R a) (physicalLatticeCurrent R h a κ cR cI v)
        (fun y => lam * physicalBackground d y) u z) ≤
      |(physicalCellLatticeMap c R).toLinearEquiv.toLinearMap.det| *
        ((d + 2 : ℕ) * ε * G * OAI.Analysis.PDE.Green.physicalCutoffConstant b * ∫ z, η z) := by
  let A := extendedPhysicalLatticeCurrent R h a ha κ cR cI v
  let B := fun y => lam * extendedPhysicalBackground d a ha y
  have hBgerm (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖) (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) :
      B =ᶠ[𝓝 x] (fun y => lam * physicalBackground d y) := by
    have hg := (extendedPhysical_fields_eq_near R h a ha κ cR cI v x ht hr).2
    filter_upwards [hg] with y hy
    exact congrArg (fun q : ℝ => lam * q) hy
  have hD (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) :
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => B y + u y) x =
        OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => lam * physicalBackground d y + u y) x := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ
    filter_upwards [hBgerm x hx.1.1.le hx.2.le] with y hy
    exact congrArg (fun q : ℝ => q + u y) hy
  have hB (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖) (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) :
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B x =
        lam • OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x :=
    extendedPhysicalBackground_scaled_hessian a ha lam x ht hr
  have hAeq (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖) (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) :
      A x = physicalLatticeCurrent R h a κ cR cI v x :=
    (extendedPhysical_fields_eq_near R h a ha κ cR cI v x ht hr).1.eq_of_nhds
  have hdiv (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) (j) :
      OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0 := by
    have hg := (extendedPhysical_fields_eq_near R h a ha κ cR cI v x hx.1.1.le hx.2.le).1
    change A =ᶠ[𝓝 x] physicalLatticeCurrent R h a κ cR cI v at hg
    rw [hg.fderiv_eq]
    exact physicalLatticeCurrent_strongDivergence_zero R h a hh κ cR cI v x
      (physicalNullHeight_ne_zero_on_domain ha hx) j
  have hcommon (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (ht : a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4)
      (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x = 0) :
      ∃ w : Fin (d + 2) → Quaternion ℝ, w ≠ 0 ∧
        OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x *ᵥ w = 0 ∧
        OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B x *ᵥ w = 0 ∧
        star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) ⬝ᵥ w = 0 := by
    have hy : physicalNullHeight d x ≠ 0 := norm_pos_iff.mp
      (ha.trans_le (physicalNullHeight_on_closed_fiber d a ha x ht.1.le hr.le))
    obtain ⟨w, hw, hrw, hBw, hgw⟩ := physicalFullDefining_common_kernel d a ha.ne' x hy
    refine ⟨w, hw, hrw, ?_, hgw⟩
    rw [hB x ht.1.le hr.le, Matrix.smul_mulVec, hBw, smul_zero]
  have hApos (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) :
      (OAI.OLinearAlgebra.Moore.complexify (A x)).PosSemidef := by
    rw [hAeq x hx.1.1.le hx.2.le]
    exact physicalLatticeCurrent_posSemidef R h a hh κ cR cI v x
      (physicalNullHeight_ne_zero_on_domain ha hx)
  have hBpos (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) :
      (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B x).submatrix Fin.succ Fin.succ)).PosSemidef := by
    have hp : (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B x)).PosSemidef := by
      rw [hB x hx.1.1.le hx.2.le, OAI.OLinearAlgebra.Moore.complexify_real_smul]
      exact (physicalBackground_hessian_posSemidef x
        (physicalNullHeight_ne_zero_on_domain ha hx)).smul hlam.le
    exact hp.submatrix (fun i : Fin (d + 1) × Fin 2 => (i.1.succ, i.2))
  have hann (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) :
      OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B x) = 0 := by
    rw [OAI.OLinearAlgebra.Moore.realTrace_mul_comm, hAeq x hx.1.1.le hx.2.le, hB x hx.1.1.le hx.2.le,
      Matrix.smul_mul, physicalBackground_mul_latticeCurrent_zero R h a hh ha.ne' κ cR cI v x
        (physicalNullHeight_ne_zero_on_domain ha hx), smul_zero]
    simp [OAI.OLinearAlgebra.Moore.realTrace]
  have hBdet (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) :
      OAI.OLinearAlgebra.Moore.mooreDet (d + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B x) = 0 := by
    rw [hB x hx.1.1.le hx.2.le, OAI.OLinearAlgebra.Moore.mooreDet_smul,
      physicalBackground_mooreDet_zero d x (physicalNullHeight_ne_zero_on_domain ha hx), mul_zero]
  have hw := physical_lattice_combined_energy_weak_bound c b R OAI.Analysis.Calculus.Quaternion.threeSlots
    OAI.Analysis.Calculus.Quaternion.threeSlots_orthonormal a ha
    ((contDiff_extendedPhysicalLatticeCurrent R h a hh ha κ cR cI v).of_le (by simp))
    (extendedPhysicalLatticeCurrent_isHermitian R h a hh ha κ cR cI v)
    (fun j x => extendedPhysicalLatticeCurrent_cellPeriod c R h a ha κ cR cI v j
      (fun i => hfreq i j) x) hdiv
    ((contDiff_const.mul (contDiff_extendedPhysicalBackground d a ha)).of_le (by simp)) hu
    (fun j x => congrArg (fun q : ℝ => lam * q) (extendedPhysicalBackground_cellPeriod c R a ha j x))
    hup hcommon hlam hApos hBpos
    (fun x hx => by rw [hD x hx]; exact hDpos x hx)
    (fun x hx => by
      have hAx := hAeq x hx.1.1.le hx.2.le
      dsimp only [A] at hAx
      rw [hD x hx, hAx]
      exact hequation x hx)
    hann hBdet hε hG
    (fun x ht hr => by
      have hAx := hAeq x ht.1.le hr.le
      dsimp only [A] at hAx
      rw [hAx]
      exact hboundary x ht hr)
    hη hηs hηpos hηann
  convert hw using 1
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : Laplacian.laplacian η z = 0
  · simp only [hz, zero_mul]
  · rw [extendedPhysical_energy_eq R h a ha κ cR cI v OAI.Analysis.Calculus.Quaternion.threeSlots lam u z
      (hηann z (OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz)).1.le]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0762

noncomputable section WrapFile0764
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetEnergy {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (κ cR cI : ι → ℝ)
    (v : ι → Fin d → ℝ) (lam : ℝ) (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ) :=
  OAI.Analysis.PDE.Green.setFiberCombinedEnergy OAI.Analysis.Calculus.Quaternion.threeSlots lam (physicalLatticeEnergyCell R a)
    (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground d x) u

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_energy_nonneg_of_equation {n m : ℕ} {ι : Type*} [Fintype ι]
    (c : (Fin (n + 3) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ}
    (hu : ContDiff ℝ 3 u)
    (hup : ∀ (j : Fin (n + 2)) x, u (x + physicalCellPeriod c R j) = u x)
    (hu0 : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a, u x ≤ 0)
    (huz : ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ ∧
      ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ < 4) → OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a x = 0 → u x = 0)
    (hDpos : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
      (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * physicalBackground (n + 1) y + u y) x).submatrix Fin.succ Fin.succ)).PosDef)
    (hequation : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
      OAI.OLinearAlgebra.Moore.mooreDet (n + 2) ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * physicalBackground (n + 1) y + u y) x).submatrix Fin.succ Fin.succ) =
          lam * (physicalLatticeCurrent R h a κ cR cI v x 0 0).re)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : z ∈ physicalEnergyAnnulus a) :
    0 ≤ packetEnergy R h a κ cR cI v lam u z := by
  have hd (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z))) :
      OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a := by
    refine ⟨?_, ?_⟩
    · simpa only [OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using And.intro hz.1 hz.2
    · apply physicalLatticeEnergyCell_fiber_defining_neg R a z
      rwa [physicalLatticeEnergyCell_fiber]
  apply (actual_packet_energy_comparison R h a hh ha κ cR cI v lam hlam z hz.1.le hz.2.le hu
    (physicalCellPeriod_to_fiberPeriod c R hup z) ?_
    (fun y hy => hu0 _ (hd y hy)) ?_ ?_).1
  · intro y hy
    apply huz
    · simpa only [OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using And.intro hz.1 hz.2
    · simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
        Function.comp_apply] using hy
  · intro y hy
    rw [packetPotential_spatial_hessian lam (hu.of_le (by norm_num)) z y
      (physicalNullHeight_ne_zero_on_domain ha (hd y hy))]
    exact (hDpos _ (hd y hy)).posSemidef
  · intro y hy
    rw [packetPotential_spatial_hessian lam (hu.of_le (by norm_num)) z y
      (physicalNullHeight_ne_zero_on_domain ha (hd y hy))]
    exact hequation _ (hd y hy)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetPropagationError {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (ε G : ℝ) : ℝ :=
  |(physicalCellLatticeMap c R).toLinearEquiv.toLinearMap.det| *
    ((d + 2 : ℕ) * ε * G * OAI.Analysis.PDE.Green.physicalCutoffConstant b)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetPropagationError_nonneg {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) {ε G : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G) :
    0 ≤ packetPropagationError c b R ε G := by
  unfold packetPropagationError
  exact mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hε) hG)
    (OAI.Analysis.PDE.Green.physicalCutoffConstant_nonneg b))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_actual_packet_energy_cylinder_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (n m k : ℕ) (ι : Type) [Fintype ι]
      (c : (Fin (n + 3) × Fin 3) ≃ Fin (m + 1))
      (b : (Fin (n + 2) × Fin 3) ≃ Fin (k + 1))
      (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)) (h a : ℝ),
    0 < h → 0 < a → 4 * a ≤ 1 →
    ∀ (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ),
    (∀ i j, ∃ l : ℤ, inner ℝ (packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ) * (2 * Real.pi) / 100) →
    ∀ (lam : ℝ), 0 < lam → ∀ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ, ContDiff ℝ ∞ u →
    (∀ (j : Fin (n + 2)) x, u (x + physicalCellPeriod c R j) = u x) →
    (∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a, u x ≤ 0) →
    (∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
      (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * physicalBackground (n + 1) y + u y) x).submatrix Fin.succ Fin.succ)).PosDef) →
    (∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
      OAI.OLinearAlgebra.Moore.mooreDet (n + 2) ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * physicalBackground (n + 1) y + u y) x).submatrix Fin.succ Fin.succ) =
          lam * (physicalLatticeCurrent R h a κ cR cI v x 0 0).re) →
    ∀ ε G : ℝ, 0 ≤ ε → 0 ≤ G →
    (∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ ∧
        ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ < 4) → OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a x = 0 →
      u x = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a) x) ᵥ*
          physicalLatticeCurrent R h a κ cR cI v x‖ ≤ ε ∧
        ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots u x‖ ≤ G) → ∀ θ : ℝ,
    (∫ t in (1 : ℝ)..2, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      packetEnergy R h a κ cR cI v lam u (cylinderEnergyEquiv (cylinderPoint t (2 * a) φ))) ≤
      C * (1 + |Real.log (2 * a)|) ^ 3 *
        (packetEnergy R h a κ cR cI v lam u (cylinderEnergyEquiv (cylinderPoint 0 (4 * a) θ)) +
          4 * packetPropagationError c b R ε G) := by
  obtain ⟨C, hC, hc⟩ := exists_packetEnergy_cylinder_constant
  refine ⟨C, hC, ?_⟩
  intro n m k ι inst c b R h a hh ha ha4 κ cR cI v hfreq lam hlam u hu hup hu0 hD hPDE
    ε G hε hG hboundary θ
  apply hc (n + 1) ι R h a hh ha ha4 κ cR cI v OAI.Analysis.Calculus.Quaternion.threeSlots lam u hu
    (packetPropagationError c b R ε G) (packetPropagationError_nonneg c b R hε hG) ?_ ?_ θ
  · intro η hη hηs hs hp
    have hw := packet_combined_energy_weak_bound c b R h a hh ha κ cR cI v hfreq hlam
      (hu.of_le (by simp)) hup hD hPDE hε hG hboundary (hη.of_le (by simp)) hηs hp hs
    simpa only [packetPropagationError, mul_assoc] using hw
  · intro z hz
    exact packet_energy_nonneg_of_equation c R h a hh ha κ cR cI v hlam
      (hu.of_le (by simp)) hup hu0 (fun x ht hr => (hboundary x ht hr).1) hD hPDE z hz

end OAI.Analysis.PDE.Concentration
end
end WrapFile0764

noncomputable section WrapFile1709
open Set Module InnerProductSpace
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance mooreGlobalFirstGroup : NormedAddCommGroup (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance mooreGlobalFirstSpace : NormedSpace ℝ (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance mooreGlobalSecondGroup : NormedAddCommGroup
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance mooreGlobalSecondSpace : NormedSpace ℝ
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_periodic_moore_schauder
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    (r : CoordinateSpace n 4 → ℝ) (hr : ContDiff ℝ 3 r)
    (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    UniformPeriodicMooreSchauderEstimate e b hΩD α := by
  intro lam M hlam hM
  let L := (flattenFourSlots n).symm
  let e' := L.toContinuousLinearEquiv.trans e
  let r' := r ∘ L
  have hgeometry := fourSlot_schauder_geometry e b hr hrp hbounded hreg
  have hΩD' : L ⁻¹' {x | r x < 0} ⊆ L ⁻¹' {x | r x ≤ 0} := preimage_mono hΩD
  obtain ⟨C, hC, hest⟩ := uniform_periodic_schauder (m := n * 4) (by omega)
    e' b hK r' hgeometry.1 hgeometry.2.1 hgeometry.2.2.1 hgeometry.2.2.2
    (hΩD := hΩD') hα hα1 hlam hM.le hM.le
  refine ⟨C, hC, ?_⟩
  intro ψ hψ _hψp _hpos hlower hnorm hholder B hB F hFn hFh U _hUD u hu hup hu0 hU0 hU1 hU2 heq
  let A := fun x => detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
  let A' := fun x => isometryConjugate L (A (L x))
  have hAc : Continuous A := continuous_moore_schauder_coefficient (hψ.of_le (by simp))
  have hA'c : Continuous A' := continuous_isometryConjugate_field L A hAc
  have hA's : ∀ x, r' x ≤ 0 → (A' x).toLinearMap.IsSymmetric := by
    intro x _
    exact isometryConjugate_isSymmetric L _ (detRealOperator_isSymmetric _)
  have hA'l : ∀ x, r' x ≤ 0 → ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A' x v) := by
    intro x hx v
    calc
      lam * ‖v‖ ^ 2 = lam * ‖L v‖ ^ 2 := by rw [L.norm_map]
      _ ≤ inner ℝ (L v) (A (L x) (L v)) := hlower (L x) hx (L v)
      _ = inner ℝ (A (L x) (L v)) (L v) := real_inner_comm _ _
      _ = inner ℝ (A' x v) v := (inner_isometryConjugate L (A (L x)) v v).symm
      _ = inner ℝ v (A' x v) := real_inner_comm _ _
  have hA'n : ∀ x, r' x ≤ 0 → ‖A' x‖ ≤ M := by
    intro x hx
    simpa only [A', norm_isometryConjugate] using hnorm (L x) hx
  have hA'u : ∀ x, r' x ≤ 0 → ∀ v, inner ℝ v (A' x v) ≤ M * ‖v‖ ^ 2 := by
    intro x hx v
    exact inner_operator_upper_of_norm_le _ (hA'n x hx) v
  have hA'h : ∀ x, r' x ≤ 0 → ∀ y, r' y ≤ 0 →
      ‖A' x - A' y‖ ≤ M * dist x y ^ α := by
    intro x hx y hy
    exact isometryConjugate_holder L A hholder hx hy
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  obtain ⟨W, hwu, hWnorm, hW0, hW1, hW2⟩ :=
    exists_C2Holder_isometry_pullback hΩ hΩD hα.le L u hu U hU0 hU1 hU2
  have hwperiodic : LatticePeriodic e' b (u ∘ L) := hup.comp_domain_equiv L.toContinuousLinearEquiv
  have hwzero : ∀ x, r' x = 0 → (u ∘ L) x = 0 := by
    intro x hx
    change r (L x) = 0 at hx
    exact hu0 (L x) hx.le (not_lt.mpr hx.ge)
  have hF'n : ∀ x, r' x ≤ 0 → |(F ∘ L) x| ≤ B := by
    intro x hx
    exact hFn ⟨L x, hx⟩
  have hF'h : ∀ x, r' x ≤ 0 → ∀ y, r' y ≤ 0 →
      |(F ∘ L) x - (F ∘ L) y| ≤ B * dist x y ^ α := by
    intro x hx y hy
    simpa only [Function.comp_apply, Subtype.dist_eq, L.isometry.dist_eq] using
      hFh ⟨L x, hx⟩ ⟨L y, hy⟩
  have heq' : ∀ x, r' x ≤ 0 → OAI.Analysis.PDE.Elliptic.ellipticTrace A' (u ∘ L) x = (F ∘ L) x := by
    intro x hx
    rw [ellipticTrace_isometry_pullback L A u (hu.of_le (by norm_num))]
    exact ellipticTrace_eq_of_moore_jet_equation
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u (hu.of_le (by norm_num)) U hU2 F heq (L x) hx
  have hWvalue : ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value W‖ ≤ ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value U‖ := by
    apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    intro x
    rw [hW0, ← hU0 ⟨L x, x.property⟩]
    exact (OAI.Analysis.Normed.Function.Holder.C2Holder.value U).norm_coe_le_norm _
  calc
    ‖U‖ = ‖W‖ := hWnorm.symm
    _ ≤ C * (B + ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value W‖) :=
      hest A' hA'c hA's hA'l hA'u hA'n hA'h (u ∘ L) hwu hwperiodic hwzero
        (F ∘ L) B hB hF'n hF'h heq' W hW0 hW1 hW2
    _ ≤ C * (B + ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value U‖) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hWvalue) hC.le

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1709

noncomputable section WrapFile1721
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
theorem exists_C3_moore_dirichlet_solution_unconditional
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat,
      ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖v‖ ≤ C * ‖f‖ ∧
        v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
        ∀ x : {x | r x ≤ 0}, OAI.OLinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
          (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) =
            OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x := by
  exact exists_C3_moore_dirichlet_solution_of_uniform_schauder
    hn e lat hK hr hrp hbounded hreg hrpos hα hα1.le
    (uniform_periodic_moore_schauder hn e lat hK r (hr.of_le (by simp))
      hrp hbounded hreg hα hα1) ψ hψ hψp hψpos

omit [FiniteDimensional ℝ P] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDirichletSolvable_unconditional
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) :
    MooreDirichletSolvable e lat hΩD α (fun x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) :=
  mooreDirichletSolvable_of_bounded e lat _
    (exists_C3_moore_dirichlet_solution_unconditional
      hn e lat hK hr hrp hbounded hreg hrpos hα hα1 ψ hψ hψp hψpos)

omit [FiniteDimensional ℝ P] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodicMooreDirichlet_derivative_equiv_unconditional
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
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
  exact exists_periodicMooreDirichlet_derivative_equiv_of_uniform_schauder
    hn e lat hK hr hrp hbounded hreg hrpos hclosure hα hα1.le
    (uniform_periodic_moore_schauder hn e lat hK r (hr.of_le (by simp))
      hrp hbounded hreg hα hα1) ψ hψ hψp hψpos v hv u hH

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1721

noncomputable section WrapFile1863
noncomputable section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseOperatorFirstGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseOperatorFirstSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseOperatorSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseOperatorSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseOperatorC2Bounded {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := NormedSpace.toIsBoundedSMul
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseOperatorC2Continuous {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := IsBoundedSMul.continuousSMul

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def restrictedMooreDerivative
    {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) {α : ℝ} (hα : 0 ≤ α)
    (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) :
    OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap D ℝ α :=
  (fderiv ℝ (mooreDirichletOperator hα OAI.Analysis.Calculus.Quaternion.fourSlots) g).comp
    (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩD) (α := α) e lat).subtypeL

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_restrictedMooreDerivative
    {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) {α : ℝ} (hα : 0 ≤ α)
    (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) :
    Continuous (restrictedMooreDerivative hΩD hα e lat) := by
  have hd := (contDiff_mooreDirichletOperator (hΩK := hΩD) hα OAI.Analysis.Calculus.Quaternion.fourSlots 2).continuous_fderiv
    (by norm_num : (2 : ℕ∞ω) ≠ 0)
  exact hd.clm_comp continuous_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def HasRestrictedMooreLowerBound
    {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) {α : ℝ} (hα : 0 ≤ α)
    (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) : Prop :=
  ∃ C > 0, ∀ u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat,
    ‖u‖ ≤ C*‖restrictedMooreDerivative hΩD hα e lat g u‖

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem restrictedMooreDerivative_eq_periodic
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α : ℝ} (hα : 0 ≤ α)
    (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (hΩ : IsOpen Ω) (hclosure : D ⊆ closure Ω)
    (hΩp : LatticePeriodic e lat (fun x => x ∈ Ω))
    (hDp : LatticePeriodic e lat (fun x => x ∈ D))
    (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hgp : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)))
    (L : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat →L[ℝ]
      OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat)
    (hL : fderiv ℝ (periodicMooreDirichletOperator hΩ hclosure hΩp hDp hα OAI.Analysis.Calculus.Quaternion.fourSlots g hgp) 0 = L)
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat) :
    (L u).val = restrictedMooreDerivative hΩD hα e lat g u := by
  have h := fderiv_periodicMooreDirichletOperator_coe hΩ hclosure hΩp hDp hα OAI.Analysis.Calculus.Quaternion.fourSlots g hgp 0 u
  have hLu := congrArg (fun T : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat →L[ℝ]
      OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat => (T u).val) hL
  have hzero : g + (0 : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat).val = g := add_zero g
  exact hLu.symm.trans (h.trans (congrArg
    (fun v => fderiv ℝ (mooreDirichletOperator hα OAI.Analysis.Calculus.Quaternion.fourSlots) v u.val) hzero))

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem restrictedMooreDerivative_lower_of_equiv
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α : ℝ} (hα : 0 ≤ α)
    (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (hΩ : IsOpen Ω) (hclosure : D ⊆ closure Ω)
    (hΩp : LatticePeriodic e lat (fun x => x ∈ Ω))
    (hDp : LatticePeriodic e lat (fun x => x ∈ D))
    (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hgp : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)))
    (L : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat ≃L[ℝ]
      OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat)
    (hL : fderiv ℝ (periodicMooreDirichletOperator hΩ hclosure hΩp hDp hα OAI.Analysis.Calculus.Quaternion.fourSlots g hgp) 0 =
      L.toContinuousLinearMap) : HasRestrictedMooreLowerBound hΩD hα e lat g := by
  apply bounded_below_of_equiv_norm
    (F := OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat)
    (restrictedMooreDerivative hΩD hα e lat g) L
  intro u
  change ‖(L u).val‖ = _
  exact congrArg norm (restrictedMooreDerivative_eq_periodic hα e lat hΩ hclosure
    hΩp hDp g hgp L.toContinuousLinearMap hL u)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem restrictedMooreDerivative_bounded_below
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
    (hn : 1 ≤ n) (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : (CoordinateSpace n 4) → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hgp : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)))
    (ψ : (CoordinateSpace n 4) → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (hfield : ∀ x : {x | r x ≤ 0},
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots g) x =
        quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) :
    HasRestrictedMooreLowerBound hΩD hα.le e lat g := by
  have hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular r (hr.of_le (by simp)) hreg]
  let hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  let hΩp := hrp.comp (fun t => t < 0)
  let hDp := hrp.comp (fun t => t ≤ 0)
  have hzero : g + (0 : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat).val = g := add_zero g
  obtain ⟨L,hL⟩ := exists_periodicMooreDirichlet_derivative_equiv_unconditional (hΩD := hΩD)
    hn e lat hK hr hrp hbounded hreg hrpos hclosure hα hα1 ψ hψ hψp hψpos g hgp 0
    (fun x => (congrArg (fun v => OAI.Analysis.Normed.Function.Holder.HolderMap.value
      (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) hzero).trans (hfield x))
  exact restrictedMooreDerivative_lower_of_equiv hα.le e lat hΩ hclosure hΩp hDp g hgp L hL

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1863

noncomputable section WrapFile1867
noncomputable section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseEstimateFirstGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseEstimateFirstSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseEstimateSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseEstimateSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def HasMooreSolutionBound {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) {α : ℝ}
    (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) (ψ : (CoordinateSpace n 4) → ℝ)
    (C : ℝ) (f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat) : Prop :=
  ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖U‖ ≤ C*‖f‖ ∧
    U ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
    ∀ x : D, OAI.OLinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots U) x) =
        OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x

omit [FiniteDimensional ℝ P] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_solution_estimate_of_restricted_bound
    (hn : 1 ≤ n) (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : (CoordinateSpace n 4) → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) (C : ℝ)
    (hbound : ∀ u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat,
      ‖u‖ ≤ C*‖restrictedMooreDerivative hΩD hα.le e lat g u‖)
    (ψ : (CoordinateSpace n 4) → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (hfield : ∀ x : {x | r x ≤ 0},
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots g) x =
        quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
    (f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat) :
    HasMooreSolutionBound hΩD e lat ψ C f := by
  obtain ⟨_,_,hsolve⟩ := exists_C3_moore_dirichlet_solution_unconditional
    (hΩD := hΩD) hn e lat hK hr hrp hbounded hreg hrpos hα hα1 ψ hψ hψp hψpos
  obtain ⟨U,_,hU,hUL⟩ := hsolve f
  have heq : restrictedMooreDerivative hΩD hα.le e lat g ⟨U,hU⟩ = f.val := by
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    change OAI.Analysis.Normed.Function.Holder.HolderMap.value (fderiv ℝ (mooreDirichletOperator hα.le OAI.Analysis.Calculus.Quaternion.fourSlots) g U) x = _
    exact (fderiv_mooreDirichletOperator_closed_value hα.le OAI.Analysis.Calculus.Quaternion.fourSlots g U x).trans
      ((congrArg (fun A => OAI.OLinearAlgebra.Moore.mooreDifferential n A
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots U) x)) (hfield x)).trans (hUL x))
  have hnorm : ‖U‖ ≤ C*‖f‖ := calc
    ‖U‖ ≤ C*‖restrictedMooreDerivative hΩD hα.le e lat g ⟨U,hU⟩‖ := hbound ⟨U,hU⟩
    _ = C*‖f‖ := congrArg (fun y => C*‖y‖) heq
  exact ⟨U,hnorm,hU,hUL⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1867

noncomputable section WrapFile1722
noncomputable section
open Set Filter Module
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smooth_invertible_image_mem_nhds
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → Y} (hF : ContDiff ℝ ∞ F) (u : X) (L : X ≃L[ℝ] Y)
    (hL : fderiv ℝ F u = L.toContinuousLinearMap)
    {O : Set X} (hO : IsOpen O) (hu : u ∈ O) :
    ∀ᶠ f in 𝓝 (F u), ∃ w ∈ O, F w = f ∧ (fderiv ℝ F w).IsInvertible := by
  obtain ⟨G,hG,hGu,hbranch,_⟩ := smooth_localInverse_with_invertible_derivative hF u L hL
  have hGt : Tendsto G (𝓝 (F u)) (𝓝 u) := by
    simpa only [ContinuousAt,hGu] using hG.continuousAt
  filter_upwards [hbranch,hGt.eventually (hO.mem_nhds hu)] with f hf hp
  exact ⟨G f,hp,hf⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem continuousAdd_of_normed (X : Type*) [NormedAddCommGroup X] :
    ContinuousAdd X := inferInstance

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance continuityInverseFirstGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance continuityInverseFirstSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance continuityInverseSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance continuityInverseSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance continuityInverseC2Bounded {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := NormedSpace.toIsBoundedSMul
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance continuityInverseC2Continuous {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := IsBoundedSMul.continuousSMul
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance continuityInverseC2Add {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    ContinuousAdd (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := continuousAdd_of_normed _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def PositiveInvertibleMooreNeighborhood
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α : ℝ}
    (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (hΩ : IsOpen Ω) (hclosure : D ⊆ closure Ω)
    (hΩp : LatticePeriodic e lat (fun x => x ∈ Ω))
    (hDp : LatticePeriodic e lat (fun x => x ∈ D))
    (hα : 0 ≤ α) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hvp : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat) : Prop :=
  let F := periodicMooreDirichletOperator hΩ hclosure hΩp hDp hα OAI.Analysis.Calculus.Quaternion.fourSlots v hvp
  ∀ᶠ f in 𝓝 (F u), ∃ w : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat,
    (∀ x : D, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value
      (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (v+w.val)) x)).PosDef) ∧
    F w = f ∧ (fderiv ℝ F w).IsInvertible

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicMooreDirichlet_positive_invertible_continuation
    {Ω : Set (CoordinateSpace n 4)} {r : (CoordinateSpace n 4) → ℝ} {hΩD : Ω ⊆ {x | r x ≤ 0}} {α : ℝ}
    (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V}
    (hΩ : IsOpen Ω) (hclosure : {x | r x ≤ 0} ⊆ closure Ω)
    (hΩp : LatticePeriodic e lat (fun x => x ∈ Ω))
    (hr : Continuous r) (hrp : LatticePeriodic e lat r)
    (hK : IsCompact K) (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hα : 0 ≤ α) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hvp : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat)
    (hpos : ∀ x : {x | r x ≤ 0}, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value
      (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (v+u.val)) x)).PosDef)
    (L : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat ≃L[ℝ]
      OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat)
    (hL : fderiv ℝ (periodicMooreDirichletOperator hΩ hclosure hΩp
      (hrp.comp (fun t => t ≤ 0)) hα OAI.Analysis.Calculus.Quaternion.fourSlots v hvp) u = L.toContinuousLinearMap) :
    PositiveInvertibleMooreNeighborhood e lat hΩ hclosure hΩp
      (hrp.comp (fun t => t ≤ 0)) hα v hvp u := by
  let : Fact (IsOpen Ω) := ⟨hΩ⟩
  let F := periodicMooreDirichletOperator hΩ hclosure hΩp
    (hrp.comp (fun t => t ≤ 0)) hα OAI.Analysis.Calculus.Quaternion.fourSlots v hvp
  let O : Set (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat) :=
    {w | ∀ x : latticeSublevelCell e lat K r, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value
      (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (v+w.val)) ⟨x,x.property.2⟩)).PosDef}
  have hO : IsOpen O := (isOpen_positive_hessian_on_compact
    (hΩK := hΩD) (α := α) hΩ hclosure
    (isCompact_latticeSublevelCell e lat hK hr) inter_subset_right).preimage
      (continuous_const.add continuous_subtype_val)
  have huO : u ∈ O := fun x => hpos ⟨x,x.property.2⟩
  have hF : ContDiff ℝ ∞ F := contDiff_periodicMooreDirichletOperator
    hΩ hclosure hΩp (hrp.comp (fun t => t ≤ 0)) hα OAI.Analysis.Calculus.Quaternion.fourSlots v hvp
  have he := smooth_invertible_image_mem_nhds hF u L hL hO huO
  filter_upwards [he] with f hf
  obtain ⟨w,hp,hf⟩ := hf
  refine ⟨w,?_,hf⟩
  apply (positive_hessian_iff_latticeCell hΩ hclosure hΩp hrp hbounded (v+w.val) ?_).mpr hp
  change LatticePeriodic e lat
    (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v+OAI.Analysis.Normed.Function.Holder.C2Holder.value w.val))
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_add]
  exact hvp.add w.property.2

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1722

noncomputable section WrapFile1723
noncomputable section
open Set Filter Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance continuityBaseFirstGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance continuityBaseFirstSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance continuityBaseSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance continuityBaseSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem SmoothPathSolution.closed_equation
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ}
    (s : SmoothPathSolution e lat r B₀ F₀ F₁)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 2 B₀) (hF₀ : Continuous F₀) (hF₁ : Continuous F₁) :
    ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet n
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) = densityPath F₀ F₁ s.t x := by
  apply equality_on_regular_sublevel_of_interior hr hreg
    (continuous_mooreHessian OAI.Analysis.Calculus.Quaternion.fourSlots (hB₀.add (s.smooth.of_le (by norm_num))))
    ((continuous_const.mul hF₀).add (continuous_const.mul hF₁))
  intro x hx
  exact s.equation x (neg_of_mem_interior_regular_sublevel hreg hx)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem SmoothPathSolution.closed_positive
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ}
    (s : SmoothPathSolution e lat r B₀ F₀ F₁)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 2 B₀) (hF₀ : Continuous F₀) (hF₁ : Continuous F₁)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∀ x, r x ≤ 0 →
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x)).PosDef :=
  quaternionHessian_posDef_on_regular_sublevel hr hreg
    (hB₀.add (s.smooth.of_le (by norm_num)))
    ((continuous_const.mul hF₀).add (continuous_const.mul hF₁))
    (fun x hx => densityPath_pos (hpos₀ x hx) (hpos₁ x hx) s.parameter) s.positive s.equation

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def IsPathBanachBase
    (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (B : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) (s : SmoothPathSolution e lat r B₀ F₀ F₁)
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat) : Prop :=
  ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value
    (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val)) x =
      quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem SmoothPathSolution.exists_banach_base
    (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hr : Continuous r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hB₀ : ContDiff ℝ 2 B₀) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (B : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hB₂ : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative B x = fderiv ℝ (fderiv ℝ B₀) x)
    (s : SmoothPathSolution e lat r B₀ F₀ F₁) :
    ∃ u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat,
      IsPathBanachBase e lat B s u := by
  obtain ⟨U,_,_,_,_,_,hU₂,hU⟩ := exists_periodic_dirichlet_C2Holder_jet e lat hK hr hrp hbounded
    s.u (s.smooth.of_le (by norm_num)) s.periodic s.zero hα hα1
  refine ⟨⟨U,hU⟩,?_⟩
  intro x
  apply quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots (B+U) _ x
  change OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative B x+OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = _
  rw [hB₂,hU₂]
  exact (second_fderiv_add hB₀ (s.smooth.of_le (by norm_num)) x).symm

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1723

noncomputable section WrapFile1725
noncomputable section
open Set Filter Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance continuityStepFirstGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance continuityStepFirstSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance continuityStepSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance continuityStepSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def IsRoughPathPoint
    (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r : (CoordinateSpace n 4) → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hrp : LatticePeriodic e lat r) (hα : 0 ≤ α)
    (B : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hBp : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value B)))
    (F₀ F₁ : (CoordinateSpace n 4) → ℝ) (t : ℝ)
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat) : Prop :=
  (∀ x : {x | r x ≤ 0}, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value
    (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val)) x)).PosDef) ∧
  (∀ x : {x | r x ≤ 0}, OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value
    (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val)) x) = densityPath F₀ F₁ t x) ∧
  (fderiv ℝ (periodicMooreDirichletOperator hΩ hclosure
    (hrp.comp (fun t => t < 0)) (hrp.comp (fun t => t ≤ 0)) hα OAI.Analysis.Calculus.Quaternion.fourSlots B hBp) u).IsInvertible

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem SmoothPathSolution.rough_continuation
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
    (hn : 1 ≤ n) (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 1 F₀) (hF₁ : ContDiff ℝ 1 F₁)
    (hrp : LatticePeriodic e lat r) (hB₀p : LatticePeriodic e lat B₀)
    (hF₀p : LatticePeriodic e lat F₀) (hF₁p : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hα : 0 < α) (hα1 : α < 1) (B : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hBp : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value B)))
    (hB₂ : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative B x = fderiv ℝ (fderiv ℝ B₀) x)
    (s : SmoothPathSolution e lat r B₀ F₀ F₁) :
    ∀ᶠ t in 𝓝 s.t, ∃ u, IsRoughPathPoint e lat hΩ hclosure hrp hα.le B hBp F₀ F₁ t u := by
  obtain ⟨u,hu⟩ := s.exists_banach_base e lat hK hr.continuous hrp hbounded
    (hB₀.of_le (by norm_num)) hα.le hα1.le B hB₂
  have hψ : ContDiff ℝ 3 (fun y => B₀ y+s.u y) := (hB₀.add s.smooth).of_le (by norm_num)
  have hp := s.closed_positive (hr.of_le (by simp)) hreg (hB₀.of_le (by norm_num))
    hF₀.continuous hF₁.continuous hpos₀ hpos₁
  obtain ⟨L,hL⟩ := exists_periodicMooreDirichlet_derivative_equiv_unconditional
    (hΩD := hΩD) hn e lat hK hr hrp hbounded hreg hrpos hclosure hα hα1
    (fun y => B₀ y+s.u y) hψ (hB₀p.add s.periodic) hp B hBp u hu
  have hpu : ∀ x : {x | r x ≤ 0}, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value
      (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val)) x)).PosDef := by
    intro x
    rw [hu x]
    exact hp x x.property
  have he := periodicMooreDirichlet_positive_invertible_continuation
    e lat hΩ hclosure (hrp.comp (fun t => t < 0)) hr.continuous hrp hK hbounded hα.le B hBp u hpu L hL
  obtain ⟨f₀,hf₀⟩ := exists_lattice_holder_field e lat hK hr.continuous hrp hbounded F₀ hF₀ hF₀p hα.le hα1.le
  obtain ⟨f₁,hf₁⟩ := exists_lattice_holder_field e lat hK hr.continuous hrp hbounded F₁ hF₁ hF₁p hα.le hα1.le
  let F := periodicMooreDirichletOperator hΩ hclosure (hrp.comp (fun t => t < 0))
    (hrp.comp (fun t => t ≤ 0)) hα.le OAI.Analysis.Calculus.Quaternion.fourSlots B hBp
  have hFu : F u = densityPathLattice f₀ f₁ s.t := by
    apply Subtype.ext
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    change OAI.Analysis.Normed.Function.Holder.HolderMap.value (mooreDirichletOperator hα.le OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val)) x = _
    rw [mooreDirichletOperator,OAI.Analysis.Normed.Function.Holder.value_mooreDetField,hu x,densityPathLattice_value f₀ f₁ hf₀ hf₁]
    exact s.closed_equation (hr.of_le (by simp)) hreg (hB₀.of_le (by norm_num))
      hF₀.continuous hF₁.continuous x x.property
  have ht : Tendsto (densityPathLattice f₀ f₁) (𝓝 s.t) (𝓝 (F u)) := by
    rw [hFu]
    exact (continuous_densityPathLattice f₀ f₁).tendsto s.t
  filter_upwards [ht.eventually he] with t ht
  obtain ⟨w,hwp,hwF,hwi⟩ := ht
  refine ⟨w,hwp,?_,hwi⟩
  intro x
  have hx := congrArg (fun f => OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x) hwF
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value (mooreDirichletOperator hα.le OAI.Analysis.Calculus.Quaternion.fourSlots (B+w.val)) x = _ at hx
  rw [mooreDirichletOperator,OAI.Analysis.Normed.Function.Holder.value_mooreDetField] at hx
  exact hx.trans (densityPathLattice_value f₀ f₁ hf₀ hf₁ t x)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1725

noncomputable section WrapFile1805
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem SmoothPathSolvable.classical_endpoint
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ}
    (hs : SmoothPathSolvable e lat r B₀ F₀ F₁ 1)
    (hr : ContDiff ℝ 1 r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : Continuous F₀) (hF₁ : Continuous F₁)
    (hBp : LatticePeriodic e lat B₀)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ ψ : (CoordinateSpace n 4) → ℝ, ContDiff ℝ 4 ψ ∧ LatticePeriodic e lat ψ ∧
      (∀ x, r x = 0 → ψ x = B₀ x) ∧
      (∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) ∧
      (∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F₁ x) := by
  obtain ⟨s,hs⟩ := hs
  refine ⟨fun x => B₀ x+s.u x, hB₀.add s.smooth,
    hBp.add s.periodic, (fun x hx => by dsimp only; rw [s.zero x hx,add_zero]), ?_, ?_⟩
  · exact s.closed_positive hr hreg (hB₀.of_le (by norm_num)) hF₀ hF₁ hpos₀ hpos₁
  · intro x hx
    have heq := s.closed_equation hr hreg (hB₀.of_le (by norm_num)) hF₀ hF₁ x hx
    rw [hs] at heq
    simpa [densityPath] using heq

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1805

noncomputable section WrapFile1910
noncomputable section
open Set Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance smoothDataDualGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance smoothDataDualSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance smoothDataSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance smoothDataSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance smoothDataC2Bounded : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance smoothDataC2Continuous : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_moore_jet_data
    {K : Set V} (hK : IsCompact K)
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hα : 0 < α) (hα1 : α < 1)
    (B₀ ψ : (CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ 3 B₀) (hψ : ContDiff ℝ 3 ψ)
    (hB₀p : LatticePeriodic e b B₀) (hψp : LatticePeriodic e b ψ)
    (hψbd : ∀ x, r x = 0 → ψ x = B₀ x) :
    ∃ (B : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (u : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (_ : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value B))),
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative B x = fderiv ℝ (fderiv ℝ B₀) x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (B+u.val) x =
        fderiv ℝ (fderiv ℝ ψ) x) := by
  obtain ⟨B,_,_,_,hBv,_,hB₂,hBp⟩ := exists_periodic_C2Holder_jet e b hK hr.continuous
    hrp hbounded (hΩD := hΩK) B₀ hB₀ hB₀p hα.le hα1.le
  obtain ⟨g,_,_,_,hgv,_,hg₂,hgp⟩ := exists_periodic_C2Holder_jet e b hK hr.continuous
    hrp hbounded (hΩD := hΩK) ψ hψ hψp hα.le hα1.le
  have humem : g-B ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e b := by
    constructor
    · intro x hx
      change OAI.Analysis.Normed.Function.Holder.C2Holder.value g x - OAI.Analysis.Normed.Function.Holder.C2Holder.value B x = 0
      rw [hgv,hBv,hψbd x (le_antisymm x.property (not_lt.mp hx)),sub_self]
    · change LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g-OAI.Analysis.Normed.Function.Holder.C2Holder.value B))
      have hext : OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g-OAI.Analysis.Normed.Function.Holder.C2Holder.value B) =
          fun x ↦ OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g) x -
            OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value B) x := by
        funext x
        by_cases hx : r x ≤ 0 <;> simp [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension,zeroExtend,hx]
      rw [hext]
      intro x l
      dsimp only
      rw [hgp x l,hBp x l]
  let u : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) := ⟨g-B,humem⟩
  have hfull : B+u.val = g := by
    change B+(g-B)=g
    abel
  have hjet (x : {x | r x ≤ 0}) : OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (B+u.val) x =
      fderiv ℝ (fderiv ℝ ψ) x := by
    rw [hfull]
    exact hg₂ x
  exact ⟨B,u,hBp,hB₂,hjet⟩

omit [FiniteDimensional ℝ P] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smooth_moore_data_invertible
    (hn : 1 ≤ n) {K : Set V} (hK : IsCompact K)
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    (hα : 0 < α) (hα1 : α < 1)
    (ψ : (CoordinateSpace n 4) → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e b ψ)
    (hpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (B : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (u : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hBp : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value B)))
    (hjet : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (B+u.val) x =
      fderiv ℝ (fderiv ℝ ψ) x) :
    (fderiv ℝ (periodicMooreDirichletOperator (isOpen_lt hr.continuous continuous_const)
      hclosure (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le OAI.Analysis.Calculus.Quaternion.fourSlots B hBp) u).IsInvertible := by
  have hH (x : {x | r x ≤ 0}) :
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val)) x =
      quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x :=
    quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val) ψ x (hjet x)
  obtain ⟨L,hL⟩ := exists_periodicMooreDirichlet_derivative_equiv_unconditional
    hn e b hK hr hrp hbounded hreg hrpos hclosure hα hα1 ψ hψ hψp hpos B hBp u hH
  rw [hL]
  exact ⟨L,rfl⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1910

noncomputable section WrapFile0801
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrableOn_packet_product {d : ℕ} {S : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    {T : Set (Option (Fin d) → ℂ)} (hS : MeasurableSet S) (hT : MeasurableSet T)
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ}
    (hf : IntegrableOn f ((physicalPacketSplit d) ⁻¹' (S ×ˢ T))) :
    IntegrableOn (fun p : OAI.Analysis.Calculus.Current.SpatialSpace d × (Option (Fin d) → ℂ) =>
      f (spatialPacketEmbedding d p.1 p.2)) (S ×ˢ T) := by
  let e := physicalPacketSplit d
  have hST := hS.prod hT
  have hpre : MeasurableSet (e ⁻¹' (S ×ˢ T)) := hST.preimage e.measurable
  have hi := (measurePreserving_physicalPacketSplit d).symm.integrable_comp_of_integrable
    ((integrable_indicator_iff hpre).mpr hf)
  have heq : (fun p => ((e ⁻¹' (S ×ˢ T)).indicator f) (e.symm p)) =
      (S ×ˢ T).indicator (fun p => f (spatialPacketEmbedding d p.1 p.2)) := by
    ext p
    have hp : e.symm p ∈ e ⁻¹' (S ×ˢ T) ↔ p ∈ S ×ˢ T := by
      change e (e.symm p) ∈ S ×ˢ T ↔ _
      rw [e.apply_symm_apply]
    by_cases h : p ∈ S ×ˢ T
    · rw [Set.indicator_of_mem (hp.mpr h), Set.indicator_of_mem h]
      congr 1
      exact physicalPacketSplit_symm d p.1 p.2
    · rw [Set.indicator_of_notMem (fun hc => h (hp.mp hc)), Set.indicator_of_notMem h]
  change Integrable (fun p => ((e ⁻¹' (S ×ˢ T)).indicator f) (e.symm p)) volume at hi
  rw [heq] at hi
  exact (integrable_indicator_iff hST).mp hi

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem product_patch_integral_lower {d : ℕ} {S : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    {T P : Set (Option (Fin d) → ℂ)} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hP : MeasurableSet P) (hPT : P ⊆ T) (hPf : volume P ≠ ⊤)
    {f : OAI.Analysis.Calculus.Current.SpatialSpace d × (Option (Fin d) → ℂ) → ℝ} {g : OAI.Analysis.Calculus.Current.SpatialSpace d → ℝ}
    (hf : IntegrableOn f (S ×ˢ T)) (hg : IntegrableOn g S)
    (hf0 : ∀ p ∈ S ×ˢ T, 0 ≤ f p) (c : ℝ)
    (hlower : ∀ y ∈ S, ∀ q ∈ P, c * g y ≤ f (y, q)) :
    c * volume.real P * (∫ y in S, g y) ≤ ∫ p in S ×ˢ T, f p := by
  have hpconst : Integrable (fun _ : Option (Fin d) → ℂ => (1 : ℝ)) (volume.restrict P) :=
    integrableOn_const hPf
  have hgprod : IntegrableOn (fun p : OAI.Analysis.Calculus.Current.SpatialSpace d × (Option (Fin d) → ℂ) => c * g p.1)
      (S ×ˢ P) := by
    have hh := (hg.const_mul c).mul_prod hpconst
    change Integrable _ (volume.restrict (S ×ˢ P))
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa only [mul_one] using hh
  have hsub : S ×ˢ P ⊆ S ×ˢ T := Set.prod_mono subset_rfl hPT
  have hlow := setIntegral_mono_on hgprod (hf.mono_set hsub) (hS.prod hP)
    (fun p hp => hlower p.1 hp.1 p.2 hp.2)
  have hmono := setIntegral_mono_set hf ((ae_restrict_iff' (hS.prod hT)).mpr
    (Filter.Eventually.of_forall hf0)) (Filter.Eventually.of_forall hsub)
  have he : (∫ p in S ×ˢ P, c * g p.1) = c * volume.real P * (∫ y in S, g y) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    calc
      _ = (∫ y in S, c * g y) * (∫ _ in P, (1 : ℝ)) := by
        simpa only [mul_one] using integral_prod_mul (fun y => c * g y)
          (fun _ : Option (Fin d) → ℂ => (1 : ℝ))
      _ = _ := by
        rw [integral_const_mul, integral_const]
        simp only [smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
        ring
  rw [he] at hlow
  exact hlow.trans hmono

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_patch_integral_lower {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (τ : ℂ)
    {P : Set (Option (Fin d) → ℂ)}
    (hT : MeasurableSet {q : Option (Fin d) → ℂ | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0})
    (hP : MeasurableSet P) (hPT : P ⊆ {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0})
    (hPf : volume P ≠ ⊤) {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ} {g : OAI.Analysis.Calculus.Current.SpatialSpace d → ℝ}
    (hf : IntegrableOn f (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber d a τ)) (hg : IntegrableOn g (closedPhysicalSpatialCell R))
    (hf0 : ∀ y, spatialDefiningFunction d a τ y < 0 → 0 ≤ f y) (c : ℝ)
    (hlower : ∀ y ∈ closedPhysicalSpatialCell R, ∀ q ∈ P, c * g y ≤ f (spatialPacketEmbedding d y q)) :
    c * volume.real P * (∫ y in physicalSpatialCell R, g y) ≤
      ∫ y in spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) '' OAI.Analysis.PDE.Green.physicalSpatialFiber d a τ, f y := by
  rw [physicalPacketSplit_latticeCell] at hf ⊢
  have hS := (isCompact_closedPhysicalSpatialCell R).measurableSet
  have hprod := integrableOn_packet_product hS hT hf
  have hl := product_patch_integral_lower hS hT hP hPT hPf hprod hg
    (fun p hp => hf0 _ (by rw [spatialPacketEmbedding_defining]; exact hp.2)) c hlower
  rw [integral_closedPhysicalSpatialCell R] at hl
  apply hl.trans_eq
  rw [physicalPacketSplit_setIntegral hS hT hf]
  rw [Measure.volume_eq_prod] at hprod ⊢
  rw [setIntegral_prod _ hprod]
  exact integral_integral_swap
    (by simpa only [Measure.prod_restrict, IntegrableOn, Function.uncurry_def] using hprod)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isCompact_physicalOutputPatch {d : ℕ} (a : ℝ) (τ : ℂ) (γ : ℝ)
    (_ : 0 < a) (_ : a ≤ ‖τ‖) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 100) :
    IsCompact (physicalOutputPatch (d := d) a τ γ) := by
  apply (isCompact_outputParameterPatch d γ).image_of_continuousOn
  intro u hu
  exact (OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse a τ u (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator
    (OAI.Analysis.PDE.Green.openFiberParameterBall_subset d (outputParameterPatch_subset hγ hγ1 hu)))).continuousAt.continuousWithinAt

end OAI.Analysis.PDE.Concentration
end
end WrapFile0801

noncomputable section WrapFile0799
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Metric OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_output_pointwise_gain {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hv : ∀ η ∈ K, ‖gaussianVelocity η‖ < 1) (A N F B : ℝ)
    (hA : 0 ≤ A) (hN : 0 ≤ N) (hF : 0 ≤ F) (hB : 0 ≤ B) :
    ∃ c C h₀ L₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ 10000 ≤ L₀ ∧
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
      ∀ (y : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)) (q : Option (Fin (n + 1)) → ℂ),
      q ∈ physicalOutputPatch (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) (Real.sqrt L)⁻¹ →
      c * h ^ 2 * (‖packetBaseWave κ cR cI v (physicalNullTime (n + 1) (z (0, 0))) y‖ ^ 2 /
        (C * h ^ (2 * (n + 1)) * L ^ ((gaussianDerivativeOrder (n + 1) : ℝ) + (n + 1)))) ^
          (((n : ℝ) + 2) / ((n : ℝ) + 1)) ≤
        (-u (spatialPacketEmbedding (n + 1) y q)) *
          (physicalLatticeCurrent R h (h * L) κ cR cI v
            (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z (spatialPacketEmbedding (n + 1) y q)) 0 0).re := by
  obtain ⟨C, L₀, hC, hL₀, hrec⟩ := packet_output_full_ball hK hpos hv A hA
  obtain ⟨h₀, hh₀, hh₀1, hupper⟩ := physical_density_le_largeBackground n N F B hN hF hB
  obtain ⟨c, hc, hbar⟩ := exists_physical_ball_energy_lower n
  refine ⟨c, C, h₀, L₀, hc, hC, hh₀, hh₀1, hL₀, ?_⟩
  intro R h L hh hhsmall hL ι _ κ cR cI v hκ hm hf hs hcount hfreq hcoeff hvel
    z ht ht' u hu huc hu0 hPSD hPDE y q hq
  have hL0 : 0 < L := by linarith
  have hha : h ≤ h * L := by nlinarith
  let x₀ := spatialPacketEmbedding (n + 1) y q
  let den : ℝ := C * h ^ (2 * (n + 1)) * L ^ ((gaussianDerivativeOrder (n + 1) : ℝ) + (n + 1))
  let m : ℝ := ‖packetBaseWave κ cR cI v (physicalNullTime (n + 1) (z (0, 0))) y‖ ^ 2 / den
  have hden : 0 < den := by dsimp [den]; positivity
  have hm0 : 0 ≤ m := div_nonneg (sq_nonneg _) hden.le
  obtain ⟨hball, hlower⟩ := hrec R h L hh hL κ cR cI v hκ hm hf hs z ht ht' y q hq
  have hmlower (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3) (hx : x ∈ closedBall x₀ h) :
      m ≤ (physicalLatticeCurrent R h (h * L) κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z x) 0 0).re := by
    apply (div_le_iff₀ hden).mpr
    simpa only [den, mul_comm, Nat.cast_add, Nat.cast_one, Nat.add_assoc] using hlower x hx
  have hx₀ : x₀ ∈ closedBall x₀ h := mem_closedBall_self hh.le
  have hml : m ≤ largeBackground (n + 1) h ^ (n + 1) :=
    (hmlower x₀ hx₀).trans (hupper R h (h * L) κ cR cI v z x₀ hh hhsmall hha ht
      hκ hcount hfreq hcoeff hvel (hball hx₀).le)
  exact hbar R h (h * L) hh (mul_pos hh hL0) κ cR cI v z ht x₀
    (largeBackground (n + 1) h) m (largeBackground_pos (n + 1) hh) hm0 hml hball u
    (hu.mono (fun x hx => hball (ball_subset_closedBall hx)))
    (huc.mono (fun x hx => show spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 from
      (show spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0 from hball hx).le))
    (fun x hx => hu0 x (hball hx).le)
    (fun x hx => hPSD x (hball (ball_subset_closedBall hx)))
    (fun x hx => hPDE x (hball (ball_subset_closedBall hx)))
    (fun x hx => hmlower x (ball_subset_closedBall hx))

end OAI.Analysis.PDE.Concentration
end
end WrapFile0799
