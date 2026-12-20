import Mathlib.Topology.UnitInterval
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part054
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part055
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part056
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part057
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part059
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part060
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part061
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part062

noncomputable section WrapFile1255
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chartCoefficient_gradient
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (y : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hinv : (chartGradientMap P (G y)).comp (chartGradientMap G y) =
      ContinuousLinearMap.id ℝ _) (v : OAI.Analysis.PDE.Variational.CellVectors m) :
    chartCoefficient A G P w y (chartGradientMap G y v) =
      w y • coordinateTangentMap (fderiv ℝ P (G y)) (A (G y) v) := by
  have he : chartGradientMap P (G y) (chartGradientMap G y v) = v :=
    congrArg (fun T => T v) hinv
  simp only [chartCoefficient, smul_apply, ContinuousLinearMap.comp_apply, he]
  rw [chartGradientMap_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_weakDivergenceEquation
    {U V Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U) (hV : IsOpen V) (hΩ : IsOpen Ω)
    (hVb : Bornology.IsBounded V)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ y ∈ U, P (G y) = y) (hGP : ∀ z ∈ V, G (P z) = z)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (p q : H1Pair m) (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hw : ∀ y ∈ U, w y = |(fderiv ℝ G y).det|)
    (hq : ∀ᵐ y ∂volume, y ∈ U → q.2 y = chartGradientMap G y (p.2 (G y)))
    (he : WeakDivergenceEquation (V ∩ Ω) (fun z => A z (p.2 z)) f) :
    WeakDivergenceEquation (U ∩ G ⁻¹' Ω)
      (fun y => chartCoefficient A G P w y (q.2 y))
      (fun y => w y * f (G y)) := by
  have hmap : MapsTo G (U ∩ G ⁻¹' Ω) (V ∩ Ω) := fun y hy => ⟨hGU hy.1, hy.2⟩
  have hpmap : MapsTo P (V ∩ Ω) (U ∩ G ⁻¹' Ω) := by
    intro z hz
    exact ⟨hPV hz.1, by simpa only [mem_preimage, hGP z hz.1] using hz.2⟩
  have hraw := (weakDivergenceEquation_iff_weakFluxEquation _ _ _).mp he
  have ht := hraw.pullback volume (hU.inter (hΩ.preimage hG.continuous)) (hV.inter hΩ)
    (hVb.subset inter_subset_left) hG hP hmap hpmap
    (fun y hy => hPG y hy.1) (fun z hz => hGP z hz.1)
  have hv : WeakDivergenceEquation (U ∩ G ⁻¹' Ω)
      (fun y => |(fderiv ℝ G y).det| • coordinateTangentMap (fderiv ℝ P (G y))
        (A (G y) (p.2 (G y)))) (fun y => |(fderiv ℝ G y).det| * f (G y)) := by
    apply (weakDivergenceEquation_iff_weakFluxEquation _ _ _).mpr
    exact ht
  apply OAI.Analysis.PDE.Variational.weakEquation_congr_on hv Subset.rfl
  · filter_upwards [hq] with y hy
    intro hyU
    rw [hy hyU.1, chartCoefficient_gradient A G P w y
      (chartGradientMap_inverse hU hV (hG.of_le (by simp)) (hP.of_le (by simp)) hGU hPG hGP hyU.1),
      hw y hyU.1]
  · exact Eventually.of_forall (fun y hy => by rw [hw y hy.1])

end OAI.Analysis.PDE.Weak
end
end WrapFile1255

noncomputable section WrapFile0562
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weighted_normalCutoff_bound_of_active_fibers {n s : ℕ}
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)} (hS : MeasurableSet S) (hb : Bornology.IsBounded S)
    {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} (hr : Continuous r)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hηc : Continuous η) (hηi : Integrable η)
    {M : ℝ}
    (hM : ∀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s, η z ≠ 0 → ∀ k : ℕ,
      (∫ y in (fiberEmbedding n s z) ⁻¹' S,
        normalCutoffWeight (r (fiberEmbedding n s z y)) k) ≤ M)
    (k : ℕ) :
    (∫ x in S, normalCutoffWeight (r x) k * ‖η (timeProjection n s x)‖) ≤
      M * ∫ z, ‖η z‖ := by
  have hw : Continuous (fun x => normalCutoffWeight (r x) k) :=
    (continuous_normalCutoffWeight k).comp hr
  have hi : IntegrableOn (fun x => ‖η (timeProjection n s x)‖ * normalCutoffWeight (r x) k) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb
      ((hηc.comp (timeProjection n s).continuous).norm.mul hw)
  have he := integral_set_time_weight hS (fun z => ‖η z‖) hi
  have hreorder : (∫ x in S, normalCutoffWeight (r x) k * ‖η (timeProjection n s x)‖) =
      ∫ x in S, ‖η (timeProjection n s x)‖ * normalCutoffWeight (r x) k := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => mul_comm _ _)
  rw [hreorder, he, ← integral_const_mul]
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun z => mul_nonneg (norm_nonneg _)
      (integral_nonneg (fun y => normalCutoffWeight_nonneg _ _)))) (hηi.norm.const_mul M) ?_
  apply Filter.Eventually.of_forall
  intro z
  by_cases hz : η z = 0
  · simp only [hz, norm_zero, zero_mul, mul_zero, le_refl]
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hM z hz k) (norm_nonneg (η z))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_physical_spatial_cutoff_bound {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : ℝ) (τ : ℂ), 0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 →
      ∀ k : ℕ, (∫ y in euclideanCoordinates c ⁻¹'
          Icc (physicalBoxLower (physicalOptionCoordinates c))
            (physicalBoxUpper (physicalOptionCoordinates c)),
        normalCutoffWeight (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ
          (physicalSpatialProjection d y)) k) ≤ M := by
  obtain ⟨M, hM, hbound⟩ := exists_uniform_physical_cutoff_bound d (physicalOptionCoordinates c)
  refine ⟨M, hM, ?_⟩
  intro a τ ha ht ht' k
  have heq := (measurePreserving_euclideanCoordinates c).setIntegral_preimage_emb
    (euclideanCoordinates c).toHomeomorph.measurableEmbedding
    (fun x => normalCutoffWeight (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ
      (complexSpatialProjection (physicalOptionCoordinates c) x)) k)
    (Icc (physicalBoxLower (physicalOptionCoordinates c))
      (physicalBoxUpper (physicalOptionCoordinates c)))
  simp only [complexSpatialProjection_euclidean] at heq
  rw [heq]
  exact hbound a τ ha ht ht' k

end OAI.Analysis.PDE.Green
end
end WrapFile0562

noncomputable section WrapFile0563
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalCutoffWeight_eq_of_sublevel {r R : ℝ}
    (heq : r < 0 → R = r) (hneg : R < 0 ↔ r < 0) (k : ℕ) :
    normalCutoffWeight R k = normalCutoffWeight r k := by
  by_cases h : r < 0
  · rw [heq h]
  · rw [normalCutoffWeight_zero (le_of_not_gt h),
      normalCutoffWeight_zero (le_of_not_gt (fun hR => h (hneg.mp hR)))]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_extension_cutoff_weight {d : ℕ}
    (a : ℝ) (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ) {T : Set ℂ}
    (heq : ∀ τ ∈ T, ∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      R =ᶠ[𝓝 (τ, q)] (fun p => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2))
    (hneg : ∀ τ ∈ T, ∀ q, R (τ, q) < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0)
    {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} (hz : energyComplexTime z ∈ T)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (k : ℕ) :
    normalCutoffWeight (R (fullPhysicalProjection d (fiberEmbedding (d + 1) 3 z y))) k =
      normalCutoffWeight (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (energyComplexTime z)
        (physicalSpatialProjection d y)) k := by
  rw [fullPhysicalProjection_fiber]
  exact normalCutoffWeight_eq_of_sublevel
    (fun h => (heq _ hz _ h.le).eq_of_nhds) (hneg _ hz _) k

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_physical_weighted_cutoff_bound {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : ℝ), 0 < a →
      ∀ (T : Set ℂ), (∀ τ ∈ T, a ≤ ‖τ‖ ∧ ‖τ‖ ≤ 4) →
      ∀ (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ), Continuous R →
      (∀ τ ∈ T, ∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
        R =ᶠ[𝓝 (τ, q)] (fun p => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2)) →
      (∀ τ ∈ T, ∀ q, R (τ, q) < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) →
      ∀ (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)), MeasurableSet S → Bornology.IsBounded S →
      (∀ z, (fiberEmbedding (d + 1) 3 z) ⁻¹' S ⊆
        euclideanCoordinates c ⁻¹' Icc (physicalBoxLower (physicalOptionCoordinates c))
          (physicalBoxUpper (physicalOptionCoordinates c))) →
      ∀ (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ), Continuous η → Integrable η →
      (energyComplexTime '' tsupport η ⊆ T) → ∀ k : ℕ,
      (∫ x in S, normalCutoffWeight (R (fullPhysicalProjection d x)) k *
        ‖η (timeProjection (d + 1) 3 x)‖) ≤ M * ∫ z, ‖η z‖ := by
  obtain ⟨M, hM, hbound⟩ := exists_uniform_physical_spatial_cutoff_bound c
  refine ⟨M, hM, ?_⟩
  intro a ha T hT R hR heq hneg S hS hSb hsubset η hη hηi hsupport k
  apply weighted_normalCutoff_bound_of_active_fibers hS hSb
    (hR.comp (fullPhysicalProjection d).continuous) hη hηi _ k
  intro z hz j
  have hzT : energyComplexTime z ∈ T :=
    hsupport (mem_image_of_mem energyComplexTime (subset_tsupport _ hz))
  let V := euclideanCoordinates c ⁻¹' Icc (physicalBoxLower (physicalOptionCoordinates c))
    (physicalBoxUpper (physicalOptionCoordinates c))
  have hw : Continuous (fun y => normalCutoffWeight
      (R (fullPhysicalProjection d (fiberEmbedding (d + 1) 3 z y))) j) :=
    (continuous_normalCutoffWeight j).comp
      (hR.comp ((fullPhysicalProjection d).continuous.comp
        ((continuous_fiberEmbedding (d + 1) 3).comp
          (continuous_const.prodMk continuous_id))))
  have hi : IntegrableOn (fun y => normalCutoffWeight
      (R (fullPhysicalProjection d (fiberEmbedding (d + 1) 3 z y))) j) V :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded (isBounded_euclidean_cell c _ _) hw
  calc
    _ ≤ ∫ y in V, normalCutoffWeight
        (R (fullPhysicalProjection d (fiberEmbedding (d + 1) 3 z y))) j := by
      apply setIntegral_mono_set hi
      · exact Filter.Eventually.of_forall (fun y => normalCutoffWeight_nonneg _ _)
      · exact Filter.Eventually.of_forall (hsubset z)
    _ = ∫ y in V, normalCutoffWeight (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a
        (energyComplexTime z) (physicalSpatialProjection d y)) j := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => physical_extension_cutoff_weight a R heq hneg hzT y j)
    _ ≤ M := hbound a _ ha (hT _ hzT).1 (hT _ hzT).2 j

end OAI.Analysis.PDE.Green
end
end WrapFile0563

noncomputable section WrapFile0564
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set MeasureTheory OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalTimeBoxLower {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1)) (L : ℝ) (j : Fin (m + 1)) : ℝ :=
  if (c.symm j).1 = 0 then -L else if (c.symm j).2 = 0 then 0 else -29

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalTimeBoxUpper {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1)) (L : ℝ) (j : Fin (m + 1)) : ℝ :=
  if (c.symm j).1 = 0 then L else if (c.symm j).2 = 0 then 1 else 29

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalTimeBoxLower_le_upper {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1)) {L : ℝ} (hL : 0 ≤ L) :
    physicalTimeBoxLower c L ≤ physicalTimeBoxUpper c L := by
  intro j
  simp only [physicalTimeBoxLower, physicalTimeBoxUpper]
  split_ifs <;> linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberEmbedding_apply_zero {n s : ℕ} (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (j : Fin s) :
    fiberEmbedding n s z y (0, j) = z (0, j) := by
  simp [fiberEmbedding, timeInjection, spatialInjection, spatialInjectionLinear]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberEmbedding_apply_succ {n s : ℕ} (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (i : Fin n) (j : Fin s) :
    fiberEmbedding n s z y (i.succ, j) = y (i, j) := by
  simp [fiberEmbedding, timeInjection, spatialInjection, spatialInjectionLinear]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalTimeBox_fiber_subset {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1)) (L : ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
    (fiberEmbedding (d + 1) 3 z) ⁻¹'
      (euclideanCoordinates c ⁻¹' Icc (physicalTimeBoxLower c L) (physicalTimeBoxUpper c L)) ⊆
    euclideanCoordinates b ⁻¹' Icc (physicalBoxLower (physicalOptionCoordinates b))
      (physicalBoxUpper (physicalOptionCoordinates b)) := by
  intro y hy
  constructor
  · intro j
    have h := hy.1 (c ((b.symm j).1.succ, (b.symm j).2))
    simpa only [physicalTimeBoxLower, Equiv.symm_apply_apply, Fin.succ_ne_zero, ite_false,
      physical_euclideanCoordinates_apply, fiberEmbedding_apply_succ,
      physicalBoxLower, physicalOptionCoordinates_slot, Prod.mk.eta] using! h
  · intro j
    have h := hy.2 (c ((b.symm j).1.succ, (b.symm j).2))
    simpa only [physicalTimeBoxUpper, Equiv.symm_apply_apply, Fin.succ_ne_zero, ite_false,
      physical_euclideanCoordinates_apply, fiberEmbedding_apply_succ,
      physicalBoxUpper, physicalOptionCoordinates_slot, Prod.mk.eta] using! h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalTimeBox_fiber_eq {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1)) (L : ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz : ∀ j : Fin 3, -L ≤ z (0, j) ∧ z (0, j) ≤ L) :
    (fiberEmbedding (d + 1) 3 z) ⁻¹'
      (euclideanCoordinates c ⁻¹' Icc (physicalTimeBoxLower c L) (physicalTimeBoxUpper c L)) =
    euclideanCoordinates b ⁻¹' Icc (physicalBoxLower (physicalOptionCoordinates b))
      (physicalBoxUpper (physicalOptionCoordinates b)) := by
  apply Subset.antisymm (physicalTimeBox_fiber_subset c b L z)
  intro y hy
  constructor
  · intro j
    obtain ⟨⟨i, s⟩, rfl⟩ := c.surjective j
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [physicalTimeBoxLower, Equiv.symm_apply_apply, ite_true,
        physical_euclideanCoordinates_apply, fiberEmbedding_apply_zero] using (hz s).1
    · have h := hy.1 (b (i, s))
      simpa only [physicalTimeBoxLower, physicalBoxLower, physicalOptionCoordinates_slot,
        Equiv.symm_apply_apply, Fin.succ_ne_zero, ite_false, physical_euclideanCoordinates_apply,
        fiberEmbedding_apply_succ] using h
  · intro j
    obtain ⟨⟨i, s⟩, rfl⟩ := c.surjective j
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [physicalTimeBoxUpper, Equiv.symm_apply_apply, ite_true,
        physical_euclideanCoordinates_apply, fiberEmbedding_apply_zero] using (hz s).2
    · have h := hy.2 (b (i, s))
      simpa only [physicalTimeBoxUpper, physicalBoxUpper, physicalOptionCoordinates_slot,
        Equiv.symm_apply_apply, Fin.succ_ne_zero, ite_false, physical_euclideanCoordinates_apply,
        fiberEmbedding_apply_succ] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalTimeBox_sublevel_fiber_eq {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1)) (L a : ℝ) (ha : 0 < a)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (ht : a ≤ ‖energyComplexTime z‖) (ht' : ‖energyComplexTime z‖ ≤ 4)
    (hz : ∀ j : Fin 3, -L ≤ z (0, j) ∧ z (0, j) ≤ L)
    (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ)
    (hneg : ∀ q, R (energyComplexTime z, q) < 0 ↔
      OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (energyComplexTime z) q < 0) :
    (fiberEmbedding (d + 1) 3 z) ⁻¹'
      ((euclideanCoordinates c ⁻¹' Icc (physicalTimeBoxLower c L) (physicalTimeBoxUpper c L)) ∩
        {x | R (fullPhysicalProjection d x) < 0}) =
      physicalSpatialFiber d a (energyComplexTime z) := by
  rw [Set.preimage_inter, physicalTimeBox_fiber_eq c b L z hz]
  rw [physicalSpatialFiber_eq_cell b a (energyComplexTime z) ha ht ht' hneg]
  congr 1
  ext y
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, fullPhysicalProjection_fiber]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalTimeBox_energy_eq {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1)) (L a : ℝ) (ha : 0 < a)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (ht : a ≤ ‖energyComplexTime z‖) (ht' : ‖energyComplexTime z‖ ≤ 4)
    (hz : ∀ j : Fin 3, -L ≤ z (0, j) ∧ z (0, j) ≤ L)
    (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ)
    (hneg : ∀ q, R (energyComplexTime z, q) < 0 ↔
      OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (energyComplexTime z) q < 0)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ))
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ) :
    setFiberCombinedEnergy e lam
      ((euclideanCoordinates c ⁻¹' Icc (physicalTimeBoxLower c L) (physicalTimeBoxUpper c L)) ∩
        {x | R (fullPhysicalProjection d x) < 0}) A B u z =
    setFiberCombinedEnergy e lam (physicalEnergyCell d a) A B u z := by
  unfold setFiberCombinedEnergy
  rw [physicalEnergyCell_fiber, physicalTimeBox_sublevel_fiber_eq c b L a ha z ht ht' hz R hneg]

end OAI.Analysis.PDE.Green
end
end WrapFile0564

noncomputable section WrapFile0565
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter MeasureTheory OAI.Analysis.PDE.Dirichlet
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_nonzero_mem_tsupport
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {x : E} (hx : Laplacian.laplacian f x ≠ 0) : x ∈ tsupport f := by
  by_contra hn
  have hz : f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hh := (InnerProductSpace.laplacian_congr_nhds hz).eq_of_nhds
  apply hx
  simpa only [InnerProductSpace.laplacian_const, Pi.zero_apply] using hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_time_test_box {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ} (hη : HasCompactSupport η) :
    ∃ L : ℝ, 0 < L ∧ ∀ z ∈ tsupport η, ∀ j : Fin 3, -L < z (0, j) ∧ z (0, j) < L := by
  obtain ⟨C, hC⟩ := hη.isBounded.exists_norm_le
  refine ⟨|C| + 1, by positivity, ?_⟩
  intro z hz j
  have hh : ‖z (0, j)‖ ≤ C := (PiLp.norm_apply_le z (0, j)).trans (hC z hz)
  rw [Real.norm_eq_abs, abs_le] at hh
  constructor <;> linarith [le_abs_self C]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalTimeBox_weak_energy_eq {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1)) (L a : ℝ) (ha : 0 < a)
    (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ)
    (ht : ∀ z ∈ tsupport η, a ≤ ‖energyComplexTime z‖ ∧ ‖energyComplexTime z‖ ≤ 4)
    (hz : ∀ z ∈ tsupport η, ∀ j : Fin 3, -L ≤ z (0, j) ∧ z (0, j) ≤ L)
    (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ)
    (hneg : ∀ z ∈ tsupport η, ∀ q, R (energyComplexTime z, q) < 0 ↔
      OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (energyComplexTime z) q < 0)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ))
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ) :
    (∫ z, Laplacian.laplacian η z * setFiberCombinedEnergy e lam
      ((euclideanCoordinates c ⁻¹' Icc (physicalTimeBoxLower c L) (physicalTimeBoxUpper c L)) ∩
        {x | R (fullPhysicalProjection d x) < 0}) A B u z) =
    ∫ z, Laplacian.laplacian η z * setFiberCombinedEnergy e lam (physicalEnergyCell d a) A B u z := by
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  dsimp only
  by_cases hΔ : Laplacian.laplacian η z = 0
  · simp only [hΔ, zero_mul]
  · have hzs := laplacian_nonzero_mem_tsupport hΔ
    rw [physicalTimeBox_energy_eq c b L a ha z (ht z hzs).1 (ht z hzs).2 (hz z hzs)
      R (hneg z hzs) e lam A B u]

end OAI.Analysis.PDE.Green
end
end WrapFile0565

noncomputable section WrapFile0654
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter MeasureTheory OAI.Analysis.PDE.Dirichlet
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullPhysicalProjection_spatial_coordinate_norm {d : ℕ}
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (i : Fin (d + 1)) (j : Fin 3) (hj : j ≠ 0) :
    ‖x (i.succ, j)‖ ≤ ‖(fullPhysicalProjection d x).2‖ := by
  let q := (fullPhysicalProjection d x).2 (finSuccEquiv d i)
  have hr : q.re = x (i.succ, 1) := by simp [q, fullPhysicalProjection]
  have hi : q.im = x (i.succ, 2) := by simp [q, fullPhysicalProjection]
  have hb : ‖q‖ ≤ ‖(fullPhysicalProjection d x).2‖ := by
    exact norm_le_pi_norm ((fullPhysicalProjection d x).2) (finSuccEquiv d i)
  fin_cases j
  · exact (hj rfl).elim
  · change ‖x (i.succ, 1)‖ ≤ ‖(fullPhysicalProjection d x).2‖
    rw [← hr, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm q).trans hb
  · change ‖x (i.succ, 2)‖ ≤ ‖(fullPhysicalProjection d x).2‖
    rw [← hi, Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm q).trans hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_face_coordinate {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (i : Fin (m + 1)) (y : Fin m → ℝ) (t : ℝ) :
    (euclideanCoordinates c).symm (i.insertNth t y) (c.symm i) = t := by
  have h := physical_euclideanCoordinates_apply c
    ((euclideanCoordinates c).symm (i.insertNth t y)) i
  simpa only [ContinuousLinearEquiv.apply_symm_apply, Fin.insertNth_apply_same] using h.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem euclideanCoordinates_symm_single_scalar
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (i : Fin (m + 1)) (t : ℝ) :
    (euclideanCoordinates c).symm (Pi.single i t) = t • EuclideanSpace.single (c.symm i) 1 := by
  have h : (Pi.single i t : Fin (m + 1) → ℝ) = t • Pi.single i 1 := by
    ext j
    simp [Pi.single_apply]
  rw [h, map_smul, euclideanCoordinates_symm_single]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_spatial_faces_time_eq {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (i : Fin (m + 1)) (y : Fin m → ℝ) (a b : ℝ)
    (j : Fin (d + 1)) (s : Fin 3) (hci : c.symm i = (j.succ, s)) :
    timeProjection (d + 1) 3 ((euclideanCoordinates c).symm (i.insertNth b y)) =
      timeProjection (d + 1) 3 ((euclideanCoordinates c).symm (i.insertNth a y)) := by
  rw [insertNth_eq_add_single, map_add, euclideanCoordinates_symm_single_scalar, map_add,
    map_smul, hci]
  change _ + (b - a) • timeProjection (d + 1) 3 (OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, s)) = _
  rw [timeProjection_coordinate_succ, smul_zero, add_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_time_face_notMem_tsupport {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (i : Fin (m + 1)) (y : Fin m → ℝ) (s : Fin 3) (hci : c.symm i = (0, s))
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ} {L : ℝ}
    (hL : ∀ z ∈ tsupport η, -L < z (0, s) ∧ z (0, s) < L) :
    timeProjection (d + 1) 3 ((euclideanCoordinates c).symm (i.insertNth L y)) ∉ tsupport η ∧
      timeProjection (d + 1) 3 ((euclideanCoordinates c).symm (i.insertNth (-L) y)) ∉ tsupport η := by
  have hp (t : ℝ) :
      timeProjection (d + 1) 3 ((euclideanCoordinates c).symm (i.insertNth t y)) (0, s) = t := by
    change (euclideanCoordinates c).symm (i.insertNth t y) (0, s) = t
    rw [← hci]
    exact physical_face_coordinate c i y t
  constructor
  · intro h
    have hh := (hL _ h).2
    rw [hp] at hh
    exact (lt_irrefl _ hh)
  · intro h
    have hh := (hL _ h).1
    rw [hp] at hh
    exact (lt_irrefl _ hh)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_time_box_compatible_faces {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1)) (L : ℝ)
    (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ) (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ)
    (hL : ∀ z ∈ tsupport η, ∀ s, -L < z (0, s) ∧ z (0, s) < L)
    (hbounded : ∀ x, timeProjection (d + 1) 3 x ∈ tsupport η →
      R (fullPhysicalProjection d x) ≤ 0 → ‖(fullPhysicalProjection d x).2‖ ≤ 28)
    (F : (Fin (d + 2) × Fin 3) → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    (hperiod : ∀ p (j : Fin (d + 1)) x, F p (x + OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0)) = F p x)
    (hzero : ∀ x, timeProjection (d + 1) 3 x ∉ tsupport η → ∀ p, F p x = 0) :
    CompatibleCellFaces c (physicalTimeBoxLower c L) (physicalTimeBoxUpper c L)
      (fun x => R (fullPhysicalProjection d x)) F := by
  intro i y hy
  by_cases hi : (c.symm i).1 = 0
  · apply Or.inr ∘ Or.inr
    have hci : c.symm i = (0, (c.symm i).2) := Prod.ext hi rfl
    have hz := physical_time_face_notMem_tsupport c i y (c.symm i).2 hci
      (fun z hz => hL z hz (c.symm i).2)
    constructor
    · simpa only [physicalTimeBoxUpper, hi, ite_true] using hzero _ hz.1 (c.symm i)
    · simpa only [physicalTimeBoxLower, hi, ite_true] using hzero _ hz.2 (c.symm i)
  · obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hi
    have hci : c.symm i = (j.succ, (c.symm i).2) := Prod.ext hj.symm rfl
    let xu := (euclideanCoordinates c).symm (i.insertNth (physicalTimeBoxUpper c L i) y)
    let xl := (euclideanCoordinates c).symm (i.insertNth (physicalTimeBoxLower c L i) y)
    have ht : timeProjection (d + 1) 3 xu = timeProjection (d + 1) 3 xl :=
      physical_spatial_faces_time_eq c i y _ _ j _ hci
    by_cases hs : (c.symm i).2 = 0
    · have hc0 : c.symm i = (j.succ, 0) := hci.trans (Prod.ext rfl hs)
      have hd : physicalTimeBoxUpper c L i - physicalTimeBoxLower c L i = 1 := by
        simp [physicalTimeBoxUpper, physicalTimeBoxLower, hi, hs]
      have hxeq : xu = xl + OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0) := by
        dsimp only [xu, xl]
        rw [insertNth_eq_add_single, hd, map_add, euclideanCoordinates_symm_single, hc0]
        rfl
      apply Or.inl
      change R (fullPhysicalProjection d xu) = R (fullPhysicalProjection d xl) ∧
        F (c.symm i) xu = F (c.symm i) xl
      rw [hxeq, fullPhysicalProjection_real_translation, hperiod]
      exact ⟨rfl, rfl⟩
    · by_cases hz : timeProjection (d + 1) 3 xu ∈ tsupport η
      · apply Or.inr ∘ Or.inl
        change 0 ≤ R (fullPhysicalProjection d xu) ∧ 0 ≤ R (fullPhysicalProjection d xl)
        have hxl : timeProjection (d + 1) 3 xl ∈ tsupport η := ht ▸ hz
        have hcu : xu (j.succ, (c.symm i).2) = 29 := by
          have h := physical_face_coordinate c i y (physicalTimeBoxUpper c L i)
          change xu (c.symm i) = physicalTimeBoxUpper c L i at h
          have h' : xu (c.symm i) = 29 := by
            simpa only [physicalTimeBoxUpper, hi, hs, ite_false] using h
          rw [hci] at h'
          exact h'
        have hcl : xl (j.succ, (c.symm i).2) = -29 := by
          have h := physical_face_coordinate c i y (physicalTimeBoxLower c L i)
          change xl (c.symm i) = physicalTimeBoxLower c L i at h
          have h' : xl (c.symm i) = -29 := by
            simpa only [physicalTimeBoxLower, hi, hs, ite_false] using h
          rw [hci] at h'
          exact h'
        constructor
        · by_contra hn
          have hb := hbounded xu hz (le_of_lt (lt_of_not_ge hn))
          have hc := fullPhysicalProjection_spatial_coordinate_norm xu j _ hs
          rw [hcu] at hc
          norm_num at hc
          linarith
        · by_contra hn
          have hb := hbounded xl hxl (le_of_lt (lt_of_not_ge hn))
          have hc := fullPhysicalProjection_spatial_coordinate_norm xl j _ hs
          rw [hcl] at hc
          norm_num at hc
          linarith
      · apply Or.inr ∘ Or.inr
        exact ⟨hzero xu hz _, hzero xl (fun h => hz (ht.symm ▸ h)) _⟩

end OAI.Analysis.PDE.Green
end
end WrapFile0654

noncomputable section WrapFile0657
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem time_test_zero_off_tsupport {n s : ℕ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s} (hx : timeProjection n s x ∉ tsupport η) :
    (fun y => η (timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0) := by
  have hz : η =ᶠ[𝓝 (timeProjection n s x)] (fun _ => 0) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hz.comp_tendsto ((timeProjection n s).continuous.tendsto x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem time_test_spatial_periodic {n s : ℕ} (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ)
    (j : Fin n) (k : Fin s) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
    η (timeProjection n s (x + OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, k))) = η (timeProjection n s x) := by
  rw [map_add, timeProjection_coordinate_succ, add_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_time_box_secondGreen_faces {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1)) (L : ℝ)
    (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ) (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ)
    (hL : ∀ z ∈ tsupport η, ∀ s, -L < z (0, s) ∧ z (0, s) < L)
    (hbound : ∀ x, timeProjection (d + 1) 3 x ∈ tsupport η →
      R (fullPhysicalProjection d x) ≤ 0 → ‖(fullPhysicalProjection d x).2‖ ≤ 28)
    (K : (Fin (d + 2) × Fin 3) → (Fin (d + 2) × Fin 3) → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    (hK : ∀ p q (j : Fin (d + 1)) x, K p q (x + OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0)) = K p q x)
    (hu : ∀ (j : Fin (d + 1)) x, u (x + OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0)) = u x) :
    CompatibleCellFaces c (physicalTimeBoxLower c L) (physicalTimeBoxUpper c L)
      (fun x => R (fullPhysicalProjection d x))
      (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector K u (fun x => η (timeProjection (d + 1) 3 x))) := by
  apply physical_time_box_compatible_faces c L R η hL hbound
  · intro p j x
    exact secondGreenFlux_periodic_add OAI.Analysis.PDE.Dirichlet.coordinateVector K u _ (OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0))
      (fun p q => hK p q j) (hu j) (time_test_spatial_periodic η j 0) p x
  · intro x hx p
    exact (secondGreenFlux_eventually_zero OAI.Analysis.PDE.Dirichlet.coordinateVector K u _ x
      (time_test_zero_off_tsupport hx)).self_of_nhds p

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_time_box_cofactor_faces {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1)) (L : ℝ)
    (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ) (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ)
    (hL : ∀ z ∈ tsupport η, ∀ s, -L < z (0, s) ∧ z (0, s) < L)
    (hbound : ∀ x, timeProjection (d + 1) 3 x ∈ tsupport η →
      R (fullPhysicalProjection d x) ≤ 0 → ‖(fullPhysicalProjection d x).2‖ ≤ 28)
    (e : Fin 3 → Quaternion ℝ) (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    (hB : ∀ (j : Fin (d + 1)) x, B (x + OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0)) = B x)
    (hu : ∀ (j : Fin (d + 1)) x, u (x + OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0)) = u x) (t : ℝ) :
    CompatibleCellFaces c (physicalTimeBoxLower c L) (physicalTimeBoxUpper c L)
      (fun x => R (fullPhysicalProjection d x))
      (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
        (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor (d + 2)
          (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q)
        u (fun x => η (timeProjection (d + 1) 3 x))) := by
  apply physical_time_box_secondGreen_faces c L R η hL hbound _ u _ hu
  intro p q j x
  rw [quaternionHessian_periodic_add e (fun y => B y + t * u y)
    (OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0)) (fun y => by rw [hB j y, hu j y])]

end OAI.Analysis.PDE.Green
end
end WrapFile0657

noncomputable section WrapFile0557
noncomputable section
namespace OAI.Analysis.PDE.Concentration

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev RealSlotCoordinates (d : ℕ) := Fin (d + 2) × Fin 3 → ℝ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialRealChange {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : RealSlotCoordinates d) (p : Fin (d + 2) × Fin 3) : ℝ :=
  if p.2 = 0 then Fin.cases (x (0, 0)) (fun i => L (fun j => x (j.succ, 0)) i) p.1
  else x p

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem spatialRealChange_time {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (x : RealSlotCoordinates d) :
    spatialRealChange L x (0, 0) = x (0, 0) := by simp [spatialRealChange]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem spatialRealChange_spatial {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : RealSlotCoordinates d) (i : Fin (d + 1)) :
    spatialRealChange L x (i.succ, 0) = L (fun j => x (j.succ, 0)) i := by
  simp [spatialRealChange]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem spatialRealChange_other {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : RealSlotCoordinates d) (i : Fin (d + 2)) (α : Fin 3) (hα : α ≠ 0) :
    spatialRealChange L x (i, α) = x (i, α) := by simp [spatialRealChange, hα]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialRealLinearEquiv {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) :
    RealSlotCoordinates d ≃ₗ[ℝ] RealSlotCoordinates d where
  toFun := spatialRealChange L
  invFun := spatialRealChange L.symm
  left_inv x := by
    funext ⟨i, α⟩
    by_cases hα : α = 0
    · subst α
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    · simp [hα]
  right_inv x := by
    funext ⟨i, α⟩
    by_cases hα : α = 0
    · subst α
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    · simp [hα]
  map_add' x y := by
    funext ⟨i, α⟩
    by_cases hα : α = 0
    · subst α
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [spatialRealChange]
      · change L (fun k => x (k.succ, 0) + y (k.succ, 0)) j =
          L (fun k => x (k.succ, 0)) j + L (fun k => y (k.succ, 0)) j
        exact congrFun (L.map_add (fun k => x (k.succ, 0)) (fun k => y (k.succ, 0))) j
    · simp [spatialRealChange, hα]
  map_smul' c x := by
    funext ⟨i, α⟩
    by_cases hα : α = 0
    · subst α
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [spatialRealChange]
      · change L (fun k => c * x (k.succ, 0)) j = c * L (fun k => x (k.succ, 0)) j
        exact congrFun (L.map_smul c (fun k => x (k.succ, 0))) j
    · simp [spatialRealChange, hα]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialRealEquiv {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) :
    RealSlotCoordinates d ≃L[ℝ] RealSlotCoordinates d :=
  (spatialRealLinearEquiv L).toContinuousLinearEquiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatialRealEquiv_apply {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (x : RealSlotCoordinates d) :
    spatialRealEquiv L x = spatialRealChange L x := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalLatticeEquiv {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 ≃L[ℝ]
      OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d + 2) × Fin 3 => ℝ)).trans
    ((spatialRealEquiv L).trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d + 2) × Fin 3 => ℝ)).symm)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalLatticeEquiv_apply {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (p : Fin (d + 2) × Fin 3) :
    physicalLatticeEquiv L x p = spatialRealChange L (fun q => x q) p := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullPhysicalProjection_latticeEquiv {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    OAI.Analysis.PDE.Green.fullPhysicalProjection d (physicalLatticeEquiv L x) =
      OAI.Analysis.PDE.Green.fullPhysicalProjection d x := by
  apply Prod.ext
  · change ((physicalLatticeEquiv L x (0, 1) : ℂ) +
      Complex.I * (physicalLatticeEquiv L x (0, 2) : ℂ)) = _
    simp only [physicalLatticeEquiv_apply]
    rfl
  · funext i
    change ((physicalLatticeEquiv L x (((finSuccEquiv d).symm i).succ, 1) : ℂ) +
      Complex.I * (physicalLatticeEquiv L x (((finSuccEquiv d).symm i).succ, 2) : ℂ)) = _
    simp only [physicalLatticeEquiv_apply]
    rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalFullDefining_latticeEquiv {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (a : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    OAI.Analysis.PDE.Green.physicalFullDefining d a (physicalLatticeEquiv L x) =
      OAI.Analysis.PDE.Green.physicalFullDefining d a x := by
  unfold OAI.Analysis.PDE.Green.physicalFullDefining
  rw [fullPhysicalProjection_latticeEquiv]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0557

noncomputable section WrapFile0558
noncomputable section
namespace OAI.Analysis.PDE.Concentration

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def sideHundredLattice {d : ℕ}
    (R : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) :
    (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ) :=
  R.trans ((LinearEquiv.smulOfNeZero ℝ (Fin (d + 1) → ℝ) 100 (by norm_num)).toContinuousLinearEquiv)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem sideHundredLattice_apply {d : ℕ}
    (R : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (x : Fin (d + 1) → ℝ) :
    sideHundredLattice R x = (100 : ℝ) • R x := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sideHundredLattice_period {d : ℕ}
    (R : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (i : Fin (d + 1)) :
    sideHundredLattice R (Pi.single i 1) = (100 : ℝ) • R (Pi.single i 1) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sideHundred_physical_defining {d : ℕ}
    (R : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (a : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    OAI.Analysis.PDE.Green.physicalFullDefining d a
      (physicalLatticeEquiv (sideHundredLattice R) x) =
        OAI.Analysis.PDE.Green.physicalFullDefining d a x :=
  physicalFullDefining_latticeEquiv _ _ _

end OAI.Analysis.PDE.Concentration
end
end WrapFile0558

noncomputable section WrapFile1537
open Set
open scoped Topology Matrix ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_hessian_bound {n : ℕ}
    {r B₀ F : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF : ContDiff ℝ 2 F)
    (hK : IsCompact {x | r x ≤ 0}) (hKne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hFpos : ∀ x, r x ≤ 0 → 0 < F x) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hbase : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 4 u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x ∈ interior {x | r x ≤ 0},
        (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x ≤ 0 →
        OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ C := by
  have hn : 1 ≤ n + 1 := by omega
  obtain ⟨B, hB, hbnd⟩ := uniform_boundary_hessian_bound hr (hB₀.of_le (by norm_num))
    (hF.of_le (by norm_num)) hK hKne hreg hFpos hr₀ hbase hdet hconvex
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hKne hF.continuous.continuousOn
  have hm := hFpos y hy
  obtain ⟨M, hM, hFM⟩ := exists_compact_norm_bound hF.continuous hK
  obtain ⟨L, hL, hlog⟩ := exists_log_second_directional_bound hF hK hFpos
  obtain ⟨R, hR, hrR⟩ := exists_compact_norm_bound hr.continuous hK
  let c := (L * M) / (r₀ * (F y / (2 * (M ^ 2 + 1))))
  let d : ℝ := Fintype.card (Fin (n + 1) × Fin 4)
  let H := d ^ 2 * ((d + 2) * (B + c * R))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨B + H + 1, by positivity, ?_⟩
  intro u hu huz hup hueq x hx
  have hboundary := hbnd u (hu.of_le (by norm_num)) huz hup hueq
  have hbd : ∀ x ∈ {x | r x ≤ 0}, x ∉ interior {x | r x ≤ 0} → r x = 0 :=
    fun _ hx hxi ↦ sublevel_boundary_zero hr.continuous hx hxi
  by_cases hxi : x ∈ interior {x | r x ≤ 0}
  · have hest := quaternionic_hessian_norm_estimate hn hK (hB₀.add hu)
      (hr.of_le (by norm_num)) hup
      (fun z hz ↦ hueq z (interior_subset (s := {x | r x ≤ 0}) hz))
      hm hM.le hr₀ hL.le hB.le
      (fun z hz ↦ ⟨hmin (interior_subset hz), (le_abs_self _).trans
        (by simpa only [Real.norm_eq_abs] using hFM z (interior_subset hz))⟩)
      (fun z hz ↦ hconvex z (interior_subset (s := {x | r x ≤ 0}) hz))
      (fun v z hz ↦ hlog z (interior_subset hz) v)
      (by
        intro v z hz hzi
        rw [directionalDerivative_twice ((hB₀.add hu).of_le (by norm_num))]
        calc
          fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) z v v ≤
              |fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) z v v| := le_abs_self _
          _ ≤ ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) z‖ * ‖v‖ * ‖v‖ := bilinear_abs_le _ _ _
          _ ≤ B * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hboundary z (hbd z hz hzi)) (norm_nonneg v)) (norm_nonneg v)
          _ = B * ‖v‖ ^ 2 := by ring)
      hbd (fun _ hz ↦ hz) x hxi
    change ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤
      d ^ 2 * ((d + 2) * (B - c * r x)) at hest
    have hrx : -r x ≤ R := (neg_le_abs _).trans
      (by simpa only [Real.norm_eq_abs] using hrR x hx)
    have hinner : B - c * r x ≤ B + c * R := by
      nlinarith [mul_le_mul_of_nonneg_left hrx hc]
    have hHess : ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ H :=
      hest.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hinner (by positivity)) (sq_nonneg d))
    linarith
  · exact (hboundary x (hbd x hx hxi)).trans (by linarith)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1537

noncomputable section WrapFile1538
open Set
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realHessian_norm_le_second_derivative {n s : ℕ}
    (ψ : CoordinateSpace n s → ℝ) (x : CoordinateSpace n s) :
    ‖realHessian ψ x‖ ≤ ‖fderiv ℝ (fderiv ℝ ψ) x‖ := by
  apply (Matrix.norm_le_iff (ContinuousLinearMap.opNorm_nonneg _)).mpr
  intro i j
  simpa only [realHessian, Real.norm_eq_abs, norm_coordinateVector, mul_one] using
    bilinear_abs_le (fderiv ℝ (fderiv ℝ ψ) x) (coordinateVector i) (coordinateVector j)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_norm_le_second_derivative {n s : ℕ} (e : Fin s → Q)
    (ψ : CoordinateSpace n s → ℝ) (x : CoordinateSpace n s) :
    ‖quaternionHessian e ψ x‖ ≤ hessianMapBound (n := n) e * ‖fderiv ℝ (fderiv ℝ ψ) x‖ := by
  exact (hessianMap_norm_le e (realHessian ψ x)).trans
    (mul_le_mul_of_nonneg_left (realHessian_norm_le_second_derivative ψ x) (hessianMapBound_nonneg e))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem logPrincipalSymbol_eq_inverse {n : ℕ}
    (A C : Matrix (Fin n) (Fin n) Q) (hA : (OAI.OLinearAlgebra.Moore.complexify A).PosDef)
    (hAC : A * C = 1) (hCA : C * A = 1) (v : CoordinateSpace n 4) :
    logPrincipalSymbol A v = inversePrincipalSymbol OAI.Analysis.Calculus.Quaternion.fourSlots C v := by
  have hd := OAI.OLinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef A hA
  unfold logPrincipalSymbol inversePrincipalSymbol
  rw [OAI.OLinearAlgebra.Moore.mooreDifferential_inverse n A _ C (OAI.OLinearAlgebra.Moore.isHermitian_of_complexify hA.isHermitian)
    (OAI.Analysis.Calculus.Quaternion.outer_isHermitian _) hAC hCA, quaternionRealTrace_outer]
  exact mul_div_cancel_left₀ _ hd.ne'

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_solution_ellipticity {n : ℕ}
    {r B₀ F : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF : ContDiff ℝ 2 F)
    (hK : IsCompact {x | r x ≤ 0}) (hKne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hFpos : ∀ x, r x ≤ 0 → 0 < F x) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hbase : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ u : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 4 u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x ∈ interior {x | r x ≤ 0},
        (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x ∈ interior {x | r x ≤ 0},
        OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x ≤ 0 → ∀ v : CoordinateSpace (n + 1) 4,
        c * ‖v‖ ^ 2 ≤ logPrincipalSymbol (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) v ∧
        logPrincipalSymbol (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) v ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨B, hB, hnorm⟩ := uniform_hessian_bound hr hB₀ hF hK hKne hreg hFpos hr₀ hbase hdet hconvex
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hKne hF.continuous.continuousOn
  let R := hessianMapBound (n := n + 1) OAI.Analysis.Calculus.Quaternion.fourSlots * B
  obtain ⟨c, C, hc, hC, hell⟩ := logPrincipalSymbol_uniform_of_bounded_data
    (by omega : 1 ≤ n + 1) R (F y) (hFpos y hy)
  refine ⟨c, C, hc, hC, ?_⟩
  intro u hu huz hup hueq x hx v
  have hψ : ContDiff ℝ 2 (fun y ↦ B₀ y + u y) := (hB₀.add hu).of_le (by norm_num)
  have hr1 : ContDiff ℝ 1 r := hr.of_le (by norm_num)
  have heq := equality_on_regular_sublevel_of_interior hr1 hreg
    (continuous_mooreHessian OAI.Analysis.Calculus.Quaternion.fourSlots hψ) hF.continuous hueq
  have hpsd := quaternionHessian_posSemidef_on_regular_sublevel hr1 hreg hψ hup x hx
  have hbound : ‖quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x‖ ≤ R :=
    (quaternionHessian_norm_le_second_derivative OAI.Analysis.Calculus.Quaternion.fourSlots _ x).trans
      (mul_le_mul_of_nonneg_left (hnorm u hu huz hup heq x hx) (hessianMapBound_nonneg OAI.Analysis.Calculus.Quaternion.fourSlots))
  apply hell _ ⟨hbound, quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hψ.contDiffAt,
    (OAI.OLinearAlgebra.Moore.complexify_posSemidef_iff (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hψ.contDiffAt)).mp hpsd, ?_⟩ v
  rw [heq x hx]
  exact hmin hx

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1538

noncomputable section WrapFile1421
open InnerProductSpace Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance euclideanHolderMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance euclideanHolderMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance euclideanHolderMatrixMapGroup :
    NormedAddCommGroup (((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) →L[ℝ] (Fin m → Fin m → ℝ)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_euclideanCoefficientMatrix_le (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) :
    ‖euclideanCoefficientMatrix A‖ ≤ ‖A‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg A)).mpr
  intro i j
  change ‖inner ℝ (A (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)‖ ≤ ‖A‖
  calc
    _ ≤ ‖A (EuclideanSpace.single i 1)‖ * ‖(EuclideanSpace.single j 1 : (EuclideanSpace ℝ (Fin m)))‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖A‖ := by simpa using A.le_opNorm (EuclideanSpace.single i 1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def euclideanCoefficientMatrixCLM : ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  euclideanCoefficientMatrix.mkContinuous 1 (fun A => by simpa using norm_euclideanCoefficientMatrix_le A)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_euclideanCoefficientMatrixCLM_le : ‖(euclideanCoefficientMatrixCLM (m := m))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  change ‖euclideanCoefficientMatrix A‖ ≤ 1 * ‖A‖
  simpa only [one_mul] using norm_euclideanCoefficientMatrix_le A

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_euclideanCoefficientHolder_le {α : ℝ} (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) α) :
    ‖OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM euclideanCoefficientMatrixCLM B‖ ≤ ‖B‖ := by
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le euclideanCoefficientMatrixCLM B).trans
    ((mul_le_mul_of_nonneg_right norm_euclideanCoefficientMatrixCLM_le (norm_nonneg B)).trans_eq (one_mul _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_chart_matrix_holder_fields
    (G P : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m))) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S : Set (EuclideanSpace ℝ (Fin m))} (hne : S.Nonempty) (hS : IsCompact S) (hSc : Convex ℝ S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ A : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)), Continuous A → ∀ N : ℝ, 0 ≤ N →
      (∀ x ∈ S, ‖A (G x)‖ ≤ N) →
      (∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α) →
      ∃ (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α) (b : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α),
        ‖B‖ ≤ C*N ∧ ‖b‖ ≤ C*N ∧
        (∀ x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = euclideanCoefficientMatrix
          (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x)))) ∧
        (∀ x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value b x = OAI.Analysis.PDE.Elliptic.inverseChartDrift A G P x) := by
  obtain ⟨C, hC, hfields⟩ := OAI.Analysis.PDE.Elliptic.exists_chart_holder_fields G P hG hP hne hS hSc hdiam hα hα1
  refine ⟨C, hC, ?_⟩
  intro A hA N hN hAn hAh
  obtain ⟨B, b, hBn, hbn, hB, hb⟩ := hfields A hA N hN hAn hAh
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM euclideanCoefficientMatrixCLM B, b,
    (norm_euclideanCoefficientHolder_le B).trans hBn, hbn, ?_, hb⟩
  intro x hx
  change euclideanCoefficientMatrix (OAI.Analysis.Normed.Function.Holder.HolderMap.value B x) = _
  rw [hB x hx]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1421

noncomputable section WrapFile1423
open InnerProductSpace Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem toEuclideanCLM_euclideanCoefficientMatrix (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)))
    (hA : A.toLinearMap.IsSymmetric) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (euclideanCoefficientMatrix A) = A := by
  apply ContinuousLinearMap.ext
  intro x
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  have hrepr := A.toLinearMap.toMatrix_mulVec_repr b b x
  have hmul : (euclideanCoefficientMatrix A).mulVec (x : Fin m → ℝ) = (A x : Fin m → ℝ) := by
    rw [euclideanCoefficientMatrix_eq_toMatrix A hA]
    exact hrepr
  ext i
  exact (congrFun (Matrix.ofLp_toEuclideanCLM (euclideanCoefficientMatrix A) x) i).trans
    (congrFun hmul i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pullback_coefficient_isSymmetric (J A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)))
    (hA : A.toLinearMap.IsSymmetric) :
    (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (J (A (J.adjoint x))) y = inner ℝ x (J (A (J.adjoint y)))
  rw [← J.adjoint_inner_right, ← J.adjoint_inner_left]
  exact hA _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_nondivergence_equation {α : ℝ}
    (A : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (G P : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m))) (u : (EuclideanSpace ℝ (Fin m)) → ℝ)
    (hG : ContDiff ℝ 2 G) (hP : ContDiff ℝ 1 P) (hu : ContDiff ℝ 2 u)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α) (b : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α)
    (x : (EuclideanSpace ℝ (Fin m))) (hA : (A (G x)).toLinearMap.IsSymmetric)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (hB : OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = euclideanCoefficientMatrix
      (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))))
    (hb : OAI.Analysis.Normed.Function.Holder.HolderMap.value b x = OAI.Analysis.PDE.Elliptic.inverseChartDrift A G P x) :
    nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value B) (fun y => u (G y)) x =
      OAI.Analysis.PDE.Elliptic.ellipticTrace A u (G x) +
        fderiv ℝ (fun y => u (G y)) x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b x) := by
  let C := fun y => OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (fderiv ℝ P (G y)) (A (G y))
  have hs : (C x).toLinearMap.IsSymmetric := pullback_coefficient_isSymmetric _ _ hA
  have he := ellipticTrace_eq_nondivergenceOperator C (fun y => u (G y)) (hu.comp hG) x hs
  have hc : nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value B) (fun y => u (G y)) x =
      nondivergenceOperator (fun y => euclideanCoefficientMatrix (C y)) (fun y => u (G y)) x := by
    simp only [nondivergenceOperator, hB, C]
  rw [hc, ← he, hb]
  exact OAI.Analysis.PDE.Elliptic.ellipticTrace_inverse_chart_with_drift A
    (hP.differentiable one_ne_zero (G x)) hG.contDiffAt hu.contDiffAt hinv

end OAI.Analysis.PDE.Schauder
end
end WrapFile1423

noncomputable section WrapFile1586
open Set Metric
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_closedBall_holder_field (x₀ : E) {ρ α N : ℝ}
    (hρ : 0 ≤ ρ) (hα : 0 < α) (hN : 0 ≤ N) (f : E → F)
    (hn : ∀ x ∈ closedBall x₀ ρ, ‖f x‖ ≤ N)
    (hh : ∀ x ∈ closedBall x₀ ρ, ∀ y ∈ closedBall x₀ ρ,
      ‖f x - f y‖ ≤ N * ‖x-y‖^α) :
    ∃ g : OAI.Analysis.Normed.Function.Holder.HolderMap E F α,
      (∀ x ∈ closedBall x₀ ρ, OAI.Analysis.Normed.Function.Holder.HolderMap.value g x = f x) ∧ ‖g‖ ≤ N := by
  let S := closedBall x₀ ρ
  have hholder (x y : S) : ‖f x - f y‖ ≤ N * dist x y ^ α := by
    simpa only [Subtype.dist_eq, dist_eq_norm] using hh x x.property y y.property
  obtain ⟨g, hg, hgn⟩ := OAI.Analysis.PDE.Elliptic.exists_convex_holder_extension_of_bounds
    (show S.Nonempty from ⟨x₀, mem_closedBall_self hρ⟩)
    (isClosed_closedBall.isComplete) (convex_closedBall x₀ ρ) hα.le hN
    (fun x : S => f x) (OAI.Analysis.PDE.Nonlinear.continuous_of_holder_bound hα hholder)
    (fun x => hn x x.property) hholder
  exact ⟨g, fun x hx => hg ⟨x, hx⟩, hgn⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_closedBall_matrix_field {m : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin m)) {ρ α N : ℝ}
    (hρ : 0 ≤ ρ) (hα : 0 < α) (hN : 0 ≤ N)
    (A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hn : ∀ x ∈ closedBall x₀ ρ, ‖A x‖ ≤ N)
    (hh : ∀ x ∈ closedBall x₀ ρ, ∀ y ∈ closedBall x₀ ρ,
      ‖A x - A y‖ ≤ N * ‖x-y‖^α) :
    ∃ g : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      (∀ x ∈ closedBall x₀ ρ, OAI.Analysis.Normed.Function.Holder.HolderMap.value g x = OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (A x)) ∧ ‖g‖ ≤ N := by
  obtain ⟨B, hB, hBn⟩ := exists_closedBall_holder_field x₀ hρ hα hN A hn hh
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrixCLM B, ?_,
    (OAI.Analysis.PDE.Schauder.norm_euclideanCoefficientHolder_le B).trans hBn⟩
  intro x hx
  change OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.Normed.Function.Holder.HolderMap.value B x) = _
  rw [hB x hx]

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1586

noncomputable section WrapFile1424
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pullbackEllipticOperator_uniform_bounds (J D A : E →L[ℝ] E)
    (hinv : J.comp D = ContinuousLinearMap.id ℝ E)
    {C ell Λ : ℝ} (hC : 0 < C) (hJ : ‖J‖ ≤ C) (hD : ‖D‖ ≤ C)
    (hell : 0 ≤ ell) (hΛ : 0 ≤ Λ)
    (hlo : ∀ v : E, ell * ‖v‖^2 ≤ inner ℝ v (A v))
    (hhi : ∀ v : E, inner ℝ v (A v) ≤ Λ * ‖v‖^2) (v : E) :
    (ell / C^2) * ‖v‖^2 ≤ inner ℝ v (pullbackEllipticOperator J A v) ∧
      inner ℝ v (pullbackEllipticOperator J A v) ≤ (Λ * C^2) * ‖v‖^2 := by
  have hadj : D.adjoint.comp J.adjoint = ContinuousLinearMap.id ℝ E := by
    rw [← ContinuousLinearMap.adjoint_comp, hinv, ContinuousLinearMap.adjoint_id]
  have hnormlo : ‖v‖ ≤ C * ‖J.adjoint v‖ := by
    have he : D.adjoint (J.adjoint v) = v :=
      congrArg (fun T : E →L[ℝ] E => T v) hadj
    calc
      _ = ‖D.adjoint (J.adjoint v)‖ := congrArg norm he.symm
      _ ≤ ‖D.adjoint‖ * ‖J.adjoint v‖ := D.adjoint.le_opNorm _
      _ ≤ C * ‖J.adjoint v‖ := by rw [ContinuousLinearMap.adjoint.norm_map]; gcongr
  have hnormhi : ‖J.adjoint v‖ ≤ C * ‖v‖ := by
    apply (J.adjoint.le_opNorm v).trans
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right hJ (norm_nonneg v)
  have hslo : ‖v‖^2 ≤ C^2 * ‖J.adjoint v‖^2 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg v) hnormlo]
  have hshi : ‖J.adjoint v‖^2 ≤ C^2 * ‖v‖^2 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg (J.adjoint v)) hnormhi]
  rw [pullbackEllipticOperator_form]
  constructor
  · calc
      _ = (ell * ‖v‖^2) / C^2 := by ring
      _ ≤ ell * ‖J.adjoint v‖^2 := by
        apply (div_le_iff₀ (sq_pos_of_pos hC)).mpr
        nlinarith [mul_le_mul_of_nonneg_left hslo hell]
      _ ≤ _ := hlo _
  · exact (hhi _).trans ((mul_le_mul_of_nonneg_left hshi hΛ).trans_eq (by ring))

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1424

noncomputable section WrapFile1422
noncomputable section
open Set
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_global_chart_matrix
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S K : Set E} (hne : S.Nonempty) (hS : IsCompact S) (hconv : Convex ℝ S)
    (hGK : MapsTo G S K) (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (A : E → E →L[ℝ] E) (a : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E) α),
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = A x) →
      ∃ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
        ‖B‖ ≤ C*‖a‖ ∧ ∀ x, e x ∈ S → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x =
          OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Dirichlet.isometryConjugate e
            (pullbackEllipticOperator (fderiv ℝ P (G (e x))) (A (G (e x))))) := by
  obtain ⟨C,hC,hfield⟩ := exists_chart_holder_fields_on G P hG hP hS hconv hGK hdiam hα hα1
  refine ⟨C,hC,?_⟩
  intro A a ha
  obtain ⟨b,_,hbn,_,hb,_⟩ := hfield A a ha
  let T := e ⁻¹' S
  let ι : T → S := fun x => ⟨e x,x.property⟩
  have hι : Continuous ι := by fun_prop
  let f : T → Matrix (Fin m) (Fin m) ℝ := fun x =>
    OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Dirichlet.isometryConjugate e (OAI.Analysis.Normed.Function.Holder.HolderMap.value b (ι x)))
  have hf : Continuous f := by
    apply OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrixCLM.continuous.comp
    exact continuous_const.clm_comp (((OAI.Analysis.Normed.Function.Holder.HolderMap.value b).continuous.comp hι).clm_comp continuous_const)
  have hn (x : T) : ‖f x‖ ≤ ‖b‖ := by
    apply (OAI.Analysis.PDE.Schauder.norm_euclideanCoefficientMatrix_le _).trans
    rw [OAI.Analysis.PDE.Dirichlet.norm_isometryConjugate]
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le b _
  have hh (x y : T) : ‖f x-f y‖ ≤ ‖b‖*dist x y^α := by
    change ‖OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix _-OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix _‖ ≤ _
    rw [← map_sub]
    apply (OAI.Analysis.PDE.Schauder.norm_euclideanCoefficientMatrix_le _).trans
    rw [← OAI.Analysis.PDE.Dirichlet.isometryConjugate_sub,OAI.Analysis.PDE.Dirichlet.norm_isometryConjugate]
    simpa only [ι, Subtype.dist_eq, e.isometry.dist_eq] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le b (ι x) (ι y)
  have hTne : T.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨e.symm x,by simpa only [T,mem_preimage,e.apply_symm_apply] using hx⟩
  have hTc : IsComplete T := (hS.isClosed.preimage e.continuous).isComplete
  have hTconv : Convex ℝ T := hconv.linear_preimage e.toLinearEquiv.toLinearMap
  obtain ⟨B,hB,hBn⟩ := exists_convex_holder_extension_of_bounds hTne hTc hTconv hα
    (norm_nonneg b) f hf hn hh
  refine ⟨B,hBn.trans hbn,?_⟩
  intro x hx
  exact (hB ⟨x,hx⟩).trans (congrArg (fun D => OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Dirichlet.isometryConjugate e D))
    (hb (ι ⟨x,hx⟩)))

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1422

noncomputable section WrapFile1042
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_hessian_bound_bounded_density_lattice {n : ℕ}
    (e : CoordinateSpace (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {r₀ m M L₁ L : ℝ} (hr₀ : 0 < r₀) (hm : 0 < m) (hM : 0 ≤ M)
    (hL₁ : 0 ≤ L₁) (hL : 0 ≤ L)
    (hbase : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 2 F →
      (∀ x, r x ≤ 0 → m ≤ F x) → (∀ x, r x ≤ 0 → F x ≤ M) →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ F x‖ ≤ L₁) →
      (∀ x, r x ≤ 0 → ∀ v, -L * ‖v‖ ^ 2 ≤
        deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      ∀ u : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 4 u →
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
  obtain ⟨b, B, hb, hbB, hbar⟩ := uniform_solution_barriers_bounded_density_lattice hn e lat hK hne
    hB2 hr2 hbounded hBper hrper hbase hR hdet (U := M) hm
  obtain ⟨D, hD, hbnd⟩ := uniform_boundary_hessian_bound_bounded_density_lattice e lat hK hr
    (hB₀.of_le (by norm_num)) hrper hBper hbounded hreg hm hM hL₁ hb hbB hr₀
    (fun x hx ↦ hbase x hx.le) hconvex
  obtain ⟨R, hRpos, hrR⟩ := exists_lattice_norm_bound e lat hK hr.continuous
    hrper hbounded hr.continuous.continuousOn hrper
  let c := (L * M) / (r₀ * (m / (2 * (M ^ 2 + 1))))
  let d : ℝ := Fintype.card (Fin (n + 1) × Fin 4)
  let H := d ^ 2 * ((d + 2) * (D + c * R))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨D + H + 1, by positivity, ?_⟩
  intro F hF hmin hFM hFL hlog u hu huper huz hup hueq x hx
  have hψ : ContDiff ℝ 4 (fun y ↦ B₀ y + u y) := hB₀.add hu
  have heqD : ∀ z, r z ≤ 0 →
      OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) z) = F z :=
    equality_on_regular_sublevel_of_interior (hr.of_le (by norm_num)) hreg
      (continuous_mooreHessian OAI.Analysis.Calculus.Quaternion.fourSlots (hψ.of_le (by norm_num)))
      hF.continuous (fun z hz ↦ hueq z (neg_of_mem_interior_regular_sublevel hreg hz))
  have hub := hbar F hmin hFM u (hu.of_le (by norm_num)) huper hup hueq huz
  have hboundary := hbnd F (hF.of_le (by norm_num)) hmin hFM hFL u (hu.of_le (by norm_num)) huper huz hub hup heqD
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
      (hBper.add huper) hbounded hup hueq v hm hM hr₀ (mul_nonneg hL (sq_nonneg ‖v‖))
      (fun z hz ↦ ⟨hmin z hz.le, hFM z hz.le⟩)
      (fun z hz ↦ hconvex z hz.le)
      (fun z hz ↦ by simpa only [neg_mul] using hlog z hz.le v) hbdir x hx
    rw [directionalDerivative_twice (hψ.of_le (by norm_num))] at hv
    have hv' : fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x v v ≤ (D - c * r x) * ‖v‖ ^ 2 := by
      convert hv using 1 ; dsimp [c] ; ring
    exact hv'.trans (mul_le_mul_of_nonneg_right hinner (sq_nonneg _))
  exact hnorm.trans (by linarith)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1042

noncomputable section WrapFile1044
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_hessian_bound_densityPath_lattice {n : ℕ}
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
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 4 u →
      LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x < 0 →
        (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 → OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = densityPath F₀ F₁ t x) →
      ∀ x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ C := by
  obtain ⟨m, U, L₁, hm, hU, hL₁, hb⟩ := densityPath_uniform_bounds_lattice e lat hK
    hr.continuous hrper hbounded hne hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  obtain ⟨L₂, hL₂, hlog⟩ := densityPath_uniform_log_second_lattice e lat hK
    hr.continuous hrper hbounded hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  obtain ⟨C, hC, hbound⟩ := uniform_hessian_bound_bounded_density_lattice e lat hK
    hr hB₀ hrper hBper hbounded hne hreg hr₀ hm hU.le hL₁.le hL₂.le hbase hdet hconvex
  refine ⟨C, hC, ?_⟩
  intro t ht
  exact hbound (densityPath F₀ F₁ t) (contDiff_densityPath hF₀ hF₁ t)
    (fun x hx ↦ (hb t ht x hx).1) (fun x hx ↦ (hb t ht x hx).2.1)
    (fun x hx ↦ (hb t ht x hx).2.2) (hlog t ht)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1044

noncomputable section WrapFile1541
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_value_gradient_densityPath_lattice {n : ℕ}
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
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 4 u →
      LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x < 0 →
        (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 → OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = densityPath F₀ F₁ t x) →
      ∀ x, r x ≤ 0 → ‖B₀ x + u x‖ ≤ C₀ ∧
        ‖fderiv ℝ (fun y ↦ B₀ y + u y) x‖ ≤ C₁ := by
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
  obtain ⟨m, U, L, hm, hU, hL, hdata⟩ := densityPath_uniform_bounds_lattice e lat hK
    hr.continuous hrper hbounded hne hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  obtain ⟨b, B, hb, hbB, hbar⟩ := uniform_solution_barriers_bounded_density_lattice hn e lat hK hne
    hB2 hr2 hbounded hBper hrper hbase hR hdet (U := U) hm
  have hB : 0 < B := hb.trans_le hbB
  obtain ⟨G, hG, hgrad⟩ := uniform_gradient_bound_from_bounded_densities_lattice hn e lat hK
    hr2 (hB₀.of_le (by norm_num)) hrper hBper hbounded hreg hb.le hbB hr₀
    (fun x hx ↦ hconvex x hx.le) hm hU.le hL.le
  obtain ⟨A₀, hA₀, hval⟩ := exists_lattice_norm_bound e lat hK hr.continuous
    hrper hbounded hB₀.continuous.continuousOn hBper
  obtain ⟨A₁, hA₁, hder⟩ := exists_lattice_norm_bound e lat hK hr.continuous
    hrper hbounded (hB₀.fderiv_right (m := 0) (by norm_num)).continuous.continuousOn hBper.fderiv
  obtain ⟨R, hRpos, hrval⟩ := exists_lattice_norm_bound e lat hK hr.continuous
    hrper hbounded hr.continuous.continuousOn hrper
  refine ⟨A₀ + B * R, A₁ + G, by positivity, by positivity, ?_⟩
  intro t ht u hu huper huz hup hueq x hx
  have hf := contDiff_densityPath hF₀ hF₁ t
  have hmin := fun z hz ↦ (hdata t ht z hz).1
  have hmax := fun z hz ↦ (hdata t ht z hz).2.1
  have hDF := fun z hz ↦ (hdata t ht z hz).2.2
  have hub := hbar (densityPath F₀ F₁ t) hmin hmax u
    (hu.of_le (by norm_num)) huper hup hueq huz
  have hug := hgrad (densityPath F₀ F₁ t) (hf.of_le (by norm_num)) hmin hmax hDF
    u (hu.of_le (by norm_num)) huper huz hub hup hueq
  have huneg : u x ≤ 0 := (hub x hx).2.trans (mul_nonpos_of_nonneg_of_nonpos hb.le hx)
  have hrnorm : -r x ≤ R := (neg_le_abs _).trans (hrval x hx)
  have hunorm : ‖u x‖ ≤ B * R := by
    rw [Real.norm_eq_abs, abs_of_nonpos huneg]
    nlinarith [(hub x hx).1, mul_le_mul_of_nonneg_left hrnorm hB.le]
  refine ⟨(norm_add_le _ _).trans (add_le_add (hval x hx) hunorm), ?_⟩
  change ‖fderiv ℝ (B₀ + u) x‖ ≤ A₁ + G
  rw [fderiv_add (hB₀.differentiable (by norm_num) x) (hu.differentiable (by norm_num) x)]
  exact (norm_add_le _ _).trans (add_le_add (hder x hx) (hug x hx))

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1541

noncomputable section WrapFile1045
open Set Module
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_quaternionHessian_two {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ : CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 4 ψ) :
    ContDiff ℝ 2 (quaternionHessian e ψ) := by
  have hD : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)
  have hH : ContDiff ℝ 2 (realHessian ψ) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    exact (hD.clm_apply contDiff_const).clm_apply contDiff_const
  exact (hessianMatrixCLM e).contDiff.comp hH

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def initialDensity {n : ℕ} (B₀ r : CoordinateSpace n 4 → ℝ) (x : CoordinateSpace n 4) : ℝ :=
  OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + r y) x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_initialDensity {n : ℕ} {B₀ r : CoordinateSpace n 4 → ℝ}
    (hB : ContDiff ℝ 4 B₀) (hr : ContDiff ℝ 4 r) :
    ContDiff ℝ 2 (initialDensity B₀ r) :=
  (OAI.OLinearAlgebra.Moore.contDiff_mooreDet n 2).comp (contDiff_quaternionHessian_two OAI.Analysis.Calculus.Quaternion.fourSlots (hB.add hr))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem initialDensity_pos {n : ℕ} {B₀ r : CoordinateSpace n 4 → ℝ}
    (hB : ContDiff ℝ 2 B₀) (hr : ContDiff ℝ 2 r) {x : CoordinateSpace n 4}
    (hbase : (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hconvex : (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef) :
    0 < initialDensity B₀ r x := by
  apply OAI.OLinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef
  have hadd := quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB hr (1 : ℝ) x
  simp only [one_smul] at hadd
  rw [hadd, OAI.OLinearAlgebra.Moore.complexify_add]
  exact Matrix.PosDef.posSemidef_add hbase hconvex

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem initialDensity_periodic {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {B₀ r : CoordinateSpace n 4 → ℝ}
    (hB : LatticePeriodic e lat B₀) (hr : LatticePeriodic e lat r) :
    LatticePeriodic e lat (initialDensity B₀ r) :=
  ((hB.add hr).quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp (OAI.OLinearAlgebra.Moore.mooreDet n)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem initialDensity_path_zero {n : ℕ} (B₀ r F : CoordinateSpace n 4 → ℝ) :
    densityPath (initialDensity B₀ r) F 0 = initialDensity B₀ r := by
  funext x
  simp [densityPath]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem initialDensity_path_one {n : ℕ} (B₀ r F : CoordinateSpace n 4 → ℝ) :
    densityPath (initialDensity B₀ r) F 1 = F := by
  funext x
  simp [densityPath]

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1045

noncomputable section WrapFile1047
open Set Module
open scoped ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def SmoothPathSolution.initial {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F : CoordinateSpace n 4 → ℝ)
    (hr : ContDiff ℝ 4 r) (hB : ContDiff ℝ 4 B₀)
    (hrper : LatticePeriodic e lat r)
    (hbase : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef) :
    SmoothPathSolution e lat r B₀ (initialDensity B₀ r) F where
  t := 0
  parameter := by constructor <;> norm_num
  u := r
  smooth := hr
  periodic := hrper
  zero := fun _ hx ↦ hx
  positive := by
    intro x hx
    have hadd := quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots
      (hB.of_le (by norm_num)) (hr.of_le (by norm_num)) (1 : ℝ) x
    simp only [one_smul] at hadd
    rw [hadd, OAI.OLinearAlgebra.Moore.complexify_add]
    exact Matrix.PosDef.posSemidef_add (hbase x hx.le) (hpos x hx.le)
  equation := by
    intro x _
    simp [densityPath, initialDensity]

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1047

noncomputable section WrapFile1048
noncomputable section
open Set Filter Module
open scoped Topology

namespace OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuity_method_interval (P : ℝ → Prop) (hzero : P 0)
    (hclosed : ∀ (s : ℕ → ℝ) (t : ℝ), (∀ k, s k ∈ Icc (0 : ℝ) 1) →
      (∀ k, P (s k)) → t ∈ Icc (0 : ℝ) 1 → Tendsto s atTop (𝓝 t) → P t)
    (hopen : ∀ t ∈ Icc (0 : ℝ) 1, P t →
      ∀ᶠ y in 𝓝 t, y ∈ Icc (0 : ℝ) 1 → P y) :
    ∀ t ∈ Icc (0 : ℝ) 1, P t := by
  let S : Set (Icc (0 : ℝ) 1) := {t | P t}
  have hSclosed : IsClosed S := IsSeqClosed.isClosed (by
    intro s t hs ht
    exact hclosed (fun k => (s k).val) t (fun k => (s k).property) hs t.property
      ((continuous_subtype_val.tendsto t).comp ht))
  have hSopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    filter_upwards [(continuous_subtype_val.tendsto t).eventually
      (hopen t t.property ht)] with y hy
    exact hy y.property
  have hfull : S = univ := (show IsClopen S from ⟨hSclosed,hSopen⟩).eq_univ
    ⟨⟨0,by constructor <;> norm_num⟩,hzero⟩
  intro t ht
  have hm : (⟨t,ht⟩ : Icc (0 : ℝ) 1) ∈ S := hfull ▸ mem_univ _
  exact hm

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def SmoothPathSolvable
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F₀ F₁ : CoordinateSpace n 4 → ℝ) (t : ℝ) : Prop :=
  ∃ s : SmoothPathSolution e lat r B₀ F₀ F₁, s.t = t

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem SmoothPathSolvable.all_parameters
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : CoordinateSpace n 4 → ℝ}
    (hzero : SmoothPathSolvable e lat r B₀ F₀ F₁ 0)
    (hclosed : ∀ (s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁) (t : ℝ),
      t ∈ Icc (0 : ℝ) 1 → Tendsto (fun k => (s k).t) atTop (𝓝 t) →
      SmoothPathSolvable e lat r B₀ F₀ F₁ t)
    (hopen : ∀ s : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∀ᶠ y in 𝓝 s.t, y ∈ Icc (0 : ℝ) 1 → SmoothPathSolvable e lat r B₀ F₀ F₁ y) :
    ∀ t ∈ Icc (0 : ℝ) 1, SmoothPathSolvable e lat r B₀ F₀ F₁ t := by
  apply continuity_method_interval _ hzero
  · intro a t _ ha ht hat
    choose s hs using ha
    apply hclosed s t ht
    simpa only [hs] using hat
  · intro t _ ht
    obtain ⟨s,rfl⟩ := ht
    exact hopen s

open scoped ComplexOrder Matrix.Norms.Elementwise
open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem SmoothPathSolvable.of_classical_potential
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : CoordinateSpace n 4 → ℝ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hB₀ : ContDiff ℝ 4 B₀) (hB₀p : LatticePeriodic e lat B₀)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 4 ψ)
    (hψp : LatticePeriodic e lat ψ) (hψbd : ∀ x, r x = 0 → ψ x = B₀ x)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (hψeq : ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) =
      densityPath F₀ F₁ t x) :
    SmoothPathSolvable e lat r B₀ F₀ F₁ t := by
  have hfun : (fun x => B₀ x+(ψ x-B₀ x)) = ψ := by funext x; ring
  refine ⟨{
    t := t
    parameter := ht
    u := fun x => ψ x-B₀ x
    smooth := hψ.sub hB₀
    periodic := by
      intro x l
      change ψ (e.symm ((e x).1+(l:P),(e x).2)) -
        B₀ (e.symm ((e x).1+(l:P),(e x).2)) = ψ x-B₀ x
      rw [hψp x l,hB₀p x l]
    zero := fun x hx => sub_eq_zero.mpr (hψbd x hx)
    positive := ?_
    equation := ?_
  },rfl⟩
  · intro x hx
    rw [hfun]
    exact hψpos x hx.le
  · intro x hx
    rw [hfun]
    exact hψeq x hx.le

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1048

noncomputable section WrapFile1804
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_initialDensity_infty {n : ℕ}
    {B₀ r : CoordinateSpace n 4 → ℝ} (hB₀ : ContDiff ℝ ∞ B₀) (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (initialDensity B₀ r) := by
  exact (OAI.OLinearAlgebra.Moore.contDiff_mooreDet n ∞).comp
    (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_infty OAI.Analysis.Calculus.Quaternion.fourSlots (hB₀.add hr))

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1804

noncomputable section WrapFile1513
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_fderiv_le_affine {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ x : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ u x‖ ≤
      ‖fderiv ℝ (fun z => u (x₀ + L z)) (L.symm (x-x₀))‖ * ‖L.symm.toContinuousLinearMap‖ := by
  have he : (fderiv ℝ (fun z => u (x₀ + L z)) (L.symm (x-x₀))).comp L.symm.toContinuousLinearMap =
      fderiv ℝ u x := by
    have hd := OAI.Analysis.PDE.Nonlinear.fderiv_linearAffine u (hu.differentiable (by norm_num))
      x₀ (L.symm (x-x₀)) L.toContinuousLinearMap
    change fderiv ℝ (fun z => u (x₀ + L z)) (L.symm (x-x₀)) = _ at hd
    rw [hd]
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      L.apply_symm_apply, add_sub_cancel]
  rw [← he]
  exact ContinuousLinearMap.opNorm_comp_le _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_second_fderiv_le_affine {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ x : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ (fderiv ℝ u) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ (fun z => u (x₀ + L z))) (L.symm (x-x₀))‖ * ‖L.symm.toContinuousLinearMap‖^2 := by
  apply bilinear_norm_le_pullback
  intro v w
  have hd := second_fderiv_comp_affine u hu L.toContinuousLinearMap x₀
    (L.symm (x-x₀)) (L.symm v) (L.symm w)
  simpa only [ContinuousLinearEquiv.coe_coe, L.apply_symm_apply, add_sub_cancel] using hd.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_radialCutoff_mul_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E → ℝ) {r : ℝ} (hr : 0 < r) (x : E) (hx : ‖x‖ < r) :
    fderiv ℝ (fun y => radialCutoff r y * u y) x = fderiv ℝ u x := by
  apply Filter.EventuallyEq.fderiv_eq
  have hb : ∀ᶠ y in 𝓝 x, y ∈ ball 0 r := isOpen_ball.mem_nhds (by simpa using hx)
  filter_upwards [hb] with y hy
  rw [radialCutoff_one hr (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hy)), one_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem affine_halfspace_local_lower_jets {m : ℕ} (k : Fin m) {α J ε : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hJ : 0 ≤ J) (hε : 0 < ε) :
    ∃ D > 0, ∀ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
      ‖L.symm.toContinuousLinearMap‖ ≤ J → ∀ c : ℝ, 0 < c →
      (∀ z, L z k = c * z k) →
      ∀ (x₀ : EuclideanSpace ℝ (Fin m)), x₀ k = 0 →
      ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u →
      ∀ H M, 0 ≤ H → 0 ≤ M →
      (∀ z, 0 ≤ z k → |radialCutoff (1/2) z * u (x₀ + L z)| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L z))) x -
          fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L z))) y‖ ≤ H * ‖x-y‖^α) →
      ∀ x ∈ ball x₀ ((1/4)/(J+1)), 0 ≤ x k →
        |u x| ≤ M ∧ ‖fderiv ℝ u x‖ ≤ ε*H+D*M ∧ ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε*H+D*M := by
  let C := J^2+J+1
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨B, hB, hb⟩ := halfspace_lower_jet_interpolation k hα hα1 (div_pos hε hC)
  refine ⟨C*B, by positivity, ?_⟩
  intro L hLn c hc hnormal x₀ hx₀ u hu H M hH hM hbound hh x hx hxk
  let v := fun z => u (x₀ + L z)
  let w := fun z => radialCutoff (1/2) z * v z
  have hv : ContDiff ℝ 2 v := hu.comp (contDiff_const.add L.contDiff)
  have hw : ContDiff ℝ 2 w := ((contDiff_radialCutoff _).of_le (by simp)).mul hv
  have hwc : HasCompactSupport w := (hasCompactSupport_radialCutoff (by norm_num)).mul_right
  obtain ⟨hess, grad, _, _⟩ := hb w hw hwc H M hH hM hbound hh
  let z := L.symm (x-x₀)
  have hpoint : x₀ + L z = x := by simp only [z, L.apply_symm_apply, add_sub_cancel]
  have hzk : 0 ≤ z k := by
    have he := hnormal z
    have he' : c * z k = x k := by
      rw [← he]
      simp only [z, L.apply_symm_apply, PiLp.sub_apply, hx₀, sub_zero]
    exact nonneg_of_mul_nonneg_right (by rw [he']; exact hxk) hc
  have hznorm : ‖z‖ < 1/4 := by
    have hxx : ‖x-x₀‖ < (1/4)/(J+1) := by simpa only [mem_ball, dist_eq_norm] using hx
    calc
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖x-x₀‖ := L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ J * ‖x-x₀‖ := mul_le_mul_of_nonneg_right hLn (norm_nonneg _)
      _ ≤ (J+1) * ‖x-x₀‖ := by nlinarith [norm_nonneg (x-x₀)]
      _ < (J+1) * ((1/4)/(J+1)) := mul_lt_mul_of_pos_left hxx (by positivity)
      _ = 1/4 := by field_simp
  have hzh : ‖z‖ < 1/2 := by linarith
  have hvalue : w z = u x := by
    change radialCutoff (1/2) z * u (x₀ + L z) = _
    rw [radialCutoff_one (by norm_num) hzh.le, one_mul, hpoint]
  have hg := grad z hzk
  have h2 := hess z hzk
  rw [fderiv_radialCutoff_mul_eq v (by norm_num) z hzh] at hg
  rw [hessian_radialCutoff_mul_eq v (by norm_num) z hzh] at h2
  let A := (ε/C)*H+B*M
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hCJ : J ≤ C := by dsimp only [C]; nlinarith [sq_nonneg J]
  have hCJ2 : J^2 ≤ C := by dsimp only [C]; linarith
  have hCA : C*A = ε*H+(C*B)*M := by dsimp only [A]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · have hvb := hbound z hzk
    change |w z| ≤ M at hvb
    rwa [hvalue] at hvb
  · calc
      _ ≤ ‖fderiv ℝ v z‖ * ‖L.symm.toContinuousLinearMap‖ := norm_fderiv_le_affine u hu L x₀ x
      _ ≤ A * C := mul_le_mul hg (hLn.trans hCJ) (norm_nonneg _) hA
      _ = _ := by rw [mul_comm, hCA]
  · calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ v) z‖ * ‖L.symm.toContinuousLinearMap‖^2 := norm_second_fderiv_le_affine u hu L x₀ x
      _ ≤ A * C := mul_le_mul h2 ((pow_le_pow_left₀ (norm_nonneg _) hLn 2).trans hCJ2) (sq_nonneg _) hA
      _ = _ := by rw [mul_comm, hCA]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1513
