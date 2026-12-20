import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part064
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part068
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part069
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part070
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part071
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part073
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part074
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part075

noncomputable section WrapFile0576
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green
open scoped ContDiff Matrix Matrix.Norms.Elementwise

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
def closedPhysicalSpatialCell {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) : Set (OAI.Analysis.Calculus.Current.SpatialSpace d) :=
  (fun q => spatialCellMap R (spatialFromCoordinates q)) '' Icc (0 : Option (Fin d) → ℝ) 1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isCompact_closedPhysicalSpatialCell {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    IsCompact (closedPhysicalSpatialCell R) :=
  isCompact_Icc.image ((spatialCellMap R).continuous.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).symm.continuous)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalSpatialCell_subset_closed {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    physicalSpatialCell R ⊆ closedPhysicalSpatialCell R := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y.ofLp, ⟨fun i => (hy i).1.le, fun i => (hy i).2⟩, rfl⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_packet_input_density {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (hh : 0 < h)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.Calculus.Current.Index d → ℝ)
    (τ : ℂ) (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    Integrable (fun p : (Option (Fin d) → ℂ) × OAI.Analysis.Calculus.Current.SpatialSpace d =>
      OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h a κ cR cI v
        (x - nullSpatialShift p.2) (OAI.Analysis.Calculus.Current.physicalEmbedding τ p.1)))
      ((volume.restrict {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0}).prod
        (volume.restrict (physicalSpatialCell R))) := by
  let S := {q : Option (Fin d) → ℂ | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0}
  have hS : IsCompact S := OAI.Analysis.Calculus.Current.isCompact_physical_fiber_sublevel a τ ha ht 0 (by norm_num)
  have htc : Continuous (OAI.Analysis.Calculus.Current.timeComponent (d := d)) := by
    unfold OAI.Analysis.Calculus.Current.timeComponent
    apply Continuous.div_const
    apply Quaternion.continuous_re.comp
    fun_prop
  have hf : ContinuousOn (fun p : (Option (Fin d) → ℂ) × OAI.Analysis.Calculus.Current.SpatialSpace d =>
      OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h a κ cR cI v
        (x - nullSpatialShift p.2) (OAI.Analysis.Calculus.Current.physicalEmbedding τ p.1)))
      (S ×ˢ closedPhysicalSpatialCell R) := by
    intro p hp
    have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
      (hp.1.trans (show (0 : ℝ) ≤ 1 by norm_num))
    have hm : Continuous (fun p : (Option (Fin d) → ℂ) × OAI.Analysis.Calculus.Current.SpatialSpace d =>
        (x - nullSpatialShift p.2, OAI.Analysis.Calculus.Current.physicalEmbedding τ p.1)) :=
      (continuous_const.sub ((continuous_nullSpatialShift d).comp continuous_snd)).prodMk
        ((OAI.Analysis.Calculus.Current.contDiff_physicalEmbedding τ).continuous.comp continuous_fst)
    have hA := (latticeRegularizedCurrent_contDiffAt R h a hh κ cR cI v
        (x - nullSpatialShift p.2, OAI.Analysis.Calculus.Current.physicalEmbedding τ p.1)
        (show (x - nullSpatialShift p.2, OAI.Analysis.Calculus.Current.physicalEmbedding τ p.1) ∈ OAI.Analysis.Calculus.Current.currentNonzeroDomain d
          from hreg.1)).continuousAt
    have hcomp : ContinuousAt (fun p : (Option (Fin d) → ℂ) × OAI.Analysis.Calculus.Current.SpatialSpace d =>
        latticeRegularizedCurrent R h a κ cR cI v
          (x - nullSpatialShift p.2) (OAI.Analysis.Calculus.Current.physicalEmbedding τ p.1)) p :=
      hA.comp (x := p) (f := fun p : (Option (Fin d) → ℂ) × OAI.Analysis.Calculus.Current.SpatialSpace d =>
        (x - nullSpatialShift p.2, OAI.Analysis.Calculus.Current.physicalEmbedding τ p.1)) hm.continuousAt
    exact (htc.continuousAt.comp hcomp).continuousWithinAt
  have hi := (hf.integrableOn_compact (μ := volume) (hS.prod (isCompact_closedPhysicalSpatialCell R))).mono_set
    (Set.prod_mono (show {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0} ⊆ S from
      by intro q hq; exact (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0 from hq).le)
      (physicalSpatialCell_subset_closed R))
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact hi

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weighted_double_integral_le {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} {ν : Measure F} [SFinite μ] [SFinite ν]
    {f : E × F → ℝ} (hf : Integrable f (μ.prod ν))
    (hn : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 ≤ f (x, y)) {w : E → F → ℝ} {B : ℝ}
    (hw : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 ≤ w x y ∧ w x y ≤ B) :
    (∫ x, ∫ y, w x y * f (x, y) ∂ν ∂μ) ≤ B * ∫ x, ∫ y, f (x, y) ∂ν ∂μ := by
  have hle : ∀ᵐ x ∂μ, (∫ y, w x y * f (x, y) ∂ν) ≤ B * ∫ y, f (x, y) ∂ν := by
    filter_upwards [hf.prod_right_ae, hn, hw] with x hx hnx hwx
    have h := integral_mono_of_nonneg
      (by filter_upwards [hnx, hwx] with y hny hwy; exact mul_nonneg hwy.1 hny)
      (hx.const_mul B)
      (by filter_upwards [hnx, hwx] with y hny hwy; exact mul_le_mul_of_nonneg_right hwy.2 hny)
    simpa only [integral_const_mul] using h
  have h := integral_mono_of_nonneg
    (by
      filter_upwards [hn, hw] with x hnx hwx
      apply integral_nonneg_of_ae
      filter_upwards [hnx, hwx] with y hny hwy
      exact mul_nonneg hwy.1 hny)
    (hf.integral_prod_left.const_mul B) hle
  simpa only [integral_const_mul] using h

end OAI.Analysis.PDE.Concentration
end
end WrapFile0576

noncomputable section WrapFile0582
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalSpatialCell_ae_eq_closed {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    physicalSpatialCell R =ᵐ[volume] closedPhysicalSpatialCell R := by
  let e : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d :=
    R.trans ((LinearEquiv.smulOfNeZero ℝ (OAI.Analysis.Calculus.Current.SpatialSpace d) 100 (by norm_num)).toContinuousLinearEquiv)
  have he (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : e x = spatialCellMap R x := rfl
  have hq := (PiLp.volume_preserving_ofLp (Option (Fin d))).quasiMeasurePreserving.comp
    (Measure.ContinuousLinearMap.quasiMeasurePreserving volume e.symm.toContinuousLinearMap
      e.symm.toLinearEquiv.isUnit_det'.ne_zero)
  have hraw : {q : Option (Fin d) → ℝ | ∀ i, q i ∈ Ioc 0 1} =ᵐ[volume]
      Icc (0 : Option (Fin d) → ℝ) 1 := by
    simpa [MeasureTheory.volume_pi, Set.pi, Pi.zero_apply, Pi.one_apply] using
      (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Option (Fin d) => (volume : Measure ℝ))
        (f := 0) (g := 1))
  filter_upwards [hq.ae hraw] with x hx
  have hleft : x ∈ physicalSpatialCell R ↔ ∀ i, (e.symm x) i ∈ Ioc 0 1 := by
    change x ∈ e '' spatialUnitCell d ↔ _
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [e.symm_apply_apply, spatialUnitCell, Set.mem_ofPred_eq] using hy
    · intro hy
      exact ⟨e.symm x, hy, e.apply_symm_apply x⟩
  have hright : x ∈ closedPhysicalSpatialCell R ↔ (e.symm x).ofLp ∈ Icc 0 1 := by
    constructor
    · rintro ⟨q, hq, hqx⟩
      have hh : e.symm x = spatialFromCoordinates q := by
        rw [← hqx]
        exact e.symm_apply_apply _
      rw [hh]
      exact hq
    · intro hx
      refine ⟨(e.symm x).ofLp, hx, ?_⟩
      exact e.apply_symm_apply x
  exact hleft.trans (hx.trans hright.symm)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_closedPhysicalSpatialCell {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℝ) :
    (∫ x in closedPhysicalSpatialCell R, f x) = ∫ x in physicalSpatialCell R, f x :=
  setIntegral_congr_set (physicalSpatialCell_ae_eq_closed R).symm

end OAI.Analysis.PDE.Concentration
end
end WrapFile0582

noncomputable section WrapFile0776
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_weighted_input_density {d : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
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
      ∀ (w : (Option (Fin d) → ℂ) → OAI.Analysis.Calculus.Current.SpatialSpace d → ℝ) (B : ℝ), 0 ≤ B →
      (∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) τ q < 0 →
        ∀ y, 0 ≤ w q y ∧ w q y ≤ B) →
      (∫ q in {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) τ q < 0},
        ∫ y in physicalSpatialCell R, w q y *
          OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h (h * L) κ cR cI v
            (x - nullSpatialShift y) (OAI.Analysis.Calculus.Current.physicalEmbedding τ q))) ≤
        C * B * (h ^ 2 * L ^ (d + 2) * (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v x y‖ ^ 2) +
          volume.real (physicalSpatialCell R) * h ^ (50 * (d + 1))) := by
  obtain ⟨C, hC, hbound⟩ := packet_sector_input_density hK hpos A hA
  refine ⟨C, hC, ?_⟩
  intro R h L hh hL ι _ κ cR cI v m hinj hκ hm hfreq hsector x τ ht ht' w B hB hw
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have ha : 0 < h * L := mul_pos hh hL0
  let S := {q : Option (Fin d) → ℂ | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) τ q < 0}
  have hS : MeasurableSet S := (OAI.Analysis.PDE.Green.isOpen_physical_fiber (h * L) τ ha ht).measurableSet
  have hi := integrable_packet_input_density R h (h * L) hh κ cR cI v x τ ha ht
  have hweighted := weighted_double_integral_le hi
    (by
      filter_upwards [ae_restrict_mem hS] with q hq
      filter_upwards [] with y
      have hr : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) τ q ≤ 0 := hq.le
      have hy := (physical_input_height (h * L) τ q ha ht ht' hr).1
      exact (latticeRegularizedCurrent_time_pos R h (h * L) hh ha.ne' κ cR cI v _ _
        (norm_ne_zero_iff.mp (ha.trans_le hy).ne') hr).le)
    (by
      filter_upwards [ae_restrict_mem hS] with q hq
      exact Filter.Eventually.of_forall fun y => hw q hq y)
  have hraw := hbound R h L hh hL κ cR cI v m hinj hκ hm hfreq hsector x τ ht ht'
  apply hweighted.trans
  convert mul_le_mul_of_nonneg_left hraw hB using 1 ; ring

end OAI.Analysis.PDE.Concentration
end
end WrapFile0776

noncomputable section WrapFile1521
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Schauder

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformCutoffFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformCutoffFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformCutoffSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformCutoffSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_halfspace_radial_cutoff_jet_bound (k : Fin m)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 2 v → ∀ N : ℝ, 0 ≤ N →
      C2JetHolderBoundsOn v ({x | 0 ≤ x k} ∩ closedBall 0 2) α N →
      (∀ x, 0 ≤ x k →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*v z)) x‖ ≤ C*N) ∧
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*v z)) x-
          fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*v z)) y‖ ≤ C*N*‖x-y‖^α) := by
  let T : Set (EuclideanSpace ℝ (Fin m)) := {x | 0 ≤ x k}
  let S := T ∩ closedBall (0 : (EuclideanSpace ℝ (Fin m))) 2
  let η : (EuclideanSpace ℝ (Fin m)) → ℝ := OAI.Analysis.PDE.Schauder.radialCutoff (1/2)
  have hTc : IsClosed T := isClosed_le (continuous_const : Continuous fun _ => (_ : ℝ)) (by fun_prop)
  have hSc : IsCompact S := (isCompact_closedBall (0 : (EuclideanSpace ℝ (Fin m))) 2).inter_left hTc
  have hη : ContDiff ℝ 3 η := (OAI.Analysis.PDE.Schauder.contDiff_radialCutoff _).of_le (by simp)
  have hs : tsupport η ⊆ closedBall (0 : (EuclideanSpace ℝ (Fin m))) 1 := by
    have hh : tsupport (OAI.Analysis.PDE.Schauder.radialCutoff (1/2) : (EuclideanSpace ℝ (Fin m)) → ℝ) ⊆ closedBall 0 (2*(1/2)) :=
      OAI.Analysis.PDE.Schauder.tsupport_radialCutoff_subset (by norm_num)
    simpa only [show (2:ℝ)*(1/2)=1 by norm_num] using hh
  obtain ⟨A,hA,hηA⟩ := exists_smooth_jet_holder_bounds η hη hSc hα hα1
  refine ⟨16*A,by positivity,?_⟩
  intro v hv N hN hvN
  let f := fun z ↦ η z*v z
  let F := fderiv ℝ (fderiv ℝ f)
  obtain ⟨hFn,hFh⟩ := cutoff_hessian_bounds_on η v (hη.of_le (by norm_num)) hv
    hA.le hN hηA hvN
  have hFzero x (hx : x ∉ closedBall (0 : (EuclideanSpace ℝ (Fin m))) 1) : F x = 0 := by
    apply OAI.Analysis.PDE.Schauder.hessian_zero_outside_support f x
    exact fun h ↦ hx (hs (tsupport_mul_subset_left h))
  have hFnT x (hxT : x ∈ T) : ‖F x‖ ≤ 4*A*N := by
    by_cases hx : x ∈ closedBall (0 : (EuclideanSpace ℝ (Fin m))) 2
    · exact hFn x ⟨hxT,hx⟩
    · rw [hFzero x (fun h ↦ hx (closedBall_subset_closedBall (by norm_num : (1:ℝ)≤2) h)),norm_zero]
      positivity
  have hFhT := holder_on_of_support_separated F T 0 (r := 1) (R := 2) (by norm_num) hα
    (C := 8*A*N) (M := 4*A*N) (by positivity) (by positivity)
    (fun x _ hx ↦ hFzero x hx) hFnT hFh
  constructor
  · intro x hx
    exact (hFnT x hx).trans (by nlinarith [mul_nonneg hA.le hN])
  · intro x hx y hy
    have hh := hFhT x hx y hy
    norm_num only [show (2:ℝ)-1=1 by norm_num, Real.one_rpow, div_one] at hh
    exact hh.trans_eq (by ring)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1521

noncomputable section WrapFile1522
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformChartFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformChartFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformChartSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformChartSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalized_linear_mapsTo_halfball (k : Fin m) (L : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)))
    {r K R : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) (hL : ‖L‖ ≤ K)
    (hrK : r*K < R/2) (hp : MapsTo L {x | 0 ≤ x k} {x | 0 ≤ x k}) :
    MapsTo (fun z ↦ L (r • z)) ({x | 0 ≤ x k} ∩ closedBall 0 2)
      ({x | 0 ≤ x k} ∩ closedBall 0 R) := by
  intro x hx
  constructor
  · apply hp
    change 0 ≤ (r • x) k
    simp only [PiLp.smul_apply,smul_eq_mul]
    exact mul_nonneg hr hx.1
  · have hxnorm : ‖x‖ ≤ 2 := by simpa only [mem_closedBall,dist_zero_right] using hx.2
    rw [mem_closedBall,dist_zero_right]
    calc
      _ ≤ ‖L‖*‖r • x‖ := L.le_opNorm _
      _ = ‖L‖*(r*‖x‖) := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
      _ ≤ K*(r*2) := mul_le_mul hL (mul_le_mul_of_nonneg_left hxnorm hr)
        (mul_nonneg hr (norm_nonneg _)) hK
      _ ≤ R := by nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_halfspace_chart_hessian_bound
    (k : Fin m) (G : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m))) (hG : ContDiff ℝ 3 G)
    {R r K : ℝ} (_ : 0 < R) (hr : 0 < r) (hK : 0 ≤ K) (hrK : r*K < R/2)
    {Ω Kset : Set (EuclideanSpace ℝ (Fin m))} (himage : MapsTo G ({x | 0 ≤ x k} ∩ closedBall 0 R) Kset)
    {hΩK : Ω ⊆ Kset} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)), ‖L‖ ≤ K →
      MapsTo L {x | 0 ≤ x k} {x | 0 ≤ x k} →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 2 u → ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x, 0 ≤ x k →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (G (L (r • z))))) x‖ ≤ C*‖U‖) ∧
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (G (L (r • z))))) x-
          fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (G (L (r • z))))) y‖ ≤ C*‖U‖*‖x-y‖^α) := by
  let S : Set (EuclideanSpace ℝ (Fin m)) := {x | 0 ≤ x k} ∩ closedBall 0 R
  have hHc : IsClosed ({x : (EuclideanSpace ℝ (Fin m)) | 0 ≤ x k}) := isClosed_le (continuous_const : Continuous fun _ => (_ : ℝ)) (by fun_prop)
  have hHv : Convex ℝ ({x : (EuclideanSpace ℝ (Fin m)) | 0 ≤ x k}) := by
    intro x hx y hy a b ha hb _
    change 0 ≤ (a • x+b • y) k
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hSc : IsCompact S := (isCompact_closedBall (0 : (EuclideanSpace ℝ (Fin m))) R).inter_left hHc
  have hSv : Convex ℝ S := hHv.inter (convex_closedBall 0 R)
  obtain ⟨B,hB,hGB⟩ := exists_chart_jet_holder_bound G hG hSc hSv himage
    (hΩK := hΩK) hα hα1
  obtain ⟨D,hD,hcut⟩ := exists_halfspace_radial_cutoff_jet_bound k hα hα1
  let P := r*K
  have hP : 0 ≤ P := mul_nonneg hr.le hK
  let Q := affineJetConstant P α
  have hQ : 0 < Q := (affineJetConstant_bounds (α := α) hP).1
  refine ⟨D*(Q*B),by positivity,?_⟩
  intro L hL hp u hu U hU₀ hU₁ hU₂
  let A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) := r • L
  have hA : ‖A‖ ≤ P := by
    dsimp [A,P]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hL hr.le
  have hmap : MapsTo (fun z ↦ (0 : (EuclideanSpace ℝ (Fin m)))+A z) ({x | 0 ≤ x k} ∩ closedBall 0 2) S := by
    simpa only [zero_add,A,smul_apply,map_smul] using
      normalized_linear_mapsTo_halfball k L hr.le hK hL hrK hp
  let v := fun z ↦ u (G z)
  have hv : ContDiff ℝ 2 v := hu.comp (hG.of_le (by norm_num))
  have hbase : C2JetHolderBoundsOn v S α (B*‖U‖) := hGB u hu U hU₀ hU₁ hU₂
  have hpull := hbase.affine_uniform hv (mul_nonneg hB.le (norm_nonneg U)) hP hα A 0 hA hmap
  have hvc : ContDiff ℝ 2 (fun z ↦ v ((0:(EuclideanSpace ℝ (Fin m)))+A z)) := hv.comp (contDiff_const.add A.contDiff)
  have hh := hcut (fun z ↦ v ((0:(EuclideanSpace ℝ (Fin m)))+A z)) hvc (Q*(B*‖U‖)) (by positivity) hpull
  simpa only [v,zero_add,A,smul_apply,map_smul,mul_assoc] using hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_halfspace_equiv_chart_hessian_bound
    (k : Fin m) (G : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m))) (hG : ContDiff ℝ 3 G)
    {R r K : ℝ} (hR : 0 < R) (hr : 0 < r) (hK : 0 ≤ K) (hrK : r*K < R/2)
    {Ω Kset : Set (EuclideanSpace ℝ (Fin m))} (himage : MapsTo G ({x | 0 ≤ x k} ∩ closedBall 0 R) Kset)
    {hΩK : Ω ⊆ Kset} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] (EuclideanSpace ℝ (Fin m)), ‖L.toContinuousLinearMap‖ ≤ K →
      (∃ c : ℝ, 0 < c ∧ ∀ z : (EuclideanSpace ℝ (Fin m)), (L z) k = c*z k) →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 2 u → ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x, 0 ≤ x k →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (G (L (r • z))))) x‖ ≤ C*‖U‖) ∧
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (G (L (r • z))))) x-
          fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (G (L (r • z))))) y‖ ≤ C*‖U‖*‖x-y‖^α) := by
  obtain ⟨C,hC,hbound⟩ := exists_uniform_halfspace_chart_hessian_bound k G hG hR hr hK hrK
    himage (hΩK := hΩK) hα hα1
  refine ⟨C,hC,?_⟩
  intro L hL ⟨c,hc,he⟩
  apply hbound L.toContinuousLinearMap hL
  intro z hz
  change 0 ≤ (L z) k
  rw [he]
  exact mul_nonneg hc.le hz

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1522

noncomputable section WrapFile1428
open Set Metric InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coordinate_half_patch_diameter (k : Fin m) :
    ∀ x ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k (0 : (EuclideanSpace ℝ (Fin m))) (1/2),
      ∀ y ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k (0 : (EuclideanSpace ℝ (Fin m))) (1/2), ‖x-y‖ ≤ 1 := by
  intro x hx y hy
  have hx' : ‖x‖ ≤ (1/2 : ℝ) := by simpa only [mem_closedBall, dist_zero_right] using hx.1
  have hy' : ‖y‖ ≤ (1/2 : ℝ) := by simpa only [mem_closedBall, dist_zero_right] using hy.1
  exact (norm_sub_le x y).trans (by linarith)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_matrix_ellipticity (J D A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)))
    (hinv : J.comp D = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
    (hA : A.toLinearMap.IsSymmetric) {C ell Λ : ℝ}
    (hC : 0 < C) (hJ : ‖J‖ ≤ C) (hD : ‖D‖ ≤ C)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hlo : ∀ v : (EuclideanSpace ℝ (Fin m)), ell * ‖v‖^2 ≤ inner ℝ v (A v))
    (hhi : ∀ v : (EuclideanSpace ℝ (Fin m)), inner ℝ v (A v) ≤ Λ * ‖v‖^2) :
    (OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A)).PosDef ∧
      (∀ v : (EuclideanSpace ℝ (Fin m)), (ell / C^2) * ‖v‖^2 ≤ inner ℝ v
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A)) v)) ∧
      (∀ v : (EuclideanSpace ℝ (Fin m)), inner ℝ v
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A)) v) ≤
          (Λ * C^2) * ‖v‖^2) := by
  have hs := OAI.Analysis.PDE.Schauder.pullback_coefficient_isSymmetric J A hA
  have hb := OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator_uniform_bounds J D A hinv hC hJ hD hell.le hΛ hlo hhi
  have hp : (OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A)).PosDef := by
    apply OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix_posDef _ hs
    intro v hv
    rw [real_inner_comm]
    exact (mul_pos (div_pos hell (sq_pos_of_pos hC))
      (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hb v).1
  refine ⟨hp, ?_, ?_⟩
  · intro v
    rw [OAI.Analysis.PDE.Schauder.toEuclideanCLM_euclideanCoefficientMatrix _ hs]
    exact (hb v).1
  · intro v
    rw [OAI.Analysis.PDE.Schauder.toEuclideanCLM_euclideanCoefficientMatrix _ hs]
    exact (hb v).2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem SchauderJetBoundsOn.mono_bound {u : (EuclideanSpace ℝ (Fin m)) → ℝ} {S : Set (EuclideanSpace ℝ (Fin m))} {α M N : ℝ}
    (h : SchauderJetBoundsOn u S α M) (hMN : M ≤ N) :
    SchauderJetBoundsOn u S α N := by
  refine ⟨fun x hx => (h.value x hx).trans hMN,
    fun x hx => (h.first x hx).trans hMN,
    fun x hx => (h.second x hx).trans hMN, ?_⟩
  intro x hx y hy
  exact (h.second_holder x hx y hy).trans
    (mul_le_mul_of_nonneg_right hMN (Real.rpow_nonneg (norm_nonneg _) _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem SchauderJetBoundsOn.mono_set {u : (EuclideanSpace ℝ (Fin m)) → ℝ} {S T : Set (EuclideanSpace ℝ (Fin m))} {α M : ℝ}
    (h : SchauderJetBoundsOn u S α M) (hTS : T ⊆ S) :
    SchauderJetBoundsOn u T α M :=
  ⟨fun x hx => h.value x (hTS hx), fun x hx => h.first x (hTS hx),
    fun x hx => h.second x (hTS hx),
    fun x hx y hy => h.second_holder x (hTS hx) y (hTS hy)⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1428

noncomputable section WrapFile1429
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_conjugate_ellipticity (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (J D A : E →L[ℝ] E)
    (hinv : J.comp D = ContinuousLinearMap.id ℝ E)
    (hA : A.toLinearMap.IsSymmetric) {M ell Λ : ℝ}
    (hM : 0 < M) (hJ : ‖J‖ ≤ M) (hD : ‖D‖ ≤ M) (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hlo : ∀ v, ell*‖v‖^2 ≤ inner ℝ v (A v))
    (hhi : ∀ v, inner ℝ v (A v) ≤ Λ*‖v‖^2) :
    let B := OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Dirichlet.isometryConjugate e (pullbackEllipticOperator J A))
    B.PosDef ∧
      (∀ v : (EuclideanSpace ℝ (Fin m)), (ell/M^2)*‖v‖^2 ≤ inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) B v)) ∧
      (∀ v : (EuclideanSpace ℝ (Fin m)), inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) B v) ≤ (Λ*M^2)*‖v‖^2) ∧
      (∀ k : Fin m, ell/M^2 ≤ B k k) := by
  dsimp only
  rw [OAI.Analysis.PDE.Dirichlet.isometryConjugate_pullback]
  have hi : (OAI.Analysis.PDE.Dirichlet.isometryConjugate e J).comp (OAI.Analysis.PDE.Dirichlet.isometryConjugate e D) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [OAI.Analysis.PDE.Dirichlet.isometryConjugate_comp,hinv]
    ext v
    simp only [OAI.Analysis.PDE.Dirichlet.isometryConjugate_apply,ContinuousLinearMap.id_apply,e.symm_apply_apply]
  have hl (v : (EuclideanSpace ℝ (Fin m))) : ell*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.isometryConjugate e A v) := by
    rw [real_inner_comm,OAI.Analysis.PDE.Dirichlet.inner_isometryConjugate,real_inner_comm]
    simpa only [e.norm_map] using hlo (e v)
  have hh (v : (EuclideanSpace ℝ (Fin m))) : inner ℝ v (OAI.Analysis.PDE.Dirichlet.isometryConjugate e A v) ≤ Λ*‖v‖^2 := by
    rw [real_inner_comm,OAI.Analysis.PDE.Dirichlet.inner_isometryConjugate,real_inner_comm]
    simpa only [e.norm_map] using hhi (e v)
  obtain ⟨hp,hlo',hhi'⟩ := OAI.Analysis.PDE.Dirichlet.chart_matrix_ellipticity (OAI.Analysis.PDE.Dirichlet.isometryConjugate e J)
    (OAI.Analysis.PDE.Dirichlet.isometryConjugate e D) (OAI.Analysis.PDE.Dirichlet.isometryConjugate e A) hi (OAI.Analysis.PDE.Dirichlet.isometryConjugate_isSymmetric e A hA)
    hM (by simpa only [OAI.Analysis.PDE.Dirichlet.norm_isometryConjugate] using hJ)
    (by simpa only [OAI.Analysis.PDE.Dirichlet.norm_isometryConjugate] using hD) hell hΛ hl hh
  refine ⟨hp,hlo',hhi',?_⟩
  intro k
  have hs := OAI.Analysis.PDE.Schauder.pullback_coefficient_isSymmetric (OAI.Analysis.PDE.Dirichlet.isometryConjugate e J) (OAI.Analysis.PDE.Dirichlet.isometryConjugate e A)
    (OAI.Analysis.PDE.Dirichlet.isometryConjugate_isSymmetric e A hA)
  have h := hlo' (EuclideanSpace.single k 1)
  rw [OAI.Analysis.PDE.Schauder.toEuclideanCLM_euclideanCoefficientMatrix _ hs] at h
  change ell/M^2 ≤ inner ℝ
    (pullbackEllipticOperator (OAI.Analysis.PDE.Dirichlet.isometryConjugate e J) (OAI.Analysis.PDE.Dirichlet.isometryConjugate e A)
      (EuclideanSpace.single k 1)) (EuclideanSpace.single k 1)
  rw [real_inner_comm]
  simpa only [PiLp.norm_single,norm_one,one_pow,mul_one] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_global_elliptic_chart_matrix
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S K : Set E} (hne : S.Nonempty) (hS : IsCompact S) (hconv : Convex ℝ S)
    (hGK : MapsTo G S K) (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (hinv : ∀ x ∈ S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    {α ell Λ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hell : 0 < ell) (hΛ : 0 ≤ Λ) :
    ∃ C M, 0 < C ∧ 0 < M ∧ ∀ (A : E → E →L[ℝ] E) (a : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E) α),
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = A x) →
      (∀ x ∈ K, (A x).toLinearMap.IsSymmetric) →
      (∀ x ∈ K, ∀ v, ell*‖v‖^2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ K, ∀ v, inner ℝ v (A x v) ≤ Λ*‖v‖^2) →
      ∃ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
        ‖B‖ ≤ C*‖a‖ ∧
        (∀ x, e x ∈ S → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix
          (OAI.Analysis.PDE.Dirichlet.isometryConjugate e (pullbackEllipticOperator (fderiv ℝ P (G (e x))) (A (G (e x)))))) ∧
        ∀ x, e x ∈ S → (OAI.Analysis.Normed.Function.Holder.HolderMap.value B x).PosDef ∧
          (∀ v : (EuclideanSpace ℝ (Fin m)), (ell/M^2)*‖v‖^2 ≤ inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value B x) v)) ∧
          (∀ v : (EuclideanSpace ℝ (Fin m)), inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value B x) v) ≤ (Λ*M^2)*‖v‖^2) ∧
          (∀ k : Fin m, ell/M^2 ≤ OAI.Analysis.Normed.Function.Holder.HolderMap.value B x k k) := by
  obtain ⟨C,hC,hfield⟩ := exists_global_chart_matrix e G P hG hP hne hS hconv hGK hdiam hα hα1
  obtain ⟨M₀,hM₀⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M₁,hM₁⟩ := hS.exists_bound_of_continuousOn
    (((hP.continuous_fderiv (by norm_num)).comp hG.continuous).continuousOn)
  let M := max 1 (max M₀ M₁)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hD x (hx : x ∈ S) : ‖fderiv ℝ G x‖ ≤ M :=
    (hM₀ x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hJ x (hx : x ∈ S) : ‖fderiv ℝ P (G x)‖ ≤ M :=
    (hM₁ x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C,M,hC,hM,?_⟩
  intro A a ha hs hl hh
  obtain ⟨B,hBn,hB⟩ := hfield A a ha
  refine ⟨B,hBn,hB,?_⟩
  intro x hx
  rw [hB x hx]
  have hi : (fderiv ℝ P (G (e x))).comp (fderiv ℝ G (e x)) = ContinuousLinearMap.id ℝ E :=
    clm_left_inverse_comm _ _ (inverse_jacobian_of_local_right_inverse
      (hP.differentiable (by norm_num) _) (hG.differentiable (by norm_num) _) (hinv (e x) hx))
  exact chart_conjugate_ellipticity e _ _ _ hi (hs _ (hGK hx)) hM (hJ _ hx) (hD _ hx)
    hell hΛ (hl _ (hGK hx)) (hh _ (hGK hx))

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1429

noncomputable section WrapFile1675
open Set Module InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure PeriodicSchauderData
    (e : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r : (EuclideanSpace ℝ (Fin m)) → ℝ)
    (hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}) (α ell Λ N : ℝ) where
  coefficient : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))
  coefficient_continuous : Continuous coefficient
  coefficient_symmetric : ∀ x, r x ≤ 0 → (coefficient x).toLinearMap.IsSymmetric
  elliptic_lower : ∀ x, r x ≤ 0 → ∀ v : (EuclideanSpace ℝ (Fin m)),
    ell*‖v‖^2 ≤ inner ℝ v (coefficient x v)
  elliptic_upper : ∀ x, r x ≤ 0 → ∀ v : (EuclideanSpace ℝ (Fin m)),
    inner ℝ v (coefficient x v) ≤ Λ*‖v‖^2
  coefficient_norm : ∀ x, r x ≤ 0 → ‖coefficient x‖ ≤ N
  coefficient_holder : ∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
    ‖coefficient x-coefficient y‖ ≤ N*dist x y^α
  solution : (EuclideanSpace ℝ (Fin m)) → ℝ
  solution_smooth : ContDiff ℝ 3 solution
  solution_periodic : LatticePeriodic e b solution
  solution_zero : ∀ x, r x = 0 → solution x = 0
  forcing : (EuclideanSpace ℝ (Fin m)) → ℝ
  forcingBound : ℝ
  forcingBound_nonneg : 0 ≤ forcingBound
  forcing_norm : ∀ x, r x ≤ 0 → |forcing x| ≤ forcingBound
  forcing_holder : ∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
    |forcing x-forcing y| ≤ forcingBound*dist x y^α
  equation : ∀ x, r x ≤ 0 → OAI.Analysis.PDE.Elliptic.ellipticTrace coefficient solution x = forcing x
  jets : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α
  jets_value : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value jets x = solution x
  jets_first : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative jets x = fderiv ℝ solution x
  jets_second : ∀ x : {x | r x ≤ 0},
    OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative jets x = fderiv ℝ (fderiv ℝ solution) x

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicSchauderData.solution_bound
    {e : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r : (EuclideanSpace ℝ (Fin m)) → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α ell Λ N : ℝ}
    (d : PeriodicSchauderData e b r hΩD α ell Λ N)
    (x : (EuclideanSpace ℝ (Fin m))) (hx : r x ≤ 0) : |d.solution x| ≤ ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value d.jets‖ := by
  have hv := (OAI.Analysis.Normed.Function.Holder.C2Holder.value d.jets).norm_coe_le_norm ⟨x, hx⟩
  simpa only [d.jets_value, Real.norm_eq_abs] using hv

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1675

noncomputable section WrapFile1526
noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance isoFirstGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance isoFirstSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance isoSecondGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance isoSecondSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance isoThirdGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance isoThirdSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem trilinear_norm_le_of_apply (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ v w z, ‖T v w z‖ ≤ C*‖v‖*‖w‖*‖z‖) : ‖T‖ ≤ C := by
  apply T.opNorm_le_bound hC
  intro v
  apply (T v).opNorm_le_bound (mul_nonneg hC (norm_nonneg _))
  intro w
  exact (T v w).opNorm_le_bound (by positivity) (h v w)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem trilinear_norm_le_isometric_pullback (e : E ≃ₗᵢ[ℝ] F)
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (U : F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ v w z, T v w z = U (e v) (e w) (e z)) : ‖T‖ ≤ ‖U‖ := by
  apply trilinear_norm_le_of_apply T (norm_nonneg _)
  intro v w z
  rw [h]
  calc
    _ ≤ ‖U (e v) (e w)‖*‖e z‖ := (U (e v) (e w)).le_opNorm (e z)
    _ ≤ (‖U (e v)‖*‖e w‖)*‖e z‖ :=
      mul_le_mul_of_nonneg_right ((U (e v)).le_opNorm (e w)) (norm_nonneg _)
    _ ≤ ((‖U‖*‖e v‖)*‖e w‖)*‖e z‖ := by
      gcongr
      exact U.le_opNorm (e v)
    _ = _ := by simp only [e.norm_map]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem trilinear_norm_eq_isometric_pullback (e : E ≃ₗᵢ[ℝ] F)
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (U : F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ v w z, T v w z = U (e v) (e w) (e z)) : ‖T‖ = ‖U‖ := by
  apply le_antisymm (trilinear_norm_le_isometric_pullback e T U h)
  apply trilinear_norm_le_isometric_pullback e.symm U T
  intro v w z
  simpa only [LinearIsometryEquiv.apply_symm_apply] using (h (e.symm v) (e.symm w) (e.symm z)).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem third_fderiv_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 3 u) (x v w z : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x v w z =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (e x) (e v) (e w) (e z) := by
  rw [OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian _ (hu.comp e.contDiff),
    directional_isometry_comp e u (hu.differentiable (by norm_num)) v]
  have hh := OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between _
    (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) (e v))
    e.toContinuousLinearEquiv.toContinuousLinearMap x w z
  simpa only [OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian u hu] using! hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_third_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 3 u) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x‖ =
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (e x)‖ :=
  trilinear_norm_eq_isometric_pullback e _ _ (third_fderiv_isometry_comp e u hu x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_third_sub_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 3 u) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x-
      fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) y‖ =
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (e x)-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (e y)‖ := by
  apply trilinear_norm_eq_isometric_pullback e
  intro v w z
  simp only [sub_apply,third_fderiv_isometry_comp e u hu]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1526

noncomputable section WrapFile1527
noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transFirstGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transFirstSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transSecondGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transSecondSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transThirdGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transThirdSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_third_holder_isometry (e : E ≃ₗᵢ[ℝ] F) {K : Set F} {α : ℝ}
    (hα : 0 ≤ α) (u : F → ℝ) (hu : ContDiff ℝ 4 u)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap K (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) α)
    (hT : ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) :
    ∃ T' : OAI.Analysis.Normed.Function.Holder.HolderMap (e ⁻¹' K) (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      ‖T'‖ ≤ ‖T‖ ∧ ∀ x : e ⁻¹' K,
        OAI.Analysis.Normed.Function.Holder.HolderMap.value T' x = fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x := by
  have hu3 : ContDiff ℝ 3 u := hu.of_le (by norm_num)
  have hc : Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e)))) :=
    ((((hu.comp e.contDiff).fderiv_right (m := 3) (by norm_num)).fderiv_right
      (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).continuous
  have hn x (hx : x ∈ e ⁻¹' K) :
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x‖ ≤ ‖T‖ := by
    rw [norm_third_isometry_comp e u hu3, ← hT ⟨e x,hx⟩]
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le T _
  let v := OAI.Analysis.Normed.Function.Holder.boundedRestriction (fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e)))) hc.continuousOn ‖T‖ hn
  have hh (x y : e ⁻¹' K) : ‖v x-v y‖ ≤ ‖T‖*(dist x y)^α := by
    change ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x-
      fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) y‖ ≤ _
    rw [norm_third_sub_isometry_comp e u hu3, ← hT ⟨e x,x.property⟩, ← hT ⟨e y,y.property⟩]
    simpa only [Subtype.dist_eq,e.isometry.dist_eq] using
      OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le T ⟨e x,x.property⟩ ⟨e y,y.property⟩
  let T' := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα v hh
  refine ⟨T', ?_, fun _ => rfl⟩
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (norm_nonneg _)
  · intro x
    exact hn x x.property
  · exact hh

end OAI.Analysis.PDE.Schauder
end
end WrapFile1527

noncomputable section WrapFile1413
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder

variable {n m : ℕ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance coordinateSourceFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance coordinateSourceFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance coordinateSourceSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance coordinateSourceSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance coordinateSourceEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance coordinateSourceEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_coordinate_log_chart_sources
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    {Ω K S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hΩK : Ω ⊆ K) (hΩ : IsOpen Ω) (hS : IsOpen S)
    (hconv : Convex ℝ S) (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (G P : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 4 P)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    (hinv : ∀ x ∈ S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    (B₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α R N Z : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hR : 0 ≤ R) (hN : 0 ≤ N) (hZ : 0 ≤ Z) :
    ∃ C > 0, ∀ (u f : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α),
      ContDiff ℝ 3 u → ‖U‖ ≤ R →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      ∀ (A : OAI.Analysis.Normed.Function.Holder.HolderMap K ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α) (W : OAI.Analysis.Normed.Function.Holder.HolderMap K ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α),
      ‖A‖ ≤ N → ‖W‖ ≤ Z →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value W x = (f x)⁻¹ • fderiv ℝ f x) →
      (∀ x ∈ S, DifferentiableAt ℝ f (G x)) →
      (∀ x ∈ S, (fun z => OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)) =ᶠ[𝓝 (G x)] f) →
      ∃ Q : Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap (e ⁻¹' closure S) ℝ α,
        (∀ i, ‖Q i‖ ≤ C) ∧
        ∀ i x, ∀ hx : e x ∈ S, ellipticTrace
          (fun z => OAI.Analysis.PDE.Dirichlet.isometryConjugate e (pullbackEllipticOperator (fderiv ℝ P (G (e z)))
            (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G (e z))))))
          (OAI.Analysis.PDE.Dirichlet.directionalDerivative (((fun y => u y-B₀ y) ∘ G) ∘ e)
            (EuclideanSpace.single i 1)) x =
            OAI.Analysis.Normed.Function.Holder.HolderMap.value (Q i) ⟨x,subset_closure hx⟩ := by
  have hall (i : Fin m) := exists_uniform_log_chart_source hΩK hΩ hS hconv hcompact hdiam
    G P hG hP hGK hGΩ hinv B₀ hB₀ (e (EuclideanSpace.single i 1))
    (by rw [e.norm_map, PiLp.norm_single]; norm_num) hα hα1 hR hN hZ
  choose c hc hs using hall
  let C := (∑ i, c i)+1
  have hci (i : Fin m) : c i ≤ C := by
    have hsum : c i ≤ ∑ j, c j := Finset.single_le_sum (fun j _ => (hc j).le) (Finset.mem_univ i)
    exact hsum.trans (le_add_of_nonneg_right (by norm_num))
  have hcs : 0 ≤ ∑ i, c i := Finset.sum_nonneg (fun i _ => (hc i).le)
  refine ⟨C, by dsimp only [C]; linarith, ?_⟩
  intro u f U hu hUn hU A W hAn hWn hA hW hf heq
  have hq (i : Fin m) := hs i u f U hu hUn hU A W hAn hWn hA hW hf heq
  choose q hqn hqeq using hq
  let g : (e ⁻¹' closure S) → closure S := fun x => ⟨e x,x.property⟩
  have hg : Continuous g := by fun_prop
  have hgLip (x y : e ⁻¹' closure S) : dist (g x) (g y) ≤ (1:ℝ)*dist x y := by
    simpa only [g, Subtype.dist_eq, one_mul] using (e.isometry.dist_eq x y).le
  have hp (i : Fin m) := OAI.Analysis.Normed.Function.Holder.exists_holder_lipschitz_pullback hα (q i) g hg (by norm_num : (0:ℝ) ≤ 1) hgLip
  choose Q hQ hQn using hp
  refine ⟨Q, ?_, ?_⟩
  · intro i
    exact (hQn i).trans (by simpa only [Real.one_rpow, max_self, one_mul] using (hqn i).trans (hci i))
  · intro i x hx
    have hψ : ContDiff ℝ 3 ((fun y => u y-B₀ y) ∘ G) :=
      (hu.sub (hB₀.of_le (by norm_num))).comp (hG.of_le (by norm_num))
    rw [OAI.Analysis.PDE.Schauder.directional_isometry_comp e _ (hψ.differentiable (by norm_num)),
      OAI.Analysis.PDE.Dirichlet.ellipticTrace_isometry_pullback e
        (fun z => pullbackEllipticOperator (fderiv ℝ P (G z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)))) _
        (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hψ (by norm_num) _) x,
      hqeq i (e x) hx, hQ]

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1413

noncomputable section WrapFile1414
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder

variable {n m : ℕ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundarySolutionFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundarySolutionFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundarySolutionSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundarySolutionSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundarySolutionEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundarySolutionEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure BoundaryLogSolution (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (k : Fin m)
    {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hΩK : Ω ⊆ K) (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (G : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (B₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ)
    (α R N Z ell Λ : ℝ) where
  u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ
  f : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ
  U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α
  A : OAI.Analysis.Normed.Function.Holder.HolderMap K ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α
  W : OAI.Analysis.Normed.Function.Holder.HolderMap K ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α
  smooth : ContDiff ℝ 4 u
  norm_U : ‖U‖ ≤ R
  norm_A : ‖A‖ ≤ N
  norm_W : ‖W‖ ≤ Z
  value_U : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x
  first_U : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x
  second_U : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x
  value_A : ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)
  value_W : ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value W x = (f x)⁻¹ • fderiv ℝ f x
  source_differentiable : ∀ x ∈ S, DifferentiableAt ℝ f (G x)
  equation : ∀ x ∈ S,
    (fun z => OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)) =ᶠ[𝓝 (G x)] f
  lower : ∀ x ∈ K, ∀ v, ell*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) v)
  upper : ∀ x ∈ K, ∀ v, inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) v) ≤ Λ*‖v‖^2
  trace : ∀ x ∈ Metric.ball (0 : (EuclideanSpace ℝ (Fin m))) (1/2), x k = 0 → u (G (e x)) = B₀ (G (e x))

namespace BoundaryLogSolution

variable {e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} {k : Fin m}
  {Ω K S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} {hΩK : Ω ⊆ K}
  {G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} {B₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
  {α R N Z ell Λ : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def flatFunction (p : BoundaryLogSolution e k hΩK S G B₀ α R N Z ell Λ) :
    EuclideanSpace ℝ (Fin m) → ℝ :=
  ((fun y => p.u y-B₀ y) ∘ G) ∘ e

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem flatFunction_contDiff (p : BoundaryLogSolution e k hΩK S G B₀ α R N Z ell Λ)
    (hG : ContDiff ℝ 4 G) (hB₀ : ContDiff ℝ 4 B₀) :
    ContDiff ℝ 4 p.flatFunction :=
  ((p.smooth.sub hB₀).comp hG).comp e.contDiff

end BoundaryLogSolution
end OAI.Analysis.PDE.Elliptic
end
end WrapFile1414

noncomputable section WrapFile1391
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_holder_field_of_bounds {S : Set E} {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (f : E → F) (hf : ContinuousOn f S)
    (hn : ∀ x ∈ S, ‖f x‖ ≤ M)
    (hh : ∀ x ∈ S, ∀ y ∈ S, ‖f x-f y‖ ≤ M*‖x-y‖^α) :
    ∃ P : HolderMap S F α, (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value P x = f x) ∧ ‖P‖ ≤ M := by
  let b : S →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f x) hf.domRestrict M (fun x => hn x x.property)
  have hb (x y : S) : ‖b x-b y‖ ≤ M*dist x y^α := by
    change ‖f x-f y‖ ≤ M*dist x y^α
    simpa only [Subtype.dist_eq, dist_eq_norm] using hh x x.property y y.property
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα b hb, fun _ => rfl, ?_⟩
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα b hM hb).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM _) le_rfl)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_fixed_holder_on_compact [ProperSpace E] {S : Set E}
    (hS : IsCompact S) (f : E → F) (hf : ContDiff ℝ 1 f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ P : HolderMap S F α, ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value P x = f x := by
  obtain ⟨C, hC, hn, hh⟩ := OAI.Analysis.PDE.Dirichlet.smooth_jet_compact_holder_bound f hf hS hα hα1
  obtain ⟨P, hP, _⟩ := exists_holder_field_of_bounds hα hC.le f hf.continuous.continuousOn hn
    (fun x hx y hy => by simpa only [dist_eq_norm] using hh x hx y hy)
  exact ⟨P, hP⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance lowerHolderFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance lowerHolderFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance lowerHolderSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance lowerHolderSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_lower_jet_holder {S : Set E} {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (u : E → ℝ) (hu : ContDiff ℝ 2 u)
    (hb : OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn u S α M) :
    ∃ (D : HolderMap S (E →L[ℝ] ℝ) α) (H : HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α),
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ u x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ u) x) ∧
      ‖D‖ ≤ M ∧ ‖H‖ ≤ M := by
  obtain ⟨D, hD, hDn⟩ := exists_holder_field_of_bounds hα hM (fderiv ℝ u)
    (hu.continuous_fderiv (by norm_num)).continuousOn hb.first hb.first_sub
  have h₁ : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  obtain ⟨H, hH, hHn⟩ := exists_holder_field_of_bounds hα hM (fderiv ℝ (fderiv ℝ u))
    (h₁.continuous_fderiv one_ne_zero).continuousOn hb.second hb.second_sub
  exact ⟨D, H, hD, hH, hDn, hHn⟩

end OAI.Analysis.Normed.Function.Holder
end
end WrapFile1391

noncomputable section WrapFile1392
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdSubFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdSubFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdSubSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdSubSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdSubThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdSubThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_fixed_third_holder [ProperSpace E] {K : Set E} (hK : IsCompact K)
    (u : E → ℝ) (hu : ContDiff ℝ 4 u) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x := by
  have h₁ : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) := h₂.fderiv_right (by norm_num)
  exact OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact hK _ h₃ hα hα1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem third_fderiv_sub {u v : E → ℝ} (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 3 v) (x : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u y-v y))) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x - fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x := by
  have hu₁ : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hv₁ : ContDiff ℝ 2 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have hu₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) := hu₁.fderiv_right (by norm_num)
  have hv₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ v)) := hv₁.fderiv_right (by norm_num)
  have h₁ : fderiv ℝ (fun y => u y-v y) = fun y => fderiv ℝ u y-fderiv ℝ v y := by
    funext y
    exact fderiv_sub (hu.differentiable (by norm_num) y) (hv.differentiable (by norm_num) y)
  have h₂ : fderiv ℝ (fun y => fderiv ℝ u y-fderiv ℝ v y) =
      fun y => fderiv ℝ (fderiv ℝ u) y-fderiv ℝ (fderiv ℝ v) y := by
    funext y
    exact fderiv_sub (hu₁.differentiable (by norm_num) y) (hv₁.differentiable (by norm_num) y)
  rw [h₁, h₂]
  exact fderiv_sub (hu₂.differentiable one_ne_zero x) (hv₂.differentiable one_ne_zero x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem subtracted_third_holder {K : Set E} {α : ℝ} {u v : E → ℝ}
    (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 3 v)
    (T B : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (hT : ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x)
    (hB : ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x) :
    (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T-B) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u y-v y))) x) ∧ ‖T-B‖ ≤ ‖T‖+‖B‖ := by
  refine ⟨?_, norm_sub_le T B⟩
  intro x
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value T x-OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = _
  rw [hT, hB, third_fderiv_sub hu hv]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_subtracted_third_holder {K : Set E} {α : ℝ} {u v : E → ℝ}
    (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 3 v)
    (T B : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (hT : ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x)
    (hB : ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x) :
    ∃ P : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value P x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u y-v y))) x) ∧
      ‖P‖ ≤ ‖T‖+‖B‖ :=
  ⟨T-B, subtracted_third_holder hu hv T B hT hB⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_restored_third_holder {K : Set E} {α : ℝ} {u v : E → ℝ}
    (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 3 v)
    (T B : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (hT : ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u y-v y))) x)
    (hB : ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x) :
    ∃ P : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value P x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) ∧
      ‖P‖ ≤ ‖T‖+‖B‖ := by
  refine ⟨T+B, ?_, norm_add_le T B⟩
  intro x
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value T x+OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = _
  rw [hT, hB, third_fderiv_sub hu hv]
  exact sub_add_cancel _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem third_background_bound {C q R S p : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hp : p ≤ C*(R+S)) :
    p+q ≤ (C+q+1)*(1+R+S) := by
  nlinarith

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1392

noncomputable section WrapFile1894
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthFixed1Group : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthFixed1Space : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthFixed2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthFixed2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthFixed3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthFixed3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthFixed4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthFixed4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_fixed_compact_fourth_chart_jets {S : Set E} (hS : IsCompact S)
    {P : E → E} (hP : ContDiff ℝ 5 P) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ (J : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α)
      (K : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E) α)
      (L : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
      (V : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α),
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ P x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value K x = fderiv ℝ (fderiv ℝ P) x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value L x = fderiv ℝ (fderiv ℝ (fderiv ℝ P)) x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ P))) x) := by
  have h₁ : ContDiff ℝ 4 (fderiv ℝ P) := hP.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 3 (fderiv ℝ (fderiv ℝ P)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ (fderiv ℝ P))) := h₂.fderiv_right (by norm_num)
  have h₄ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ P)))) := h₃.fderiv_right (by norm_num)
  obtain ⟨J,hJ⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact hS _ (h₁.of_le (by norm_num)) hα hα1
  obtain ⟨K,hK⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact hS _ (h₂.of_le (by norm_num)) hα hα1
  obtain ⟨L,hL⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact hS _ (h₃.of_le (by norm_num)) hα hα1
  obtain ⟨V,hV⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact hS _ h₄ hα hα1
  exact ⟨J,K,L,V,hJ,hK,hL,hV⟩

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1894

noncomputable section WrapFile1885
noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem double_directional_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (v w : E) :
    OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ e) v) w =
      (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (e v)) (e w)) ∘ e := by
  rw [directional_isometry_comp e u (hu.differentiable (by norm_num)),
    directional_isometry_comp e (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (e v))
      ((OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 1) (by norm_num) _).differentiable (by norm_num))]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_double_equation_isometry (e : E ≃ₗᵢ[ℝ] F)
    (A : F → F →L[ℝ] F) (u : F → ℝ) (hu : ContDiff ℝ 4 u)
    {S : Set F} {α : ℝ} (hα : 0 ≤ α) (v w : E) (R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
    (heq : ∀ x : S, OAI.Analysis.PDE.Elliptic.ellipticTrace A
      (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (e v)) (e w)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) :
    ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap (e ⁻¹' S) ℝ α, ‖Q‖ ≤ ‖R‖ ∧
      ∀ x : e ⁻¹' S, OAI.Analysis.PDE.Elliptic.ellipticTrace (fun y => OAI.Analysis.PDE.Dirichlet.isometryConjugate e (A (e y)))
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ e) v) w) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value Q x := by
  let g : (e ⁻¹' S) → S := fun x => ⟨e x,x.property⟩
  have hg : Isometry g := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    simpa only [g,Subtype.dist_eq] using e.isometry.dist_eq (x : E) (y : E)
  refine ⟨holderIsometricPullback hα g hg R, norm_holderIsometricPullback_le hα g hg R, ?_⟩
  intro x
  rw [double_directional_isometry_comp e u (hu.of_le (by norm_num)),
    OAI.Analysis.PDE.Dirichlet.ellipticTrace_isometry_pullback e A _
      (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative
        (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 3) (by norm_num) _) (m := 2) (by norm_num) _)]
  exact heq (g x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthCoordinateE1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthCoordinateE1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthCoordinateE2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthCoordinateE2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthCoordinateF1Group : NormedAddCommGroup (F →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthCoordinateF1Space : NormedSpace ℝ (F →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthCoordinateF2Group : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthCoordinateF2Space : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_second_holder_isometry (e : E ≃ₗᵢ[ℝ] F)
    (q : F → ℝ) (hq : ContDiff ℝ 2 q) {S : Set F} {α : ℝ} (hα : 0 ≤ α)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap S (F →L[ℝ] F →L[ℝ] ℝ) α)
    (hB : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = fderiv ℝ (fderiv ℝ q) x) :
    ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap (e ⁻¹' S) (E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x : e ⁻¹' S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ (q ∘ e)) x) ∧ ‖H‖ ≤ ‖B‖ := by
  have hq' : ContDiff ℝ 1 (fderiv ℝ (q ∘ e)) :=
    (hq.comp e.contDiff).fderiv_right (by norm_num)
  apply OAI.Analysis.Normed.Function.Holder.exists_holder_field_of_bounds hα (norm_nonneg B) _
    (hq'.continuous_fderiv one_ne_zero).continuousOn
  · intro x hx
    rw [OAI.Analysis.PDE.Dirichlet.norm_second_isometry_comp e q hq, ← hB ⟨e x,hx⟩]
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le B _
  · intro x hx y hy
    rw [OAI.Analysis.PDE.Dirichlet.norm_second_sub_isometry_comp e q hq, ← hB ⟨e x,hx⟩, ← hB ⟨e y,hy⟩]
    simpa only [Subtype.dist_eq,e.isometry.dist_eq,dist_eq_norm] using
      OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le B ⟨e x,hx⟩ ⟨e y,hy⟩

end OAI.Analysis.PDE.Schauder
end
end WrapFile1885

noncomputable section WrapFile1889
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.SmoothExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance doubleTangent1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance doubleTangent1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance doubleTangent2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance doubleTangent2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_double_tangent_chart_holder
    {G P : E → E} (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {S Ω K : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hGK : MapsTo G S K) {hΩK : Ω ⊆ K} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (u : E → ℝ) (T W : E → E),
      ContDiff ℝ 4 u → ContDiff ℝ 3 T → ContDiff ℝ 2 W →
      ∀ v w : E,
      (∀ z ∈ S, (fun y => P (G y)) =ᶠ[𝓝 z] id) →
      (∀ z ∈ S, T =ᶠ[𝓝 (G z)] chartTangentField G P v) →
      (∀ z ∈ S, W =ᶠ[𝓝 (G z)] chartTangentField G P w) →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = fieldDerivative (fieldDerivative u T) W x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ (fieldDerivative (fieldDerivative u T) W) x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x =
        fderiv ℝ (fderiv ℝ (fieldDerivative (fieldDerivative u T) W)) x) →
      ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α,
        (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x =
          fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ G) v) w)) x) ∧
        ‖H‖ ≤ C*‖U‖ := by
  obtain ⟨C,hC,hchart⟩ := OAI.Analysis.PDE.Dirichlet.exists_chart_jet_holder_bound G hG hS hSc hGK
    (hΩK := hΩK) hα hα1
  refine ⟨C,hC,?_⟩
  intro u T W hu hT hW v w hinv hTg hWg U hU₀ hU₁ hU₂
  let q := fieldDerivative (fieldDerivative u T) W
  have hq₁ : ContDiff ℝ 3 (fieldDerivative u T) := contDiff_fieldDerivative hu hT (by norm_num)
  have hq : ContDiff ℝ 2 q := contDiff_fieldDerivative hq₁ hW (by norm_num)
  have hb := hchart q hq U hU₀ hU₁ hU₂
  obtain ⟨D,H,_,hH,_,hHn⟩ := OAI.Analysis.Normed.Function.Holder.exists_lower_jet_holder hα (mul_nonneg hC.le (norm_nonneg U))
    (q ∘ G) (hq.comp (hG.of_le (by norm_num))) hb
  refine ⟨H,?_,hHn⟩
  intro x
  have he := OAI.Analysis.Calculus.SmoothExtension.twice_fieldDerivative_chart_germ hG hP (hu.of_le (by norm_num)) v w (x : E)
    (hinv x x.property) (hTg x x.property) (hWg x x.property)
  have huG : ContDiff ℝ 2 (u ∘ G) := (hu.of_le (by norm_num)).comp (hG.of_le (by norm_num))
  have he' : (q ∘ G) =ᶠ[𝓝 (x : E)] OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ G) v) w := by
    filter_upwards [he] with y hy
    change fieldDerivative (fieldDerivative u T) W (G y) = _
    rw [OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice huG]
    exact hy
  exact (hH x).trans he'.fderiv.fderiv_eq

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1889

noncomputable section WrapFile1896
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthBound1Group : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthBound1Space : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthBound2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthBound2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthBound3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthBound3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthBound4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthBound4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_bounded_fourth_chart_jets {S : Set E} (hS : IsCompact S)
    {P : E → E} (hP : ContDiff ℝ 5 P) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ (J : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α)
      (K : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E) α)
      (L : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
      (V : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α),
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ P x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value K x = fderiv ℝ (fderiv ℝ P) x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value L x = fderiv ℝ (fderiv ℝ (fderiv ℝ P)) x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ P))) x) ∧
      ‖J‖ ≤ A ∧ ‖K‖ ≤ A ∧ ‖L‖ ≤ A ∧ ‖V‖ ≤ A := by
  obtain ⟨J,K,L,V,hJ,hK,hL,hV⟩ := exists_fixed_compact_fourth_chart_jets hS hP hα hα1
  let A := 1+‖J‖+‖K‖+‖L‖+‖V‖
  have hA : 1 ≤ A := by dsimp only [A]; linarith [norm_nonneg J,norm_nonneg K,norm_nonneg L,norm_nonneg V]
  refine ⟨A,hA,J,K,L,V,hJ,hK,hL,hV,?_,?_,?_,?_⟩
  · dsimp only [A]; linarith [norm_nonneg K,norm_nonneg L,norm_nonneg V]
  · dsimp only [A]; linarith [norm_nonneg J,norm_nonneg L,norm_nonneg V]
  · dsimp only [A]; linarith [norm_nonneg J,norm_nonneg K,norm_nonneg V]
  · dsimp only [A]; linarith [norm_nonneg J,norm_nonneg K,norm_nonneg L]

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1896

noncomputable section WrapFile0553
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalExtensionMatrixNormedAddCommGroup {ι : Type*} [Fintype ι] :
    NormedAddCommGroup (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Quaternion ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalExtensionMatrixNormedSpace {ι : Type*} [Fintype ι] :
    NormedSpace ℝ (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedSpace ℝ (ι → ι → Quaternion ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalNullHeight (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) : ℂ :=
  (physicalToNullCurrentPoint d x).2 none

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_physicalNullHeight (d : ℕ) : ContDiff ℝ ∞ (physicalNullHeight d) := by
  unfold physicalNullHeight physicalToNullCurrentPoint
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalNullHeight_spatialTranslate (d : ℕ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    physicalNullHeight d (x + physicalSpatialTranslate y) = physicalNullHeight d x := by
  simp only [physicalNullHeight, physicalToNullCurrentPoint_add,
    physicalToNullCurrentPoint_spatialTranslate, Prod.snd_add, add_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalNullHeight_on_closed_fiber (d : ℕ) (a : ℝ) (ha : 0 < a)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖)
    (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) : a ≤ ‖physicalNullHeight d x‖ := by
  apply (OAI.Analysis.Calculus.Current.fiber_collar_height_bounds a (physicalToNullCurrentPoint d x).2 ha _ _).1
  · rwa [imaginaryTime_physicalToNullCurrentPoint]
  · rw [physicalFullDefining_eq_null] at hr
    exact hr.trans (by norm_num)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def extendedPhysicalLatticeCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :=
  awayZeroExtension a ha (physicalNullHeight d) (physicalLatticeCurrent R h a κ cR cI v)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def extendedPhysicalBackground (d : ℕ) (a : ℝ) (ha : 0 < a) :=
  awayZeroExtension a ha (physicalNullHeight d) (physicalBackground d)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_extendedPhysicalLatticeCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    ContDiff ℝ ∞ (extendedPhysicalLatticeCurrent R h a ha κ cR cI v) := by
  apply contDiff_awayZeroExtension a ha (contDiff_physicalNullHeight d)
  intro x hx
  exact contDiffAt_physicalLatticeCurrent R h a hh κ cR cI v x hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_physicalBackground (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : physicalNullHeight d x ≠ 0) : ContDiffAt ℝ ∞ (physicalBackground d) x := by
  have hc : ContDiff ℝ ∞ (fun x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 => (physicalToNullCurrentPoint d x).2) := by
    unfold physicalToNullCurrentPoint
    fun_prop
  have hphi : ContDiffAt ℝ ∞ (fun z => ‖OAI.Analysis.Calculus.Current.phi z‖ ^ 2)
      (physicalToNullCurrentPoint d x).2 :=
    ((OAI.Analysis.Calculus.Current.contDiffAt_phi_real (physicalToNullCurrentPoint d x).2 hx).norm_sq ℂ).of_le (by simp)
  have hcomp := ContDiffAt.comp x hphi (hc.contDiffAt (x := x))
  exact hcomp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_extendedPhysicalBackground (d : ℕ) (a : ℝ) (ha : 0 < a) :
    ContDiff ℝ ∞ (extendedPhysicalBackground d a ha) :=
  contDiff_awayZeroExtension a ha (contDiff_physicalNullHeight d)
    (contDiffAt_physicalBackground d)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem extendedPhysical_fields_eq_near {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖) (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) :
    extendedPhysicalLatticeCurrent R h a ha κ cR cI v =ᶠ[𝓝 x] physicalLatticeCurrent R h a κ cR cI v ∧
    extendedPhysicalBackground d a ha =ᶠ[𝓝 x] physicalBackground d := by
  have hy := physicalNullHeight_on_closed_fiber d a ha x ht hr
  exact ⟨awayZeroExtension_eq_near a ha (contDiff_physicalNullHeight d).continuous _ hy,
    awayZeroExtension_eq_near a ha (contDiff_physicalNullHeight d).continuous _ hy⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem extendedPhysicalBackground_periodic (d : ℕ) (a : ℝ) (ha : 0 < a)
    (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    extendedPhysicalBackground d a ha (x + physicalSpatialTranslate y) =
      extendedPhysicalBackground d a ha x := by
  apply awayZeroExtension_periodic a ha _ (physicalNullHeight_spatialTranslate d y) _ x
  intro x
  simp only [physicalBackground, physicalToNullCurrentPoint_add,
    physicalToNullCurrentPoint_spatialTranslate, Prod.snd_add, add_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem extendedPhysicalLatticeCurrent_periodic {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (i : Option (Fin d))
    (hfreq : ∀ j, ∃ k : ℤ, inner ℝ (packetSpatialFrequency (κ j) (v j))
      (R (EuclideanSpace.single i 1)) = (k : ℝ) * (2 * Real.pi) / 100)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    extendedPhysicalLatticeCurrent R h a ha κ cR cI v
      (x + physicalSpatialTranslate ((100 : ℝ) • R (EuclideanSpace.single i 1))) =
      extendedPhysicalLatticeCurrent R h a ha κ cR cI v x :=
  awayZeroExtension_periodic a ha _ (physicalNullHeight_spatialTranslate d _)
    (physicalLatticeCurrent_periodic_of_dual_lattice R h a κ cR cI v i hfreq) x

end OAI.Analysis.PDE.Concentration
end
end WrapFile0553

noncomputable section WrapFile1416
noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance lowerJetsFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance lowerJetsFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance lowerJetsSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance lowerJetsSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_sub_fun (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : E) : fderiv ℝ (fderiv ℝ (fun y => f y-g y)) x =
      fderiv ℝ (fderiv ℝ f) x-fderiv ℝ (fderiv ℝ g) x := by
  have hd : fderiv ℝ (fun y => f y-g y) = fun y => fderiv ℝ f y-fderiv ℝ g y := by
    funext y
    exact fderiv_sub (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y)
  rw [hd]
  exact fderiv_sub ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_chart_remainder_lower_bound
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (G : E → E) (hG : ContDiff ℝ 3 G)
    (B₀ : E → ℝ) (hB₀ : ContDiff ℝ 3 B₀)
    {S Ω K : Set E} (hS : IsCompact S) (hconv : Convex ℝ S)
    (hGK : MapsTo G S K) {hΩK : Ω ⊆ K}
    {α R : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hR : 0 ≤ R) :
    ∃ V > 0, ∀ u : E → ℝ, ContDiff ℝ 2 u →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α, ‖U‖ ≤ R →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      ∀ x, e x ∈ S →
        ‖fderiv ℝ (((fun y => u y-B₀ y) ∘ G) ∘ e) x‖ ≤ V ∧
        ‖fderiv ℝ (fderiv ℝ (((fun y => u y-B₀ y) ∘ G) ∘ e)) x‖ ≤ V := by
  obtain ⟨C,hC,hjet⟩ := OAI.Analysis.PDE.Dirichlet.exists_chart_jet_holder_bound G hG hS hconv hGK
    (hΩK := hΩK) hα hα1
  obtain ⟨B,hB,hbackground⟩ := OAI.Analysis.PDE.Dirichlet.exists_smooth_jet_holder_bounds (B₀ ∘ G) (hB₀.comp hG) hS hα hα1
  refine ⟨C*R+B,by positivity,?_⟩
  intro u hu U hUn hU0 hU1 hU2 x hx
  have hj := hjet u hu U hU0 hU1 hU2
  have huc : ContDiff ℝ 2 (u ∘ G) := hu.comp (hG.of_le (by norm_num))
  have hbc : ContDiff ℝ 2 (B₀ ∘ G) := (hB₀.comp hG).of_le (by norm_num)
  have hrc : ContDiff ℝ 2 ((fun y => u y-B₀ y) ∘ G) :=
    (hu.sub (hB₀.of_le (by norm_num))).comp (hG.of_le (by norm_num))
  constructor
  · rw [OAI.Analysis.PDE.Dirichlet.norm_fderiv_isometry_comp e _ (hrc.differentiable (by norm_num))]
    change ‖fderiv ℝ (fun y => (u ∘ G) y-(B₀ ∘ G) y) (e x)‖ ≤ _
    have hd : fderiv ℝ (fun y => (u ∘ G) y-(B₀ ∘ G) y) (e x) =
        fderiv ℝ (u ∘ G) (e x)-fderiv ℝ (B₀ ∘ G) (e x) :=
      fderiv_sub (huc.differentiable (by norm_num) _) (hbc.differentiable (by norm_num) _)
    rw [hd]
    exact (norm_sub_le _ _).trans (add_le_add
      ((hj.first _ hx).trans (mul_le_mul_of_nonneg_left hUn hC.le)) (hbackground.first _ hx))
  · rw [OAI.Analysis.PDE.Dirichlet.norm_second_isometry_comp e _ hrc]
    change ‖fderiv ℝ (fderiv ℝ (fun y => (u ∘ G) y-(B₀ ∘ G) y)) (e x)‖ ≤ _
    rw [second_fderiv_sub_fun _ _ huc hbc]
    exact (norm_sub_le _ _).trans (add_le_add
      ((hj.second _ hx).trans (mul_le_mul_of_nonneg_left hUn hC.le)) (hbackground.second _ hx))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coordinate_tangent_zero_of_trace (k : Fin m) (u : (EuclideanSpace ℝ (Fin m)) → ℝ)
    (hu : ContDiff ℝ 1 u)
    (hz : ∀ x ∈ ball 0 (1/2 : ℝ), x k = 0 → u x = 0) :
    ∀ i, i ≠ k → ∀ x ∈ ball 0 (1/8 : ℝ), x k = 0 →
      OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) x = 0 := by
  intro i hi x hx hxk
  let ell : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ := (EuclideanSpace.proj k)
  apply directionalDerivative_zero_on_hyperplane isOpen_ball ell 0 hz
    ((ball_subset_ball (by norm_num)) hx) hxk _ (hu.differentiable one_ne_zero x)
  simp [ell, Ne.symm hi]

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1416

noncomputable section WrapFile0218
open OAI.Analysis.Fourier.Wave

open MeasureTheory FourierTransform
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem schwartz_fourierInv_apply_eq_fourier_neg {n : ℕ}
    (f : SchwartzMap (Space n) ℂ) (ξ : Space n) : (𝓕⁻ f) ξ = (𝓕 f) (-ξ) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
  exact congrFun (SchwartzMap.fourier_coe f).symm (-ξ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem even_multiplier_integral_pairing {n : ℕ} {m : Space n → ℂ}
    (heven : ∀ ξ, m (-ξ) = m ξ) (f g : SchwartzMap (Space n) ℂ)
    (hf : Integrable (fun ξ ↦ m ξ * (𝓕 f : SchwartzMap (Space n) ℂ) ξ))
    (hg : Integrable (fun ξ ↦ m ξ * (𝓕 g : SchwartzMap (Space n) ℂ) ξ)) :
    (∫ x, g x * 𝓕⁻ (fun ξ ↦ m ξ * (𝓕 f : SchwartzMap (Space n) ℂ) ξ) x) =
      ∫ x, f x * 𝓕⁻ (fun ξ ↦ m ξ * (𝓕 g : SchwartzMap (Space n) ℂ) ξ) x := by
  rw [← OAI.Analysis.Fourier.Wave.inverseFourier_integral_pairing _ hf g, ← OAI.Analysis.Fourier.Wave.inverseFourier_integral_pairing _ hg f]
  rw [← integral_neg_eq_self (fun ξ : Space n ↦ (𝓕⁻ g : SchwartzMap (Space n) ℂ) ξ *
    (m ξ * (𝓕 f : SchwartzMap (Space n) ℂ) ξ)) volume]
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [heven, schwartz_fourierInv_apply_eq_fourier_neg, neg_neg,
    schwartz_fourierInv_apply_eq_fourier_neg]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem even_brInteriorSymbol {n : ℕ} (δ : ℝ) (J : ℕ) (ξ : Space n) :
    brInteriorSymbol δ J (-ξ) = brInteriorSymbol δ J ξ := by
  simp only [brInteriorSymbol, brInteriorReal, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, norm_neg]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem brInteriorCycles_integral_pairing {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {J : ℕ} (hJ : 2 ≤ J) (f g : SchwartzMap (Space n) ℂ) :
    (∫ x, g x * brInteriorCycles δ J f x) = ∫ x, f x * brInteriorCycles δ J g x := by
  apply even_multiplier_integral_pairing
    (fun ξ ↦ by rw [smul_neg, even_brInteriorSymbol]) f g
  · exact integrable_smooth_cycles_mul (contDiff_brInteriorSymbol hδ hJ)
      (hasCompactSupport_brInteriorSymbol hδ J) (𝓕 f).integrable
  · exact integrable_smooth_cycles_mul (contDiff_brInteriorSymbol hδ hJ)
      (hasCompactSupport_brInteriorSymbol hδ J) (𝓕 g).integrable

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0218
