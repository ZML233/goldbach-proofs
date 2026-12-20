import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part094
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part095
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part096

noncomputable section WrapFile0700
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def PacketLocalSmooth (d : ℕ) (a : ℝ) (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ) : Prop :=
  ∃ U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3), IsOpen U ∧ ContDiffOn ℝ ∞ u U ∧
    ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4) →
      OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0 → x ∈ U

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PacketLocalSmooth.contDiffAt {d : ℕ} {a : ℝ}
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (hu : PacketLocalSmooth d a u)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3}
    (ht : a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4)
    (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) : ContDiffAt ℝ ∞ u x := by
  obtain ⟨U, hU, hu, hcontains⟩ := hu
  exact (hu x (hcontains x ht hr)).contDiffAt (hU.mem_nhds (hcontains x ht hr))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetLocalSmooth_of_contDiff {d : ℕ} {a : ℝ}
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (hu : ContDiff ℝ ∞ u) : PacketLocalSmooth d a u :=
  ⟨univ, isOpen_univ, hu.contDiffOn, fun _ _ _ => mem_univ _⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetCompactTransverse (d : ℕ) (a : ℝ) (T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)) :
    Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ)) :=
  {p | p.1 ∈ T ∧ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isCompact_packetCompactTransverse (d : ℕ) (a : ℝ) (ha : 0 < a)
    {T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hT : IsCompact T)
    (ht : ∀ z ∈ T, a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) :
    IsCompact (packetCompactTransverse d a T) := by
  let f : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ)) →
      (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ)) :=
    fun p => (p.1, OAI.Analysis.Calculus.Current.physicalFiberInverse a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2)
  have hf : ContinuousOn f (T ×ˢ OAI.Analysis.Calculus.Current.fiberParameterBall d) := by
    intro p hp
    have hc : Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ) =>
        (OAI.Analysis.PDE.Green.energyComplexTime p.1, p.2)) :=
      ((OAI.Analysis.PDE.Green.contDiff_energyComplexTime ∞).continuous.comp continuous_fst).prodMk continuous_snd
    have hi : ContinuousAt (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ) =>
        OAI.Analysis.Calculus.Current.physicalFiberInverse a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2) p :=
      ((OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse_joint a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2
        (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hp.2)).continuousAt).comp
          (f := fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ) =>
            (OAI.Analysis.PDE.Green.energyComplexTime p.1, p.2)) hc.continuousAt
    exact (continuousAt_fst.prodMk hi).continuousWithinAt
  have heq : f '' (T ×ˢ OAI.Analysis.Calculus.Current.fiberParameterBall d) = packetCompactTransverse d a T := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨hq.1, ?_⟩
      have hm : OAI.Analysis.Calculus.Current.physicalFiberInverse a (OAI.Analysis.PDE.Green.energyComplexTime q.1) q.2 ∈
          OAI.Analysis.Calculus.Current.physicalFiberInverse a (OAI.Analysis.PDE.Green.energyComplexTime q.1) '' OAI.Analysis.Calculus.Current.fiberParameterBall d := ⟨q.2, hq.2, rfl⟩
      rw [OAI.Analysis.PDE.Green.physicalFiberInverse_image_closed_ball a (OAI.Analysis.PDE.Green.energyComplexTime q.1) ha (ht q.1 hq.1)] at hm
      exact hm
    · rintro ⟨hp, hq⟩
      have hm : p.2 ∈ OAI.Analysis.Calculus.Current.physicalFiberInverse a (OAI.Analysis.PDE.Green.energyComplexTime p.1) '' OAI.Analysis.Calculus.Current.fiberParameterBall d := by
        rw [OAI.Analysis.PDE.Green.physicalFiberInverse_image_closed_ball a (OAI.Analysis.PDE.Green.energyComplexTime p.1) ha (ht p.1 hp)]
        exact hq
      obtain ⟨v, hv, he⟩ := hm
      exact ⟨(p.1, v), ⟨hp, hv⟩, Prod.ext rfl he⟩
  rw [← heq]
  exact (hT.prod (OAI.Analysis.Calculus.Current.isCompact_fiberParameterBall d)).image_of_continuousOn hf

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_packet_local_extension {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) {a : ℝ} (ha : 0 < a)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (hu : PacketLocalSmooth d a u)
    (hp : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R j) = u x)
    {T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hT : IsCompact T)
    (ht : ∀ z ∈ T, a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ < 4) :
    ∃ g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ, ContDiff ℝ ∞ g ∧
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic (fullPhysicalSplit d) (packetSpatialBasis R) g ∧
      ∀ x, OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ T → OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0 →
        g =ᶠ[𝓝 x] u := by
  obtain ⟨U, hU, hu, hcontains⟩ := hu
  have hCU (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (hx : (fullPhysicalSplit d x).2 ∈ packetCompactTransverse d a T) : x ∈ U := by
    apply hcontains x
    · rw [fullPhysicalSplit_fullProjection]
      exact ht _ hx.1
    · change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1
        (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2 ≤ 0
      rw [fullPhysicalSplit_fullProjection]
      exact hx.2
  obtain ⟨g, hg, hgp, hgu⟩ := exists_smooth_lattice_extension_near
    (fullPhysicalSplit d) (packetSpatialBasis R)
    (isCompact_packetCompactTransverse d a ha hT (fun z hz => (ht z hz).1.le)) hU hCU u hu
    (latticePeriodic_full_of_cell_period c R hp)
  refine ⟨g, hg, hgp, ?_⟩
  intro x hx hr
  apply hgu
  refine ⟨?_, ?_⟩
  · simpa only [fullPhysicalSplit_snd_fst] using hx
  · change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1
      (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2 ≤ 0 at hr
    rwa [fullPhysicalSplit_fullProjection] at hr

end OAI.Analysis.PDE.Concentration
end
end WrapFile0700

noncomputable section WrapFile0708
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalLatticeEnergy_congr_germs {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (ha : 0 < a)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ))
    (B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    {u g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖)
    (heq : ∀ y, OAI.Analysis.PDE.Green.physicalFullDefining d a (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) ≤ 0 →
      u =ᶠ[𝓝 (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)] g) :
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u z =
      OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B g z := by
  apply setIntegral_congr_fun (by
    rw [physicalLatticeEnergyCell_fiber, physicalPacketSplit_latticeCell]
    exact ((isCompact_closedPhysicalSpatialCell R).measurableSet.prod
      (OAI.Analysis.PDE.Green.isOpen_physical_fiber a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht).measurableSet).preimage
        (physicalPacketSplit d).measurable)
  intro y hy
  exact combinedEnergyDensity_congr_germ e lam rfl Filter.EventuallyEq.rfl
    (heq y (physicalLatticeEnergyCell_fiber_defining_neg R a z hy).le)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetCombinedEnergy_congr_germs {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    {u g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖)
    (heq : ∀ y, OAI.Analysis.PDE.Green.physicalFullDefining d a (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) ≤ 0 →
      u =ᶠ[𝓝 (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)] g) :
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground d x) u z =
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground d x) g z := by
  apply setIntegral_congr_fun (by
    rw [physicalLatticeEnergyCell_fiber, physicalPacketSplit_latticeCell]
    exact ((isCompact_closedPhysicalSpatialCell R).measurableSet.prod
      (OAI.Analysis.PDE.Green.isOpen_physical_fiber a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht).measurableSet).preimage
        (physicalPacketSplit d).measurable)
  intro y hy
  exact combinedEnergyDensity_congr_germ e lam rfl Filter.EventuallyEq.rfl
    (heq y (physicalLatticeEnergyCell_fiber_defining_neg R a z hy).le)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_packetCombinedEnergy_local {d m : ℕ} {ι : Type*} [Fintype ι]
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (hu : PacketLocalSmooth d a u)
    (hp : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R j) = u x) :
    ContDiffOn ℝ ∞ (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground d x) u)
      (physicalEnergyAnnulus a) := by
  intro z hz
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp ((isOpen_physicalEnergyAnnulus a).mem_nhds hz)
  have hrhalf : 0 < r / 2 := by positivity
  have hTsub : Metric.closedBall z (r / 2) ⊆ physicalEnergyAnnulus a := by
    intro w hw
    apply hrsub
    exact (Metric.mem_closedBall.mp hw).trans_lt (by linarith)
  obtain ⟨g, hg, hgp, hgu⟩ := exists_packet_local_extension c R ha hu hp
    (isCompact_closedBall z (r / 2)) (fun w hw => hTsub hw)
  have hgf : ContDiffOn ℝ ∞ (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground d x) g)
      (physicalEnergyAnnulus a) :=
    (contDiffOn_packetCombinedEnergy R h a hh ha κ cR cI v e lam hg).mono (fun w hw => hw.1)
  apply ((hgf z hz).contDiffAt ((isOpen_physicalEnergyAnnulus a).mem_nhds hz)).congr_of_eventuallyEq
      ?_ |>.contDiffWithinAt
  filter_upwards [Metric.ball_mem_nhds z hrhalf] with w hw
  have hwT : w ∈ Metric.closedBall z (r / 2) := Metric.ball_subset_closedBall hw
  apply packetCombinedEnergy_congr_germs R h a ha κ cR cI v e lam w (hTsub hwT).1.le
  intro y hy
  exact (hgu _ (by rwa [OAI.Analysis.PDE.Green.timeProjection_fiberEmbedding]) hy).symm

end OAI.Analysis.PDE.Concentration
end
end WrapFile0708

noncomputable section WrapFile0718
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix MeasureTheory OAI.Analysis.PDE.Energy OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_lattice_combined_energy_local_weak_bound {d m k : ℕ}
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
    (hB : ContDiff ℝ 3 B) (hu : PacketLocalSmooth d a u)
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

  obtain ⟨u', huSmooth, huPeriod, hugu⟩ := exists_packet_local_extension c R₀ ha hu hup hηs hηann
  have hu' : ContDiff ℝ 3 u' := huSmooth.of_le (by simp)
  have hup' := cell_period_of_latticePeriodic_full c R₀ huPeriod
  have hH (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a)
      (hz : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η) :
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u' y) x =
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ
    filter_upwards [hugu x hz hx.2.le] with y hy
    rw [hy]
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
      (hz : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η) (hx : r x = 0) :
      ∀ᶠ y in 𝓝 x, r y = 0 → u' y = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r y) ᵥ* A y‖ ≤ ε ∧ ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u' y‖ ≤ G := by
    have hxT := hTmem x hz
    have hb := OAI.Analysis.PDE.Green.physical_extension_local_boundary_data a R hReq hRnonpos hTann e A u ε G
      hboundary hxT hx
    have hraw : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0 := (hRnonpos _ hxT _).mp hx.le
    have hg := eventually_eventually_nhds.mpr (hugu x hz hraw)
    filter_upwards [hb, hg] with y hy hgy hyr
    change u' =ᶠ[𝓝 y] u at hgy
    rw [hgy.eq_of_nhds, OAI.Analysis.PDE.Green.quaternionGradient_congr_nhds e hgy]
    exact hy hyr
  have hreg (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : r x = 0) :
      fderiv ℝ r x ≠ 0 ∨ (fun y => η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 y)) =ᶠ[𝓝 x] (fun _ => 0) :=
    OAI.Analysis.PDE.Green.fullPhysical_extension_regular_or_test_zero (hR.of_le (by norm_num)) (Subset.refl T) hRreg x hx
  have hcommon' (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : r x = 0) :
      ((∀ᶠ y in 𝓝 x, r y = 0 → u' y = 0) ∧
        ∃ w : Fin (d + 2) → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 y)) =ᶠ[𝓝 x] (fun _ => 0) := by
    by_cases hz : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η
    · have hxT := hTmem x hz
      refine Or.inl ⟨(hboundary' x hz hx).mono (fun y hy hy0 => (hy hy0).1), ?_⟩
      apply OAI.Analysis.PDE.Green.physical_extension_common_kernel a R hReq hRnonpos e B hxT hx
      exact hcommon x (hTann _ hxT)
        ((OAI.Analysis.PDE.Green.physical_extension_boundary_germ a R hReq hRnonpos hxT hx).eq_of_nhds.symm.trans hx)
    · exact Or.inr (OAI.Analysis.PDE.Green.time_test_zero_off_tsupport hz)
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
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u' (fun x => η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x))) := by
    apply physical_lattice_secondGreen_faces c R₀ L R η hLs hbound _ u' _ hup'
    intro p q j x
    rw [hAp j x]
  have hfaceC := physical_lattice_cofactor_faces c R₀ L R η hLs hbound e B u' hBp hup'
  have hweak := combined_fiber_energy_lattice_weak_bound e he c (physicalCellLatticeMap c R₀) lo hi
    (OAI.Analysis.PDE.Green.physicalTimeBoxLower_le_upper c hL.le) hA hAh hdiv' hr hB hu' hη hηpos
    (fun x _ hx => hreg x hx) hcommon' hlam
    (fun x hx hz => hApos x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => by
      rw [hH x (hactive x hx (subset_tsupport η hz)) (subset_tsupport η hz)]
      exact hDpos x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => by
      rw [hH x (hactive x hx (subset_tsupport η hz)) (subset_tsupport η hz)]
      exact hequation x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => hann x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => hBdet x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz t ht => OAI.Analysis.PDE.Green.spatial_hessian_segment_posSemidef e
      (hB.of_le (by norm_num)) (hu'.of_le (by norm_num)) x
      (hBpos x (hactive x hx (OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz)))
      (by
        rw [hH x (hactive x hx (OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz)) (OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz)]
        exact (hDpos x (hactive x hx (OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz))).posSemidef) ht)
    hε hG hW
    (fun x _ hx => by
      by_cases hz : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η
      · have hxT := hTmem x hz
        exact Or.inl ⟨OAI.Analysis.PDE.Green.fullPhysical_extension_regular (hR.of_le (by norm_num))
          (hRreg _ hxT _ hx), hboundary' x hz hx⟩
      · exact Or.inr (OAI.Analysis.PDE.Green.time_test_zero_off_tsupport hz))
    hfaceA hfaceC
  have heq := physicalLatticeTimeBox_weak_energy_eq c b R₀ L a ha η
    (fun z hz => ⟨(hηann z hz).1.le, (hηann z hz).2.le⟩)
    (fun z hz j => ⟨(hLs z hz j).1.le, (hLs z hz j).2.le⟩) R
    (fun z hz q => hRneg _ (mem_image_of_mem OAI.Analysis.PDE.Green.energyComplexTime hz) q) e lam A B u'
  change (∫ z, Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam
    (euclideanLatticeCell c (physicalCellLatticeMap c R₀) lo hi ∩ {x | r x < 0}) A B u' z) ≤
      |(physicalCellLatticeMap c R₀).toLinearEquiv.toLinearMap.det| *
        ((d + 2 : ℕ) * ε * G * (OAI.Analysis.PDE.Green.physicalCutoffConstant b * ∫ z, ‖η z‖)) at hweak
  rw [heq] at hweak
  have henergy :
      (fun z => Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam
        (physicalLatticeEnergyCell R₀ a) A B u' z) =
      (fun z => Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam
        (physicalLatticeEnergyCell R₀ a) A B u z) := by
    funext z
    by_cases hz : Laplacian.laplacian η z = 0
    · simp only [hz, zero_mul]
    · refine congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) rfl ?_
      apply physicalLatticeEnergy_congr_germs R₀ a ha e lam A B z
        (hηann z (OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz)).1.le
      intro y hy
      exact hugu _ (by simpa only [OAI.Analysis.PDE.Green.timeProjection_fiberEmbedding] using OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz) hy
  rw [henergy] at hweak
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hηpos _), mul_assoc] using hweak

end OAI.Analysis.PDE.Concentration
end
end WrapFile0718

noncomputable section WrapFile0719
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_combined_energy_local_weak_bound {d m k : ℕ} {ι : Type*} [Fintype ι]
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv d j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    {lam : ℝ} (hlam : 0 < lam) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hu : PacketLocalSmooth d a u)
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
  have hw := physical_lattice_combined_energy_local_weak_bound c b R OAI.Analysis.Calculus.Quaternion.threeSlots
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
end WrapFile0719

noncomputable section WrapFile0709
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem actual_packet_energy_comparison_local {n m : ℕ} {ι : Type*} [Fintype ι]
    (c : (Fin (n + 3) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (lam : ℝ) (hlam : 0 < lam) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (ht' : ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ < 4)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ} (hu : PacketLocalSmooth (n + 1) a u)
    (huperiod : ∀ (j : Fin (n + 2)) x, u (x + physicalCellPeriod c R j) = u x)
    (huz : ∀ y, spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0 →
      u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) = 0)
    (hu0 : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)), u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) ≤ 0)
    (hpos : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y =>
        lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) y +
          u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y)).PosSemidef)
    (heq : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y =>
        lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) y +
          u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y) =
            lam * (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) :
    let X₀ := ∫ y in (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      (-u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) *
        (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re
    let F := OAI.Analysis.PDE.Green.setFiberCombinedEnergy OAI.Analysis.Calculus.Quaternion.threeSlots lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground (n + 1) x) u z
    0 ≤ F ∧ ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ F ∧ F ≤ X₀ := by

  obtain ⟨g, hg, hgp, hgu⟩ := exists_packet_local_extension c R ha hu huperiod
    (isCompact_singleton (x := z)) (fun w hw => by
      obtain rfl := Set.mem_singleton_iff.mp hw
      exact ⟨ht, ht'⟩)
  have hraw (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3) :
      OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) =
        spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y := by
    simp only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
      Function.comp_apply]
  have hsame (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
      g =ᶠ[𝓝 (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)] u :=
    hgu _ (by simp only [OAI.Analysis.PDE.Green.timeProjection_fiberEmbedding, Set.mem_singleton_iff]) (by rwa [hraw])
  have hinside (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : y ∈ spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)) :
      spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 := by
    rw [← hraw]
    apply (physicalLatticeEnergyCell_fiber_defining_neg R a z _).le
    rwa [physicalLatticeEnergyCell_fiber]
  have hH (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w =>
        lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w +
          g (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w)) y =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w =>
        lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w +
          u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w)) y := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ
    have hc : Continuous (fun w => OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w) :=
      (OAI.Analysis.PDE.Green.continuous_fiberEmbedding _ _).comp (continuous_const.prodMk continuous_id)
    filter_upwards [(hsame y hy).comp_tendsto hc.continuousAt] with w hw
    exact congrArg (fun t : ℝ => lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + t) hw
  have hb := actual_packet_energy_comparison R h a hh ha κ cR cI v lam hlam z ht.le ht'.le
    (hg.of_le (by simp))
    (physicalCellPeriod_to_fiberPeriod c R (cell_period_of_latticePeriodic_full c R hgp) z)
    (fun y hy => (hsame y hy.le).eq_of_nhds.trans (huz y hy))
    (fun y hy => by rw [(hsame y (hinside y hy)).eq_of_nhds]; exact hu0 y hy)
    (fun y hy => by rw [hH y (hinside y hy)]; exact hpos y hy)
    (fun y hy => by rw [hH y (hinside y hy)]; exact heq y hy)
  dsimp only at hb ⊢
  have hF := packetCombinedEnergy_congr_germs R h a ha κ cR cI v OAI.Analysis.Calculus.Quaternion.threeSlots lam z ht.le
    (fun y hy => hsame y (by rwa [← hraw]))
  rw [hF] at hb
  have hX :
      (∫ y in spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z),
        (-g (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) *
          (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) =
      (∫ y in spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z),
        (-u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) *
          (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) := by
    apply setIntegral_congr_fun (by
      rw [physicalPacketSplit_latticeCell]
      exact ((isCompact_closedPhysicalSpatialCell R).measurableSet.prod
        (OAI.Analysis.PDE.Green.isOpen_physical_fiber a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht.le).measurableSet).preimage
          (physicalPacketSplit (n + 1)).measurable)
    intro y hy
    exact congrArg (fun t : ℝ => -t *
      (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re)
      (hsame y (hinside y hy)).eq_of_nhds
  rw [hX] at hb
  exact hb

end OAI.Analysis.PDE.Concentration
end
end WrapFile0709

noncomputable section WrapFile0760
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open Laplacian InnerProductSpace Set
open scoped ContDiff Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem corrected_local_energy_superharmonic {a : ℝ} {F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ}
    (hF : ContDiffOn ℝ ∞ F (physicalEnergyAnnulus a)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hweak : ∀ η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ physicalEnergyAnnulus a → (∀ z, 0 ≤ η z) →
      (∫ z, Δ η z * F z) ≤ δ * ∫ z, η z)
    (hn : ∀ z ∈ physicalEnergyAnnulus a, 0 ≤ F z)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : z ∈ physicalEnergyAnnulus a) :
    0 ≤ F z + (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ^ 2) ∧
    Δ ((fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 => F y + (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime y‖ ^ 2)) :
      OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ) z ≤ 0 := by
  have he (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
      16 - ‖OAI.Analysis.PDE.Green.energyComplexTime y‖ ^ 2 = coordinateCylinderCorrection (0, 1) (0, 2) y := by
    rw [energyComplexTime_norm_sq]
    unfold coordinateCylinderCorrection
    ring
  simp_rw [he]
  apply corrected_energy_of_weak_bound (0, 1) (0, 2) (isOpen_physicalEnergyAnnulus a)
    (hF.of_le (by simp)) hδ hweak hz (hn z hz)
  rw [← energyComplexTime_norm_sq]
  have hnorm := norm_nonneg (OAI.Analysis.PDE.Green.energyComplexTime z)
  have hbound := hz.2
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_local_energy_cylinder_constant : ∃ C : ℝ, 0 < C ∧
    ∀ a : ℝ, 0 < a → 4 * a ≤ 1 →
    ∀ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ, ContDiffOn ℝ ∞ F (physicalEnergyAnnulus a) →
    ∀ δ : ℝ, 0 ≤ δ →
    (∀ η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ physicalEnergyAnnulus a → (∀ z, 0 ≤ η z) →
      (∫ z, Δ η z * F z) ≤ δ * ∫ z, η z) →
    (∀ z ∈ physicalEnergyAnnulus a, 0 ≤ F z) → ∀ θ : ℝ,
    (∫ t in (1 : ℝ)..2, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      F (cylinderEnergyEquiv (cylinderPoint t (2 * a) φ))) ≤
      C * (1 + |Real.log (2 * a)|) ^ 3 *
        (F (cylinderEnergyEquiv (cylinderPoint 0 (4 * a) θ)) + 4 * δ) := by
  obtain ⟨C, hC, hcylinder⟩ := exists_source_cylinder_concentration_constant
  refine ⟨C, hC, ?_⟩
  intro a ha ha4 F hF δ hδ hweak hn θ
  let G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ := fun z => F z + (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ^ 2)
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
    exact (corrected_local_energy_superharmonic hF hδ hweak hn _ (hmem hx)).2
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
end
end WrapFile0760

noncomputable section WrapFile0765
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_energy_nonneg_of_equation_local {n m : ℕ} {ι : Type*} [Fintype ι]
    (c : (Fin (n + 3) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ}
    (hu : PacketLocalSmooth (n + 1) a u)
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
  apply (actual_packet_energy_comparison_local c R h a hh ha κ cR cI v lam hlam z hz.1 hz.2 hu hup ?_
    (fun y hy => hu0 _ (hd y hy)) ?_ ?_).1
  · intro y hy
    apply huz
    · simpa only [OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using And.intro hz.1 hz.2
    · simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
        Function.comp_apply] using hy
  · intro y hy
    rw [packetPotential_spatial_hessian_at lam z y
      ((hu.contDiffAt (hd y hy).1 (hd y hy).2.le).of_le (by simp))
      (physicalNullHeight_ne_zero_on_domain ha (hd y hy))]
    exact (hDpos _ (hd y hy)).posSemidef
  · intro y hy
    rw [packetPotential_spatial_hessian_at lam z y
      ((hu.contDiffAt (hd y hy).1 (hd y hy).2.le).of_le (by simp))
      (physicalNullHeight_ne_zero_on_domain ha (hd y hy))]
    exact hequation _ (hd y hy)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_actual_packet_local_energy_cylinder_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (n m k : ℕ) (ι : Type) [Fintype ι]
      (c : (Fin (n + 3) × Fin 3) ≃ Fin (m + 1))
      (b : (Fin (n + 2) × Fin 3) ≃ Fin (k + 1))
      (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)) (h a : ℝ),
    0 < h → 0 < a → 4 * a ≤ 1 →
    ∀ (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ),
    (∀ i j, ∃ l : ℤ, inner ℝ (packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ) * (2 * Real.pi) / 100) →
    ∀ (lam : ℝ), 0 < lam → ∀ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ, PacketLocalSmooth (n + 1) a u →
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
  obtain ⟨C, hC, hc⟩ := exists_local_energy_cylinder_constant
  refine ⟨C, hC, ?_⟩
  intro n m k ι inst c b R h a hh ha ha4 κ cR cI v hfreq lam hlam u hu hup hu0 hD hPDE
    ε G hε hG hboundary θ
  apply hc a ha ha4 (packetEnergy R h a κ cR cI v lam u)
    (contDiffOn_packetCombinedEnergy_local c R h a hh ha κ cR cI v OAI.Analysis.Calculus.Quaternion.threeSlots lam hu hup)
    (packetPropagationError c b R ε G) (packetPropagationError_nonneg c b R hε hG) ?_ ?_ θ
  · intro η hη hηs hs hp
    have hw := packet_combined_energy_local_weak_bound c b R h a hh ha κ cR cI v hfreq hlam
      hu hup hD hPDE hε hG hboundary (hη.of_le (by simp)) hηs hp hs
    simpa only [packetEnergy, packetPropagationError, mul_assoc] using hw
  · intro z hz
    exact packet_energy_nonneg_of_equation_local c R h a hh ha κ cR cI v hlam
      hu hup hu0 (fun x ht hr => (hboundary x ht hr).1) hD hPDE z hz

end OAI.Analysis.PDE.Concentration
end
end WrapFile0765

noncomputable section WrapFile0766
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetFullCoordinates (n : ℕ) : (Fin (n + 3) × Fin 3) ≃ Fin ((3 * n + 8) + 1) :=
  finProdFinEquiv.trans (finCongr (by omega))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetSpatialCoordinates (n : ℕ) : (Fin (n + 2) × Fin 3) ≃ Fin ((3 * n + 5) + 1) :=
  finProdFinEquiv.trans (finCongr (by omega))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure PhysicalPacketSolution {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ) (lam : ℝ) where
  u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ
  smooth : PacketLocalSmooth (n + 1) a u
  periodic : ∀ (j : Fin (n + 2)) x,
    u (x + physicalCellPeriod (packetFullCoordinates n) R j) = u x
  nonpositive : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a, u x ≤ 0
  boundary : ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ ∧
    ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ < 4) → OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a x = 0 → u x = 0
  admissible : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
    (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
      (fun y => lam * physicalBackground (n + 1) y + u y) x).submatrix Fin.succ Fin.succ)).PosDef
  equation : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
    OAI.OLinearAlgebra.Moore.mooreDet (n + 2) ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
      (fun y => lam * physicalBackground (n + 1) y + u y) x).submatrix Fin.succ Fin.succ) =
        lam * (physicalLatticeCurrent R h a κ cR cI v x 0 0).re

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ} {lam : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberEmbedding_mem_propagationDomain {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hz : z ∈ physicalEnergyAnnulus a) {y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3}
    (hy : spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a := by
  constructor
  · simpa only [OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using And.intro hz.1 hz.2
  · simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
      Function.comp_apply] using hy

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PhysicalPacketSolution.fiber_nonpositive
    (S : PhysicalPacketSolution R h a κ cR cI v lam)
    {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} (hz : z ∈ physicalEnergyAnnulus a)
    {y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3}
    (hy : spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
    S.u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) ≤ 0 := by
  rcases hy.lt_or_eq with hy | hy
  · exact S.nonpositive _ (fiberEmbedding_mem_propagationDomain hz hy)
  · rw [S.boundary _ (by simpa only [OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using And.intro hz.1 hz.2)
      (by simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
        Function.comp_apply] using hy)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PhysicalPacketSolution.fiber_boundary
    (S : PhysicalPacketSolution R h a κ cR cI v lam)
    {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} (hz : z ∈ physicalEnergyAnnulus a)
    {y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3}
    (hy : spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0) :
    S.u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) = 0 :=
  S.boundary _ (by simpa only [OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using And.intro hz.1 hz.2)
    (by simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
      Function.comp_apply] using hy)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PhysicalPacketSolution.fiber_admissible
    (S : PhysicalPacketSolution R h a κ cR cI v lam) (ha : 0 < a)
    {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} (hz : z ∈ physicalEnergyAnnulus a)
    {y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3}
    (hy : spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w =>
      lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w +
        S.u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w)) y)).PosDef := by
  have hd := fiberEmbedding_mem_propagationDomain hz hy
  rw [packetPotential_spatial_hessian_at lam z y
    ((S.smooth.contDiffAt hd.1 hd.2.le).of_le (by simp))
    (physicalNullHeight_ne_zero_on_domain ha hd)]
  exact S.admissible _ hd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PhysicalPacketSolution.fiber_equation
    (S : PhysicalPacketSolution R h a κ cR cI v lam) (ha : 0 < a)
    {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} (hz : z ∈ physicalEnergyAnnulus a)
    {y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3}
    (hy : spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w =>
      lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w +
        S.u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w)) y) =
          lam * (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re := by
  have hd := fiberEmbedding_mem_propagationDomain hz hy
  rw [packetPotential_spatial_hessian_at lam z y
    ((S.smooth.contDiffAt hd.1 hd.2.le).of_le (by simp))
    (physicalNullHeight_ne_zero_on_domain ha hd)]
  exact S.equation _ hd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PhysicalPacketSolution.fiber_periodic
    (S : PhysicalPacketSolution R h a κ cR cI v lam) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit (n + 1)) (packetSpatialBasis R)
      (fun y => S.u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) :=
  latticePeriodic_fiber_of_cell_period (packetFullCoordinates n) R S.periodic z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PhysicalPacketSolution.fiber_smooth
    (S : PhysicalPacketSolution R h a κ cR cI v lam) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz : z ∈ physicalEnergyAnnulus a) :
    ContDiffOn ℝ ∞ (fun y => S.u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
      {y | spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0} := by
  intro y hy
  have ht : a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)).1‖ ∧
      ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)).1‖ < 4 := by
    simpa only [OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using And.intro hz.1 hz.2
  have hr : OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) ≤ 0 := by
    simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
      Function.comp_apply] using
      (show spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 from hy)
  exact ((S.smooth.contDiffAt ht hr).comp y
    ((OAI.Analysis.PDE.Green.contDiff_fiberEmbedding (n + 2) 3 ∞).comp
      (contDiff_const.prodMk contDiff_id)).contDiffAt).contDiffWithinAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PhysicalPacketSolution.fiber_smooth_interior
    (S : PhysicalPacketSolution R h a κ cR cI v lam) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz : z ∈ physicalEnergyAnnulus a) :
    ContDiffOn ℝ ∞ (fun y => S.u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
      {y | spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0} :=
  (S.fiber_smooth z hz).mono (fun y hy =>
    show spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 from
      (show spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 from hy).le)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PhysicalPacketSolution.energy_comparison
    (S : PhysicalPacketSolution R h a κ cR cI v lam)
    (hh : 0 < h) (ha : 0 < a) (hlam : 0 < lam)
    {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} (hz : z ∈ physicalEnergyAnnulus a) :
    let X₀ := ∫ y in (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      (-S.u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) *
        (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re
    0 ≤ packetEnergy R h a κ cR cI v lam S.u z ∧
      ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ packetEnergy R h a κ cR cI v lam S.u z ∧
      packetEnergy R h a κ cR cI v lam S.u z ≤ X₀ := by
  have hi (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z))) :
      spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 := by
    have hn := physicalLatticeEnergyCell_fiber_defining_neg R a z
      (y := y) (by rwa [physicalLatticeEnergyCell_fiber])
    simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
      Function.comp_apply] using hn
  exact actual_packet_energy_comparison_local (packetFullCoordinates n) R h a hh ha κ cR cI v
    lam hlam z hz.1 hz.2 S.smooth S.periodic
    (fun y hy => S.fiber_boundary hz hy)
    (fun y hy => S.fiber_nonpositive hz (hi y hy).le)
    (fun y hy => (S.fiber_admissible ha hz (hi y hy)).posSemidef)
    (fun y hy => S.fiber_equation ha hz (hi y hy))

end OAI.Analysis.PDE.Concentration
end
end WrapFile0766

noncomputable section WrapFile0895
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise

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
theorem exists_packet_fixed_data_exact {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    (lam : ℝ) (hlam : 0 < lam) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (ht' : ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4) :
    ∃ D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots
        (OAI.Analysis.PDE.Concentration.physicalSpatialSplit (n + 1)) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R),
      (∀ y, D.defining y < 0 ↔ OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) ∧
      (∀ y, D.defining y ≤ 0 ↔ OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) ∧
      (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 →
        D.defining =ᶠ[𝓝 y] OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) ∧
        D.background =ᶠ[𝓝 y] (fun w => lam * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w) ∧
        D.density y = lam * (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v
          (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) ∧
      D.background = (fun y => lam * OAI.Analysis.PDE.Concentration.extendedPhysicalBackground (n + 1) a ha
        (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) ∧
      D.density = (fun y => lam * (OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent R h a ha κ cR cI v
        (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) := by
  let emb := fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 => OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y
  have hemb : ContDiff ℝ ∞ emb :=
    (OAI.Analysis.PDE.Green.contDiff_fiberEmbedding (n + 2) 3 ∞).comp (contDiff_const.prodMk contDiff_id)
  let B := fun y => lam * OAI.Analysis.PDE.Concentration.extendedPhysicalBackground (n + 1) a ha (emb y)
  let F := fun y => lam * (OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent R h a ha κ cR cI v (emb y) 0 0).re
  have hB : ContDiff ℝ ∞ B :=
    contDiff_const.mul ((OAI.Analysis.PDE.Concentration.contDiff_extendedPhysicalBackground (n + 1) a ha).comp hemb)
  have hF : ContDiff ℝ ∞ F := by
    have hA : ContDiff ℝ ∞ (fun y =>
        (OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent R h a ha κ cR cI v (emb y) :
          Fin (n + 3) → Fin (n + 3) → Quaternion ℝ)) :=
      (OAI.Analysis.PDE.Concentration.contDiff_extendedPhysicalLatticeCurrent R h a hh ha κ cR cI v).comp hemb
    exact contDiff_const.mul ((OAI.Analysis.PDE.Green.contDiff_quaternion_real ∞).comp
      ((contDiff_apply_apply ℝ 0 0).comp hA))
  have hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.PDE.Concentration.physicalSpatialSplit (n + 1)) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R) B := by
    apply OAI.Analysis.PDE.Concentration.latticePeriodic_fiber_of_cell_period (OAI.Analysis.PDE.Concentration.packetFullCoordinates n) R
      (u := fun x => lam * OAI.Analysis.PDE.Concentration.extendedPhysicalBackground (n + 1) a ha x) (z := z)
    intro j x
    rw [OAI.Analysis.PDE.Concentration.extendedPhysicalBackground_cellPeriod (OAI.Analysis.PDE.Concentration.packetFullCoordinates n) R a ha j x]
  have hFp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.PDE.Concentration.physicalSpatialSplit (n + 1)) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R) F := by
    apply OAI.Analysis.PDE.Concentration.latticePeriodic_fiber_of_cell_period (OAI.Analysis.PDE.Concentration.packetFullCoordinates n) R
      (u := fun x => lam * (OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent R h a ha κ cR cI v x 0 0).re) (z := z)
    intro j x
    rw [OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent_cellPeriod (OAI.Analysis.PDE.Concentration.packetFullCoordinates n) R h a ha κ cR cI v j
      (fun i => hfreq i j) x]
  have hfields (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
      B =ᶠ[𝓝 y] (fun w => lam * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w) ∧
      F y = lam * (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v (emb y) 0 0).re := by
    have htime : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) (emb y)).1‖ := by
      simpa only [emb, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using ht
    have hdom : OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a (emb y) ≤ 0 := by
      simpa only [emb, OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber,
        OAI.Analysis.PDE.Concentration.spatialDefiningFunction, Function.comp_apply] using hy
    obtain ⟨hA, hBg⟩ := OAI.Analysis.PDE.Concentration.extendedPhysical_fields_eq_near R h a ha κ cR cI v (emb y) htime hdom
    constructor
    · have hg := hBg.comp_tendsto hemb.continuous.continuousAt
      filter_upwards [hg] with w hw
      dsimp only [Function.comp_apply] at hw
      dsimp only [B]
      rw [hw]
      exact congrArg (fun q : ℝ => lam * q) (OAI.Analysis.PDE.Concentration.physicalBackground_fiber (n + 1) z w)
    · exact congrArg (fun A : Matrix (Fin (n + 3)) (Fin (n + 3)) (Quaternion ℝ) => lam * (A 0 0).re)
        hA.eq_of_nhds
  have hFpos (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) : 0 < F y := by
    rw [(hfields y hy).2]
    apply mul_pos hlam
    apply OAI.Analysis.PDE.Concentration.physicalLatticeCurrent_time_pos R h a hh ha.ne' κ cR cI v
    · rw [OAI.Analysis.PDE.Concentration.physicalToNullCurrentPoint_fiber_imaginary]
      exact (OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht
        (hy.trans (show (0 : ℝ) ≤ 1 by norm_num))).1
    · rw [OAI.Analysis.PDE.Concentration.physicalToNullCurrentPoint_fiber_imaginary]
      exact hy
  obtain ⟨r, hr, hrp, hrg, hrn, hrl, hrr, hrpos⟩ :=
    exists_physical_dirichlet_geometry a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht ht' (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)
  let D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Concentration.physicalSpatialSplit (n + 1)) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R) := {
    dimension := by omega
    defining := r
    background := B
    density := F
    transverse := {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z) q ≤ 0}
    compact := OAI.Analysis.Calculus.Current.isCompact_physical_fiber_sublevel a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht 0 (by norm_num)
    bounded := fun x hx => by
      simpa only [OAI.Analysis.PDE.Concentration.physicalSpatialSplit_snd, OAI.Analysis.PDE.Concentration.spatialDefiningFunction, Function.comp_apply,
        Set.mem_ofPred_eq] using (hrl x).mp hx
    defining_smooth := hr
    background_smooth := hB
    density_smooth := hF
    defining_periodic := hrp
    background_periodic := hBp
    density_periodic := hFp
    regular := hrr
    defining_positive := hrpos
    background_nonnegative := fun y hy => by
      obtain ⟨w, hw⟩ := OAI.Analysis.PDE.Concentration.extendedPhysicalBackground_fiber_rank_one a ha lam hlam.le z ht y ((hrl y).mp hy)
      change (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B y)).PosSemidef
      rw [hw]
      exact OAI.OLinearAlgebra.Moore.complexify_outer_posSemidef w
    background_degenerate := fun y hy => by
      obtain ⟨w, hw⟩ := OAI.Analysis.PDE.Concentration.extendedPhysicalBackground_fiber_rank_one a ha lam hlam.le z ht y ((hrl y).mp hy)
      change OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B y) = 0
      rw [hw]
      exact OAI.OLinearAlgebra.Moore.mooreDet_outer_zero n w
    density_positive := fun y hy => hFpos y ((hrl y).mp hy) }
  exact ⟨D, hrn, hrl, (fun y hy => ⟨hrg y hy, hfields y hy⟩), rfl, rfl⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_packet_fixed_data {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    (lam : ℝ) (hlam : 0 < lam) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (ht' : ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4) :
    ∃ D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots
        (OAI.Analysis.PDE.Concentration.physicalSpatialSplit (n + 1)) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R),
      (∀ y, D.defining y < 0 ↔ OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) ∧
      (∀ y, D.defining y ≤ 0 ↔ OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) ∧
      (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 →
        D.defining =ᶠ[𝓝 y] OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) ∧
        D.background =ᶠ[𝓝 y] (fun w => lam * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w) ∧
        D.density y = lam * (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v
          (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) := by
  obtain ⟨D,hn,hl,hg,_,_⟩ := exists_packet_fixed_data_exact R h a hh ha κ cR cI v hfreq lam hlam z ht ht'
  exact ⟨D,hn,hl,hg⟩

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0895

noncomputable section WrapFile0896
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff Matrix.Norms.Elementwise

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
def packetPaddedEmbedding (n : ℕ) (p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 := OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 p.1 (dropFourth (n + 2) p.2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_packetPaddedEmbedding (n : ℕ) : ContDiff ℝ ∞ (packetPaddedEmbedding n) :=
  (OAI.Analysis.PDE.Green.contDiff_fiberEmbedding (n + 2) 3 ∞).comp
    (contDiff_fst.prodMk ((dropFourth (n + 2)).contDiff.comp contDiff_snd))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetPaddedBackground (n : ℕ) (a : ℝ) (ha : 0 < a) (lam : ℝ)
    (p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) : ℝ :=
  lam * OAI.Analysis.PDE.Concentration.extendedPhysicalBackground (n + 1) a ha (packetPaddedEmbedding n p)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetPaddedSource {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ) (lam : ℝ)
    (p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) : ℝ :=
  lam * (OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent R h a ha κ cR cI v (packetPaddedEmbedding n p) 0 0).re

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_packetPaddedBackground (n : ℕ) (a : ℝ) (ha : 0 < a) (lam : ℝ) :
    ContDiff ℝ ∞ (packetPaddedBackground n a ha lam) :=
  contDiff_const.mul ((OAI.Analysis.PDE.Concentration.contDiff_extendedPhysicalBackground (n + 1) a ha).comp
    (contDiff_packetPaddedEmbedding n))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_packetPaddedSource {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ) (lam : ℝ) :
    ContDiff ℝ ∞ (packetPaddedSource R h a ha κ cR cI v lam) := by
  have hA : ContDiff ℝ ∞ (fun p =>
      (OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent R h a ha κ cR cI v (packetPaddedEmbedding n p) :
        Fin (n + 3) → Fin (n + 3) → Quaternion ℝ)) :=
    (OAI.Analysis.PDE.Concentration.contDiff_extendedPhysicalLatticeCurrent R h a hh ha κ cR cI v).comp
      (contDiff_packetPaddedEmbedding n)
  exact contDiff_const.mul ((OAI.Analysis.PDE.Green.contDiff_quaternion_real ∞).comp
    ((contDiff_apply_apply ℝ 0 0).comp hA))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetPaddedBackground_periodic {n : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (a : ℝ) (ha : 0 < a) (lam : ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (fun x => packetPaddedBackground n a ha lam (z,x)) := by
  apply latticePeriodic_dropFourth (OAI.Analysis.PDE.Concentration.physicalSpatialSplit (n + 1)) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)
    (f := fun y => lam * OAI.Analysis.PDE.Concentration.extendedPhysicalBackground (n + 1) a ha (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
  apply OAI.Analysis.PDE.Concentration.latticePeriodic_fiber_of_cell_period (OAI.Analysis.PDE.Concentration.packetFullCoordinates n) R
    (u := fun x => lam * OAI.Analysis.PDE.Concentration.extendedPhysicalBackground (n + 1) a ha x) (z := z)
  intro j x
  rw [OAI.Analysis.PDE.Concentration.extendedPhysicalBackground_cellPeriod (OAI.Analysis.PDE.Concentration.packetFullCoordinates n) R a ha j x]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetPaddedSource_periodic {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    (lam : ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (fun x => packetPaddedSource R h a ha κ cR cI v lam (z,x)) := by
  apply latticePeriodic_dropFourth (OAI.Analysis.PDE.Concentration.physicalSpatialSplit (n + 1)) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)
    (f := fun y => lam * (OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent R h a ha κ cR cI v
      (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re)
  apply OAI.Analysis.PDE.Concentration.latticePeriodic_fiber_of_cell_period (OAI.Analysis.PDE.Concentration.packetFullCoordinates n) R
    (u := fun x => lam * (OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent R h a ha κ cR cI v x 0 0).re) (z := z)
  intro j x
  rw [OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent_cellPeriod (OAI.Analysis.PDE.Concentration.packetFullCoordinates n) R h a ha κ cR cI v j
    (fun i => hfreq i j) x]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetPaddedBackgroundHessian (n : ℕ) (a : ℝ) (ha : 0 < a) (lam : ℝ)
    (p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (fun x => packetPaddedBackground n a ha lam (p.1,x))) p.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_packetPaddedBackgroundHessian (n : ℕ) (a : ℝ) (ha : 0 < a) (lam : ℝ) :
    ContDiff ℝ ∞ (packetPaddedBackgroundHessian n a ha lam) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  exact contDiffAt_spatial_fderiv (contDiffAt_spatial_fderiv
    (contDiff_packetPaddedBackground n a ha lam).contDiffAt)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetPaddedBackgroundHessian_periodic {n : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (a : ℝ) (ha : 0 < a) (lam : ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (fun x => packetPaddedBackgroundHessian n a ha lam (z,x)) :=
  (packetPaddedBackground_periodic R a ha lam z).fderiv.fderiv

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0896

noncomputable section WrapFile0897
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_packet_data_extensions {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    (lam : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖)
    {T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hT : IsCompact T) :
    ∃ (B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →
        OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →L[ℝ] ℝ)
      (F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ),
      ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ F ∧
      (∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1))
        (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) (fun x => B (z,x))) ∧
      (∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1))
        (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) (fun x => F (z,x))) ∧
      ∀ z ∈ T, ∀ x, paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0 →
        B =ᶠ[𝓝 (z,x)] pullPhysicalCoefficient (n + 1) a z₀ (packetPaddedBackgroundHessian n a ha lam) ∧
        F =ᶠ[𝓝 (z,x)] pullPhysicalCoefficient (n + 1) a z₀ (packetPaddedSource R h a ha κ cR cI v lam) := by
  obtain ⟨B, hBs, hBp, hBe⟩ := exists_pullPhysicalCoefficient_extension (n + 1) a z₀ ha hz₀
    (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) hT
    (packetPaddedBackgroundHessian n a ha lam) (contDiff_packetPaddedBackgroundHessian n a ha lam)
    (packetPaddedBackgroundHessian_periodic R a ha lam)
  obtain ⟨F, hFs, hFp, hFe⟩ := exists_pullPhysicalCoefficient_extension (n + 1) a z₀ ha hz₀
    (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) hT
    (packetPaddedSource R h a ha κ cR cI v lam) (contDiff_packetPaddedSource R h a hh ha κ cR cI v lam)
    (packetPaddedSource_periodic R h a ha κ cR cI v hfreq lam)
  exact ⟨B,F,hBs,hFs,hBp,hFp,fun z hz x hx => ⟨hBe z hz x hx,hFe z hz x hx⟩⟩

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0897

noncomputable section WrapFile0988
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped Topology ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_packet_parameterJetFields {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    (lam : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖)
    {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ} (hr : Continuous r)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1))
      (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (hrl : ∀ x, r x ≤ 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    {U T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hU : IsOpen U) (hT : IsCompact T) (hUT : U ⊆ T)
    (hTreg : ∀ z ∈ T, a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) :
    ∃ C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U (paddedPhysicalSplit (n + 1))
        (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)),
      (∀ z ∈ U, ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian z) x =
        packetTransportJ (n + 1) a z₀ (z,x)) ∧
      (∀ z ∈ U, ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature z) x =
        packetTransportK (n + 1) a z₀ (z,x)) ∧
      (∀ z ∈ U, ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z) x =
        pullPhysicalCoefficient (n + 1) a z₀ (packetPaddedBackgroundHessian n a ha lam) (z,x)) ∧
      (∀ z ∈ U, ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z) x =
        pullPhysicalCoefficient (n + 1) a z₀ (packetPaddedSource R h a ha κ cR cI v lam) (z,x)) := by
  obtain ⟨J,K,hJ,hK,hJp,hKp,heJK⟩ := exists_packetTransport_extensions (n + 1) a z₀ ha hz₀
    (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) hT hTreg
  obtain ⟨B,F,hB,hF,hBp,hFp,heBF⟩ := exists_packet_data_extensions R h a hh ha κ cR cI v hfreq lam z₀ hz₀ hT
  have hcompact := OAI.Analysis.Calculus.Current.isCompact_physical_fiber_sublevel (d := n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) ha hz₀ 0 (by norm_num)
  have hbounded (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) (hx : r x ≤ 0) :
      (paddedPhysicalSplit (n + 1) x).2 ∈
        {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) q ≤ 0} := (hrl x).mp hx
  obtain ⟨C,hCJ,hCK,hCB,hCF⟩ := OAI.Analysis.PDE.Schauder.exists_parameterJetFields
    (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
    hcompact hr hrp hbounded hα hα1 hU J K B F hJ.contDiffOn hK.contDiffOn hB.contDiffOn hF.contDiffOn
    (fun z _ => hJp z) (fun z _ => hKp z) (fun z _ => hBp z) (fun z _ => hFp z)
  refine ⟨C,?_,?_,?_,?_⟩
  · intro z hz x
    exact (hCJ z hz x).trans (heJK z (hUT hz) x ((hrl x).mp x.property)).1.eq_of_nhds
  · intro z hz x
    exact (hCK z hz x).trans (heJK z (hUT hz) x ((hrl x).mp x.property)).2.eq_of_nhds
  · intro z hz x
    exact (hCB z hz x).trans (heBF z (hUT hz) x ((hrl x).mp x.property)).1.eq_of_nhds
  · intro z hz x
    exact (hCF z hz x).trans (heBF z (hUT hz) x ((hrl x).mp x.property)).2.eq_of_nhds

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0988
