import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part100
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part101
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part102

noncomputable section WrapFile0810
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Module Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped Topology ContDiff MatrixOrder ComplexOrder Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_solution_uniform_barrier (n : ℕ) (N K C : ℝ)
    (hN : 0 ≤ N) (hK : 0 ≤ K) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
      {ι : Type} [Fintype ι] (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
      (lam : ℝ), 0 < h → h ≤ 1 → h ≤ a → 0 ≤ lam →
      (∀ j, 0 < κ j) → (Fintype.card ι : ℝ) ≤ N / h ^ (n + 2) →
      (∀ j, κ j ≤ K / h) → (∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C) →
      (∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600) →
      ∀ S : PhysicalPacketSolution R h a κ cR cI v lam,
      ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
        (B / h ^ (5 * (n + 2))) * OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a x ≤ S.u x := by
  obtain ⟨D, hD, hd⟩ := physical_packet_density_crude_bound (n + 1) N K C hN hK hC
  obtain ⟨c, hc, hb⟩ := physical_uniform_solution_bound n
  let B := (D + 1) / c
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro R ι inst h a κ cR cI v lam hh hh1 hha hlam hκ hcount hfreq hcoeff hv S x hx
  have ha : 0 < a := hh.trans_le hha
  obtain ⟨z, y, hxy⟩ : ∃ z y, x = OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y := by
    refine ⟨(OAI.Analysis.PDE.Green.timeSpaceEquiv (n + 2) 3 x).1, (OAI.Analysis.PDE.Green.timeSpaceEquiv (n + 2) 3 x).2, ?_⟩
    rw [← OAI.Analysis.PDE.Green.timeSpaceEquiv_symm_apply, MeasurableEquiv.symm_apply_apply]
  subst x
  have hz : z ∈ physicalEnergyAnnulus a := by
    change a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ < 4
    simpa only [OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using hx.1
  have hy : spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 := by
    simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
      Function.comp_apply] using hx.2
  have hdensity (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hw : spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) w < 0) :
      (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w) 0 0).re ≤
        ((B / h ^ (5 * (n + 2))) * c) ^ (n + 1) := by
    have hdw := hd R h a κ cR cI v z w hh hh1 hha hz.1.le hκ hcount hfreq hcoeff hv hw.le
    have hp : 0 < h ^ (5 * (n + 2)) := pow_pos hh _
    have hp1 : h ^ (5 * (n + 2)) ≤ 1 := pow_le_one₀ hh.le hh1
    have he : B / h ^ (5 * (n + 2)) * c = (D + 1) / h ^ (5 * (n + 2)) := by
      dsimp only [B]
      field_simp
    rw [he]
    have hbase : 1 ≤ (D + 1) / h ^ (5 * (n + 2)) := (le_div_iff₀ hp).mpr (by linarith)
    have hpow : (D + 1) / h ^ (5 * (n + 2)) ≤
        ((D + 1) / h ^ (5 * (n + 2))) ^ (n + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hbase)
    exact hdw.trans ((div_le_div_of_nonneg_right (by linarith : D ≤ D + 1) hp.le).trans hpow)
  have hhbound := (hb a (OAI.Analysis.PDE.Green.energyComplexTime z) ha hz.1.le hz.2.le (packetSpatialBasis R)
    (fun w => S.u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w))
    (fun w => (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w) 0 0).re)
    (B / h ^ (5 * (n + 2))) lam (by dsimp [B]; positivity) hlam
    ((S.fiber_smooth_interior z hz).of_le (by simp)) (S.fiber_smooth z hz).continuousOn
    (S.fiber_periodic z) (fun w hw => S.fiber_boundary hz hw)
    (fun w hw => S.fiber_equation ha hz hw) hdensity y hy.le).1
  simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
    Function.comp_apply] using hhbound

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalized_packet_uniform_barrier {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hcap : ∀ η ∈ K, ‖gaussianVelocity η‖ ≤ 1 / 40) :
    ∃ B : ℝ, 0 < B ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ {ι : Type} [Fintype ι] (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
      (m : ι → Option (Fin (n + 1)) → ℤ) (lam : ℝ),
      0 < h → h ≤ 1 → h ≤ a → 0 ≤ lam → Function.Injective m → (∀ j, 0 < κ j) →
      (∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
        (m j i : ℝ) * (2 * Real.pi) / 100) →
      (∀ j, h • packetSpatialFrequency (κ j) (v j) ∈ K) →
      (∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) →
      ∀ S : PhysicalPacketSolution R h a κ cR cI v lam,
      ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
        (B / h ^ (5 * (n + 2))) * OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a x ≤ S.u x := by
  obtain ⟨N, hN, hcount⟩ := compact_angular_frequency_count hK
  obtain ⟨F, hF, hfreq⟩ := compact_packet_frequency_bound hK
  obtain ⟨B, hB, hb⟩ := packet_solution_uniform_barrier n N F 1 hN.le hF.le (by norm_num)
  refine ⟨B, hB, ?_⟩
  intro R hR ι inst h a κ cR cI v m lam hh hh1 hha hlam hinj hκ hm hf hnorm
  apply hb R h a κ cR cI v lam hh hh1 hha hlam hκ
  · apply (le_div_iff₀ (pow_pos hh (n + 2))).mpr
    exact hcount R hR h hh hh1 _ m hinj hf hm
  · intro j; exact hfreq (v j) hh (hκ j) (hf j)
  · exact packet_coefficient_le_one R κ cR cI v m hinj hm hnorm
  · intro j; exact packet_velocity_bound (v j) hh (hκ j) (hcap _ (hf j))

end OAI.Analysis.PDE.Concentration
end
end WrapFile0810

noncomputable section WrapFile0812
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Module Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped Topology ContDiff MatrixOrder ComplexOrder Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalized_packet_boundary_gradient {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hcap : ∀ η ∈ K, ‖gaussianVelocity η‖ ≤ 1 / 40) :
    ∃ G : ℝ, 0 < G ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ {ι : Type} [Fintype ι] (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
      (m : ι → Option (Fin (n + 1)) → ℤ) (lam : ℝ),
      0 < h → h ≤ 1 → h ≤ a → 0 ≤ lam → Function.Injective m → (∀ j, 0 < κ j) →
      (∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
        (m j i : ℝ) * (2 * Real.pi) / 100) →
      (∀ j, h • packetSpatialFrequency (κ j) (v j) ∈ K) →
      (∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) →
      ∀ S : PhysicalPacketSolution R h a κ cR cI v lam,
      ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ ∧
        ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ < 4) →
        OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a x = 0 →
        ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots S.u x‖ ≤ G / h ^ (5 * (n + 2) + 1) := by
  obtain ⟨B, hB, hb⟩ := normalized_packet_uniform_barrier hK hcap
  refine ⟨B * (40 * ((n : ℝ) + 2) ^ 2), by positivity, ?_⟩
  intro R hR ι inst h a κ cR cI v m lam hh hh1 hha hlam hinj hκ hm hf hnorm S x ht hr
  have hbar := hb R hR h a κ cR cI v m lam hh hh1 hha hlam hinj hκ hm hf hnorm S
  have hg := physical_boundary_gradient_of_local_barrier (hh.trans_le hha)
    (by positivity : 0 ≤ B / h ^ (5 * (n + 2)))
    (fun y hy hr => (S.smooth.contDiffAt hy hr).differentiableAt (by simp))
    (fun y hy => ⟨hbar y hy, S.nonpositive y hy⟩) S.boundary x ht hr
  calc
    _ ≤ (B / h ^ (5 * (n + 2))) * (40 * (((n + 1 : ℕ) : ℝ) + 1) ^ 2 / a) := hg
    _ ≤ (B / h ^ (5 * (n + 2))) * (40 * (((n + 1 : ℕ) : ℝ) + 1) ^ 2 / h) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) hh hha
    _ = _ := by simp only [Nat.cast_add, Nat.cast_one, pow_succ]; ring

end OAI.Analysis.PDE.Concentration
end
end WrapFile0812

noncomputable section WrapFile0814
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetFluxConstant (d : ℕ) : ℝ := 40 * ((d : ℝ) + 2) * ((d : ℝ) + 1) ^ 2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetErrorConstant (n : ℕ) (G C : ℝ) : ℝ :=
  ((n : ℝ) + 3) * packetFluxConstant (n + 1) * G *
    OAI.Analysis.PDE.Green.physicalCutoffConstant (packetSpatialCoordinates n) * C

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetErrorConstant_nonneg (n : ℕ) {G C : ℝ} (hG : 0 ≤ G) (hC : 0 ≤ C) :
    0 ≤ packetErrorConstant n G C := by
  unfold packetErrorConstant packetFluxConstant
  exact mul_nonneg (mul_nonneg (by positivity) (OAI.Analysis.PDE.Green.physicalCutoffConstant_nonneg _)) hC

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_propagation_error_absorb (n : ℕ)
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    {h L E G C : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hL : 1 ≤ L)
    (hE : 0 ≤ E) (hG : 0 ≤ G) (hC : 0 ≤ C)
    (hlower : volume.real (physicalSpatialCell R) * h ^ (n + 2) ≤ C * E) :
    packetPropagationError (packetFullCoordinates n) (packetSpatialCoordinates n) R
      (packetFluxConstant (n + 1) * h ^ (55 * (n + 2) + 1))
      (G / h ^ (5 * (n + 2) + 1)) ≤
    packetErrorConstant n G C *
      (h ^ 2 * L ^ ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) * E) := by
  let D := ((n : ℝ) + 3) * packetFluxConstant (n + 1) * G *
    OAI.Analysis.PDE.Green.physicalCutoffConstant (packetSpatialCoordinates n)
  have hD : 0 ≤ D := mul_nonneg (by dsimp [packetFluxConstant]; positivity)
    (OAI.Analysis.PDE.Green.physicalCutoffConstant_nonneg _)
  have he : packetPropagationError (packetFullCoordinates n) (packetSpatialCoordinates n) R
      (packetFluxConstant (n + 1) * h ^ (55 * (n + 2) + 1))
      (G / h ^ (5 * (n + 2) + 1)) =
      D * (volume.real (physicalSpatialCell R) * h ^ (50 * (n + 2))) := by
    unfold packetPropagationError
    rw [abs_det_physicalCellLatticeMap]
    rw [show 55 * (n + 2) + 1 = 50 * (n + 2) + (5 * (n + 2) + 1) by omega, pow_add]
    dsimp only [D]
    push_cast
    field_simp
    ring
  rw [he]
  have hb := input_regularization_absorb (n + 1) hh hh1 hL ENNReal.toReal_nonneg hE hC hlower
  have hpow : L ^ (n + 3) ≤
      L ^ ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hL
    push_cast
    have hp : 0 ≤ (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1) := by positivity
    linarith
  have hb' : volume.real (physicalSpatialCell R) * h ^ (50 * (n + 2)) ≤
      C * (h ^ 2 * L ^ ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) * E) :=
    hb.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (sq_nonneg h)) hE) hC)
  exact (mul_le_mul_of_nonneg_left hb' hD).trans_eq (by dsimp [D, packetErrorConstant]; ring)

end OAI.Analysis.PDE.Concentration
end
end WrapFile0814

noncomputable section WrapFile0805
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Module Matrix MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_input_energy_bound {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ (h L : ℝ), 0 < h → h ≤ 1 → 1 ≤ L → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ) (m : ι → Option (Fin (n + 1)) → ℤ),
      Function.Injective m → (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k)) (R (EuclideanSpace.single i 1)) =
        (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      (∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) →
      (∀ b < (1 : ℝ), ∃ y, b < ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) →
      ∀ (lam : ℝ), 0 < lam → ∀ S : PhysicalPacketSolution R h (h * L) κ cR cI v lam,
      ∀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3, z ∈ physicalEnergyAnnulus (h * L) → z (0, 0) = 0 →
      ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4 * (h * L) →
      packetEnergy R h (h * L) κ cR cI v lam S.u z ≤
        C * h ^ 2 * L ^ ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) *
          (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) := by
  obtain ⟨C, hC, hc⟩ := packet_input_Green_X0 hK hpos A hA
  refine ⟨C, hC, ?_⟩
  intro R hR h L hh hh1 hL ι inst κ cR cI v m hm hκ hfreq hKmem hsector hnorm hnorm'
    lam hlam S z hz hz0 hzt
  have ha : 0 < h * L := mul_pos hh (lt_of_lt_of_le zero_lt_one hL)
  apply (S.energy_comparison hh ha hlam hz).2.2.trans
  exact hc R hR h L hh hh1 hL κ cR cI v m hm hκ hfreq hKmem hsector hnorm hnorm'
    z hz0 hz.1.le hzt (packetSpatialBasis R) (fun y => S.u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
    lam hlam.le ((S.fiber_smooth_interior z hz).of_le (by simp))
    (S.fiber_smooth z hz).continuousOn (S.fiber_periodic z)
    (fun y hy => S.fiber_boundary hz hy)
    (fun y hy => S.fiber_nonpositive hz hy.le)
    (fun y hy => S.fiber_equation ha hz hy)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
set_option maxRecDepth 8000 in
theorem packet_output_energy_bound {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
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
      ∀ S : PhysicalPacketSolution R h (h * L) κ cR cI v (largeBackground (n + 1) h),
      ∀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3, z ∈ physicalEnergyAnnulus (h * L) →
      ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4 * (h * L) →
      c * h ^ 2 * L ^ (1 - (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        (gaussianDerivativeOrder (n + 1) : ℝ)) *
        (∫ y in physicalSpatialCell R,
          ‖packetBaseWave κ cR cI v (physicalNullTime (n + 1) (z (0, 0))) y‖ ^
            (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)))) ≤
      packetEnergy R h (h * L) κ cR cI v (largeBackground (n + 1) h) S.u z := by
  obtain ⟨c, h₀, L₀, hc, hh₀, hh₀1, hL₀, hb⟩ := packet_output_X0_normalized hK hpos hcap A hA
  let β : ℝ := ((n : ℝ) + 1) / ((n : ℝ) + 3)
  have hβ : 0 < β := by dsimp [β]; positivity
  refine ⟨β * c, h₀, L₀, mul_pos hβ hc, hh₀, hh₀1, hL₀, ?_⟩
  intro R hR h L hh hsmall hL ι inst κ cR cI v m hm hκ hfreq hKmem hsector hnorm S z hz hzt
  have hLp : 0 < L := by linarith
  have ha : 0 < h * L := mul_pos hh hLp
  have hout := hb R hR h L hh hsmall hL κ cR cI v m hm hκ hfreq hKmem hsector hnorm
    z hz.1.le hzt (fun y => S.u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
    ((S.fiber_smooth_interior z hz).of_le (by simp))
    (S.fiber_smooth z hz).continuousOn
    (fun y hy => S.fiber_nonpositive hz hy)
    (fun y hy => (S.fiber_admissible ha hz hy).posSemidef)
    (fun y hy => S.fiber_equation ha hz hy)
  have he := (S.energy_comparison hh ha (largeBackground_pos (n + 1) hh) hz).2.1
  have hhout := (mul_le_mul_of_nonneg_left hout hβ.le).trans he
  simpa only [mul_assoc, β] using hhout

end OAI.Analysis.PDE.Concentration
end
end WrapFile0805

noncomputable section WrapFile0807
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Matrix MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderEnergyPoint_time (t r θ : ℝ) :
    cylinderEnergyEquiv (cylinderPoint t r θ) (0, 0) = t := by
  simp [cylinderPoint, cylinderRadial, cylinderAxis, EuclideanSpace.basisFun_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderEnergyPoint_radius (t r θ : ℝ) (hr : 0 ≤ r) :
    ‖OAI.Analysis.PDE.Green.energyComplexTime (cylinderEnergyEquiv (cylinderPoint t r θ))‖ = r := by
  simp only [energyComplexTime_cylinderEnergyEquiv, cylinderComplexEquiv_point,
    Complex.norm_polarCoord_symm, abs_of_nonneg hr]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
set_option maxRecDepth 8000 in
theorem packet_restricted_bound_from_solution {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hcap : ∀ η ∈ K, ‖gaussianVelocity η‖ ≤ 1 / 40) (A : ℝ) (hA : 0 ≤ A) :
    ∃ c C h₀ L₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ 10000 ≤ L₀ ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ (h L : ℝ), 0 < h → h ≤ h₀ → L₀ ≤ L → 4 * (h * L) ≤ 1 →
      ∀ {ι : Type} [Fintype ι] (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
      (m : ι → Option (Fin (n + 1)) → ℤ), Function.Injective m →
      (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k))
        (R (EuclideanSpace.single i 1)) = (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      (∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) →
      (∀ b < (1 : ℝ), ∃ y, b < ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) →
      ∀ S : PhysicalPacketSolution R h (h * L) κ cR cI v (largeBackground (n + 1) h),
      ∀ ε G : ℝ, 0 ≤ ε → 0 ≤ G →
      (∀ x, (h * L < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ ∧
          ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ < 4) → OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) (h * L) x = 0 →
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) (h * L)) x) ᵥ*
          physicalLatticeCurrent R h (h * L) κ cR cI v x‖ ≤ ε) →
      (∀ x, (h * L < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ ∧
          ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ < 4) → OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) (h * L) x = 0 →
        ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots S.u x‖ ≤ G) →
      c * h ^ 2 * L ^ (1 - (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        (gaussianDerivativeOrder (n + 1) : ℝ)) *
        (∫ t in (1 : ℝ)..2, ∫ y in physicalSpatialCell R,
          ‖packetBaseWave κ cR cI v (physicalNullTime (n + 1) t) y‖ ^
            (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)))) ≤
      C * (1 + |Real.log (2 * (h * L))|) ^ 3 *
        (h ^ 2 * L ^ ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) *
          (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) +
          packetPropagationError (packetFullCoordinates n) (packetSpatialCoordinates n) R ε G) := by
  obtain ⟨Ci, hCi, hin⟩ := packet_input_energy_bound hK hpos A hA
  obtain ⟨co, h₀, L₀, hco, hh₀, hh₀1, hL₀, hout⟩ := packet_output_energy_bound hK hpos hcap A hA
  obtain ⟨Cc, hCc, hcyl⟩ := exists_actual_packet_local_energy_cylinder_constant
  refine ⟨(2 * Real.pi) * co, Cc * max Ci 4, h₀, L₀,
    by positivity, mul_pos hCc (lt_of_lt_of_le (by norm_num) (le_max_right Ci 4)),
    hh₀, hh₀1, hL₀, ?_⟩
  intro R hR h L hh hsmall hL ha4 ι inst κ cR cI v m hm hκ hfreq hKmem hsector hnorm hnorm'
    S ε G hε hG hflux hgrad
  have hL1 : 1 ≤ L := by linarith
  have ha : 0 < h * L := mul_pos hh (lt_of_lt_of_le zero_lt_one hL1)
  let F := packetEnergy R h (h * L) κ cR cI v (largeBackground (n + 1) h) S.u
  let W : ℝ → ℝ := fun t => ∫ y in physicalSpatialCell R,
    ‖packetBaseWave κ cR cI v (physicalNullTime (n + 1) t) y‖ ^
      (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)))
  let δ := packetPropagationError (packetFullCoordinates n) (packetSpatialCoordinates n) R ε G
  let H := h ^ 2 * L ^ ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) *
    (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2)
  have hδ : 0 ≤ δ := packetPropagationError_nonneg _ _ R hε hG
  have hH : 0 ≤ H := mul_nonneg (by positivity)
    (integral_nonneg (fun _ => sq_nonneg _))
  have hmem (t r φ : ℝ) (hlo : h * L < r) (hhi : r < 4) :
      cylinderEnergyEquiv (cylinderPoint t r φ) ∈ physicalEnergyAnnulus (h * L) := by
    change h * L < ‖OAI.Analysis.PDE.Green.energyComplexTime _‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime _‖ < 4
    rw [cylinderEnergyPoint_radius t r φ (ha.le.trans hlo.le)]
    exact ⟨hlo, hhi⟩
  have hi := hin R hR h L hh (hsmall.trans hh₀1) hL1 κ cR cI v m hm hκ hfreq hKmem
    hsector hnorm hnorm' (largeBackground (n + 1) h) (largeBackground_pos (n + 1) hh) S
    (cylinderEnergyEquiv (cylinderPoint 0 (4 * (h * L)) 0))
    (hmem _ _ _ (by linarith) (by linarith))
    (cylinderEnergyPoint_time _ _ _) (by rw [cylinderEnergyPoint_radius _ _ _ (by positivity)])
  have hi' : F (cylinderEnergyEquiv (cylinderPoint 0 (4 * (h * L)) 0)) ≤ Ci * H := by
    simpa only [F, H, mul_assoc] using hi
  have hFc : ContDiffOn ℝ ∞ F (physicalEnergyAnnulus (h * L)) :=
    contDiffOn_packetCombinedEnergy_local (packetFullCoordinates n) R h (h * L) hh ha κ cR cI v
      OAI.Analysis.Calculus.Quaternion.threeSlots (largeBackground (n + 1) h) S.smooth S.periodic
  have hKU : cylinderShell 1 2 (2 * (h * L)) (2 * (h * L)) ⊆ cylinderAnnulus (h * L) := by
    intro x hx
    exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hpoint (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 2) (φ : ℝ) :
      (co * h ^ 2 * L ^ (1 - (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        (gaussianDerivativeOrder (n + 1) : ℝ))) * W t ≤
      (F ∘ cylinderEnergyEquiv) (cylinderPoint t (2 * (h * L)) φ) := by
    have hb := hout R hR h L hh hsmall hL κ cR cI v m hm hκ hfreq hKmem hsector hnorm S
      (cylinderEnergyEquiv (cylinderPoint t (2 * (h * L)) φ))
      (hmem _ _ _ (by linarith) (by linarith))
      (by rw [cylinderEnergyPoint_radius _ _ _ (by positivity)]; linarith)
    simpa only [cylinderEnergyPoint_time, F, W, Function.comp_apply] using hb
  have hlo := cylinder_integral_lower_of_time_bound (isOpen_cylinderAnnulus (h * L))
    (contDiffOn_comp_cylinderEnergyEquiv hFc) (by positivity : 0 ≤ 2 * (h * L)) hKU
    (continuous_packet_spatial_integral R κ cR cI v (fun i => (hκ i).le) (by positivity))
    _ hpoint
  have hcy := hcyl n (3 * n + 8) (3 * n + 5) ι (packetFullCoordinates n) (packetSpatialCoordinates n)
    R h (h * L) hh ha ha4 κ cR cI v
    (fun i j => ⟨m i (finSuccEquiv (n + 1) j), hfreq i (finSuccEquiv (n + 1) j)⟩)
    (largeBackground (n + 1) h) (largeBackground_pos (n + 1) hh) S.u S.smooth S.periodic
    S.nonpositive S.admissible S.equation ε G hε hG
    (fun x ht hr => ⟨S.boundary x ht hr, hflux x ht hr, hgrad x ht hr⟩) 0
  have hlog : 0 ≤ Cc * (1 + |Real.log (2 * (h * L))|) ^ 3 := by positivity
  have hupper : (∫ t in (1 : ℝ)..2, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      F (cylinderEnergyEquiv (cylinderPoint t (2 * (h * L)) φ))) ≤
      (Cc * max Ci 4) * (1 + |Real.log (2 * (h * L))|) ^ 3 * (H + δ) := by
    have hinit : F (cylinderEnergyEquiv (cylinderPoint 0 (4 * (h * L)) 0)) + 4 * δ ≤
        Ci * H + 4 * δ := by linarith [hi']
    refine hcy.trans ((mul_le_mul_of_nonneg_left hinit hlog).trans ?_)
    have hb1 := mul_le_mul_of_nonneg_right (le_max_left Ci 4) hH
    have hb2 := mul_le_mul_of_nonneg_right (le_max_right Ci 4) hδ
    calc
      _ ≤ Cc * (1 + |Real.log (2 * (h * L))|) ^ 3 * (max Ci 4 * (H + δ)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hlog
      _ = _ := by ring
  have hall := hlo.trans hupper
  simpa only [W, H, δ, Function.comp_apply, mul_assoc] using hall

end OAI.Analysis.PDE.Concentration
end
end WrapFile0807

noncomputable section WrapFile0815
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
set_option maxRecDepth 8000 in
theorem normalized_packet_concentration {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hcap : ∀ η ∈ K, ‖gaussianVelocity η‖ ≤ 1 / 40) (A : ℝ) (hA : 0 ≤ A) :
    ∃ c C h₀ L₀ B : ℝ, 0 < c ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ 10000 ≤ L₀ ∧ 0 < B ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ (h L : ℝ), 0 < h → h ≤ h₀ → L₀ ≤ L → B * Real.log h⁻¹ ≤ L → 4 * (h * L) ≤ 1 →
      ∀ {ι : Type} [Fintype ι] (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
      (m : ι → Option (Fin (n + 1)) → ℤ), Function.Injective m →
      (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k))
        (R (EuclideanSpace.single i 1)) = (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      (∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) →
      (∀ b < (1 : ℝ), ∃ y, b < ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) →
      ∀ _ : PhysicalPacketSolution R h (h * L) κ cR cI v (largeBackground (n + 1) h),
      c * h ^ 2 * L ^ (1 - (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        (gaussianDerivativeOrder (n + 1) : ℝ)) *
        (∫ t in (1 : ℝ)..2, ∫ y in physicalSpatialCell R,
          ‖packetBaseWave κ cR cI v (physicalNullTime (n + 1) t) y‖ ^
            (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)))) ≤
      C * (1 + |Real.log (2 * (h * L))|) ^ 3 *
        (h ^ 2 * L ^ ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) *
          (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2)) := by
  obtain ⟨c, C, h₀, L₀, hc, hC, hh₀, hh₀1, hL₀, hmain⟩ :=
    packet_restricted_bound_from_solution hK hpos hcap A hA
  obtain ⟨G, hG, hgrad⟩ := normalized_packet_boundary_gradient hK hcap
  obtain ⟨h₁, B, hh₁, hh₁1, hB, hflux⟩ :=
    normalized_packet_boundary_flux hK hpos hcap (55 * (n + 2) + 1)
  obtain ⟨CN, hCN, hnormlower⟩ := compact_angular_energy_lower hK
  let D := packetErrorConstant n G CN
  have hD : 0 ≤ D := packetErrorConstant_nonneg n hG.le hCN.le
  refine ⟨c, C * (1 + D), min h₀ h₁, L₀, B, hc, by positivity,
    lt_min hh₀ hh₁, (min_le_left _ _).trans hh₀1, hL₀, hB, ?_⟩
  intro R hR h L hh hsmall hL hlog ha4 ι inst κ cR cI v m hinj hκ hm hf hs hnorm hnorm' S
  have hsmall₀ := hsmall.trans (min_le_left h₀ h₁)
  have hsmall₁ := hsmall.trans (min_le_right h₀ h₁)
  have hh1 := hsmall₀.trans hh₀1
  have hL1 : 1 ≤ L := by linarith
  have hha : h ≤ h * L := by nlinarith
  let ε := packetFluxConstant (n + 1) * h ^ (55 * (n + 2) + 1)
  let Γ := G / h ^ (5 * (n + 2) + 1)
  have hε : 0 ≤ ε := by dsimp [ε, packetFluxConstant]; positivity
  have hΓ : 0 ≤ Γ := by dsimp [Γ]; positivity
  have hfg (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3)
      (ht : h * L < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ ∧
        ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ < 4)
      (hr : OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) (h * L) x = 0) :
      ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots S.u x‖ ≤ Γ :=
    hgrad R hR h (h * L) κ cR cI v m (largeBackground (n + 1) h) hh hh1 hha
      (largeBackground_pos (n + 1) hh).le hinj hκ hm hf hnorm S x ht hr
  have hff (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3)
      (ht : h * L < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ ∧
        ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ < 4)
      (hr : OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) (h * L) x = 0) :
      ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) (h * L)) x) ᵥ*
        physicalLatticeCurrent R h (h * L) κ cR cI v x‖ ≤ ε := by
    exact hflux R hR h L κ cR cI v m hh hsmall₁ hL1 hlog hinj hκ hm hf hnorm x ht.1.le hr
  have hestimate := hmain R hR h L hh hsmall₀ hL ha4 κ cR cI v m hinj hκ hm hf hs
    hnorm hnorm' S ε Γ hε hΓ hff hfg
  have hlower := hnormlower R hR h hh hh1 (fun i => packetSpatialFrequency (κ i) (v i)) m
    (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) 0)
    hinj hf hm hnorm'
  change volume.real (physicalSpatialCell R) * h ^ (n + 2) ≤
    CN * ∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2 at hlower
  have herr := packet_propagation_error_absorb n R hh hh1 hL1
    (integral_nonneg fun _ => sq_nonneg _) hG.le hCN.le hlower
  let H := h ^ 2 * L ^ ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) *
    (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2)
  have herr' : packetPropagationError (packetFullCoordinates n) (packetSpatialCoordinates n)
      R ε Γ ≤ D * H := herr
  apply hestimate.trans
  calc
    _ ≤ C * (1 + |Real.log (2 * (h * L))|) ^ 3 * ((1 + D) * H) :=
      mul_le_mul_of_nonneg_left (by nlinarith [herr']) (by positivity)
    _ = _ := by dsimp only [H]; ring

end OAI.Analysis.PDE.Concentration
end
end WrapFile0815

noncomputable section WrapFile0816
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetLogScale (D h : ℝ) : ℝ := D * (1 + Real.log h⁻¹)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_packet_log_scale (L₀ B : ℝ) :
    ∃ D h₀ : ℝ, 1 ≤ D ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      L₀ ≤ packetLogScale D h ∧ B * Real.log h⁻¹ ≤ packetLogScale D h ∧
        4 * (h * packetLogScale D h) ≤ 1 := by
  let D := max 1 (max L₀ B)
  have hD : 1 ≤ D := le_max_left _ _
  have hDL : L₀ ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hDB : B ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hc : Continuous (fun h : ℝ => 4 * D * (h - h * Real.log h)) :=
    continuous_const.mul (continuous_id.sub Real.continuous_mul_log)
  have hn : ∀ᶠ h : ℝ in 𝓝 0, 4 * D * (h - h * Real.log h) < 1 :=
    hc.continuousAt.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp hn
  refine ⟨D, min 1 (δ / 2), hD, lt_min zero_lt_one (by positivity), min_le_left _ _, ?_⟩
  intro h hh hsmall
  have hh1 : h ≤ 1 := hsmall.trans (min_le_left _ _)
  have hlog : 0 ≤ Real.log h⁻¹ := Real.log_nonneg ((one_le_inv₀ hh).mpr hh1)
  have hT : 1 ≤ 1 + Real.log h⁻¹ := by linarith
  have hbase : D ≤ packetLogScale D h := by
    exact le_mul_of_one_le_right (zero_le_one.trans hD) hT
  refine ⟨hDL.trans hbase, ?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right hDB hlog
    dsimp only [packetLogScale]
    nlinarith
  · have hnear : dist h 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh]
      have hs := hsmall.trans (min_le_right 1 (δ / 2))
      linarith
    have hv := (hb hnear).le
    simpa only [packetLogScale, Real.log_inv, sub_eq_add_neg] using (show 4 * (h * (D * (1 - Real.log h))) ≤ 1 by
      nlinarith [hv])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinder_log_le_scale_log {h L : ℝ} (hh : 0 < h) (hL : 1 ≤ L)
    (ha : 4 * (h * L) ≤ 1) :
    1 + |Real.log (2 * (h * L))| ≤ 1 + Real.log h⁻¹ := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have harg : 0 < 2 * (h * L) := by positivity
  have hlog := Real.log_nonpos harg.le (by linarith : 2 * (h * L) ≤ 1)
  rw [abs_of_nonpos hlog, Real.log_inv]
  have hharg : h ≤ 2 * (h * L) := by nlinarith
  linarith [Real.log_le_log hh hharg]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cancel_weighted_scales {c C Q h L u v W E : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hL : 0 < L)
    (hb : c * h ^ 2 * L ^ v * W ≤ C * Q * (h ^ 2 * L ^ u * E)) :
    W ≤ (C / c) * Q * L ^ (u - v) * E := by
  have hp : 0 < c * h ^ 2 * L ^ v := by positivity
  have he : C * Q * (h ^ 2 * L ^ u * E) =
      (c * h ^ 2 * L ^ v) * ((C / c) * Q * L ^ (u - v) * E) := by
    rw [Real.rpow_sub hL]
    field_simp
  rw [he] at hb
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_scale_exponent (n : ℕ) :
    ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) -
      (1 - (((n : ℝ) + 2) / ((n : ℝ) + 1)) * (gaussianDerivativeOrder (n + 1) : ℝ)) =
      3 * ((n : ℝ) + 3) ^ 2 / ((n : ℝ) + 1) := by
  unfold gaussianDerivativeOrder
  push_cast
  field_simp
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_log_exponent (n : ℕ) :
    3 * ((n : ℝ) + 3) ^ 2 / ((n : ℝ) + 1) + 3 =
      (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))) * (3 * ((n : ℝ) + 5) / 2) := by
  field_simp
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_log_scale_bound (n : ℕ) {c C D h W E : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hD : 1 ≤ D) (hh : 0 < h) (hh1 : h ≤ 1) (hE : 0 ≤ E)
    (ha : 4 * (h * packetLogScale D h) ≤ 1)
    (hb : c * h ^ 2 * (packetLogScale D h) ^
        (1 - (((n : ℝ) + 2) / ((n : ℝ) + 1)) * (gaussianDerivativeOrder (n + 1) : ℝ)) * W ≤
      C * (1 + |Real.log (2 * (h * packetLogScale D h))|) ^ 3 *
        (h ^ 2 * (packetLogScale D h) ^
          ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) * E)) :
    W ≤ ((C / c) * D ^ (3 * ((n : ℝ) + 3) ^ 2 / ((n : ℝ) + 1))) *
      (1 + Real.log h⁻¹) ^ ((2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))) * (3 * ((n : ℝ) + 5) / 2)) * E := by
  have hlog : 0 ≤ Real.log h⁻¹ := Real.log_nonneg ((one_le_inv₀ hh).mpr hh1)
  have hT : 0 < 1 + Real.log h⁻¹ := by positivity
  have hL1 : 1 ≤ packetLogScale D h := hD.trans
    (le_mul_of_one_le_right (zero_le_one.trans hD) (by linarith))
  have hL : 0 < packetLogScale D h := zero_lt_one.trans_le hL1
  have hbound := cancel_weighted_scales hc hh hL hb
  rw [packet_scale_exponent] at hbound
  have hlog3 := pow_le_pow_left₀ (by positivity) (cylinder_log_le_scale_log hh hL1 ha) 3
  apply hbound.trans
  calc
    _ ≤ (C / c) * (1 + Real.log h⁻¹) ^ 3 *
        (packetLogScale D h) ^ (3 * ((n : ℝ) + 3) ^ 2 / ((n : ℝ) + 1)) * E := by
      apply mul_le_mul_of_nonneg_right _ hE
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL.le _)
      exact mul_le_mul_of_nonneg_left hlog3 (div_nonneg hC hc.le)
    _ = _ := by
      rw [packetLogScale, Real.mul_rpow (zero_le_one.trans hD) hT.le]
      rw [← packet_log_exponent, Real.rpow_add hT]
      simp only [Real.rpow_ofNat]
      ring

end OAI.Analysis.PDE.Concentration
end
end WrapFile0816

noncomputable section WrapFile0817
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
set_option maxRecDepth 8000 in
theorem normalized_packet_logarithmic_bound {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hcap : ∀ η ∈ K, ‖gaussianVelocity η‖ ≤ 1 / 40) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C D h₀ : ℝ, 0 < C ∧ 1 ≤ D ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∀ {ι : Type} [Fintype ι] (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
      (m : ι → Option (Fin (n + 1)) → ℤ), Function.Injective m →
      (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k))
        (R (EuclideanSpace.single i 1)) = (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt (packetLogScale D h) *
        ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      (∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) →
      (∀ b < (1 : ℝ), ∃ y, b < ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) →
      ∀ _ : PhysicalPacketSolution R h (h * packetLogScale D h)
        κ cR cI v (largeBackground (n + 1) h),
      (∫ t in (1 : ℝ)..2, ∫ y in physicalSpatialCell R,
        ‖packetBaseWave κ cR cI v (physicalNullTime (n + 1) t) y‖ ^
          (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)))) ≤
      C * (1 + Real.log h⁻¹) ^
        ((2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))) * (3 * ((n : ℝ) + 5) / 2)) *
        (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) := by
  obtain ⟨c, C, h₀, L₀, B, hc, hC, hh₀, hh₀1, hL₀, hB, hmain⟩ :=
    normalized_packet_concentration hK hpos hcap A hA
  obtain ⟨D, h₁, hD, hh₁, hh₁1, hscale⟩ := exists_packet_log_scale L₀ B
  refine ⟨(C / c) * D ^ (3 * ((n : ℝ) + 3) ^ 2 / ((n : ℝ) + 1)), D,
    min h₀ h₁, by positivity, hD, lt_min hh₀ hh₁, (min_le_left _ _).trans hh₀1, ?_⟩
  intro R hR h hh hsmall ι inst κ cR cI v m hinj hκ hm hf hs hnorm hnorm' S
  have hh₀' := hsmall.trans (min_le_left h₀ h₁)
  obtain ⟨hL, hlog, ha⟩ := hscale h hh (hsmall.trans (min_le_right h₀ h₁))
  have hestimate := hmain R hR h (packetLogScale D h) hh hh₀' hL hlog ha κ cR cI v m
    hinj hκ hm hf hs hnorm hnorm' S
  exact packet_log_scale_bound n hc hC.le hD hh (hh₀'.trans hh₀1)
    (integral_nonneg fun _ => sq_nonneg _) ha hestimate

end OAI.Analysis.PDE.Concentration
end
end WrapFile0817

noncomputable section WrapFile0819
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem recover_homogeneous_estimate {P p C W E : ℝ} (hP : 0 < P)
    (hb : (P⁻¹) ^ p * W ≤ C * ((P⁻¹) ^ 2 * E)) :
    W ≤ C * P ^ (p - 2) * E := by
  have hp : 0 < (P⁻¹) ^ p := Real.rpow_pos_of_pos (inv_pos.mpr hP) p
  have he : (P⁻¹) ^ p * (C * P ^ (p - 2) * E) = C * ((P⁻¹) ^ 2 * E) := by
    rw [Real.rpow_sub hP, Real.inv_rpow hP.le, Real.rpow_two]
    field_simp
  rw [← he] at hb
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
set_option maxRecDepth 8000 in
theorem packet_mixed_logarithmic_bound {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hcap : ∀ η ∈ K, ‖gaussianVelocity η‖ ≤ 1 / 40) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C D h₀ : ℝ, 0 < C ∧ 1 ≤ D ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∀ {ι : Type} [Fintype ι] (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
      (m : ι → Option (Fin (n + 1)) → ℤ), Function.Injective m →
      (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k))
        (R (EuclideanSpace.single i 1)) = (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt (packetLogScale D h) *
        ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      ∀ _ : PhysicalPacketSolution R h (h * packetLogScale D h) κ
        (fun i => (packetSupNorm κ cR cI v)⁻¹ * cR i)
        (fun i => (packetSupNorm κ cR cI v)⁻¹ * cI i) v (largeBackground (n + 1) h),
      (∫ t in (1 : ℝ)..2, ∫ y in physicalSpatialCell R,
        ‖packetBaseWave κ cR cI v (physicalNullTime (n + 1) t) y‖ ^
          (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)))) ≤
      C * (1 + Real.log h⁻¹) ^
        ((2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))) * (3 * ((n : ℝ) + 5) / 2)) *
        (packetSupNorm κ cR cI v) ^
          ((2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))) - 2) *
        (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) := by
  obtain ⟨C, D, h₀, hC, hD, hh₀, hh₀1, hmain⟩ :=
    normalized_packet_logarithmic_bound hK hpos hcap A hA
  refine ⟨C, D, h₀, hC, hD, hh₀, hh₀1, ?_⟩
  intro R hR h hh hsmall ι inst κ cR cI v m hinj hκ hm hf hs S
  by_cases hP : 0 < packetSupNorm κ cR cI v
  swap
  · have hP0 : packetSupNorm κ cR cI v = 0 :=
      le_antisymm (le_of_not_gt hP) (packetSupNorm_nonneg κ cR cI v)
    have hw := packet_zero_of_supNorm_zero R κ cR cI v m hinj hm hP0
    have hp : 0 < 2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by positivity
    simp [hw, Real.zero_rpow hp.ne']
  have hb := hmain R hR h hh hsmall κ
    (fun i => (packetSupNorm κ cR cI v)⁻¹ * cR i)
    (fun i => (packetSupNorm κ cR cI v)⁻¹ * cI i) v m hinj hκ hm hf hs
    (normalized_packet_norm_le κ cR cI v hP)
    (fun b hb => normalized_packet_near_sup κ cR cI v hP hb) S
  simp_rw [integral_rpow_packetBaseWave_scale κ cR cI v (inv_nonneg.mpr hP.le)] at hb
  rw [intervalIntegral.integral_const_mul,
    integral_sq_packetBaseWave_scale κ cR cI v (inv_nonneg.mpr hP.le)] at hb
  exact recover_homogeneous_estimate hP hb

end OAI.Analysis.PDE.Concentration
end
end WrapFile0819

noncomputable section WrapFile0821
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.Fourier.WavePackets

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicMixedCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicMixedCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicMixedCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
set_option maxRecDepth 8000 in
theorem periodic_finite_packet_mixed_bound {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hcap : ∀ η ∈ K, ‖gaussianVelocity η‖ ≤ 1 / 40) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C D h₀ : ℝ, 0 < C ∧ 1 ≤ D ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∀ {ι : Type} [Fintype ι] (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
      (m : ι → Option (Fin (n + 1)) → ℤ), Function.Injective m →
      (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k))
        (R (EuclideanSpace.single i 1)) = (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt (packetLogScale D h) *
        ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      ∀ _ : PhysicalPacketSolution R.toContinuousLinearEquiv h (h * packetLogScale D h) κ
        (fun i => (packetSupNorm κ cR cI v)⁻¹ * cR i)
        (fun i => (packetSupNorm κ cR cI v)⁻¹ * cI i) v (largeBackground (n + 1) h),
      ∀ φ : EuclideanSpace ℝ (Fin (n + 2)) → ℂ,
      (∀ j, φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency (fun i => m j (finSuccEquiv (n + 1) i))) = 1) →
      let f := torusIndexedWave (fun j i => m j (finSuccEquiv (n + 1) i))
        (fun j => cR j + cI j * Complex.I)
      (∫ t in (1 : ℝ)..2, ∫ x, ‖OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h t f x‖ ^
          (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)))) ≤
        C * (1 + Real.log h⁻¹) ^
          ((2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))) * (3 * ((n : ℝ) + 5) / 2)) *
          ‖f‖ ^ ((2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))) - 2) *
          (∫ x, ‖f x‖ ^ 2) := by
  obtain ⟨C, D, h₀, hC, hD, hh₀, hh₀1, hmain⟩ :=
    packet_mixed_logarithmic_bound hK hpos hcap A hA
  refine ⟨C, D, h₀, hC, hD, hh₀, hh₀1, ?_⟩
  intro R h hh hsmall ι inst κ cR cI v m hinj hκ hm hf hs S φ hφ
  dsimp only
  have hR (i : Option (Fin (n + 1))) : ‖R.toContinuousLinearEquiv (EuclideanSpace.single i 1)‖ ≤ 1 := by
    change ‖R (EuclideanSpace.single i 1)‖ ≤ 1
    rw [R.norm_map]
    simp
  have hb := hmain R.toContinuousLinearEquiv hR h hh hsmall κ cR cI v m hinj hκ hm hf hs S
  simp_rw [integral_packetBaseWave_eq_periodicHalfWave R κ cR cI v m hinj
    (fun i => (hκ i).le) hm φ h _ hφ
      (fun z : ℂ => ‖z‖ ^ (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))))] at hb
  rw [intervalIntegral.integral_const_mul,
    integral_packetBaseWave_zero_eq_fin_torus R.toContinuousLinearEquiv κ cR cI v m hm
      (fun z : ℂ => ‖z‖ ^ 2),
    packetSupNorm_eq_fin_torus_norm R.toContinuousLinearEquiv κ cR cI v m hm] at hb
  have hJ : 0 < |LinearMap.det (spatialCellMap R.toContinuousLinearEquiv).toLinearMap| := by
    rw [← physicalSpatialCell_volume]
    exact physicalSpatialCell_volume_pos R.toContinuousLinearEquiv
  nlinarith [hb]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0821

noncomputable section WrapFile0822
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.Fourier.WavePackets

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance finiteSectorCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance finiteSectorCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance finiteSectorCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
set_option maxRecDepth 8000 in
theorem periodic_finite_sector_mixed_bound {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hcap : ∀ η ∈ K, ‖gaussianVelocity η‖ ≤ 1 / 40) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C D h₀ : ℝ, 0 < C ∧ 1 ≤ D ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∀ {ι : Type} [Fintype ι] (m : ι → Fin (n + 2) → ℤ), Function.Injective m →
      ∀ a : ι → ℂ,
      (∀ j, h • orientedPeriodicFrequency R (m j) ∈ K) →
      (∀ j, Real.sqrt (packetLogScale D h) *
        ‖gaussianVelocity (h • orientedPeriodicFrequency R (m j))‖ ≤ A) →
      let κ := fun j => gaussianFrequencyK (orientedPeriodicFrequency R (m j))
      let v := fun j => realGaussianVelocity (orientedPeriodicFrequency R (m j))
      let P := packetSupNorm κ (fun j => (a j).re) (fun j => (a j).im) v
      ∀ _ : PhysicalPacketSolution R.toContinuousLinearEquiv h (h * packetLogScale D h) κ
        (fun j => P⁻¹ * (a j).re) (fun j => P⁻¹ * (a j).im) v (largeBackground (n + 1) h),
      (∫ t in (1 : ℝ)..2, ∫ x, ‖OAI.Analysis.Fourier.WavePackets.periodicHalfWave (fun _ => 1) h t (torusIndexedWave m a) x‖ ^
          (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)))) ≤
        C * (1 + Real.log h⁻¹) ^
          ((2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))) * (3 * ((n : ℝ) + 5) / 2)) *
          ‖torusIndexedWave m a‖ ^ ((2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))) - 2) *
          (∫ x, ‖torusIndexedWave m a x‖ ^ 2) := by
  obtain ⟨C, D, h₀, hC, hD, hh₀, hh₀1, hmain⟩ :=
    periodic_finite_packet_mixed_bound hK hpos hcap A hA
  refine ⟨C, D, h₀, hC, hD, hh₀, hh₀1, ?_⟩
  intro R h hh hsmall ι inst m hinj a hf hs
  dsimp only
  intro S
  let κ := fun j => gaussianFrequencyK (orientedPeriodicFrequency R (m j))
  let v := fun j => realGaussianVelocity (orientedPeriodicFrequency R (m j))
  let mo := fun j i => m j ((finSuccEquiv (n + 1)).symm i)
  have hκ (j : ι) : 0 < κ j := by
    have hp := hpos _ (hf j)
    rw [gaussianFrequencyK_smul hh.le] at hp
    dsimp [κ]
    nlinarith
  have he (j : ι) : packetSpatialFrequency (κ j) (v j) = orientedPeriodicFrequency R (m j) :=
    packet_frequency_parameters _ (hκ j)
  have hm : Function.Injective mo := by
    intro i j hij
    apply hinj
    funext k
    have hk := congrFun hij (finSuccEquiv (n + 1) k)
    simpa only [mo, Equiv.symm_apply_apply] using hk
  have hq (j : ι) (i : Option (Fin (n + 1))) :
      inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
        (mo j i : ℝ) * (2 * Real.pi) / 100 := by
    rw [he]
    exact orientedPeriodicFrequency_quantized R (m j) i
  have hb := hmain R h hh hsmall κ (fun j => (a j).re) (fun j => (a j).im) v mo hm hκ hq
    (fun j => by rw [he]; exact hf j)
    (fun j => by rw [he]; exact hs j) S (fun _ => 1) (fun _ => rfl)
  simpa only [mo, Equiv.symm_apply_apply, Complex.re_add_im] using hb

end OAI.Analysis.PDE.Concentration
end
end WrapFile0822

noncomputable section WrapFile0824
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.Fourier.WavePackets

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance projectedSectorCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance projectedSectorCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance projectedSectorCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev SectorPolynomialSolution {n : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h L : ℝ) (s : Finset (Fin (n + 2) → ℤ))
    (φ : EuclideanSpace ℝ (Fin (n + 2)) → ℂ) (f : UnitAddTorus (Fin (n + 2)) → ℂ) :=
  let κ := fun j : s => gaussianFrequencyK (orientedPeriodicFrequency R j.val)
  let v := fun j : s => realGaussianVelocity (orientedPeriodicFrequency R j.val)
  let a := fun j : s => φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency j.val) * UnitAddTorus.mFourierCoeff f j.val
  let P := packetSupNorm κ (fun j => (a j).re) (fun j => (a j).im) v
  PhysicalPacketSolution R.toContinuousLinearEquiv h (h * L) κ
    (fun j => P⁻¹ * (a j).re) (fun j => P⁻¹ * (a j).im) v (largeBackground (n + 1) h)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_projected_sector_mixed_bound {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hcap : ∀ η ∈ K, ‖gaussianVelocity η‖ ≤ 1 / 40) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C D h₀ : ℝ, 0 < C ∧ 1 ≤ D ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∀ (s : Finset (Fin (n + 2) → ℤ)) (φ : EuclideanSpace ℝ (Fin (n + 2)) → ℂ),
      (∀ k ∉ s, φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency k) = 0) →
      (∀ k ∈ s, h • orientedPeriodicFrequency R k ∈ K) →
      (∀ k ∈ s, Real.sqrt (packetLogScale D h) *
        ‖gaussianVelocity (h • orientedPeriodicFrequency R k)‖ ≤ A) →
      ∀ f : UnitAddTorus (Fin (n + 2)) → ℂ,
      ∀ _ : SectorPolynomialSolution R h (packetLogScale D h) s φ f,
      (∫ t in (1 : ℝ)..2, ∫ x, ‖OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h t f x‖ ^
          (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)))) ≤
        C * (1 + Real.log h⁻¹) ^
          ((2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))) * (3 * ((n : ℝ) + 5) / 2)) *
          ‖OAI.Analysis.Fourier.WavePackets.spectralTorusPolynomial s φ h f‖ ^ ((2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))) - 2) *
          (∫ x, ‖OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h 0 f x‖ ^ 2) := by
  obtain ⟨C, D, h₀, hC, hD, hh₀, hh₀1, hmain⟩ :=
    periodic_finite_sector_mixed_bound hK hpos hcap A hA
  refine ⟨C, D, h₀, hC, hD, hh₀, hh₀1, ?_⟩
  intro R h hh hsmall s φ hoff hf hs f S
  have hb := hmain R h hh hsmall (fun k : s => k.val) Subtype.val_injective
    (fun k => φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency k.val) * UnitAddTorus.mFourierCoeff f k.val)
    (fun k => hf k.val k.property) (fun k => hs k.val k.property) S
  change (∫ t in (1 : ℝ)..2, ∫ x, ‖OAI.Analysis.Fourier.WavePackets.periodicHalfWave (fun _ => 1) h t
    (OAI.Analysis.Fourier.WavePackets.spectralTorusPolynomial s φ h f) x‖ ^ _) ≤ _ at hb
  simp_rw [← OAI.Analysis.Fourier.WavePackets.periodicHalfWave_eq_evolve_spectralTorusPolynomial s φ h hoff f] at hb
  rw [OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero_eq_spectralTorusPolynomial s φ h hoff f]
  exact hb

end OAI.Analysis.PDE.Concentration
end
end WrapFile0824

noncomputable section WrapFile0825
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuousMap_eLpNorm_top {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [Measure.IsOpenPosMeasure μ]
    (f : C(X, ℂ)) : eLpNorm f ⊤ μ = ENNReal.ofReal ‖f‖ := by
  have hu : eLpNorm f ⊤ μ ≤ ENNReal.ofReal ‖f‖ := by
    rw [eLpNorm_exponent_top f.continuous.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound
      (Filter.Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm f x)
  have ht : eLpNorm f ⊤ μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  have ha : ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ⊤ μ).toReal := by
    have hb := enorm_ae_le_eLpNormEssSup f μ
    rw [← eLpNorm_exponent_top f.continuous.aestronglyMeasurable] at hb
    filter_upwards [hb] with x hx
    simpa only [enorm_eq_nnnorm, ENNReal.coe_toReal, coe_nnnorm] using ENNReal.toReal_mono ht hx
  have hd := Measure.dense_of_ae ha
  have hc : IsClosed {x | ‖f x‖ ≤ (eLpNorm f ⊤ μ).toReal} :=
    isClosed_le f.continuous.norm continuous_const
  have he : {x | ‖f x‖ ≤ (eLpNorm f ⊤ μ).toReal} = univ := hc.closure_eq.symm.trans hd.closure_eq
  have hn : ‖f‖ ≤ (eLpNorm f ⊤ μ).toReal :=
    (ContinuousMap.norm_le f ENNReal.toReal_nonneg).mpr (Set.eq_univ_iff_forall.mp he)
  apply le_antisymm hu
  calc
    ENNReal.ofReal ‖f‖ ≤ ENNReal.ofReal (eLpNorm f ⊤ μ).toReal := ENNReal.ofReal_le_ofReal hn
    _ = _ := ENNReal.ofReal_toReal ht

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_power_eq_ofReal_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ENNReal.ofReal (∫ x, ‖f x‖ ^ p ∂μ) := by
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (ne_of_gt (ENNReal.ofReal_pos.mpr hp))
    ENNReal.ofReal_ne_top hf]
  simp only [ENNReal.toReal_ofReal hp.le]
  have hi : 0 ≤ ∫ x, ‖f x‖ ^ p ∂μ := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hi _) hp.le,
    ← Real.rpow_mul hi, inv_mul_cancel₀ hp.ne', Real.rpow_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuousMap_eLpNorm_two_sq {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : C(X, ℂ)) :
    eLpNorm f 2 μ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have hf : MemLp f (ENNReal.ofReal 2) μ := MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm f x)
  simpa only [ENNReal.ofReal_ofNat, Real.rpow_ofNat] using
    eLpNorm_power_eq_ofReal_integral (by norm_num : (0 : ℝ) < 2) hf

end OAI.Analysis.PDE.Concentration
end
end WrapFile0825

noncomputable section WrapFile0826
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory OAI.Analysis.Fourier.WavePackets
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicNormCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicNormCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicNormCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_periodicHalfWave_finite_le {n : ℕ} (s : Finset (Fin n → ℤ))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (hs : ∀ k ∉ s, φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency k) = 0)
    (f : UnitAddTorus (Fin n) → ℂ) (t : ℝ) (x : UnitAddTorus (Fin n)) :
    ‖OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h t f x‖ ≤
      ∑ k : s, ‖φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency k.val) * UnitAddTorus.mFourierCoeff f k.val‖ := by
  rw [OAI.Analysis.Fourier.WavePackets.periodicHalfWave_eq_finite_sum s φ h hs]
  calc
    _ ≤ ∑ k : s, ‖Complex.exp (-Complex.I * ((t * ‖OAI.Analysis.Fourier.WavePackets.periodicFrequency k.val‖ : ℝ) : ℂ)) *
        (φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency k.val) * UnitAddTorus.mFourierCoeff f k.val) *
          UnitAddTorus.mFourier k.val x‖ := norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      simp [Complex.norm_exp, OAI.Analysis.Fourier.WavePackets.norm_mFourier_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem memLp_periodicHalfWave_finite {n : ℕ} (s : Finset (Fin n → ℤ))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (hs : ∀ k ∉ s, φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency k) = 0)
    (f : UnitAddTorus (Fin n) → ℂ) (p : ℝ≥0∞) :
    MemLp (fun q : ℝ × UnitAddTorus (Fin n) => OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h q.1 f q.2) p
      (OAI.Analysis.Fourier.WavePackets.periodicSpacetimeMeasure n) := by
  let : IsFiniteMeasure (volume.restrict (Icc (1 : ℝ) 2)) := ⟨by simp⟩
  let : IsFiniteMeasure (OAI.Analysis.Fourier.WavePackets.periodicSpacetimeMeasure n) := by
    unfold OAI.Analysis.Fourier.WavePackets.periodicSpacetimeMeasure
    infer_instance
  apply MemLp.of_bound (OAI.Analysis.Fourier.WavePackets.measurable_periodicHalfWave_spacetime φ h f).aestronglyMeasurable
    (∑ k : s, ‖φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency k.val) * UnitAddTorus.mFourierCoeff f k.val‖)
  exact Filter.Eventually.of_forall fun q => norm_periodicHalfWave_finite_le s φ h hs f q.1 q.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicHalfWave_eLpNorm_power {n : ℕ} (s : Finset (Fin n → ℤ))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (hs : ∀ k ∉ s, φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency k) = 0)
    (f : UnitAddTorus (Fin n) → ℂ) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h q.1 f q.2)
      (.ofReal p) (OAI.Analysis.Fourier.WavePackets.periodicSpacetimeMeasure n) ^ p =
      ENNReal.ofReal (∫ t in (1 : ℝ)..2, ∫ x, ‖OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h t f x‖ ^ p) := by
  have hf := memLp_periodicHalfWave_finite s φ h hs f (.ofReal p)
  rw [eLpNorm_power_eq_ofReal_integral hp hf]
  have hi : Integrable (fun q : ℝ × UnitAddTorus (Fin n) => ‖OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h q.1 f q.2‖ ^ p)
      (OAI.Analysis.Fourier.WavePackets.periodicSpacetimeMeasure n) := by
    simpa only [ENNReal.toReal_ofReal hp.le] using hf.integrable_norm_rpow
      (ne_of_gt (ENNReal.ofReal_pos.mpr hp)) ENNReal.ofReal_ne_top
  rw [OAI.Analysis.Fourier.WavePackets.periodicSpacetimeMeasure, integral_prod _ hi,
    intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2), integral_Icc_eq_integral_Ioc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_mixed_bound_ennreal {n : ℕ} (s : Finset (Fin n → ℤ))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (hs : ∀ k ∉ s, φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency k) = 0)
    (f : UnitAddTorus (Fin n) → ℂ) {p R : ℝ} (hp : 2 ≤ p) (hR : 0 ≤ R)
    (hb : (∫ t in (1 : ℝ)..2, ∫ x, ‖OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h t f x‖ ^ p) ≤
      R * ‖OAI.Analysis.Fourier.WavePackets.spectralTorusPolynomial s φ h f‖ ^ (p - 2) *
        (∫ x, ‖OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h 0 f x‖ ^ 2)) :
    eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h q.1 f q.2)
      (.ofReal p) (OAI.Analysis.Fourier.WavePackets.periodicSpacetimeMeasure n) ^ p ≤
      ENNReal.ofReal R * (eLpNorm (OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h 0 f) ⊤ volume ^ (p - 2) *
        eLpNorm (OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h 0 f) 2 volume ^ (2 : ℝ)) := by
  rw [periodicHalfWave_eLpNorm_power s φ h hs f (by linarith),
    OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero_eq_spectralTorusPolynomial s φ h hs f,
    continuousMap_eLpNorm_top, continuousMap_eLpNorm_two_sq,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _), ← ENNReal.ofReal_mul hR]
  apply ENNReal.ofReal_le_ofReal
  simpa only [OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero_eq_spectralTorusPolynomial s φ h hs f, mul_assoc] using hb

end OAI.Analysis.PDE.Concentration
end
end WrapFile0826

noncomputable section WrapFile0831
open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetFrame {d : ℕ} (R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)) :
    OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d :=
  (OAI.Analysis.PDE.Concentration.spatialFinIsometry d).trans (R.trans (OAI.Analysis.PDE.Concentration.spatialFinIsometry d).symm)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem scaled_orientedPeriodicFrequency_packetFrame {d : ℕ}
    (R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)) (h : ℝ) (k : Fin (d + 1) → ℤ) :
    h • OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency (packetFrame R) k =
      (OAI.Analysis.PDE.Concentration.spatialFinIsometry d).symm (R (h • periodicFrequency k)) := by
  simp [OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency, packetFrame]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def logarithmicSectorWidth (γ₀ L : ℝ) : ℝ := γ₀ / Real.sqrt L

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem logarithmicSectorWidth_bounds {γ₀ L : ℝ} (hγ₀ : 0 < γ₀) (hL : 1 ≤ L) :
    0 < logarithmicSectorWidth γ₀ L ∧ logarithmicSectorWidth γ₀ L ≤ γ₀ := by
  have hs : 1 ≤ Real.sqrt L := (Real.one_le_sqrt).mpr hL
  refine ⟨div_pos hγ₀ (lt_of_lt_of_le zero_lt_one hs), ?_⟩
  exact div_le_self hγ₀.le hs

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem logarithmicSectorWidth_cancel {γ₀ L : ℝ} (hL : 0 < L) :
    Real.sqrt L * logarithmicSectorWidth γ₀ L = γ₀ := by
  exact mul_div_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr hL))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem logarithmicSectorWidth_count (d : ℕ) {γ₀ L : ℝ} (_ : 0 < γ₀) (hL : 0 < L) :
    ((logarithmicSectorWidth γ₀ L)⁻¹) ^ d = (γ₀⁻¹) ^ d * L ^ ((d : ℝ) / 2) := by
  rw [logarithmicSectorWidth, inv_div, div_eq_mul_inv, mul_pow, mul_comm]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
  congr 1
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem one_le_packetLogScale {D h : ℝ} (hD : 1 ≤ D) (hh : 0 < h) (hh1 : h ≤ 1) :
    1 ≤ OAI.Analysis.PDE.Concentration.packetLogScale D h := by
  have hl : 0 ≤ Real.log h⁻¹ := Real.log_nonneg ((one_le_inv₀ hh).mpr hh1)
  exact hD.trans (le_mul_of_one_le_right (zero_le_one.trans hD) (by linarith))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_small_packetLogScale (D : ℝ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      h * OAI.Analysis.PDE.Concentration.packetLogScale D h ≤ 1 / 4 := by
  have hc : Continuous (fun h : ℝ => 4 * D * (h - h * Real.log h)) :=
    continuous_const.mul (continuous_id.sub Real.continuous_mul_log)
  have hn : ∀ᶠ h : ℝ in 𝓝 0, 4 * D * (h - h * Real.log h) < 1 :=
    hc.continuousAt.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp hn
  refine ⟨min 1 (δ / 2), lt_min zero_lt_one (by positivity), min_le_left _ _, ?_⟩
  intro h hh hsmall
  have hnear : dist h 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh]
    have hs := hsmall.trans (min_le_right 1 (δ / 2))
    linarith
  have hv := hb hnear
  simp only [OAI.Analysis.PDE.Concentration.packetLogScale, Real.log_inv]
  nlinarith

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0831

noncomputable section WrapFile0827
open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set MeasureTheory OAI.Analysis.PDE.Concentration
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance bernsteinCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance bernsteinCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance bernsteinCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def frequencyBox (n M : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(M : ℤ)) (M : ℤ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem card_frequencyBox (n M : ℕ) : (frequencyBox n M).card = (2 * M + 1) ^ n := by
  have he : (M : ℤ) + 1 - -(M : ℤ) = ((2 * M + 1 : ℕ) : ℤ) := by push_cast; ring
  simp only [frequencyBox, Fintype.card_piFinset, Int.card_Icc, he, Int.toNat_natCast]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_frequency_count {n : ℕ} {φ : Space n → ℂ}
    (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ s : Finset (Fin n → ℤ), (s.card : ℝ) ≤ C * (h⁻¹) ^ n ∧
        ∀ k ∉ s, φ (h • periodicFrequency k) = 0 := by
  obtain ⟨B, hB, hbound⟩ := hc.isBounded.exists_pos_norm_le
  let c : ℝ := 2 * Real.pi / 100
  have hc0 : 0 < c := by dsimp [c]; positivity
  let R : ℝ := B / c
  have hR : 0 < R := div_pos hB hc0
  refine ⟨(2 * R + 3) ^ n, by positivity, ?_⟩
  intro h hh hh1
  let M := angularGridSize R h
  refine ⟨frequencyBox n M, ?_, ?_⟩
  · rw [card_frequencyBox, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have ht := angularGrid_card_bound n hR.le hh hh1
    simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv, mul_pow, M] using ht
  · intro k hk
    by_contra hn
    have hnorm : h * c * ‖integerVector k‖ ≤ B := by
      have hb := hbound _ (subset_tsupport φ hn)
      simpa only [periodicFrequency, norm_smul, Real.norm_eq_abs, abs_of_pos hh,
        abs_of_pos hc0, ← mul_assoc, c] using hb
    have hnorm' : ‖integerVector k‖ ≤ R / h := by
      apply (le_div_iff₀ hh).mpr
      dsimp [R]
      apply (le_div_iff₀ hc0).mpr
      nlinarith
    have hall (i : Fin n) : |((k i : ℤ) : ℝ)| ≤ (M : ℝ) := by
      have hi : |((k i : ℤ) : ℝ)| ≤ ‖integerVector k‖ := by
        simpa only [integerVector, Real.norm_eq_abs] using PiLp.norm_apply_le (integerVector k) i
      exact hi.trans (hnorm'.trans (Nat.le_ceil _))
    apply hk
    simp only [frequencyBox, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    constructor
    · exact_mod_cast (abs_le.mp (hall i)).1
    · exact_mod_cast (abs_le.mp (hall i)).2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_mFourierCoeff_le_integral {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ)
    (k : Fin n → ℤ) : ‖UnitAddTorus.mFourierCoeff f k‖ ≤ ∫ x, ‖f x‖ := by
  unfold UnitAddTorus.mFourierCoeff
  have ht := norm_integral_le_integral_norm (μ := volume)
    (fun x => UnitAddTorus.mFourier (-k) x • f x)
  simpa only [norm_smul, norm_mFourier_apply, one_mul] using ht

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_coarse_bernstein {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : UnitAddTorus (Fin n) → ℂ, ∀ t x,
        ‖periodicHalfWave φ h t f x‖ ≤ C * (h⁻¹) ^ n * ∫ y, ‖f y‖ := by
  obtain ⟨C, hC, hcount⟩ := exists_uniform_frequency_count hc
  obtain ⟨B, hφB⟩ := hφ.norm.bddAbove_range_of_hasCompactSupport hc.norm
  let D : ℝ := max 1 B
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hφD (ξ : Space n) : ‖φ ξ‖ ≤ D := (hφB ⟨ξ, rfl⟩).trans (le_max_right _ _)
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  intro h hh hh1 f t x
  obtain ⟨s, hs, hoff⟩ := hcount h hh hh1
  have hfi : 0 ≤ ∫ y, ‖f y‖ := integral_nonneg (fun _ => norm_nonneg _)
  calc
    _ ≤ ∑ k : s, ‖φ (h • periodicFrequency k.val) * UnitAddTorus.mFourierCoeff f k.val‖ :=
      OAI.Analysis.PDE.Concentration.norm_periodicHalfWave_finite_le s φ h hoff f t x
    _ ≤ ∑ _k : s, D * ∫ y, ‖f y‖ := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul]
      exact mul_le_mul (hφD _) (norm_mFourierCoeff_le_integral f k.val)
        (norm_nonneg _) hD.le
    _ = (s.card : ℝ) * (D * ∫ y, ‖f y‖) := by simp
    _ ≤ (C * (h⁻¹) ^ n) * (D * ∫ y, ‖f y‖) :=
      mul_le_mul_of_nonneg_right hs (mul_nonneg hD.le hfi)
    _ = (C * D) * (h⁻¹) ^ n * ∫ y, ‖f y‖ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_coarse_bernstein_normalized {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : UnitAddTorus (Fin n) → ℂ,
        Integrable f → eLpNorm f p volume ≤ 1 → ∀ t x,
          ‖periodicHalfWave φ h t f x‖ ≤ C * (h⁻¹) ^ n := by
  obtain ⟨C, hC, hbound⟩ := periodic_coarse_bernstein hφ hc
  refine ⟨C, hC, ?_⟩
  intro h hh hh1 p hp f hf hfn t x
  have hL1 : ENNReal.ofReal (∫ y, ‖f y‖) ≤ 1 := by
    rw [ofReal_integral_norm_eq_lintegral_enorm hf,
      ← eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
    exact (eLpNorm_le_eLpNorm_of_exponent_le hp).trans hfn
  have hL1' : (∫ y, ‖f y‖) ≤ 1 := by exact_mod_cast hL1
  exact (hbound h hh hh1 f t x).trans
    (by simpa only [mul_one] using (mul_le_mul_of_nonneg_left hL1'
      (show 0 ≤ C * (h⁻¹) ^ n by positivity)))

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0827

noncomputable section WrapFile0836
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.Fourier.WavePackets
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sectorNormCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sectorNormCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sectorNormCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_sector_norm_bound {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hcap : ∀ η ∈ K, ‖gaussianVelocity η‖ ≤ 1 / 40) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C D h₀ : ℝ, 0 < C ∧ 1 ≤ D ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∀ (s : Finset (Fin (n + 2) → ℤ)) (φ : EuclideanSpace ℝ (Fin (n + 2)) → ℂ),
      (∀ k ∉ s, φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency k) = 0) →
      (∀ k ∈ s, h • orientedPeriodicFrequency R k ∈ K) →
      (∀ k ∈ s, Real.sqrt (packetLogScale D h) *
        ‖gaussianVelocity (h • orientedPeriodicFrequency R k)‖ ≤ A) →
      ∀ f : UnitAddTorus (Fin (n + 2)) → ℂ,
      ∀ _ : SectorPolynomialSolution R h (packetLogScale D h) s φ f,
      let p : ℝ := 2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))
      eLpNorm (fun q : ℝ × UnitAddTorus (Fin (n + 2)) => OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h q.1 f q.2)
        (.ofReal p) (OAI.Analysis.Fourier.WavePackets.periodicSpacetimeMeasure (n + 2)) ^ p ≤
        ENNReal.ofReal (C * (1 + Real.log h⁻¹) ^ (p * (3 * ((n : ℝ) + 5) / 2))) *
          (eLpNorm (OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h 0 f) ⊤ volume ^ (p - 2) *
            eLpNorm (OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h 0 f) 2 volume ^ (2 : ℝ)) := by
  obtain ⟨C, D, h₀, hC, hD, hh₀, hh₀1, hmain⟩ :=
    periodic_projected_sector_mixed_bound hK hpos hcap A hA
  refine ⟨C, D, h₀, hC, hD, hh₀, hh₀1, ?_⟩
  intro R h hh hsmall s φ hoff hf hs f S
  dsimp only
  have hp : 2 ≤ 2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hq : 1 ≤ ((n : ℝ) + 2) / ((n : ℝ) + 1) := (le_div_iff₀ hn).mpr (by linarith)
    linarith
  have hlog : 0 ≤ 1 + Real.log h⁻¹ := by
    have hl := Real.log_nonneg ((one_le_inv₀ hh).mpr (hsmall.trans hh₀1))
    linarith
  exact periodic_mixed_bound_ennreal s φ h hoff f hp
    (mul_nonneg hC.le (Real.rpow_nonneg hlog _))
    (hmain R h hh hsmall s φ hoff hf hs f S)

end OAI.Analysis.PDE.Concentration
end
end WrapFile0836

noncomputable section WrapFile0837
open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sectorFromPDECircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sectorFromPDECircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sectorFromPDECircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def PositivePacketSolvability (n : ℕ) : Prop :=
  ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)) (h L : ℝ),
    0 < h → 1 ≤ L → h * L ≤ 1 / 4 →
    ∀ (s : Finset (Fin (n + 2) → ℤ)) (φ : Space (n + 2) → ℂ),
      (∀ k ∈ s, 0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK (h • OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency R k)) →
      ∀ f : UnitAddTorus (Fin (n + 2)) → ℂ,
        Nonempty (OAI.Analysis.PDE.Concentration.SectorPolynomialSolution R h L s φ f)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_sector_bound_of_packet_solvability {n : ℕ}
    (hsolve : PositivePacketSolvability n) {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hKpos : ∀ η ∈ K, 0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK η)
    (hKvel : ∀ η ∈ K, ‖OAI.Analysis.PDE.Concentration.gaussianVelocity η‖ ≤ 1 / 40) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C D h₀ : ℝ, 0 < C ∧ 1 ≤ D ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
        ∀ (R : Space (n + 2) ≃ₗᵢ[ℝ] Space (n + 2)) (φ : Space (n + 2) → ℂ),
          HasCompactSupport φ →
          (∀ ξ ∈ tsupport φ, (OAI.Analysis.PDE.Concentration.spatialFinIsometry (n + 1)).symm (R ξ) ∈ K) →
          (∀ ξ ∈ tsupport φ, Real.sqrt (OAI.Analysis.PDE.Concentration.packetLogScale D h) *
            ‖OAI.Analysis.PDE.Concentration.gaussianVelocity ((OAI.Analysis.PDE.Concentration.spatialFinIsometry (n + 1)).symm (R ξ))‖ ≤ A) →
          ∀ g : UnitAddTorus (Fin (n + 2)) → ℂ,
            let p : ℝ := 2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))
            eLpNorm (fun q : ℝ × UnitAddTorus (Fin (n + 2)) => periodicHalfWave φ h q.1 g q.2)
              (.ofReal p) (periodicSpacetimeMeasure (n + 2)) ^ p ≤
            ENNReal.ofReal (C * (1 + Real.log h⁻¹) ^ (p * (3 * ((n : ℝ) + 5) / 2))) *
              (eLpNorm (periodicHalfWave φ h 0 g) ⊤ volume ^ (p - 2) *
                eLpNorm (periodicHalfWave φ h 0 g) 2 volume ^ (2 : ℝ)) := by
  obtain ⟨C, D, hs, hC, hD, hhs, hhs1, hsector⟩ :=
    OAI.Analysis.PDE.Concentration.periodic_sector_norm_bound hK hKpos hKvel A hA
  obtain ⟨hg, hhg, hhg1, hgeom⟩ := exists_small_packetLogScale D
  refine ⟨C, D, min hs hg, hC, hD, lt_min hhs hhg,
    (min_le_left _ _).trans hhs1, ?_⟩
  intro h hh hsmall R φ hc hin hvel g
  dsimp only
  obtain ⟨s, hsamp, hoff⟩ := exists_spectral_index_set hc hh
  have hf (k : Fin (n + 2) → ℤ) (hk : k ∈ s) :
      h • OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency (packetFrame R) k ∈ K := by
    rw [scaled_orientedPeriodicFrequency_packetFrame]
    exact hin _ (subset_tsupport φ (hsamp k hk))
  have hv (k : Fin (n + 2) → ℤ) (hk : k ∈ s) :
      Real.sqrt (OAI.Analysis.PDE.Concentration.packetLogScale D h) *
        ‖OAI.Analysis.PDE.Concentration.gaussianVelocity (h • OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency (packetFrame R) k)‖ ≤ A := by
    rw [scaled_orientedPeriodicFrequency_packetFrame]
    exact hvel _ (subset_tsupport φ (hsamp k hk))
  have hh1 : h ≤ 1 := (hsmall.trans (min_le_left _ _)).trans hhs1
  obtain ⟨S⟩ := hsolve (packetFrame R) h (OAI.Analysis.PDE.Concentration.packetLogScale D h) hh
    (one_le_packetLogScale hD hh hh1) (hgeom h hh (hsmall.trans (min_le_right _ _)))
    s φ (fun k hk => hKpos _ (hf k hk)) g
  exact hsector (packetFrame R) h hh (hsmall.trans (min_le_left _ _)) s φ hoff hf hv g S

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0837

noncomputable section WrapFile0828
open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_logarithmic_amplitude_count (n : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ N : ℕ, (N + 1 : ℝ) ≤ D * (1 + Real.log h⁻¹) ∧
        C * (h⁻¹) ^ n < (2 : ℝ) ^ N := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogC : 0 ≤ Real.log (C + 1) := Real.log_nonneg (by linarith)
  let a := Real.log (C + 1) / Real.log 2
  let b := (n : ℝ) / Real.log 2
  have ha : 0 ≤ a := div_nonneg hlogC hlog2.le
  have hb : 0 ≤ b := div_nonneg (by positivity) hlog2.le
  refine ⟨a + b + 3, by linarith, ?_⟩
  intro h hh hh1
  have hhi : 0 < h⁻¹ := inv_pos.mpr hh
  have hl : 0 ≤ Real.log h⁻¹ := Real.log_nonneg ((one_le_inv₀ hh).mpr hh1)
  let x := (Real.log (C + 1) + (n : ℝ) * Real.log h⁻¹) / Real.log 2
  have hx : 0 ≤ x := div_nonneg (by positivity) hlog2.le
  let N := ⌈x⌉₊ + 1
  have hround : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  have hxexpand : x = a + b * Real.log h⁻¹ := by dsimp [x, a, b]; ring
  refine ⟨N, ?_, ?_⟩
  · have hN : (N + 1 : ℝ) < x + 3 := by
      dsimp [N]
      push_cast
      linarith
    apply hN.le.trans
    rw [hxexpand]
    nlinarith [mul_nonneg ha hl, mul_nonneg hb hl]
  · have hceil : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have hxmul : x * Real.log 2 = Real.log (C + 1) + (n : ℝ) * Real.log h⁻¹ :=
      div_mul_cancel₀ _ hlog2.ne'
    have hNlog : Real.log (C + 1) + (n : ℝ) * Real.log h⁻¹ < (N : ℝ) * Real.log 2 := by
      have ht := mul_le_mul_of_nonneg_right hceil hlog2.le
      rw [hxmul] at ht
      dsimp [N]
      push_cast
      nlinarith
    calc
      C * (h⁻¹) ^ n < (C + 1) * (h⁻¹) ^ n :=
        mul_lt_mul_of_pos_right (by linarith) (pow_pos hhi n)
      _ = Real.exp (Real.log (C + 1) + (n : ℝ) * Real.log h⁻¹) := by
        rw [Real.exp_add, Real.exp_log (by linarith : 0 < C + 1),
          Real.exp_nat_mul, Real.exp_log hhi]
      _ < Real.exp ((N : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr hNlog
      _ = (2 : ℝ) ^ N := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance amplitudeCountCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance amplitudeCountCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance amplitudeCountCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_projected_amplitude_count {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ D : ℝ, 0 < D ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ N : ℕ, (N + 1 : ℝ) ≤ D * (1 + Real.log h⁻¹) ∧
        ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : UnitAddTorus (Fin n) → ℂ,
          Integrable f → eLpNorm f p volume ≤ 1 →
          ∀ x, ‖periodicHalfWave φ h 0 f x‖ < (2 : ℝ) ^ N := by
  obtain ⟨C, hC, hbound⟩ := periodic_coarse_bernstein_normalized hφ hc
  obtain ⟨D, hD, hcount⟩ := exists_logarithmic_amplitude_count n hC.le
  refine ⟨D, hD, ?_⟩
  intro h hh hh1
  obtain ⟨N, hN, hCN⟩ := hcount h hh hh1
  exact ⟨N, hN, fun p hp f hf hfn x => (hbound h hh hh1 p hp f hf hfn 0 x).trans_lt hCN⟩

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0828

noncomputable section WrapFile0829
open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set MeasureTheory OAI.Analysis.PDE.Concentration
open scoped ENNReal FourierTransform ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance preprojectionCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance preprojectionCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance preprojectionCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mFourierCoeff_periodic_cutoff {n : ℕ} {ψ : Space n → ℂ}
    (hc : HasCompactSupport ψ) {h : ℝ} (hh : 0 < h)
    (f : UnitAddTorus (Fin n) → ℂ) (k : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (periodicHalfWave ψ h 0 f) k =
      ψ (h • periodicFrequency k) * UnitAddTorus.mFourierCoeff f k := by
  classical
  obtain ⟨s, hs, hoff⟩ := exists_spectral_index_set hc hh
  rw [periodicHalfWave_zero_eq_spectralTorusPolynomial s ψ h hoff]
  unfold spectralTorusPolynomial
  by_cases hk : k ∈ s
  · exact mFourierCoeff_torusIndexedWave_at (fun j : s => j.val)
      Subtype.val_injective _ ⟨k, hk⟩
  · rw [mFourierCoeff_torusIndexedWave_off]
    · simp [hoff k hk]
    · simpa using hk

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicHalfWave_preproject {n : ℕ} {φ ψ : Space n → ℂ}
    (hψ : HasCompactSupport ψ) (hψφ : ∀ ξ ∈ tsupport φ, ψ ξ = 1)
    {h : ℝ} (hh : 0 < h) (t : ℝ) (f : UnitAddTorus (Fin n) → ℂ) :
    periodicHalfWave φ h t (periodicHalfWave ψ h 0 f) = periodicHalfWave φ h t f := by
  funext x
  change (∑' k, periodicSymbol φ h t k *
      UnitAddTorus.mFourierCoeff (periodicHalfWave ψ h 0 f) k * UnitAddTorus.mFourier k x) =
    ∑' k, periodicSymbol φ h t k * UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k x
  apply tsum_congr
  intro k
  rw [mFourierCoeff_periodic_cutoff hψ hh]
  by_cases hφk : φ (h • periodicFrequency k) = 0
  · simp [periodicSymbol, hφk]
  · rw [hψφ _ (subset_tsupport φ hφk), one_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_enlarged_annular_projection {n : ℕ} {φ : Space n → ℂ}
    (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ ψ : Space n → ℂ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      0 ∉ tsupport ψ ∧ ∀ ξ ∈ tsupport φ, ψ ξ = 1 := by
  obtain ⟨ψ, hψ, hcψ, hsψ, heψ⟩ := OAI.Analysis.PDE.Concentration.exists_compact_complex_cutoff hc
    (isOpen_compl_singleton : IsOpen ({0}ᶜ : Set (Space n))) (by
      intro ξ hξ
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using
        (show ξ ≠ 0 from fun he => hz (he ▸ hξ)))
  refine ⟨ψ, hψ, hcψ, ?_, heψ⟩
  intro h0
  simpa using hsψ h0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverse_kernel_norm_lt_top {n : ℕ} {ψ : Space n → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    eLpNorm (𝓕⁻ ψ) 1 volume < ⊤ := by
  have he : ((𝓕⁻ (hcψ.toSchwartzMap hψ) : SchwartzMap (Space n) ℂ) : Space n → ℂ) =
      𝓕⁻ ψ := by rw [SchwartzMap.fourierInv_coe]; rfl
  rw [← he]
  exact (𝓕⁻ (hcψ.toSchwartzMap hψ)).memLp 1 |>.eLpNorm_lt_top

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_preprojection {n : ℕ} {φ : Space n → ℂ}
    (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ (ψ : Space n → ℂ) (B D : ℝ),
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ 0 ∉ tsupport ψ ∧
      (∀ ξ ∈ tsupport φ, ψ ξ = 1) ∧ 1 ≤ B ∧ 0 < D ∧
      ∀ h : ℝ, 0 < h → h ≤ 1 →
        ∃ N : ℕ, (N + 1 : ℝ) ≤ D * (1 + Real.log h⁻¹) ∧
          ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ → ∀ f : UnitAddTorus (Fin n) → ℂ,
            Measurable f → Integrable f → eLpNorm f p volume ≤ 1 →
            eLpNorm (periodicHalfWave ψ h 0 f) p volume ≤ ENNReal.ofReal B ∧
            (∀ x, ‖periodicHalfWave ψ h 0 f x‖ < (2 : ℝ) ^ N) ∧
            ∀ t, periodicHalfWave φ h t (periodicHalfWave ψ h 0 f) = periodicHalfWave φ h t f := by
  obtain ⟨ψ, hψ, hcψ, hzψ, heψ⟩ := exists_enlarged_annular_projection hc hz
  obtain ⟨D, hD, hcount⟩ := periodic_projected_amplitude_count hψ.continuous hcψ
  let B := (eLpNorm (𝓕⁻ ψ) 1 volume).toReal + 1
  have hB : 1 ≤ B := by dsimp [B]; linarith [ENNReal.toReal_nonneg (a := eLpNorm (𝓕⁻ ψ) 1 volume)]
  have hk : eLpNorm (𝓕⁻ ψ) 1 volume ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal (inverse_kernel_norm_lt_top hψ hcψ).ne]
    apply ENNReal.ofReal_le_ofReal
    dsimp [B]
    linarith
  refine ⟨ψ, B, D, hψ, hcψ, hzψ, heψ, hB, hD, ?_⟩
  intro h hh hh1
  obtain ⟨N, hN, hNf⟩ := hcount h hh hh1
  refine ⟨N, hN, ?_⟩
  intro p hp hpt f hf hfi hfn
  refine ⟨?_, hNf p hp f hfi hfn, fun t => periodicHalfWave_preproject hcψ heψ hh t f⟩
  exact (periodic_cutoff_norm_bound hcψ hψ hzψ hh hf hfi hp hpt).trans
    (by simpa only [mul_one] using mul_le_mul' hk hfn)

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0829

noncomputable section WrapFile0832
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sector_root_log_factor {c k p α x : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hp : 2 ≤ p) (hx : 0 < x) :
    (ENNReal.ofReal (c * x ^ (p * α)) * ENNReal.ofReal k ^ p *
      (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) =
    ENNReal.ofReal ((c * k ^ p * (2 : ℝ) ^ (p - 2)) ^ (1 / p) * x ^ α) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 ≤ p - 2 := by linarith
  have hreal : ((c * x ^ (p * α)) * k ^ p * (2 : ℝ) ^ (p - 2)) ^ (1 / p) =
      (c * k ^ p * (2 : ℝ) ^ (p - 2)) ^ (1 / p) * x ^ α := by
    rw [show c * x ^ (p * α) * k ^ p * (2 : ℝ) ^ (p - 2) =
      (c * k ^ p * (2 : ℝ) ^ (p - 2)) * x ^ (p * α) by ring]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx.le]
    congr 1
    congr 1
    field_simp
  rw [ENNReal.ofReal_rpow_of_nonneg hk hp0.le,
    show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp2,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hp0).le,
    hreal]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem assembled_log_factor (d : ℕ) {a b c k B D γ₀ p x : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hk : 0 ≤ k) (_ : 0 ≤ B)
    (hD : 0 < D) (hγ₀ : 0 < γ₀) (hp : 2 ≤ p) (hx : 0 < x) :
    ENNReal.ofReal (a * (logarithmicSectorWidth γ₀ (D * x))⁻¹ ^ d) *
      ENNReal.ofReal (b * x) *
      ((ENNReal.ofReal (c * x ^ (p * (3 * ((d : ℝ) + 4) / 2))) *
        ENNReal.ofReal k ^ p * (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) * ENNReal.ofReal B) =
      ENNReal.ofReal
        ((a * (γ₀⁻¹) ^ d * D ^ ((d : ℝ) / 2) * b *
          (c * k ^ p * (2 : ℝ) ^ (p - 2)) ^ (1 / p) * B) * x ^ (2 * d + 7)) := by
  rw [sector_root_log_factor hc hk hp hx, logarithmicSectorWidth_count d hγ₀ (mul_pos hD hx),
    Real.mul_rpow hD.le hx.le]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hexp : (d : ℝ) / 2 + 1 + 3 * ((d : ℝ) + 4) / 2 = (2 * d + 7 : ℕ) := by
    push_cast
    ring
  rw [← Real.rpow_natCast x (2 * d + 7), ← hexp, Real.rpow_add hx, Real.rpow_add hx, Real.rpow_one]
  ring

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0832
