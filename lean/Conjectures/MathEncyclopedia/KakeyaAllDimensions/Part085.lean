import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part068
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part070
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part072
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part075

noncomputable section WrapFile0795
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def latticeWavePart {d : ℕ} {ι : Type*} [Fintype ι]
    (L : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ) :=
  OAI.Analysis.Calculus.Current.cutoffCurrent OAI.Analysis.Calculus.Current.phaseCutoff a
    (OAI.Analysis.Calculus.Current.averagedWaveCurrent (latticeKernelMeasure L h) (latticeCubeShift L) κ cR cI v) x z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeWavePart_lateral_norm_le {d : ℕ} {ι : Type*} [Fintype ι]
    (L : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a R C k : ℝ) (hh : 0 < h) (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hκ : ∀ j, 0 < κ j) (hk : ∀ j, k ≤ κ j)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hY : z none ≠ 0)
    (hR : ∀ j, κ j / ‖z none‖ ≤ R) (hC : ∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C)
    (hv : ∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600)
    (hr : OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a z = 0) :
    ‖latticeWavePart L h a κ cR cI v x z‖ ≤ ((Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      (R ^ ((d : ℝ) / 2) * Real.exp (-(k * ‖z none‖ / 3200)) * C)) ^ 2 := by
  by_cases hg : OAI.Analysis.Calculus.Current.phaseCutoff (OAI.Analysis.Calculus.Current.phi z / (a : ℂ)) = 0
  · simp only [latticeWavePart, OAI.Analysis.Calculus.Current.cutoffCurrent, hg, zero_smul, norm_zero]
    positivity
  let := latticeKernelMeasure_isProbability L h hh
  apply (OAI.Analysis.Calculus.Current.cutoffCurrent_norm_le a _ x z).trans
  have hn := norm_integral_le_of_norm_le_const (μ := latticeKernelMeasure L h)
    (Filter.Eventually.of_forall fun t => OAI.Analysis.Calculus.Current.waveCurrent_lateral_norm_le a R C k hR0 hC0
      κ cR cI v hκ hk (x + latticeCubeShift L t) z hY hR hC hv hr hg)
  simpa [OAI.Analysis.Calculus.Current.averagedWaveCurrent, measureReal_def] using! hn

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeWavePart_lateral_power_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (L : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a R C k b M : ℝ) (hh : 0 < h) (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hκ : ∀ j, 0 < κ j) (hk : ∀ j, k ≤ κ j)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hY : z none ≠ 0)
    (hR : ∀ j, κ j / ‖z none‖ ≤ R) (hC : ∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C)
    (hv : ∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600)
    (hr : OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a z = 0)
    (hpoly : (Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      (R ^ ((d : ℝ) / 2) * C) ≤ h ^ (-b))
    (hlog : (b + M / 2) * Real.log h⁻¹ ≤ k * ‖z none‖ / 3200) :
    ‖latticeWavePart L h a κ cR cI v x z‖ ≤ h ^ M := by
  have he := OAI.Analysis.Calculus.Current.exp_neg_le_rpow_of_log_bound h (b + M / 2) _ hh hlog
  have hnonneg : 0 ≤ (Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      (R ^ ((d : ℝ) / 2) * C) := by positivity
  have hp := mul_le_mul hpoly he (Real.exp_nonneg _) (Real.rpow_nonneg hh.le _)
  have hpow : h ^ (-b) * h ^ (b + M / 2) = h ^ (M / 2) := by
    rw [← Real.rpow_add hh]
    congr 1
    ring
  rw [hpow] at hp
  have hsq := pow_le_pow_left₀ (mul_nonneg hnonneg (Real.exp_nonneg _)) hp 2
  have hsqpow : (h ^ (M / 2)) ^ 2 = h ^ M := by
    rw [pow_two, ← Real.rpow_add hh]
    congr 1
    ring
  rw [hsqpow] at hsq
  refine (latticeWavePart_lateral_norm_le L h a R C k hh hR0 hC0
    κ cR cI v hκ hk x z hY hR hC hv hr).trans ?_
  convert hsq using 1 ; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeRegularizedCurrent_normal_flux_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (L : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hY : z none ≠ 0) :
    ‖star (OAI.Analysis.Calculus.Current.fiberGradient (1 / 10) a z) ᵥ* latticeRegularizedCurrent L h a κ cR cI v x z‖ ≤
      ((d : ℝ) + 2) * ‖OAI.Analysis.Calculus.Current.fiberGradient (1 / 10) a z‖ * ‖latticeWavePart L h a κ cR cI v x z‖ := by
  have he : star (OAI.Analysis.Calculus.Current.fiberGradient (1 / 10) a z) ᵥ* latticeRegularizedCurrent L h a κ cR cI v x z =
      star (OAI.Analysis.Calculus.Current.fiberGradient (1 / 10) a z) ᵥ* latticeWavePart L h a κ cR cI v x z := by
    change _ ᵥ* (latticeWavePart L h a κ cR cI v x z +
      h ^ (50 * (d + 1)) • OAI.Analysis.Calculus.Current.fiberCofactor (1 / 10) a z) = _
    rw [Matrix.vecMul_add, Matrix.vecMul_smul, OAI.Analysis.Calculus.Current.fiberCofactor_normal_row_zero _ _ _ hY,
      smul_zero, add_zero]
  rw [he]
  simpa [OAI.Analysis.Calculus.Current.Index, norm_star, add_assoc] using OAI.Analysis.Calculus.Current.quaternion_vecMul_norm_le
    (star (OAI.Analysis.Calculus.Current.fiberGradient (1 / 10) a z)) (latticeWavePart L h a κ cR cI v x z)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalLatticeCurrent_lateral_power_flux_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (L : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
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
      physicalLatticeCurrent L h a κ cR cI v x‖ ≤
        (40 * ((d : ℝ) + 2) * ((d : ℝ) + 1) ^ 2) * h ^ (M - 1) := by
  let z := (physicalToNullCurrentPoint d x).2
  let q := (physicalToNullCurrentPoint d x).1
  have ha := hh.trans_le hha
  have hY : z none ≠ 0 := norm_pos_iff.mp (ha.trans_le hay)
  have hr' : OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a z = 0 :=
    (congrFun (physicalFullDefining_eq_null d a) x).symm.trans hr
  have hw := latticeWavePart_lateral_power_bound L h a R C k b M hh hR0 hC0
    κ cR cI v hκ hk q z hY hR hC hv hr' hpoly hlog
  have hg : ‖OAI.Analysis.Calculus.Current.fiberGradient (1 / 10) a z‖ ≤ 20 * ((d : ℝ) + 1) ^ 2 / h :=
    (OAI.Analysis.Calculus.Current.fiberGradient_norm_le a ha z hay hr'.le).trans
      (div_le_div_of_nonneg_left (by positivity) hh hha)
  have hn := latticeRegularizedCurrent_normal_flux_bound L h a κ cR cI v q z hY
  have hp := mul_le_mul (mul_le_mul_of_nonneg_left hg
    (show 0 ≤ (d : ℝ) + 2 by positivity)) hw (norm_nonneg _) (by positivity)
  have hb := hn.trans hp
  rw [physicalFullDefining_gradient d a x hY, physicalLatticeCurrent_eq_physicalMatrix]
  have hm := physicalMatrix_normal_row_bound
    (latticeRegularizedCurrent_isHermitian L h a hh κ cR cI v q z hY) (OAI.Analysis.Calculus.Current.fiberGradient (1 / 10) a z)
  refine hm.trans ((mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_)
  rw [Real.rpow_sub hh, Real.rpow_one]
  ring

end OAI.Analysis.PDE.Concentration
end
end WrapFile0795

noncomputable section WrapFile0796
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeWavePart_norm_le {d : ℕ} {ι : Type*} [Fintype ι]
    (L : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a R C : ℝ) (hh : 0 < h) (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ j, 0 < κ j)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hY : z none ≠ 0)
    (hR : ∀ j, κ j / ‖z none‖ ≤ R) (hC : ∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C)
    (hv : ∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600)
    (hr : OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a z ≤ 0) :
    ‖latticeWavePart L h a κ cR cI v x z‖ ≤ ((Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      (R ^ ((d : ℝ) / 2) * C)) ^ 2 := by
  let := latticeKernelMeasure_isProbability L h hh
  apply (OAI.Analysis.Calculus.Current.cutoffCurrent_norm_le a _ x z).trans
  have hpoint (t : OAI.Analysis.Calculus.Current.SpatialCube d) := OAI.Analysis.Calculus.Current.waveCurrent_norm_le_parameters
    κ cR cI v R C 0 hκ hR0 hC0 (x + latticeCubeShift L t) z hY hR hC
    (fun j i => OAI.Analysis.Calculus.Current.velocity_coordinate_le_one (v j) (hv j) i)
    (OAI.Analysis.Calculus.Current.fiber_ratio_coordinate_le_one a z hr)
    (fun j => mul_nonneg (div_nonneg (mul_nonneg (hκ j).le (norm_nonneg _)) (by norm_num))
      (Finset.sum_nonneg fun i _ => sq_nonneg _))
  have hn := norm_integral_le_of_norm_le_const (μ := latticeKernelMeasure L h)
    (Filter.Eventually.of_forall hpoint)
  simpa [latticeWavePart, OAI.Analysis.Calculus.Current.averagedWaveCurrent, measureReal_def] using! hn

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeWavePart_crude_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (L : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a N K C : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (_ : 0 ≤ N) (hK : 0 ≤ K) (hC0 : 0 ≤ C)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ j, 0 < κ j)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hy : h ≤ ‖z none‖)
    (hcount : (Fintype.card ι : ℝ) ≤ N / h ^ (d + 1))
    (hfreq : ∀ j, κ j ≤ K / h) (hC : ∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C)
    (hv : ∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600)
    (hr : OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a z ≤ 0) :
    ‖latticeWavePart L h a κ cR cI v x z‖ ≤
      (N * ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) * C)) ^ 2 / h ^ (5 * (d + 1)) := by
  have hY : z none ≠ 0 := norm_pos_iff.mp (hh.trans_le hy)
  have hb := latticeWavePart_norm_le L h a (K / h ^ 2) C hh (by positivity) hC0
    κ cR cI v hκ x z hY (fun j => OAI.Analysis.Calculus.Current.frequency_over_height_bound h K (κ j) _ hh
      (hκ j).le (hfreq j) hy) hC hv hr
  rw [OAI.Analysis.Calculus.Current.scale_rpow_half h K d hh hK] at hb
  have hcount' := mul_le_mul_of_nonneg_right hcount
    (show 0 ≤ ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) / h ^ d * C) by positivity)
  have hbase : (Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      (K ^ ((d : ℝ) / 2) / h ^ d * C) ≤
      N * ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) * C) / h ^ (2 * d + 1) := by
    convert hcount' using 1
    · ring
    · rw [show 2 * d + 1 = (d + 1) + d by omega, pow_add]
      ring
  have hsq := pow_le_pow_left₀ (by positivity) hbase 2
  have hpow : h ^ (5 * (d + 1)) ≤ h ^ (2 * (2 * d + 1)) :=
    pow_le_pow_of_le_one hh.le hh1 (by omega)
  calc
    _ ≤ (N * ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) * C) / h ^ (2 * d + 1)) ^ 2 := hb.trans hsq
    _ = (N * ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) * C)) ^ 2 / h ^ (2 * (2 * d + 1)) := by
      rw [div_pow, ← pow_mul, Nat.mul_comm (2 * d + 1) 2]
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hh _) hpow

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeRegularizedCurrent_crude_bound (d : ℕ) (N K C : ℝ)
    (hN : 0 ≤ N) (hK : 0 ≤ K) (hC0 : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (L : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) {ι : Type} [Fintype ι]
      (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
      (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ),
      0 < h → h ≤ 1 → h ≤ a → a ≤ ‖z none‖ →
      (∀ j, 0 < κ j) → (Fintype.card ι : ℝ) ≤ N / h ^ (d + 1) →
      (∀ j, κ j ≤ K / h) → (∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C) →
      (∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600) →
      OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a z ≤ 0 →
      ‖latticeRegularizedCurrent L h a κ cR cI v x z‖ ≤ D / h ^ (5 * (d + 1)) := by
  obtain ⟨B, hB, hcof⟩ := OAI.Analysis.Calculus.Current.regularizingCofactor_norm_bound d
  let W := (N * ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) * C)) ^ 2
  refine ⟨W + B, add_pos_of_nonneg_of_pos (sq_nonneg _) hB, ?_⟩
  intro L ι inst h a κ cR cI v x z hh hh1 hha hay hκ hcount hfreq hC hv hr
  have hw := latticeWavePart_crude_bound L h a N K C hh hh1 hN hK hC0
    κ cR cI v hκ x z (hha.trans hay) hcount hfreq hC hv hr
  have hc := hcof h a z hh hha hay hr
  have hp₁ : h ^ (48 * (d + 1)) ≤ 1 := pow_le_one₀ hh.le hh1
  have hp₂ : h ^ (5 * (d + 1)) ≤ 1 := pow_le_one₀ hh.le hh1
  have hc' : ‖h ^ (50 * (d + 1)) • OAI.Analysis.Calculus.Current.fiberCofactor (1 / 10) a z‖ ≤ B / h ^ (5 * (d + 1)) := by
    apply hc.trans
    calc
      _ ≤ B := mul_le_of_le_one_right hB.le hp₁
      _ ≤ B / h ^ (5 * (d + 1)) := (le_div_iff₀ (pow_pos hh _)).mpr
        (mul_le_of_le_one_right hB.le hp₂)
  change ‖latticeWavePart L h a κ cR cI v x z +
    h ^ (50 * (d + 1)) • OAI.Analysis.Calculus.Current.fiberCofactor (1 / 10) a z‖ ≤ _
  exact (norm_add_le _ _).trans ((add_le_add hw hc').trans_eq (by simp [W, add_div]))

end OAI.Analysis.PDE.Concentration
end
end WrapFile0796

noncomputable section WrapFile0782
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Metric Filter OAI.Analysis.Calculus.Current
open scoped ContDiff Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_small_velocity (d : ℕ) :
    IsOpen {η : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK η ∧ ‖gaussianVelocity η‖ < 1} := by
  apply isOpen_iff_mem_nhds.mpr
  intro η hη
  have hU : IsOpen {ξ : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK ξ} :=
    isOpen_lt (continuous_const : Continuous fun _ => (_ : ℝ)) continuous_gaussianFrequencyK
  have hv := ((contDiffOn_gaussianVelocity η hη.1).contDiffAt (hU.mem_nhds hη.1)).continuousAt
  filter_upwards [hU.mem_nhds hη.1, hv.norm.eventually (Iio_mem_nhds hη.2)] with ξ hξ hvξ
  exact ⟨hξ, hvξ⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_recovery_sector_cutoffs {d : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hv : ∀ η ∈ K, ‖gaussianVelocity η‖ < 1) (A : ℝ) :
    ∃ (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ) (Rχ : ℝ),
      ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) ∧
      (∀ η ∈ tsupport ρ, ‖gaussianVelocity η‖ ≤ 1) ∧
      tsupport χ ⊆ closedBall 0 Rχ ∧ (∀ η ∈ K, ρ η = 1) ∧
      (∀ W : TransverseSpace d, ‖W‖ ≤ Real.sqrt 12 * A → χ W = 1) := by
  obtain ⟨ρ, hρ, hcρ, hsρ, heρ⟩ := exists_compact_complex_cutoff hK (isOpen_small_velocity d)
    (fun η hη => ⟨hpos η hη, hv η hη⟩)
  obtain ⟨χ, hχ, hcχ, hsχ, heχ⟩ := exists_compact_complex_cutoff
    (isCompact_closedBall (0 : TransverseSpace d) (Real.sqrt 12 * A))
    (isOpen_ball : IsOpen (ball (0 : TransverseSpace d) (Real.sqrt 12 * A + 1)))
    (closedBall_subset_ball (by linarith))
  refine ⟨ρ, χ, Real.sqrt 12 * A + 1, hρ, hcρ, hχ, hcχ,
    fun η hη => (hsρ hη).1, fun η hη => (hsρ hη).2.le,
    hsχ.trans ball_subset_closedBall, heρ, ?_⟩
  intro W hW
  exact heχ W (by simpa only [mem_closedBall, dist_zero_right] using hW)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem output_recovery_power {d : ℕ} {h L : ℝ} (hL : 0 ≤ L) :
    (h ^ d * L ^ ((gaussianDerivativeOrder d : ℝ) / 2 + d / 2)) ^ 2 =
      h ^ (2 * d) * L ^ ((gaussianDerivativeOrder d : ℝ) + d) := by
  rw [mul_pow, ← Real.rpow_mul_natCast hL, ← pow_mul]
  congr 1
  · congr 1 ; omega
  · congr 1
    norm_num
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_sector_density_recovery {d : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hv : ∀ η ∈ K, ‖gaussianVelocity η‖ < 1) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
      (h L : ℝ), 0 < h → 10000 ≤ L → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ), (∀ k, 0 < κ k) →
      (∀ k i, ∃ m : ℤ, inner ℝ (packetSpatialFrequency (κ k) (v k))
        (R (EuclideanSpace.single i 1)) = (m : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      ∀ (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (τ : ℂ), h * L ≤ ‖τ‖ → ‖τ‖ ≤ 4 * (h * L) →
      ∀ q : Option (Fin d) → ℂ, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) τ q ≤ 0 →
      ‖OAI.Analysis.Calculus.Current.phi (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) / (h * L : ℝ)‖ ≤ 1 / 100 →
      ‖transverseRatio (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)‖ ≤ 2 * (Real.sqrt L)⁻¹ →
      ∀ y y' : OAI.Analysis.Calculus.Current.SpatialSpace d, ‖y - y'‖ ≤ h →
      ‖packetBaseWave κ cR cI v x y‖ ^ 2 ≤
        C * h ^ (2 * d) * L ^ ((gaussianDerivativeOrder d : ℝ) + d) *
          OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h (h * L) κ cR cI v
            (x - nullSpatialShift y') (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)) := by
  obtain ⟨ρ, χ, Rχ, hρ, hcρ, hχ, hcχ, hpρ, hvρ, hsχ, heρ, heχ⟩ :=
    exists_recovery_sector_cutoffs hK hpos hv A
  obtain ⟨C, hC, hb⟩ := packet_density_recovery hρ hcρ hχ hcχ hpρ hvρ Rχ (2 * Real.sqrt 12) hsχ
  let σ : ℝ := (gaussianDerivativeOrder d : ℝ) / 2 + d / 2
  have hσ : 0 ≤ σ := by dsimp [σ]; positivity
  let P : ℝ := (12 : ℝ) ^ σ
  refine ⟨C ^ 2 * P ^ 2 * 3 ^ (d + 3) + 1, by positivity, ?_⟩
  intro R h L hh hL ι _ κ cR cI v hκ hm hf hs x τ ht ht' q hr hp hW y y' hy
  have hL0 : 0 < L := by linarith
  have ha : 0 < h * L := mul_pos hh hL0
  obtain ⟨hyl, hyu⟩ := physical_input_height (h * L) τ q ha ht ht' hr
  let ℓ := ‖OAI.Analysis.Calculus.Current.physicalEmbedding τ q none‖ / h
  have hl : L ≤ ℓ := (le_div_iff₀ hh).mpr (by nlinarith)
  have hu : ℓ ≤ 12 * L := (div_le_iff₀ hh).mpr (by nlinarith)
  have he : ‖OAI.Analysis.Calculus.Current.physicalEmbedding τ q none‖ = h * ℓ := by dsimp [ℓ]; field_simp
  have hsqrt : Real.sqrt ℓ ≤ Real.sqrt 12 * Real.sqrt L := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 12)]
    exact Real.sqrt_le_sqrt hu
  have hRW : Real.sqrt ℓ * ‖transverseRatio (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)‖ ≤ 2 * Real.sqrt 12 := by
    calc
      _ ≤ (Real.sqrt 12 * Real.sqrt L) * (2 * (Real.sqrt L)⁻¹) :=
        mul_le_mul hsqrt hW (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hcut (k : ι) : radialAngularCutoff ρ χ (Real.sqrt ℓ)
      (h • packetSpatialFrequency (κ k) (v k)) = 1 :=
    scaled_sector_cutoff_eq_one hA hL0 (hL0.le.trans hl) hu heχ (heρ _ (hf k)) (hs k)
  have hraw := hb R h ℓ (h * L) hh (by linarith) ha.ne' κ cR cI v hκ x
    (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) he (transverseRatio_norm_le_one (h * L) _ hr) hRW hcut hm hr hp y y' hy
  have hμ : 0 ≤ OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h (h * L) κ cR cI v
      (x - nullSpatialShift y') (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)) := by
    have hh' := smoothed_gaussian_zero_le_density R ρ χ hh (by linarith) (h * L) ha.ne'
      κ cR cI v hκ x (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) he hcut hm hr hp y'
    exact (smoothedSquare_nonneg hh _ _).trans hh'
  have hpow : ℓ ^ σ ≤ P * L ^ σ := by
    calc
      _ ≤ (12 * L) ^ σ := Real.rpow_le_rpow (hL0.le.trans hl) hu hσ
      _ = _ := Real.mul_rpow (by norm_num) hL0.le
  have hbpow : (C * h ^ d * ℓ ^ σ) ^ 2 ≤ C ^ 2 * P ^ 2 * (h ^ d * L ^ σ) ^ 2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ C * h ^ d * ℓ ^ σ by positivity)
      (mul_le_mul_of_nonneg_left hpow (show 0 ≤ C * h ^ d by positivity)) 2
    convert h using 1 ; ring
  apply hraw.trans
  have hmain := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hbpow (show 0 ≤ (3 : ℝ) ^ (d + 3) by positivity)) hμ
  dsimp only [σ] at hmain
  rw [output_recovery_power hL0.le] at hmain
  nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hh.le (2 * d))
    (Real.rpow_nonneg hL0.le ((gaussianDerivativeOrder d : ℝ) + d))) hμ]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0782

noncomputable section WrapFile0800
noncomputable section
namespace OAI.Analysis.PDE.Concentration

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem output_normalized_power (n : ℕ) {C h L w : ℝ}
    (hC : 0 < C) (hh : 0 < h) (hL : 0 < L) (hw : 0 ≤ w) :
    (w ^ 2 / (C * h ^ (2 * (n + 1)) *
      L ^ ((gaussianDerivativeOrder (n + 1) : ℝ) + (n + 1)))) ^
        (((n : ℝ) + 2) / ((n : ℝ) + 1)) =
    (C ^ (((n : ℝ) + 2) / ((n : ℝ) + 1)))⁻¹ * (h ^ (2 * (n + 2)))⁻¹ *
      L ^ (-(((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        ((gaussianDerivativeOrder (n + 1) : ℝ) + (n + 1))) *
      w ^ (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))) := by
  let q : ℝ := ((n : ℝ) + 2) / ((n : ℝ) + 1)
  let M : ℝ := gaussianDerivativeOrder (n + 1)
  have hwq : (w ^ 2) ^ q = w ^ (2 * q) := by
    rw [← Real.rpow_natCast w 2, ← Real.rpow_mul hw]
    norm_num
  have hhq : (h ^ (2 * (n + 1))) ^ q = h ^ (2 * (n + 2)) := by
    rw [← Real.rpow_natCast h (2 * (n + 1)), ← Real.rpow_mul hh.le, ← Real.rpow_natCast h (2 * (n + 2))]
    congr 1
    dsimp [q]
    push_cast
    field_simp
  have hLq : (L ^ (M + (n + 1))) ^ q = L ^ ((M + (n + 1)) * q) :=
    (Real.rpow_mul hL.le _ _).symm
  change (w ^ 2 / (C * h ^ (2 * (n + 1)) * L ^ (M + (n + 1)))) ^ q =
    (C ^ q)⁻¹ * (h ^ (2 * (n + 2)))⁻¹ * L ^ (-q * (M + (n + 1))) * w ^ (2 * q)
  rw [Real.div_rpow (sq_nonneg _) (by positivity), hwq,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC.le (by positivity), hhq, hLq]
  rw [show -q * (M + (n + 1)) = -((M + (n + 1)) * q) by ring, Real.rpow_neg hL.le]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem output_logarithmic_scale (n : ℕ) {L : ℝ} (hL : 0 < L) :
    L ^ (n + 3) *
      L ^ (-(((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        ((gaussianDerivativeOrder (n + 1) : ℝ) + (n + 1))) =
      L ^ (1 - (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        (gaussianDerivativeOrder (n + 1) : ℝ)) := by
  rw [← Real.rpow_natCast L (n + 3), ← Real.rpow_add hL]
  congr 1
  push_cast
  field_simp
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem output_volume_weight_scale (n : ℕ) (c v C : ℝ) {h L : ℝ}
    (hh : 0 < h) (hL : 0 < L) :
    (c * h ^ 2) * (v * h ^ (2 * (n + 2)) * L ^ (n + 3)) *
      ((C ^ (((n : ℝ) + 2) / ((n : ℝ) + 1)))⁻¹ * (h ^ (2 * (n + 2)))⁻¹ *
        L ^ (-(((n : ℝ) + 2) / ((n : ℝ) + 1)) *
          ((gaussianDerivativeOrder (n + 1) : ℝ) + (n + 1)))) =
      (c * v / C ^ (((n : ℝ) + 2) / ((n : ℝ) + 1))) * h ^ 2 *
        L ^ (1 - (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
          (gaussianDerivativeOrder (n + 1) : ℝ)) := by
  calc
    _ = (c * v / C ^ (((n : ℝ) + 2) / ((n : ℝ) + 1))) * h ^ 2 *
      (L ^ (n + 3) * L ^ (-(((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        ((gaussianDerivativeOrder (n + 1) : ℝ) + (n + 1)))) := by
      field_simp
    _ = _ := by rw [output_logarithmic_scale n hL]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0800

noncomputable section WrapFile1730
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_small_linear_perturbation (M : ℝ) (hM : 0 ≤ M) :
    ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, |t| < d → ∀ B : E →L[ℝ] E,
      ‖B‖ ≤ M → (ContinuousLinearMap.id ℝ E + t • B).IsInvertible := by
  have hi : (ContinuousLinearMap.id ℝ E).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hi.eventually_nhds
  refine ⟨ε / (M + 1), div_pos hε (by positivity), ?_⟩
  intro t ht B hB
  apply hball
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  calc
    |t| * ‖B‖ ≤ |t| * M := mul_le_mul_of_nonneg_left hB (abs_nonneg t)
    _ ≤ |t| * (M + 1) := by gcongr; linarith
    _ < ε := (lt_div_iff₀ (by positivity : 0 < M + 1)).mp ht

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_add_smul_id {g : E → E} (hg : Differentiable ℝ g) (t : ℝ) (x : E) :
    fderiv ℝ (fun y ↦ y + t • g y) x =
      ContinuousLinearMap.id ℝ E + t • fderiv ℝ g x := by
  exact ((hasFDerivAt_id x).add ((hg x).hasFDerivAt.const_smul t)).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_small_displacement_inverse [Nontrivial E]
    {g : E → E} {K : NNReal} (hg : ContDiff ℝ ∞ g) (hK : LipschitzWith K g) :
    ∃ d : ℝ, 0 < d ∧
      (∀ t : ℝ, |t| < d → Function.Bijective (fun x ↦ x + t • g x)) ∧
      ContDiffOn ℝ ∞
        (fun p : ℝ × E ↦ Function.invFun (fun x ↦ x + p.1 • g x) p.2)
        {p | |p.1| < d} := by
  obtain ⟨d, hd, hderiv⟩ := exists_uniform_small_linear_perturbation (E := E) (K : ℝ) K.coe_nonneg
  let a : ℝ := min d ((K + 1 : ℝ)⁻¹)
  have ha : 0 < a := lt_min hd (inv_pos.mpr (by positivity))
  have hbij (t : ℝ) (ht : |t| < a) : Function.Bijective (fun x ↦ x + t • g x) := by
    have hc : ‖t‖₊ * K < 1 := by
      change |t| * (K : ℝ) < 1
      have hta : |t| < (K + 1 : ℝ)⁻¹ := lt_of_lt_of_le ht (min_le_right _ _)
      calc
        |t| * (K : ℝ) ≤ |t| * (K + 1 : ℝ) := by gcongr; linarith
        _ < 1 := (lt_div_iff₀ (by positivity : 0 < (K : ℝ) + 1)).mp (by simpa only [one_div] using hta)
    have hl : LipschitzWith (‖t‖₊ * K) (fun x ↦ t • g x) := by
      rw [lipschitzWith_iff_norm_sub_le]
      intro x y
      rw [← smul_sub, norm_smul]
      change ‖t‖ * ‖g x - g y‖ ≤ (‖t‖ * (K : ℝ)) * ‖x-y‖
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hK.norm_sub_le x y) (norm_nonneg t)
    obtain ⟨H, hH⟩ := exists_homeomorph_of_lipschitz_displacement
      (fun x ↦ t • g x) hl hc
    have heq : (fun x ↦ x + t • g x) = H := funext (fun x ↦ (hH x).symm)
    rw [heq]
    exact H.bijective
  refine ⟨a, ha, hbij, ?_⟩
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_parametric_invFun (fun p : ℝ × E ↦ p.2 + p.1 • g p.2) (by simp)
  · have hopen : IsOpen {t : ℝ | |t| < a} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hopen.mem_nhds hp] with t ht
    exact hbij t ht
  · exact (contDiff_snd.add (contDiff_fst.smul (hg.comp contDiff_snd))).contDiffAt
  · rw [fderiv_add_smul_id (hg.differentiable (by simp))]
    exact hderiv p.1 (lt_of_lt_of_le hp (min_le_left _ _)) _
      (norm_fderiv_le_of_lipschitz ℝ hK)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_cutoffShift_inverse [Nontrivial E]
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (v : E) :
    ∃ d : ℝ, 0 < d ∧
      (∀ t : ℝ, |t| < d → Function.Bijective (cutoffShift η v t)) ∧
      ContDiffOn ℝ ∞
        (fun p : ℝ × E ↦ Function.invFun (cutoffShift η v p.1) p.2)
        {p | |p.1| < d} := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hη (by simp)
  have hl : LipschitzWith (K * ‖v‖₊) (fun x ↦ η x • v) := by
    simpa using cutoffShift_displacement_lipschitz hK v 1
  have he (t : ℝ) : cutoffShift η v t = fun x ↦ x + t • (η x • v) := by
    funext x
    simp only [cutoffShift, mul_smul]
  simp_rw [he]
  exact exists_smooth_small_displacement_inverse (g := fun x ↦ η x • v)
    (hη.smul contDiff_const) hl

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1730

noncomputable section WrapFile1731
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_slice_right {h : ℝ × E → E} (hh : Differentiable ℝ h) (t : ℝ) (x : E) :
    fderiv ℝ (fun y ↦ h (t, y)) x =
      (fderiv ℝ h (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  have hi : HasFDerivAt (fun y : E ↦ (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x := by
    change HasFDerivAt (fun y : E ↦ (t, y))
      ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) x
    simpa only [id_eq] using (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  exact ((hh (t, x)).hasFDerivAt.comp x hi).fderiv

omit [CompleteSpace E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eventually_uniform_fderiv_small
    {h : ℝ × E → E} (hh : ContDiff ℝ ∞ h) {K : Set E} (hK : IsCompact K)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) (hzero : ∀ x, h (0, x) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, ‖fderiv ℝ (fun y ↦ h (t, y)) x‖ < ε := by
  let D : ℝ × E → E →L[ℝ] E := fun p ↦
    (fderiv ℝ h p).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hD : Continuous D :=
    (hh.continuous_fderiv (by simp)).clm_comp continuous_const
  have hslice (t : ℝ) (x : E) : fderiv ℝ (fun y ↦ h (t, y)) x = D (t, x) :=
    fderiv_slice_right (hh.differentiable (by simp)) t x
  have hDzero (x : E) : D (0, x) = 0 := by
    rw [← hslice]
    have he : (fun y ↦ h (0, y)) = fun _ ↦ (0 : E) := funext hzero
    rw [he]
    exact (hasFDerivAt_const (0 : E) x).fderiv
  have hk : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, ‖D (t, x)‖ < ε := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    exact hD.norm.continuousAt.eventually_lt continuousAt_const (by simpa [hDzero] using hε)
  filter_upwards [hk] with t ht x
  by_cases hx : x ∈ K
  · simpa only [hslice] using ht x hx
  · have he : (fun y ↦ h (t, y)) =ᶠ[𝓝 x] fun _ ↦ (0 : E) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact hs t y hy
    rw [he.fderiv_eq, (hasFDerivAt_const (0 : E) x).fderiv, norm_zero]
    exact hε

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_compact_deformation_inverse [Nontrivial E]
    {h : ℝ × E → E} (hh : ContDiff ℝ ∞ h) {K : Set E} (hK : IsCompact K)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) (hzero : ∀ x, h (0, x) = 0) :
    ∃ d : ℝ, 0 < d ∧
      (∀ t : ℝ, |t| < d → Function.Bijective (fun x ↦ x + h (t, x))) ∧
      ContDiffOn ℝ ∞
        (fun p : ℝ × E ↦ Function.invFun (fun x ↦ x + h (p.1, x)) p.2)
        {p | |p.1| < d} := by
  have hi : (ContinuousLinearMap.id ℝ E).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hi.eventually_nhds
  let c : NNReal := ⟨min (1/2) ε, lt_min (by norm_num) hε |>.le⟩
  have hc : 0 < (c : ℝ) := lt_min (by norm_num) hε
  obtain ⟨d, hd, hb⟩ := Metric.mem_nhds_iff.mp (eventually_uniform_fderiv_small hh hK hs hzero hc)
  have hsmall (t : ℝ) (ht : |t| < d) (x : E) :
      ‖fderiv ℝ (fun y ↦ h (t, y)) x‖ < (c : ℝ) := by
    apply hb
    simpa only [mem_ball, Real.dist_eq, sub_zero] using ht
  have hbij (t : ℝ) (ht : |t| < d) : Function.Bijective (fun x ↦ x + h (t, x)) := by
    have hl : LipschitzWith c (fun x ↦ h (t, x)) := by
      apply lipschitzWith_of_nnnorm_fderiv_le
        ((hh.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
      intro x
      exact (hsmall t ht x).le
    have hc1 : c < 1 := by
      change min (1/2 : ℝ) ε < 1
      exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    obtain ⟨H, hH⟩ := exists_homeomorph_of_lipschitz_displacement _ hl hc1
    have he : (fun x ↦ x + h (t, x)) = H := funext (fun x ↦ (hH x).symm)
    rw [he]
    exact H.bijective
  refine ⟨d, hd, hbij, ?_⟩
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_parametric_invFun (fun p : ℝ × E ↦ p.2 + h p) (by simp)
  · have hopen : IsOpen {t : ℝ | |t| < d} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hopen.mem_nhds hp] with t ht
    exact hbij t ht
  · exact (contDiff_snd.add hh).contDiffAt
  · let x := Function.invFun (fun x ↦ x + h (p.1, x)) p.2
    change (fderiv ℝ (fun y ↦ y + h (p.1, y)) x).IsInvertible
    have hsmooth : Differentiable ℝ (fun y ↦ h (p.1, y)) :=
      (hh.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have hder : fderiv ℝ (fun y ↦ y + h (p.1, y)) x =
        ContinuousLinearMap.id ℝ E + fderiv ℝ (fun y ↦ h (p.1, y)) x :=
      ((hasFDerivAt_id x).add (hsmooth x).hasFDerivAt).fderiv
    rw [hder]
    apply hball
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (hsmall p.1 hp _).trans_le (min_le_right _ _)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1731

noncomputable section WrapFile1734
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.SmoothExtension

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [Nontrivial E] [AddCommGroup T]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_periodic_deformation_inverse
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K)
    (hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w)
    (h : ℝ × E → E) (hh : ContDiff ℝ ∞ h)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) (hzero : ∀ x, h (0, x) = 0) :
    ∃ d : ℝ, 0 < d ∧
      (∀ t : ℝ, |t| < d → Function.Bijective (periodicPerturbation L (fun x ↦ h (t, x)))) ∧
      ContDiffOn ℝ ∞
        (fun p : ℝ × E ↦ Function.invFun (periodicPerturbation L (fun x ↦ h (p.1, x))) p.2)
        {p | |p.1| < d} := by
  classical
  obtain ⟨d, hd, hbij, hInv⟩ := exists_smooth_compact_deformation_inverse hh hK hs hzero
  let g : ℝ × E → E := fun p ↦
    if |p.1| < d then Function.invFun (fun x ↦ x + h (p.1, x)) p.2 - p.2 else 0
  have hfg (t : ℝ) (ht : |t| < d) (x : E) :
      (x + g (t, x)) + h (t, x + g (t, x)) = x := by
    have he := Function.invFun_eq ((hbij t ht).surjective x)
    simpa only [g, ite_eq_left ht, add_sub_cancel] using he
  have hgf (t : ℝ) (ht : |t| < d) (x : E) :
      (x + h (t, x)) + g (t, x + h (t, x)) = x := by
    apply (hbij t ht).injective
    exact hfg t ht (x + h (t, x))
  have gs : ∀ t x, x ∉ K → g (t, x) = 0 := by
    intro t x hx
    by_cases ht : |t| < d
    · have he : x + g (t, x) = x := by
        apply (hbij t ht).injective
        dsimp only
        rw [hfg t ht, hs t x hx, add_zero]
      exact (add_eq_left.mp he)
    · simp [g, ht]
  have hI : IsOpen {t : ℝ | |t| < d} := isOpen_lt continuous_abs continuous_const
  have hg : ContDiffOn ℝ ∞ g {p | |p.1| < d} := by
    apply (hInv.sub contDiffOn_snd).congr
    intro p hp
    change |p.1| < d at hp
    simp [g, hp]
  have hperbij (t : ℝ) (ht : |t| < d) :
      Function.Bijective (periodicPerturbation L (fun x ↦ h (t, x))) :=
    periodicPerturbation_bijective L _ _ (hs t) (gs t) hdis (hgf t ht) (hfg t ht)
  refine ⟨d, hd, hperbij, ?_⟩
  have hpG : ContDiffOn ℝ ∞
      (fun p : ℝ × E ↦ periodicPerturbation L (fun x ↦ g (p.1, x)) p.2)
      {p | |p.1| < d} := by
    exact contDiffOn_snd.add (contDiffOn_parametricPeriodization L hL hK g gs hI hg)
  apply hpG.congr
  intro p hp
  apply (hperbij p.1 hp).injective
  rw [Function.invFun_eq ((hperbij p.1 hp).surjective p.2)]
  exact (periodicPerturbation_leftInverse L _ _ (gs p.1) (hs p.1) hdis (hfg p.1 hp) p.2).symm

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1734

noncomputable section WrapFile1735
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.SmoothExtension OAI.Analysis.PDE.Elliptic

variable {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [AddCommGroup T]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_chart_shift
    (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    (r : E → ℝ) (hrp : ∀ x z, r (x + L z) = r x)
    {G P : E → E} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    {a : E} (hG0 : G 0 = a)
    (hinv : (fun z ↦ P (G z)) =ᶠ[𝓝 (0 : E)] id)
    (ℓ : E →L[ℝ] ℝ) (c : ℝ)
    (hlevel : ∀ z ∈ ball (0 : E) 1, r (G z) = c + ℓ z)
    (v : E) (hv : ℓ v = 0) :
    ∃ Φ : ℝ × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0, x) = x) ∧
      (∀ t : ℝ, |t| < d → Function.Bijective (fun x ↦ Φ (t, x))) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ Function.invFun (fun x ↦ Φ (p.1, x)) p.2)
        {p | |p.1| < d} ∧
      (∀ t x z, Φ (t, x + L z) = Φ (t, x) + L z) ∧
      (∀ t : ℝ, |t| < d → ∀ x, r (Φ (t, x)) = r x) ∧
      ((fun p : ℝ × E ↦ Φ (p.1, G p.2)) =ᶠ[𝓝 (0, (0 : E))]
        (fun p ↦ G (p.2 + p.1 • v))) := by
  classical
  obtain ⟨hPa, R₀, hR₀, U, hU, haU, hRU, hGP, hPU⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_inverse_chart_neighborhood (hP.of_le (by simp)) (hG.of_le (by simp))
      hG0 hinv (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨gap, hgap, hgapL⟩ := OAI.Analysis.Calculus.SmoothExtension.exists_positive_period_gap L hLi hL
  let R : ℝ := min R₀ (gap/4)
  have hR : 0 < R := lt_min hR₀ (by positivity)
  have hRR : R ≤ R₀ := min_le_left _ _
  have hRg : 2 * R < gap := by
    have : R ≤ gap/4 := min_le_right _ _
    linarith
  let K : Set E := closedBall a R
  have hK : IsCompact K := isCompact_closedBall a R
  have hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w :=
    disjoint_period_translates_of_radius L hgapL hRg a
  obtain ⟨ρ, η, hρ, hη, hηc, hρoff, hηW, hplateau, hρone, hηone⟩ :=
    exists_nested_chart_cutoffs hG.continuous hG0 hR
  have hρU : Function.support ρ ⊆ U := by
    intro x hx
    have hdist : dist x a < R := by
      by_contra hn
      exact hx (hρoff x (le_of_not_gt hn))
    exact hRU (hdist.le.trans hRR)
  let h : ℝ × E → E := fun p ↦ chartShiftDisplacement G P ρ η v p.1 p.2
  have hh : ContDiff ℝ ∞ h := contDiff_chartShiftDisplacement hG hP hρ hη v
  have hs : ∀ t x, x ∉ K → h (t, x) = 0 := by
    intro t x hx
    exact chartShiftDisplacement_eq_zero G P ρ η v t
      (hρoff x (le_of_not_ge hx))
  have hz : ∀ x, h (0, x) = 0 := chartShiftDisplacement_zero G P ρ η v
  obtain ⟨d₀, hd₀, hb, hInv⟩ := exists_smooth_periodic_deformation_inverse L hL hK hdis h hh hs hz
  obtain ⟨d₁, hd₁, hsb, _⟩ := exists_smooth_cutoffShift_inverse hη hηc v
  let d : ℝ := min d₀ d₁
  have hd : 0 < d := lt_min hd₀ hd₁
  let Φ : ℝ × E → E := fun p ↦ periodicPerturbation L (fun x ↦ h (p.1, x)) p.2
  have hΦ : ContDiff ℝ ∞ Φ :=
    contDiff_snd.add (contDiff_parametricPeriodization L hL hK h hs hh)
  refine ⟨Φ, d, hd, hΦ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change x + (∑' z, h (0, x + L z)) = x
    simp only [hz, tsum_zero, add_zero]
  · intro t ht
    exact hb t (ht.trans_le (min_le_left _ _))
  · apply hInv.mono
    intro p hp
    change |p.1| < d₀
    exact (show |p.1| < d from hp).trans_le (min_le_left _ _)
  · intro t x z
    exact periodicPerturbation_add L _ z x
  · intro t ht x
    apply periodicPerturbation_preserves_level L _ r (hs t) hdis hrp
    intro y
    apply chartShiftDisplacement_preserves_level G P ρ η r v t hρU hηW hPU hGP
    · intro z hz hne
      rw [← hGP z hz]
      exact hplateau (P z) hne
    · exact (hsb t (ht.trans_le (min_le_right _ _))).injective
    · exact hlevel
    · exact hv
  · have hρG : (fun z ↦ ρ (G z)) =ᶠ[𝓝 (0 : E)] fun _ ↦ 1 := by
      exact hρone.comp_tendsto (by simpa only [hG0] using hG.continuous.tendsto (0 : E))
    have hGK : ∀ᶠ z in 𝓝 (0 : E), G z ∈ K := by
      have hbK : K ∈ 𝓝 a := closedBall_mem_nhds a hR
      exact (show Tendsto G (𝓝 (0 : E)) (𝓝 a) by
        simpa only [hG0] using hG.continuous.tendsto (0 : E)).eventually hbK
    filter_upwards [(continuous_snd.tendsto (0, (0 : E))).eventually hinv,
      (continuous_snd.tendsto (0, (0 : E))).eventually hρG,
      (continuous_snd.tendsto (0, (0 : E))).eventually hηone,
      (continuous_snd.tendsto (0, (0 : E))).eventually hGK] with p hpg hrho heta hgk
    change periodicPerturbation L (fun x ↦ h (p.1, x)) (G p.2) = _
    have he := periodicPerturbation_at L (fun x ↦ h (p.1, x)) (hs p.1) hdis
      (G p.2) 0 (by simpa only [map_zero, add_zero] using hgk)
    simp only [map_zero, add_zero] at he
    rw [he]
    change G p.2 + ρ (G p.2) • (G (cutoffShift η v p.1 (P (G p.2))) - G (P (G p.2))) = _
    change P (G p.2) = p.2 at hpg
    rw [hrho, one_smul, hpg]
    simp only [cutoffShift, heta, mul_one, add_sub_cancel]

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1735

noncomputable section WrapFile1911
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

namespace ParameterDeformation

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace Z] [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_slice_right {h : Z × E → E} (hh : Differentiable ℝ h) (t : Z) (x : E) :
    fderiv ℝ (fun y ↦ h (t, y)) x =
      (fderiv ℝ h (t, x)).comp (ContinuousLinearMap.inr ℝ Z E) := by
  have hi : HasFDerivAt (fun y : E ↦ (t, y)) (ContinuousLinearMap.inr ℝ Z E) x := by
    change HasFDerivAt (fun y : E ↦ (t, y))
      ((0 : E →L[ℝ] Z).prod (ContinuousLinearMap.id ℝ E)) x
    simpa only [id_eq] using (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  exact ((hh (t, x)).hasFDerivAt.comp x hi).fderiv

omit [CompleteSpace Z] [CompleteSpace E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eventually_uniform_fderiv_small
    {h : Z × E → E} (hh : ContDiff ℝ ∞ h) {K : Set E} (hK : IsCompact K)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) (hzero : ∀ x, h (0, x) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : Z), ∀ x, ‖fderiv ℝ (fun y ↦ h (t, y)) x‖ < ε := by
  let D : Z × E → E →L[ℝ] E := fun p ↦
    (fderiv ℝ h p).comp (ContinuousLinearMap.inr ℝ Z E)
  have hD : Continuous D :=
    (hh.continuous_fderiv (by simp)).clm_comp continuous_const
  have hslice (t : Z) (x : E) : fderiv ℝ (fun y ↦ h (t, y)) x = D (t, x) :=
    ParameterDeformation.fderiv_slice_right (hh.differentiable (by simp)) t x
  have hDzero (x : E) : D (0, x) = 0 := by
    rw [← hslice]
    have he : (fun y ↦ h (0, y)) = fun _ ↦ (0 : E) := funext hzero
    rw [he]
    exact (hasFDerivAt_const (0 : E) x).fderiv
  have hk : ∀ᶠ t in 𝓝 (0 : Z), ∀ x ∈ K, ‖D (t, x)‖ < ε := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    exact hD.norm.continuousAt.eventually_lt continuousAt_const (by simpa [hDzero] using hε)
  filter_upwards [hk] with t ht x
  by_cases hx : x ∈ K
  · simpa only [hslice] using ht x hx
  · have he : (fun y ↦ h (t, y)) =ᶠ[𝓝 x] fun _ ↦ (0 : E) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact hs t y hy
    rw [he.fderiv_eq, (hasFDerivAt_const (0 : E) x).fderiv, norm_zero]
    exact hε

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_compact_deformation_inverse [Nontrivial E]
    {h : Z × E → E} (hh : ContDiff ℝ ∞ h) {K : Set E} (hK : IsCompact K)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) (hzero : ∀ x, h (0, x) = 0) :
    ∃ d : ℝ, 0 < d ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (fun x ↦ x + h (t, x))) ∧
      ContDiffOn ℝ ∞
        (fun p : Z × E ↦ Function.invFun (fun x ↦ x + h (p.1, x)) p.2)
        {p | ‖p.1‖ < d} := by
  have hi : (ContinuousLinearMap.id ℝ E).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hi.eventually_nhds
  let c : NNReal := ⟨min (1/2) ε, lt_min (by norm_num) hε |>.le⟩
  have hc : 0 < (c : ℝ) := lt_min (by norm_num) hε
  obtain ⟨d, hd, hb⟩ := Metric.mem_nhds_iff.mp (ParameterDeformation.eventually_uniform_fderiv_small hh hK hs hzero hc)
  have hsmall (t : Z) (ht : ‖t‖ < d) (x : E) :
      ‖fderiv ℝ (fun y ↦ h (t, y)) x‖ < (c : ℝ) := by
    apply hb
    simpa only [mem_ball, dist_zero_right] using ht
  have hbij (t : Z) (ht : ‖t‖ < d) : Function.Bijective (fun x ↦ x + h (t, x)) := by
    have hl : LipschitzWith c (fun x ↦ h (t, x)) := by
      apply lipschitzWith_of_nnnorm_fderiv_le
        ((hh.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
      intro x
      exact (hsmall t ht x).le
    have hc1 : c < 1 := by
      change min (1/2 : ℝ) ε < 1
      exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    obtain ⟨H, hH⟩ := exists_homeomorph_of_lipschitz_displacement _ hl hc1
    have he : (fun x ↦ x + h (t, x)) = H := funext (fun x ↦ (hH x).symm)
    rw [he]
    exact H.bijective
  refine ⟨d, hd, hbij, ?_⟩
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_parametric_invFun (fun p : Z × E ↦ p.2 + h p) (by simp)
  · have hopen : IsOpen {t : Z | ‖t‖ < d} := isOpen_lt continuous_norm continuous_const
    filter_upwards [hopen.mem_nhds hp] with t ht
    exact hbij t ht
  · exact (contDiff_snd.add hh).contDiffAt
  · let x := Function.invFun (fun x ↦ x + h (p.1, x)) p.2
    change (fderiv ℝ (fun y ↦ y + h (p.1, y)) x).IsInvertible
    have hsmooth : Differentiable ℝ (fun y ↦ h (p.1, y)) :=
      (hh.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have hder : fderiv ℝ (fun y ↦ y + h (p.1, y)) x =
        ContinuousLinearMap.id ℝ E + fderiv ℝ (fun y ↦ h (p.1, y)) x :=
      ((hasFDerivAt_id x).add (hsmooth x).hasFDerivAt).fderiv
    rw [hder]
    apply hball
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (hsmall p.1 hp _).trans_le (min_le_right _ _)

end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1911

noncomputable section WrapFile1913
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

namespace ParameterDeformation

open OAI.Analysis.Calculus.SmoothExtension

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [Nontrivial E] [AddCommGroup T]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_periodic_deformation_inverse
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K)
    (hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w)
    (h : Z × E → E) (hh : ContDiff ℝ ∞ h)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) (hzero : ∀ x, h (0, x) = 0) :
    ∃ d : ℝ, 0 < d ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (periodicPerturbation L (fun x ↦ h (t, x)))) ∧
      ContDiffOn ℝ ∞
        (fun p : Z × E ↦ Function.invFun (periodicPerturbation L (fun x ↦ h (p.1, x))) p.2)
        {p | ‖p.1‖ < d} := by
  classical
  obtain ⟨d, hd, hbij, hInv⟩ := ParameterDeformation.exists_smooth_compact_deformation_inverse hh hK hs hzero
  let g : Z × E → E := fun p ↦
    if ‖p.1‖ < d then Function.invFun (fun x ↦ x + h (p.1, x)) p.2 - p.2 else 0
  have hfg (t : Z) (ht : ‖t‖ < d) (x : E) :
      (x + g (t, x)) + h (t, x + g (t, x)) = x := by
    have he := Function.invFun_eq ((hbij t ht).surjective x)
    simpa only [g, ite_eq_left ht, add_sub_cancel] using he
  have hgf (t : Z) (ht : ‖t‖ < d) (x : E) :
      (x + h (t, x)) + g (t, x + h (t, x)) = x := by
    apply (hbij t ht).injective
    exact hfg t ht (x + h (t, x))
  have gs : ∀ t x, x ∉ K → g (t, x) = 0 := by
    intro t x hx
    by_cases ht : ‖t‖ < d
    · have he : x + g (t, x) = x := by
        apply (hbij t ht).injective
        dsimp only
        rw [hfg t ht, hs t x hx, add_zero]
      exact (add_eq_left.mp he)
    · simp [g, ht]
  have hI : IsOpen {t : Z | ‖t‖ < d} := isOpen_lt continuous_norm continuous_const
  have hg : ContDiffOn ℝ ∞ g {p | ‖p.1‖ < d} := by
    apply (hInv.sub contDiffOn_snd).congr
    intro p hp
    change ‖p.1‖ < d at hp
    simp [g, hp]
  have hperbij (t : Z) (ht : ‖t‖ < d) :
      Function.Bijective (periodicPerturbation L (fun x ↦ h (t, x))) :=
    periodicPerturbation_bijective L _ _ (hs t) (gs t) hdis (hgf t ht) (hfg t ht)
  refine ⟨d, hd, hperbij, ?_⟩
  have hpG : ContDiffOn ℝ ∞
      (fun p : Z × E ↦ periodicPerturbation L (fun x ↦ g (p.1, x)) p.2)
      {p | ‖p.1‖ < d} := by
    exact contDiffOn_snd.add (ParameterDeformation.contDiffOn_parametricPeriodization L hL hK g gs hI hg)
  apply hpG.congr
  intro p hp
  apply (hperbij p.1 hp).injective
  rw [Function.invFun_eq ((hperbij p.1 hp).surjective p.2)]
  exact (periodicPerturbation_leftInverse L _ _ (gs p.1) (hs p.1) hdis (hfg p.1 hp) p.2).symm

end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1913

noncomputable section WrapFile1762
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Dirichlet

variable {E F : Type*} [TopologicalSpace E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_open_parameter_germ_slices
    {f g : ℝ × E → F} {x : E} (h : f =ᶠ[𝓝 (0, x)] g) :
    ∃ O : Set E, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O,
      (fun t : ℝ ↦ f (t, y)) =ᶠ[𝓝 0] fun t ↦ g (t, y) := by
  rw [nhds_prod_eq] at h
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨O, hOV, hO, hxO⟩ := mem_nhds_iff.mp hV
  refine ⟨O, hO, hxO, ?_⟩
  intro y hy
  filter_upwards [hU] with t ht
  exact hUV ⟨ht, hOV hy⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1762

noncomputable section WrapFile1914
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

namespace ParameterDeformation

open OAI.Analysis.Calculus.SmoothExtension OAI.Analysis.PDE.Elliptic

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [AddCommGroup T]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_chart_shift
    (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    (r : E → ℝ) (hrp : ∀ x z, r (x + L z) = r x)
    {G P : E → E} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    {a : E} (hG0 : G 0 = a)
    (hinv : (fun z ↦ P (G z)) =ᶠ[𝓝 (0 : E)] id)
    (ℓ : E →L[ℝ] ℝ) (c : ℝ)
    (hlevel : ∀ z ∈ ball (0 : E) 1, r (G z) = c + ℓ z)
    (A : Z →L[ℝ] E) (hA : ∀ t, ℓ (A t) = 0) :
    ∃ Φ : Z × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0, x) = x) ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (fun x ↦ Φ (t, x))) ∧
      ContDiffOn ℝ ∞ (fun p : Z × E ↦ Function.invFun (fun x ↦ Φ (p.1, x)) p.2)
        {p | ‖p.1‖ < d} ∧
      (∀ t x z, Φ (t, x + L z) = Φ (t, x) + L z) ∧
      (∀ t : Z, ‖t‖ < d → ∀ x, r (Φ (t, x)) = r x) ∧
      ((fun p : Z × E ↦ Φ (p.1, G p.2)) =ᶠ[𝓝 (0, (0 : E))]
        (fun p ↦ G (p.2 + A p.1))) := by
  classical
  obtain ⟨hPa, R₀, hR₀, U, hU, haU, hRU, hGP, hPU⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_inverse_chart_neighborhood (hP.of_le (by simp)) (hG.of_le (by simp))
      hG0 hinv (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨gap, hgap, hgapL⟩ := OAI.Analysis.Calculus.SmoothExtension.exists_positive_period_gap L hLi hL
  let R : ℝ := min R₀ (gap/4)
  have hR : 0 < R := lt_min hR₀ (by positivity)
  have hRR : R ≤ R₀ := min_le_left _ _
  have hRg : 2 * R < gap := by
    have : R ≤ gap/4 := min_le_right _ _
    linarith
  let K : Set E := closedBall a R
  have hK : IsCompact K := isCompact_closedBall a R
  have hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w :=
    disjoint_period_translates_of_radius L hgapL hRg a
  obtain ⟨ρ, η, hρ, hη, hηc, hρoff, hηW, hplateau, hρone, hηone⟩ :=
    exists_nested_chart_cutoffs hG.continuous hG0 hR
  have hρU : Function.support ρ ⊆ U := by
    intro x hx
    have hdist : dist x a < R := by
      by_contra hn
      exact hx (hρoff x (le_of_not_gt hn))
    exact hRU (hdist.le.trans hRR)
  let h : Z × E → E := fun p ↦ chartShiftDisplacement G P ρ η (A p.1) 1 p.2
  have hh : ContDiff ℝ ∞ h := by
    simp only [h, chartShiftDisplacement, cutoffShift, one_mul]
    fun_prop
  have hs : ∀ t x, x ∉ K → h (t, x) = 0 := by
    intro t x hx
    exact chartShiftDisplacement_eq_zero G P ρ η (A t) 1
      (hρoff x (le_of_not_ge hx))
  have hz : ∀ x, h (0, x) = 0 := by
    intro x
    simp only [h, chartShiftDisplacement, cutoffShift, map_zero, smul_zero, add_zero, sub_self]
  obtain ⟨d₀, hd₀, hb, hInv⟩ := ParameterDeformation.exists_smooth_periodic_deformation_inverse L hL hK hdis h hh hs hz
  let s : Z × E → E := fun p ↦ η p.2 • A p.1
  have hsmooth : ContDiff ℝ ∞ s :=
    (hη.comp contDiff_snd).smul (A.contDiff.comp contDiff_fst)
  have hsoff : ∀ t x, x ∉ tsupport η → s (t, x) = 0 := by
    intro t x hx
    simp only [s, image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hszero : ∀ x, s (0, x) = 0 := by
    intro x
    simp only [s, map_zero, smul_zero]
  obtain ⟨d₁, hd₁, hsb, _⟩ :=
    ParameterDeformation.exists_smooth_compact_deformation_inverse hsmooth hηc hsoff hszero
  let d : ℝ := min d₀ d₁
  have hd : 0 < d := lt_min hd₀ hd₁
  let Φ : Z × E → E := fun p ↦ periodicPerturbation L (fun x ↦ h (p.1, x)) p.2
  have hΦ : ContDiff ℝ ∞ Φ :=
    contDiff_snd.add (ParameterDeformation.contDiff_parametricPeriodization L hL hK h hs hh)
  refine ⟨Φ, d, hd, hΦ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change x + (∑' z, h (0, x + L z)) = x
    simp only [hz, tsum_zero, add_zero]
  · intro t ht
    exact hb t (ht.trans_le (min_le_left _ _))
  · apply hInv.mono
    intro p hp
    change ‖p.1‖ < d₀
    exact (show ‖p.1‖ < d from hp).trans_le (min_le_left _ _)
  · intro t x z
    exact periodicPerturbation_add L _ z x
  · intro t ht x
    apply periodicPerturbation_preserves_level L _ r (hs t) hdis hrp
    intro y
    apply chartShiftDisplacement_preserves_level G P ρ η r (A t) 1 hρU hηW hPU hGP
    · intro z hz hne
      rw [← hGP z hz]
      exact hplateau (P z) hne
    · change Function.Injective (fun x ↦ x + (1 * η x) • A t)
      simp only [one_mul]
      exact (hsb t (ht.trans_le (min_le_right _ _))).injective
    · exact hlevel
    · exact hA t
  · have hρG : (fun z ↦ ρ (G z)) =ᶠ[𝓝 (0 : E)] fun _ ↦ 1 := by
      exact hρone.comp_tendsto (by simpa only [hG0] using hG.continuous.tendsto (0 : E))
    have hGK : ∀ᶠ z in 𝓝 (0 : E), G z ∈ K := by
      have hbK : K ∈ 𝓝 a := closedBall_mem_nhds a hR
      exact (show Tendsto G (𝓝 (0 : E)) (𝓝 a) by
        simpa only [hG0] using hG.continuous.tendsto (0 : E)).eventually hbK
    filter_upwards [(continuous_snd.tendsto (0, (0 : E))).eventually hinv,
      (continuous_snd.tendsto (0, (0 : E))).eventually hρG,
      (continuous_snd.tendsto (0, (0 : E))).eventually hηone,
      (continuous_snd.tendsto (0, (0 : E))).eventually hGK] with p hpg hrho heta hgk
    change periodicPerturbation L (fun x ↦ h (p.1, x)) (G p.2) = _
    have he := periodicPerturbation_at L (fun x ↦ h (p.1, x)) (hs p.1) hdis
      (G p.2) 0 (by simpa only [map_zero, add_zero] using hgk)
    simp only [map_zero, add_zero] at he
    rw [he]
    change G p.2 + ρ (G p.2) • (G (cutoffShift η (A p.1) 1 (P (G p.2))) - G (P (G p.2))) = _
    change P (G p.2) = p.2 at hpg
    rw [hrho, one_smul, hpg]
    simp only [cutoffShift, heta, one_mul, one_smul, add_sub_cancel]

end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1914

noncomputable section WrapFile1763
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem translation_curve_germs
    {Φ : ℝ × E → E} {G : V → E} {S : Set V} (hGS : MapsTo G S K)
    {ψ B : E → ℝ} {U : ℝ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α}
    {a v : V}
    (hvalue : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x : K,
      OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) x = ψ (Φ (t,x)) - B (Φ (t,x)))
    (hflow : (fun p : ℝ × V ↦ Φ (p.1,G p.2)) =ᶠ[𝓝 (0,a)]
      (fun p ↦ G (p.2 + p.1 • v))) :
    ∃ O : Set V, IsOpen O ∧ a ∈ O ∧ ∀ z (hz : z ∈ S ∩ O),
      (fun t ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) ⟨G z,hGS hz.1⟩) =ᶠ[𝓝 0]
        fun t ↦ ψ (G (z + t • v)) - B (G (z + t • v)) := by
  obtain ⟨O,hO,ha,hgerm⟩ := exists_open_parameter_germ_slices hflow
  refine ⟨O,hO,ha,?_⟩
  intro z hz
  filter_upwards [hvalue,hgerm z hz.2] with t ht htz
  rw [ht ⟨G z,hGS hz.1⟩]
  change ψ (Φ (t,G z)) - B (Φ (t,G z)) = _
  rw [htz]

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1763

noncomputable section WrapFile1736
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.SmoothExtension

variable {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [AddCommGroup T]

omit [FiniteDimensional ℝ E] [Nontrivial E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mem_iff_of_injective_eq_self_off {F : E → E} (hi : Function.Injective F)
    {S : Set E} (hoff : ∀ x ∉ S, F x = x) (x : E) : F x ∈ S ↔ x ∈ S := by
  constructor
  · intro hx
    by_contra hn
    exact hn (by simpa only [hoff x hn] using hx)
  · intro hx
    exact mapsTo_of_injective_eq_self_off hi hoff hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_interior_shift
    (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    (S : Set E) (hS : IsOpen S) (hSp : ∀ x z, x + L z ∈ S ↔ x ∈ S)
    {a : E} (ha : a ∈ S) (v : E) :
    ∃ Φ : ℝ × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0,x) = x) ∧
      (∀ t : ℝ, |t| < d → Function.Bijective (fun x ↦ Φ (t,x))) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ Function.invFun (fun x ↦ Φ (p.1,x)) p.2)
        {p | |p.1| < d} ∧
      (∀ t x z, Φ (t,x + L z) = Φ (t,x) + L z) ∧
      (∀ t x, x ∉ S → Φ (t,x) = x) ∧
      (∀ t : ℝ, |t| < d → ∀ x, Φ (t,x) ∈ S ↔ x ∈ S) ∧
      ((fun p : ℝ × E ↦ Φ p) =ᶠ[𝓝 (0,a)] (fun p ↦ p.2 + p.1 • v)) := by
  classical
  obtain ⟨ε,hε,hεS⟩ := Metric.isOpen_iff.mp hS a ha
  obtain ⟨gap,hgap,hgapL⟩ := OAI.Analysis.Calculus.SmoothExtension.exists_positive_period_gap L hLi hL
  let R : ℝ := min (ε/2) (gap/4)
  have hR : 0 < R := lt_min (by positivity) (by positivity)
  have hRε : R < ε := (min_le_left _ _).trans_lt (by linarith)
  have hRg : 2 * R < gap := by have := min_le_right (ε/2) (gap/4); dsimp [R]; linarith
  let K : Set E := closedBall a R
  have hK : IsCompact K := isCompact_closedBall a R
  have hKS : K ⊆ S := by
    intro x hx
    exact hεS (lt_of_le_of_lt hx hRε)
  have hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w :=
    disjoint_period_translates_of_radius L hgapL hRg a
  let b : ContDiffBump a := ⟨R/2,R,by positivity,by linarith⟩
  let h : ℝ × E → E := fun p ↦ p.1 • (b p.2 • v)
  have hh : ContDiff ℝ ∞ h := contDiff_fst.smul ((b.contDiff.comp contDiff_snd).smul contDiff_const)
  have hs (t : ℝ) (x : E) (hx : x ∉ K) : h (t,x) = 0 := by
    have hxb : b x = 0 := b.zero_of_le_dist (le_of_not_ge hx)
    simp only [h,hxb,zero_smul,smul_zero]
  have hz (x : E) : h (0,x) = 0 := by simp [h]
  obtain ⟨d,hd,hbij,hi⟩ := exists_smooth_periodic_deformation_inverse L hL hK hdis h hh hs hz
  let Φ : ℝ × E → E := fun p ↦ periodicPerturbation L (fun x ↦ h (p.1,x)) p.2
  have hΦ : ContDiff ℝ ∞ Φ :=
    contDiff_snd.add (contDiff_parametricPeriodization L hL hK h hs hh)
  have hoff (t : ℝ) (x : E) (hx : x ∉ S) : Φ (t,x) = x := by
    apply periodicPerturbation_eq_self L _ (hs t) x
    intro z hz
    exact hx ((hSp x z).mp (hKS hz))
  refine ⟨Φ,d,hd,hΦ,?_,hbij,hi,?_,hoff,?_,?_⟩
  · intro x
    change x + (∑' z, h (0,x + L z)) = x
    simp only [hz,tsum_zero,add_zero]
  · intro t x z
    exact periodicPerturbation_add L _ z x
  · intro t ht x
    exact mem_iff_of_injective_eq_self_off (hbij t ht).injective (hoff t) x
  · have hb : closedBall a (R/2) ∈ 𝓝 a := closedBall_mem_nhds a (by positivity)
    filter_upwards [(continuous_snd.tendsto ((0 : ℝ),a)).eventually hb] with p hp
    have hpK : p.2 ∈ K := le_trans hp (by linarith)
    have he := periodicPerturbation_at L (fun x ↦ h (p.1,x)) (hs p.1) hdis p.2 0
      (by simpa only [map_zero,add_zero] using hpK)
    change periodicPerturbation L (fun x ↦ h (p.1,x)) p.2 = _
    rw [he]
    simp only [map_zero,add_zero,h,b.one_of_mem_closedBall hp,one_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_sublevel_interior_shift
    (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    (r : E → ℝ) (hr : Continuous r) (hrp : ∀ x z, r (x + L z) = r x)
    {a : E} (ha : r a < 0) (v : E) :
    ∃ Φ : ℝ × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0,x) = x) ∧
      (∀ t : ℝ, |t| < d → Function.Bijective (fun x ↦ Φ (t,x))) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ Function.invFun (fun x ↦ Φ (p.1,x)) p.2)
        {p | |p.1| < d} ∧
      (∀ t x z, Φ (t,x + L z) = Φ (t,x) + L z) ∧
      (∀ t x, 0 ≤ r x → Φ (t,x) = x) ∧
      (∀ t : ℝ, |t| < d → ∀ x,
        (r (Φ (t,x)) < 0 ↔ r x < 0) ∧ (r (Φ (t,x)) ≤ 0 ↔ r x ≤ 0)) ∧
      ((fun p : ℝ × E ↦ Φ p) =ᶠ[𝓝 (0,a)] (fun p ↦ p.2 + p.1 • v)) := by
  obtain ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,hoff,hdom,hgerm⟩ :=
    exists_periodic_interior_shift L hLi hL {x | r x < 0}
      (isOpen_lt hr continuous_const) (by intro x z; simp only [Set.mem_ofPred_eq,hrp x z]) ha v
  refine ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,?_,?_,hgerm⟩
  · intro t x hx
    exact hoff t x (not_lt.mpr hx)
  · intro t ht x
    have hlt : r (Φ (t,x)) < 0 ↔ r x < 0 := hdom t ht x
    refine ⟨hlt,?_⟩
    by_cases hx : r x < 0
    · exact ⟨fun _ ↦ hx.le,fun _ ↦ (hlt.mpr hx).le⟩
    · rw [hoff t x hx]

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1736

noncomputable section WrapFile1761
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {X E T : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [AddCommGroup T]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_chart_shift_isometry
    (e : X ≃ₗᵢ[ℝ] E) (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    (r : E → ℝ) (hrp : ∀ x z, r (x + L z) = r x)
    {G : X → E} {P : E → X} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    {a : E} (hG0 : G 0 = a)
    (hinv : (fun z ↦ P (G z)) =ᶠ[𝓝 (0 : X)] id)
    (ℓ : X →L[ℝ] ℝ) (c : ℝ)
    (hlevel : ∀ z ∈ ball (0 : X) 1, r (G z) = c + ℓ z)
    (v : X) (hv : ℓ v = 0) :
    ∃ Φ : ℝ × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0, x) = x) ∧
      (∀ t : ℝ, |t| < d → Function.Bijective (fun x ↦ Φ (t, x))) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ Function.invFun (fun x ↦ Φ (p.1, x)) p.2)
        {p | |p.1| < d} ∧
      (∀ t x z, Φ (t, x + L z) = Φ (t, x) + L z) ∧
      (∀ t : ℝ, |t| < d → ∀ x, r (Φ (t, x)) = r x) ∧
      ((fun p : ℝ × X ↦ Φ (p.1, G p.2)) =ᶠ[𝓝 (0, (0 : X))]
        (fun p ↦ G (p.2 + p.1 • v))) := by
  let G' : E → E := G ∘ e.symm
  let P' : E → E := e ∘ P
  let ℓ' : E →L[ℝ] ℝ := ℓ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hG' : ContDiff ℝ ∞ G' := hG.comp e.symm.toContinuousLinearEquiv.contDiff
  have hP' : ContDiff ℝ ∞ P' := e.toContinuousLinearEquiv.contDiff.comp hP
  have hzero : G' 0 = a := by simpa [G'] using hG0
  have hinv' : (fun z ↦ P' (G' z)) =ᶠ[𝓝 (0 : E)] id := by
    have ht : Tendsto e.symm (𝓝 (0 : E)) (𝓝 (0 : X)) := by
      simpa only [map_zero] using e.symm.continuous.tendsto (0 : E)
    filter_upwards [ht.eventually hinv] with z hz
    change e (P (G (e.symm z))) = z
    change P (G (e.symm z)) = e.symm z at hz
    rw [hz,e.apply_symm_apply]
  have hlevel' (z : E) (hz : z ∈ ball (0 : E) 1) : r (G' z) = c + ℓ' z := by
    apply hlevel
    simpa only [mem_ball,dist_zero_right,e.symm.norm_map] using hz
  have hv' : ℓ' (e v) = 0 := by simpa [ℓ'] using hv
  obtain ⟨Φ,d,hd,hΦ,hΦ0,hbij,hi,hper,hlev,hgerm⟩ :=
    exists_periodic_chart_shift L hLi hL r hrp hG' hP' hzero hinv' ℓ' c hlevel' (e v) hv'
  refine ⟨Φ,d,hd,hΦ,hΦ0,hbij,hi,hper,hlev,?_⟩
  have ht : Tendsto (fun p : ℝ × X ↦ (p.1,e p.2))
      (𝓝 (0,(0 : X))) (𝓝 (0,(0 : E))) := by
    simpa only [Function.comp_apply,map_zero] using
      (continuous_fst.prodMk (e.continuous.comp continuous_snd)).tendsto ((0 : ℝ),(0 : X))
  filter_upwards [ht.eventually hgerm] with p hp
  simpa only [G',Function.comp_apply,e.symm_apply_apply,map_add,map_smul] using hp

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1761

noncomputable section WrapFile1915
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

namespace ParameterDeformation

open OAI.Analysis.Calculus.SmoothExtension

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [AddCommGroup T]

omit [FiniteDimensional ℝ E] [Nontrivial E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mem_iff_of_injective_eq_self_off {F : E → E} (hi : Function.Injective F)
    {S : Set E} (hoff : ∀ x ∉ S, F x = x) (x : E) : F x ∈ S ↔ x ∈ S := by
  constructor
  · intro hx
    by_contra hn
    exact hn (by simpa only [hoff x hn] using hx)
  · intro hx
    exact mapsTo_of_injective_eq_self_off hi hoff hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_interior_shift
    (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    (S : Set E) (hS : IsOpen S) (hSp : ∀ x z, x + L z ∈ S ↔ x ∈ S)
    {a : E} (ha : a ∈ S) (A : Z →L[ℝ] E) :
    ∃ Φ : Z × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0,x) = x) ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (fun x ↦ Φ (t,x))) ∧
      ContDiffOn ℝ ∞ (fun p : Z × E ↦ Function.invFun (fun x ↦ Φ (p.1,x)) p.2)
        {p | ‖p.1‖ < d} ∧
      (∀ t x z, Φ (t,x + L z) = Φ (t,x) + L z) ∧
      (∀ t x, x ∉ S → Φ (t,x) = x) ∧
      (∀ t : Z, ‖t‖ < d → ∀ x, Φ (t,x) ∈ S ↔ x ∈ S) ∧
      ((fun p : Z × E ↦ Φ p) =ᶠ[𝓝 (0,a)] (fun p ↦ p.2 + A p.1)) := by
  classical
  obtain ⟨ε,hε,hεS⟩ := Metric.isOpen_iff.mp hS a ha
  obtain ⟨gap,hgap,hgapL⟩ := OAI.Analysis.Calculus.SmoothExtension.exists_positive_period_gap L hLi hL
  let R : ℝ := min (ε/2) (gap/4)
  have hR : 0 < R := lt_min (by positivity) (by positivity)
  have hRε : R < ε := (min_le_left _ _).trans_lt (by linarith)
  have hRg : 2 * R < gap := by have := min_le_right (ε/2) (gap/4); dsimp [R]; linarith
  let K : Set E := closedBall a R
  have hK : IsCompact K := isCompact_closedBall a R
  have hKS : K ⊆ S := by
    intro x hx
    exact hεS (lt_of_le_of_lt hx hRε)
  have hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w :=
    disjoint_period_translates_of_radius L hgapL hRg a
  let b : ContDiffBump a := ⟨R/2,R,by positivity,by linarith⟩
  let h : Z × E → E := fun p ↦ b p.2 • A p.1
  have hh : ContDiff ℝ ∞ h := (b.contDiff.comp contDiff_snd).smul (A.contDiff.comp contDiff_fst)
  have hs (t : Z) (x : E) (hx : x ∉ K) : h (t,x) = 0 := by
    have hxb : b x = 0 := b.zero_of_le_dist (le_of_not_ge hx)
    simp only [h,hxb,zero_smul]
  have hz (x : E) : h (0,x) = 0 := by simp [h]
  obtain ⟨d,hd,hbij,hi⟩ := ParameterDeformation.exists_smooth_periodic_deformation_inverse L hL hK hdis h hh hs hz
  let Φ : Z × E → E := fun p ↦ periodicPerturbation L (fun x ↦ h (p.1,x)) p.2
  have hΦ : ContDiff ℝ ∞ Φ :=
    contDiff_snd.add (ParameterDeformation.contDiff_parametricPeriodization L hL hK h hs hh)
  have hoff (t : Z) (x : E) (hx : x ∉ S) : Φ (t,x) = x := by
    apply periodicPerturbation_eq_self L _ (hs t) x
    intro z hz
    exact hx ((hSp x z).mp (hKS hz))
  refine ⟨Φ,d,hd,hΦ,?_,hbij,hi,?_,hoff,?_,?_⟩
  · intro x
    change x + (∑' z, h (0,x + L z)) = x
    simp only [hz,tsum_zero,add_zero]
  · intro t x z
    exact periodicPerturbation_add L _ z x
  · intro t ht x
    exact ParameterDeformation.mem_iff_of_injective_eq_self_off (hbij t ht).injective (hoff t) x
  · have hb : closedBall a (R/2) ∈ 𝓝 a := closedBall_mem_nhds a (by positivity)
    filter_upwards [(continuous_snd.tendsto ((0 : Z),a)).eventually hb] with p hp
    have hpK : p.2 ∈ K := le_trans hp (by linarith)
    have he := periodicPerturbation_at L (fun x ↦ h (p.1,x)) (hs p.1) hdis p.2 0
      (by simpa only [map_zero,add_zero] using hpK)
    change periodicPerturbation L (fun x ↦ h (p.1,x)) p.2 = _
    rw [he]
    simp only [map_zero,add_zero,h,b.one_of_mem_closedBall hp,one_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_sublevel_interior_shift
    (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    (r : E → ℝ) (hr : Continuous r) (hrp : ∀ x z, r (x + L z) = r x)
    {a : E} (ha : r a < 0) (A : Z →L[ℝ] E) :
    ∃ Φ : Z × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0,x) = x) ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (fun x ↦ Φ (t,x))) ∧
      ContDiffOn ℝ ∞ (fun p : Z × E ↦ Function.invFun (fun x ↦ Φ (p.1,x)) p.2)
        {p | ‖p.1‖ < d} ∧
      (∀ t x z, Φ (t,x + L z) = Φ (t,x) + L z) ∧
      (∀ t x, 0 ≤ r x → Φ (t,x) = x) ∧
      (∀ t : Z, ‖t‖ < d → ∀ x,
        (r (Φ (t,x)) < 0 ↔ r x < 0) ∧ (r (Φ (t,x)) ≤ 0 ↔ r x ≤ 0)) ∧
      ((fun p : Z × E ↦ Φ p) =ᶠ[𝓝 (0,a)] (fun p ↦ p.2 + A p.1)) := by
  obtain ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,hoff,hdom,hgerm⟩ :=
    ParameterDeformation.exists_periodic_interior_shift L hLi hL {x | r x < 0}
      (isOpen_lt hr continuous_const) (by intro x z; simp only [Set.mem_ofPred_eq,hrp x z]) ha A
  refine ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,?_,?_,hgerm⟩
  · intro t x hx
    exact hoff t x (not_lt.mpr hx)
  · intro t ht x
    have hlt : r (Φ (t,x)) < 0 ↔ r x < 0 := hdom t ht x
    refine ⟨hlt,?_⟩
    by_cases hx : r x < 0
    · exact ⟨fun _ ↦ hx.le,fun _ ↦ (hlt.mpr hx).le⟩
    · rw [hoff t x hx]

end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1915

noncomputable section WrapFile1916
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

namespace ParameterDeformation

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {X E T : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [AddCommGroup T]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_chart_shift_isometry
    (e : X ≃ₗᵢ[ℝ] E) (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    (r : E → ℝ) (hrp : ∀ x z, r (x + L z) = r x)
    {G : X → E} {P : E → X} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    {a : E} (hG0 : G 0 = a)
    (hinv : (fun z ↦ P (G z)) =ᶠ[𝓝 (0 : X)] id)
    (ℓ : X →L[ℝ] ℝ) (c : ℝ)
    (hlevel : ∀ z ∈ ball (0 : X) 1, r (G z) = c + ℓ z)
    (A : Z →L[ℝ] X) (hA : ∀ t, ℓ (A t) = 0) :
    ∃ Φ : Z × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0, x) = x) ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (fun x ↦ Φ (t, x))) ∧
      ContDiffOn ℝ ∞ (fun p : Z × E ↦ Function.invFun (fun x ↦ Φ (p.1, x)) p.2)
        {p | ‖p.1‖ < d} ∧
      (∀ t x z, Φ (t, x + L z) = Φ (t, x) + L z) ∧
      (∀ t : Z, ‖t‖ < d → ∀ x, r (Φ (t, x)) = r x) ∧
      ((fun p : Z × X ↦ Φ (p.1, G p.2)) =ᶠ[𝓝 (0, (0 : X))]
        (fun p ↦ G (p.2 + A p.1))) := by
  let G' : E → E := G ∘ e.symm
  let P' : E → E := e ∘ P
  let ℓ' : E →L[ℝ] ℝ := ℓ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hG' : ContDiff ℝ ∞ G' := hG.comp e.symm.toContinuousLinearEquiv.contDiff
  have hP' : ContDiff ℝ ∞ P' := e.toContinuousLinearEquiv.contDiff.comp hP
  have hzero : G' 0 = a := by simpa [G'] using hG0
  have hinv' : (fun z ↦ P' (G' z)) =ᶠ[𝓝 (0 : E)] id := by
    have ht : Tendsto e.symm (𝓝 (0 : E)) (𝓝 (0 : X)) := by
      simpa only [map_zero] using e.symm.continuous.tendsto (0 : E)
    filter_upwards [ht.eventually hinv] with z hz
    change e (P (G (e.symm z))) = z
    change P (G (e.symm z)) = e.symm z at hz
    rw [hz,e.apply_symm_apply]
  have hlevel' (z : E) (hz : z ∈ ball (0 : E) 1) : r (G' z) = c + ℓ' z := by
    apply hlevel
    simpa only [mem_ball,dist_zero_right,e.symm.norm_map] using hz
  let A' : Z →L[ℝ] E := e.toContinuousLinearEquiv.toContinuousLinearMap.comp A
  have hA' : ∀ t, ℓ' (A' t) = 0 := by
    intro t
    simpa [ℓ', A'] using hA t
  obtain ⟨Φ,d,hd,hΦ,hΦ0,hbij,hi,hper,hlev,hgerm⟩ :=
    ParameterDeformation.exists_periodic_chart_shift L hLi hL r hrp hG' hP' hzero hinv' ℓ' c hlevel' A' hA'
  refine ⟨Φ,d,hd,hΦ,hΦ0,hbij,hi,hper,hlev,?_⟩
  have ht : Tendsto (fun p : Z × X ↦ (p.1,e p.2))
      (𝓝 (0,(0 : X))) (𝓝 (0,(0 : E))) := by
    simpa only [Function.comp_apply,map_zero] using
      (continuous_fst.prodMk (e.continuous.comp continuous_snd)).tendsto ((0 : Z),(0 : X))
  filter_upwards [ht.eventually hgerm] with p hp
  simpa only [G',A',ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.coe_toContinuousLinearEquiv,Function.comp_apply,e.symm_apply_apply,map_add] using hp

end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1916

noncomputable section WrapFile1937
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Dirichlet

namespace ParameterDeformation

variable {Z E F : Type*} [TopologicalSpace Z] [Zero Z] [TopologicalSpace E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_open_parameter_germ_slices
    {f g : Z × E → F} {x : E} (h : f =ᶠ[𝓝 (0, x)] g) :
    ∃ O : Set E, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O,
      (fun t : Z ↦ f (t, y)) =ᶠ[𝓝 0] fun t ↦ g (t, y) := by
  rw [nhds_prod_eq] at h
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨O, hOV, hO, hxO⟩ := mem_nhds_iff.mp hV
  refine ⟨O, hO, hxO, ?_⟩
  intro y hy
  filter_upwards [hU] with t ht
  exact hUV ⟨ht, hOV hy⟩

end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1937

noncomputable section WrapFile1938
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

namespace ParameterDeformation

open OAI.Analysis.Normed.Function.Holder

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem translation_curve_germs
    {Φ : Z × E → E} {G : V → E} {S : Set V} (hGS : MapsTo G S K)
    {ψ B : E → ℝ} {U : Z → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α}
    {a : V} (A : Z →L[ℝ] V)
    (hvalue : ∀ᶠ t in 𝓝 (0 : Z), ∀ x : K,
      OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) x = ψ (Φ (t,x)) - B (Φ (t,x)))
    (hflow : (fun p : Z × V ↦ Φ (p.1,G p.2)) =ᶠ[𝓝 (0,a)]
      (fun p ↦ G (p.2 + A p.1))) :
    ∃ O : Set V, IsOpen O ∧ a ∈ O ∧ ∀ z (hz : z ∈ S ∩ O),
      (fun t ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) ⟨G z,hGS hz.1⟩) =ᶠ[𝓝 0]
        fun t ↦ ψ (G (z + A t)) - B (G (z + A t)) := by
  obtain ⟨O,hO,ha,hgerm⟩ := ParameterDeformation.exists_open_parameter_germ_slices hflow
  refine ⟨O,hO,ha,?_⟩
  intro z hz
  filter_upwards [hvalue,hgerm z hz.2] with t ht htz
  rw [ht ⟨G z,hGS hz.1⟩]
  change ψ (Φ (t,G z)) - B (Φ (t,G z)) = _
  rw [htz]

end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1938

noncomputable section WrapFile2002
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder

variable {Z T E X : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

omit [NormedSpace ℝ Z] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mixed_translation_family_germs
    {Φ : T × E → E} {G : X → E} {Q : Set X} (hGQ : MapsTo G Q K)
    {f : Z × E → ℝ} {U : Z × T → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α}
    {p₀ : Z} {a : X} (A : T →L[ℝ] X)
    (hvalue : ∀ᶠ p in 𝓝 (p₀,(0:T)), ∀ x : K,
      OAI.Analysis.Normed.Function.Holder.C2Holder.value (U p) x = f (p.1,Φ (p.2,x)))
    (hflow : (fun p : T × X ↦ Φ (p.1,G p.2)) =ᶠ[𝓝 (0,a)]
      fun p ↦ G (p.2+A p.1)) :
    ∃ S : Set Z, IsOpen S ∧ p₀ ∈ S ∧
      ∃ O : Set X, IsOpen O ∧ a ∈ O ∧
        ∀ p ∈ S, ∀ x (hx : x ∈ Q ∩ O),
          (fun s : Z × T ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U ((p,0)+s)) ⟨G x,hGQ hx.1⟩)
            =ᶠ[𝓝 0] fun s ↦ f (p+s.1,G (x+A s.2)) := by
  rw [nhds_prod_eq] at hvalue
  obtain ⟨S₀,hS₀,V,hV,hSV⟩ := Filter.mem_prod_iff.mp hvalue
  obtain ⟨S,hSS₀,hS,hp₀⟩ := mem_nhds_iff.mp hS₀
  obtain ⟨O,hO,ha,hgerm⟩ := ParameterDeformation.exists_open_parameter_germ_slices hflow
  refine ⟨S,hS,hp₀,O,hO,ha,?_⟩
  intro p hp x hx
  have hnear : ∀ᶠ q in 𝓝 (p,(0:T)), ∀ y : K,
      OAI.Analysis.Normed.Function.Holder.C2Holder.value (U q) y = f (q.1,Φ (q.2,y)) := by
    rw [nhds_prod_eq]
    exact Filter.mem_prod_iff.mpr ⟨S,hS.mem_nhds hp,V,hV,
      fun q hq ↦ hSV ⟨hSS₀ hq.1,hq.2⟩⟩
  have ht : Tendsto (fun s : Z × T ↦ (p,0)+s) (𝓝 0) (𝓝 (p,(0:T))) := by
    have hc : Continuous (fun s : Z × T ↦ (p,0)+s) := continuous_const.add continuous_id
    simpa only [add_zero] using hc.tendsto (0 : Z × T)
  have hf : ∀ᶠ s : Z × T in 𝓝 0, Φ (s.2,G x) = G (x+A s.2) :=
    (continuous_snd.tendsto (0 : Z × T)).eventually (hgerm x hx.2)
  filter_upwards [ht.eventually hnear,hf] with s hs hsflow
  have hv := hs ⟨G x,hGQ hx.1⟩
  simpa only [Prod.fst_add,Prod.snd_add,zero_add,hsflow] using hv

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end WrapFile2002

noncomputable section WrapFile0773
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set OAI.Analysis.Calculus.Current
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_sector_input_sup {d : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
      (h L : ℝ), 0 < h → 1 ≤ L → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ), (∀ k, 0 < κ k) →
      (∀ k i, ∃ m : ℤ, inner ℝ (packetSpatialFrequency (κ k) (v k)) (R (EuclideanSpace.single i 1)) =
        (m : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      ∀ (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (B : ℝ), (∀ y, ‖packetBaseWave κ cR cI v x y‖ ≤ B) →
      ∀ (τ : ℂ), h * L ≤ ‖τ‖ → ‖τ‖ ≤ 4 * (h * L) →
      ∀ q : Option (Fin d) → ℂ, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) τ q ≤ 0 →
      ∀ y, OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h (h * L) κ cR cI v
        (x - nullSpatialShift y) (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)) ≤
        C * (((h ^ d)⁻¹ * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 - d / 2)) ^ 2 * B ^ 2 +
          h ^ (50 * (d + 1)) / (h * L) ^ (2 * (d + 1))) := by
  obtain ⟨ρ, χ, hρ, hcρ, hχ, hcχ, hpρ, heρ, heχ⟩ := exists_sector_cutoffs hK hpos A hA
  obtain ⟨Cs, hCs, hb⟩ := packet_density_upper hρ hcρ hχ hcχ hpρ 1
  obtain ⟨Co, hCo, hco⟩ := timeComponent_fiberCofactor_bound d
  let σ : ℝ := ((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 - d / 2
  have hσ : 0 ≤ σ := by
    dsimp [σ, gaussianDerivativeOrder]
    push_cast
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  let P : ℝ := (12 : ℝ) ^ σ
  have hP : 0 ≤ P := Real.rpow_nonneg (by norm_num) _
  refine ⟨Cs * P ^ 2 + Co, by positivity, ?_⟩
  intro R h L hh hL ι _ κ cR cI v hκ hm hfreq hsector x B hB τ ht ht' q hr y
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have ha : 0 < h * L := mul_pos hh hL0
  obtain ⟨hyl, hyu⟩ := physical_input_height (h * L) τ q ha ht ht' hr
  let ℓ := ‖OAI.Analysis.Calculus.Current.physicalEmbedding τ q none‖ / h
  have hl : L ≤ ℓ := (le_div_iff₀ hh).mpr (by nlinarith)
  have hu : ℓ ≤ 12 * L := (div_le_iff₀ hh).mpr (by nlinarith)
  have he : ‖OAI.Analysis.Calculus.Current.physicalEmbedding τ q none‖ = h * ℓ := by dsimp [ℓ]; field_simp
  have hcut (k : ι) : radialAngularCutoff ρ χ (Real.sqrt ℓ)
      (h • packetSpatialFrequency (κ k) (v k)) = 1 :=
    scaled_sector_cutoff_eq_one hA hL0 (hL0.le.trans hl) hu heχ (heρ _ (hfreq k)) (hsector k)
  have hraw := hb R h ℓ (h * L) hh (hL.trans hl) κ cR cI v hκ x (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)
    he (transverseRatio_norm_le_one (h * L) _ hr) hcut hm B hB y
  have hp : ℓ ^ σ ≤ P * L ^ σ := by
    calc
      _ ≤ (12 * L) ^ σ := Real.rpow_le_rpow (hL0.le.trans hl) hu hσ
      _ = _ := Real.mul_rpow (by norm_num) hL0.le
  have hq : ((h ^ d)⁻¹ * ℓ ^ σ) ^ 2 ≤
      P ^ 2 * ((h ^ d)⁻¹ * L ^ σ) ^ 2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ (h ^ d)⁻¹ * ℓ ^ σ by positivity)
      (mul_le_mul_of_nonneg_left hp (show 0 ≤ (h ^ d)⁻¹ by positivity)) 2
    convert h using 1 ; ring
  have hreg := hco (h * L) (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) ha hyl hr
  have hmain := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hCs) (sq_nonneg B)
  have herr := mul_le_mul_of_nonneg_left hreg (pow_nonneg hh.le (50 * (d + 1)))
  change OAI.Analysis.Calculus.Current.timeComponent _ ≤ (Cs * P ^ 2 + Co) *
    (((h ^ d)⁻¹ * L ^ σ) ^ 2 * B ^ 2 + h ^ (50 * (d + 1)) / (h * L) ^ (2 * (d + 1)))
  apply hraw.trans
  have hm0 : 0 ≤ ((h ^ d)⁻¹ * L ^ σ) ^ 2 * B ^ 2 := by positivity
  have he0 : 0 ≤ h ^ (50 * (d + 1)) / (h * L) ^ (2 * (d + 1)) := by positivity
  calc
    _ ≤ Cs * P ^ 2 * (((h ^ d)⁻¹ * L ^ σ) ^ 2 * B ^ 2) +
        Co * (h ^ (50 * (d + 1)) / (h * L) ^ (2 * (d + 1))) := by
      convert add_le_add hmain herr using 1 ; ring
    _ ≤ _ := by
      nlinarith [mul_nonneg hCo.le hm0, mul_nonneg (mul_nonneg hCs (sq_nonneg P)) he0]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0773

noncomputable section WrapFile0774
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem input_multiplier_square (d : ℕ) {h L : ℝ} (hL : 0 ≤ L) :
    (((h ^ d)⁻¹ * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 - d / 2)) ^ 2) =
      ((h ^ d)⁻¹) ^ 2 * L ^ (d + 6) := by
  rw [mul_pow, ← Real.rpow_mul_natCast hL]
  congr 1
  rw [← Real.rpow_natCast]
  congr 1
  simp only [gaussianDerivativeOrder, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem input_regularization_error_le_one (d : ℕ) {h L : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hL : 1 ≤ L) :
    h ^ (50 * (d + 1)) / (h * L) ^ (2 * (d + 1)) ≤ 1 := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  apply (div_le_one (pow_pos (mul_pos hh hL0) _)).mpr
  exact (pow_le_pow_of_le_one hh.le hh1 (by omega : 2 * (d + 1) ≤ 50 * (d + 1))).trans
    (pow_le_pow_left₀ hh.le (by nlinarith : h ≤ h * L) _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem input_multiplier_square_ge_one (d : ℕ) {h L : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hL : 1 ≤ L) :
    1 ≤ ((h ^ d)⁻¹) ^ 2 * L ^ (d + 6) := by
  have hp : 0 < h ^ d := pow_pos hh d
  have hq : h ^ d ≤ 1 := pow_le_one₀ hh.le hh1
  have hi : 1 ≤ (h ^ d)⁻¹ := (one_le_inv₀ hp).mpr hq
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hi) (one_le_pow₀ hL)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem input_barrier_power (d : ℕ) (hd : 0 < d) {h L : ℝ}
    (hh : 0 < h) (hL : 0 < L) (B c : ℝ) :
    (B * L ^ (1 + (gaussianDerivativeOrder d : ℝ) / d) * (c / (h * L) ^ 2)) ^ d =
      (B * c) ^ d * ((h ^ d)⁻¹) ^ 2 * L ^ (d + 6) := by
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hd)
  have hp : (L ^ (1 + (gaussianDerivativeOrder d : ℝ) / d)) ^ d = L ^ (3 * d + 6) := by
    rw [← Real.rpow_mul_natCast hL.le, ← Real.rpow_natCast]
    congr 1
    simp only [gaussianDerivativeOrder, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    field_simp
    ring
  rw [mul_pow, mul_pow, hp, div_pow, mul_pow]
  rw [show 3 * d + 6 = (d + 6) + 2 * d by omega, pow_add, pow_mul]
  simp only [mul_pow]
  field_simp
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_input_barrier_coefficient (d : ℕ) (hd : 0 < d)
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ (h L : ℝ), 0 < h → h ≤ 1 → 1 ≤ L →
      C * (((h ^ d)⁻¹ * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 - d / 2)) ^ 2 +
        h ^ (50 * (d + 1)) / (h * L) ^ (2 * (d + 1))) ≤
      (B * L ^ (1 + (gaussianDerivativeOrder d : ℝ) / d) * (c / (h * L) ^ 2)) ^ d := by
  refine ⟨(2 * C + 1) / c, by positivity, ?_⟩
  intro h L hh hh1 hL
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  rw [input_multiplier_square d hL0.le, input_barrier_power d hd hh hL0]
  have hcoef : 2 * C ≤ (((2 * C + 1) / c) * c) ^ d := by
    rw [div_mul_cancel₀ _ hc.ne']
    exact (by linarith : 2 * C ≤ 2 * C + 1).trans
      (le_self_pow₀ (by linarith : 1 ≤ 2 * C + 1) hd.ne')
  have herr := input_regularization_error_le_one d hh hh1 hL
  have hmain := input_multiplier_square_ge_one d hh hh1 hL
  have hm0 : 0 ≤ ((h ^ d)⁻¹) ^ 2 * L ^ (d + 6) := by positivity
  have hbound := mul_le_mul_of_nonneg_right hcoef hm0
  nlinarith

end OAI.Analysis.PDE.Concentration
end
end WrapFile0774

noncomputable section WrapFile1655
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthTensorFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthTensorFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthTensorSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthTensorSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthTensorThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthTensorThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthTensorFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthTensorFourthSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def HasFourthHolderBound (S : Set E) (α : ℝ) (u : E → ℝ) (M : ℝ) : Prop :=
  ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
    (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value Q x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x) ∧
    ‖Q‖ ≤ M

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasFourthHolderBound.mono {S : Set E} {α : ℝ} {u : E → ℝ} {M N : ℝ}
    (h : HasFourthHolderBound S α u M) (hMN : M ≤ N) : HasFourthHolderBound S α u N := by
  obtain ⟨Q,hQ,hQn⟩ := h
  exact ⟨Q,hQ,hQn.trans hMN⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourth_derivative_directional_third
    (u : E → ℝ) (hu : ContDiff ℝ 4 u) (x v : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v))) x := by
  have h₁ : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) := h₂.fderiv_right (by norm_num)
  have he : (fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y v) =
      fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v)) := by
    funext y
    exact OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian u (hu.of_le (by norm_num)) y v
  have hd := congrArg (fun f => fderiv ℝ f x) he
  rw [fderiv_clm_apply ((h₃.differentiable (by norm_num)) x) (differentiableAt_const v)] at hd
  have hc : fderiv ℝ (fun _ : E => v) x = 0 := (hasFDerivAt_const v x).fderiv
  rw [hc, ContinuousLinearMap.comp_zero, zero_add] at hd
  ext w a b
  have hs := ((h₂.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num)).eq v w
  have hvw := congrArg (fun L => L w a b) hd
  exact (congrArg (fun L => L a b) hs).trans hvw

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourth_norm_le_of_directional_thirds
    (b : OrthonormalBasis I ℝ E) (u : E → ℝ) (hu : ContDiff ℝ 4 u)
    (x : E) (M : ℝ)
    (h : ∀ i, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (b i)))) x‖ ≤ M) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x‖ ≤ (Fintype.card I : ℝ)*M := by
  calc
    _ ≤ ∑ i, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x (b i)‖ :=
      OAI.Analysis.PDE.Nonlinear.clm_norm_le_sum_basis b _
    _ ≤ ∑ _i : I, M := Finset.sum_le_sum (fun i _ => by
      simpa only [fourth_derivative_directional_third u hu] using h i)
    _ = _ := by simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourth_difference_le_of_directional_thirds
    (b : OrthonormalBasis I ℝ E) (u : E → ℝ) (hu : ContDiff ℝ 4 u)
    (x y : E) (M : ℝ)
    (h : ∀ i, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (b i)))) x-
      fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (b i)))) y‖ ≤ M) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x-
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) y‖ ≤ (Fintype.card I : ℝ)*M := by
  calc
    _ ≤ ∑ i, ‖(fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x-
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) y) (b i)‖ := OAI.Analysis.PDE.Nonlinear.clm_norm_le_sum_basis b _
    _ ≤ ∑ _i : I, M := Finset.sum_le_sum (fun i _ => by
      simpa only [sub_apply, fourth_derivative_directional_third u hu] using h i)
    _ = _ := by simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_fourth_holder_of_directional_thirds
    (b : OrthonormalBasis I ℝ E) {S : Set E} {α : ℝ} (hα : 0 ≤ α)
    (u : E → ℝ) (hu : ContDiff ℝ 4 u)
    (T : I → OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (hT : ∀ i (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (T i) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (b i)))) x)
    {M : ℝ} (hM : 0 ≤ M) (hTn : ∀ i, ‖T i‖ ≤ M) :
    ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value Q x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x) ∧
      ‖Q‖ ≤ (Fintype.card I : ℝ)*M := by
  have hn (x : S) : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x‖ ≤
      (Fintype.card I : ℝ)*M := by
    apply fourth_norm_le_of_directional_thirds b u hu x M
    intro i
    rw [← hT i x]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le _ _).trans (hTn i)
  have hh (x y : S) :
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x-
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) y‖ ≤
          ((Fintype.card I : ℝ)*M)*dist x y^α := by
    have he := fourth_difference_le_of_directional_thirds b u hu x y (M*dist x y^α) (by
      intro i
      rw [← hT i x, ← hT i y]
      exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le _ _ _).trans
        (mul_le_mul_of_nonneg_right (hTn i) (Real.rpow_nonneg dist_nonneg _)))
    simpa only [mul_assoc] using he
  have h₁ : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) := h₂.fderiv_right (by norm_num)
  have hc : Continuous (fun x : S => fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x) :=
    (h₃.continuous_fderiv one_ne_zero).comp continuous_subtype_val
  let Q₀ : S →ᵇ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ hc ((Fintype.card I : ℝ)*M) hn
  have hN : 0 ≤ (Fintype.card I : ℝ)*M := mul_nonneg (Nat.cast_nonneg _) hM
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα Q₀ hh, fun _ => rfl, ?_⟩
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα Q₀ hN hh).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hc hN hn) le_rfl)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_fourth_holder_of_tangential_thirds [DecidableEq I]
    (b : OrthonormalBasis I ℝ E) (k : I) {S : Set E} {α : ℝ} (hα : 0 ≤ α)
    (u : E → ℝ) (hu : ContDiff ℝ 4 u)
    (T : I → OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Tk : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (hT : ∀ i, i ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T i) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (b i)))) x)
    (hTk : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value Tk x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (b k)))) x)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hTn : ∀ i, i ≠ k → ‖T i‖ ≤ M) (hTkn : ‖Tk‖ ≤ N) :
    ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value Q x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x) ∧
      ‖Q‖ ≤ (Fintype.card I : ℝ)*(M+N) := by
  let U (i : I) := if i = k then Tk else T i
  have hU (i : I) (x : S) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (U i) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (b i)))) x := by
    by_cases hi : i = k
    · subst i
      simpa only [U, ite_eq_left rfl] using hTk x
    · simpa only [U, ite_eq_right hi] using hT i hi x
  have hUn (i : I) : ‖U i‖ ≤ M+N := by
    by_cases hi : i = k
    · simpa only [U, ite_eq_left hi] using hTkn.trans (le_add_of_nonneg_left hM)
    · simpa only [U, ite_eq_right hi] using (hTn i hi).trans (le_add_of_nonneg_right hN)
  exact exists_fourth_holder_of_directional_thirds b hα u hu U hU
    (add_nonneg hM hN) hUn

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1655
