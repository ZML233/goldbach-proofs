import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Hausdorff
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part003
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part004
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part006
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part008
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part009

noncomputable section WrapFile0733
namespace OAI.Analysis.PDE.Concentration

open Set
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def cylinderEscapeBarrier (ρ r : ℝ) : ℝ :=
  Real.log r - Real.log ρ + (-Real.log ρ) * (r ^ 2 - ρ ^ 2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def cylinderEscapeBarrierDeriv (ρ r : ℝ) : ℝ :=
  1 / r + 2 * (-Real.log ρ) * r

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_cylinderEscapeBarrier (ρ : ℝ) :
    ContDiffOn ℝ ∞ (cylinderEscapeBarrier ρ) (Ioi 0) := by
  have hl : ContDiffOn ℝ ∞ Real.log (Ioi 0) :=
    fun r hr => (Real.contDiffAt_log.mpr hr.ne').contDiffWithinAt
  exact (hl.sub contDiffOn_const).add
    (contDiffOn_const.mul ((contDiffOn_id.pow 2).sub contDiffOn_const))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_cylinderEscapeBarrier (ρ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (cylinderEscapeBarrier ρ) (cylinderEscapeBarrierDeriv ρ r) r := by
  convert ((Real.hasDerivAt_log hr.ne').sub_const (Real.log ρ)).add
    ((((hasDerivAt_id r).pow 2).sub_const (ρ ^ 2)).const_mul (-Real.log ρ)) using 1
  · rfl
  · dsimp [cylinderEscapeBarrierDeriv]
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_cylinderEscapeBarrierDeriv (ρ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (cylinderEscapeBarrierDeriv ρ) (-1 / r ^ 2 + 2 * (-Real.log ρ)) r := by
  convert ((hasDerivAt_id r).inv hr.ne').add
    ((hasDerivAt_id r).const_mul (2 * (-Real.log ρ))) using 1
  · funext x
    simp [cylinderEscapeBarrierDeriv, one_div]
  · simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderEscapeBarrier_radial_laplacian (ρ : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (cylinderEscapeBarrier ρ)) r + deriv (cylinderEscapeBarrier ρ) r / r =
      4 * (-Real.log ρ) := by
  have he : deriv (cylinderEscapeBarrier ρ) =ᶠ[nhds r] cylinderEscapeBarrierDeriv ρ := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact (hasDerivAt_cylinderEscapeBarrier ρ hx).deriv
  rw [he.deriv_eq, (hasDerivAt_cylinderEscapeBarrierDeriv ρ hr).deriv,
    (hasDerivAt_cylinderEscapeBarrier ρ hr).deriv]
  dsimp [cylinderEscapeBarrierDeriv]
  field_simp
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem cylinderEscapeBarrier_inner (ρ : ℝ) : cylinderEscapeBarrier ρ ρ = 0 := by
  simp [cylinderEscapeBarrier]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderEscapeBarrier_bounds {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r) (hr1 : r ≤ 1) :
    0 ≤ cylinderEscapeBarrier ρ r ∧ cylinderEscapeBarrier ρ r ≤ 2 * (-Real.log ρ) := by
  have hr := hρ.trans_le hρr
  have hρ1 := hρr.trans hr1
  have hL : 0 ≤ -Real.log ρ := neg_nonneg.mpr (Real.log_nonpos hρ.le hρ1)
  have hloglo := Real.log_le_log hρ hρr
  have hloghi := Real.log_nonpos hr.le hr1
  have hsq : 0 ≤ r ^ 2 - ρ ^ 2 := by nlinarith
  have hsq1 : r ^ 2 - ρ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ρ]
  have hlo := mul_nonneg hL hsq
  have hhi := mul_le_mul_of_nonneg_left hsq1 hL
  dsimp [cylinderEscapeBarrier]
  constructor <;> nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderEscapeBarrier_subsolution {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r) (hr1 : r ≤ 1) :
    cylinderEscapeBarrier ρ r / 100 ≤
      deriv (deriv (cylinderEscapeBarrier ρ)) r + deriv (cylinderEscapeBarrier ρ) r / r := by
  rw [cylinderEscapeBarrier_radial_laplacian ρ (hρ.trans_le hρr)]
  have hb := (cylinderEscapeBarrier_bounds hρ hρr hr1).2
  have hL : 0 ≤ -Real.log ρ := neg_nonneg.mpr (Real.log_nonpos hρ.le (hρr.trans hr1))
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderEscapeBarrier_outer_pos {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    0 < cylinderEscapeBarrier ρ 1 := by
  have hL : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ hρ1)
  have hsq : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  simp only [cylinderEscapeBarrier, Real.log_one, zero_sub, one_pow]
  exact add_pos_of_pos_of_nonneg hL (mul_nonneg hL.le hsq)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderEscapeBarrier_double_lower {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    Real.log 2 ≤ cylinderEscapeBarrier ρ (2 * ρ) := by
  have hL : 0 ≤ -Real.log ρ := neg_nonneg.mpr (Real.log_nonpos hρ.le hρ1.le)
  have hsq : 0 ≤ (2 * ρ) ^ 2 - ρ ^ 2 := by nlinarith [sq_nonneg ρ]
  rw [cylinderEscapeBarrier, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hρ.ne']
  nlinarith [mul_nonneg hL hsq]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderEscapeBarrier_ratio_lower {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    Real.log 2 / (2 * (-Real.log ρ)) ≤ cylinderEscapeBarrier ρ (2 * ρ) / cylinderEscapeBarrier ρ 1 := by
  exact div_le_div₀ ((Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)).trans
    (cylinderEscapeBarrier_double_lower hρ hρ1)) (cylinderEscapeBarrier_double_lower hρ hρ1)
    (cylinderEscapeBarrier_outer_pos hρ hρ1) (cylinderEscapeBarrier_bounds hρ hρ1.le le_rfl).2

end OAI.Analysis.PDE.Concentration
end WrapFile0733

noncomputable section WrapFile0753
namespace OAI.Analysis.PDE.Concentration

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem logarithmic_factors_upper {ρ D H v : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hD : 0 ≤ D) (hv : 0 ≤ v)
    (h : H * (Real.log 3 / (4 * (Real.log 3 - Real.log ρ))) *
      (Real.log 2 / (2 * (-Real.log ρ))) ≤ D * v) :
    H ≤ (8 * D / (Real.log 3 * Real.log 2)) * (Real.log 3 - Real.log ρ) ^ 2 * v := by
  have hp : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hr : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ hρ1)
  have hL : 0 < Real.log 3 - Real.log ρ := by linarith
  have hden : 0 < 8 * (Real.log 3 - Real.log ρ) * (-Real.log ρ) := by positivity
  have he : H * (Real.log 3 / (4 * (Real.log 3 - Real.log ρ))) *
      (Real.log 2 / (2 * (-Real.log ρ))) =
      (H * (Real.log 3 * Real.log 2)) /
        (8 * (Real.log 3 - Real.log ρ) * (-Real.log ρ)) := by
    field_simp
    ring
  rw [he] at h
  have hh := (div_le_iff₀ hden).mp h
  have hs : 8 * (Real.log 3 - Real.log ρ) * (-Real.log ρ) ≤
      8 * (Real.log 3 - Real.log ρ) ^ 2 := by nlinarith
  have hh' := hh.trans (mul_le_mul_of_nonneg_left hs (mul_nonneg hD hv))
  have hfinal := (le_div_iff₀ (mul_pos hp hr)).mpr hh'
  convert hfinal using 1 ; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem logarithmic_factors_cubic_upper {ρ D H v : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hD : 0 ≤ D) (hv : 0 ≤ v)
    (h : H * (Real.log 3 / (4 * (Real.log 3 - Real.log ρ))) *
      (Real.log 2 / (2 * (-Real.log ρ))) ≤ D * v) :
    H ≤ (8 * D / (Real.log 3 * Real.log 2) * (Real.log 3 + 1) ^ 2) *
      (1 + |Real.log ρ|) ^ 3 * v := by
  have hp : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hr : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ hρ1)
  have hL : 0 ≤ Real.log 3 - Real.log ρ := by linarith
  have habs : |Real.log ρ| = -Real.log ρ := abs_of_neg (Real.log_neg hρ hρ1)
  have hbase : Real.log 3 - Real.log ρ ≤ (Real.log 3 + 1) * (1 + |Real.log ρ|) := by
    rw [habs]
    nlinarith [mul_nonneg hp.le hq.le]
  have hs := pow_le_pow_left₀ hL hbase 2
  have hcub : (1 + |Real.log ρ|) ^ 2 ≤ (1 + |Real.log ρ|) ^ 3 := by
    nlinarith [sq_nonneg (1 + |Real.log ρ|), abs_nonneg (Real.log ρ),
      mul_nonneg (sq_nonneg (1 + |Real.log ρ|)) (abs_nonneg (Real.log ρ))]
  have hs' : (Real.log 3 - Real.log ρ) ^ 2 ≤
      (Real.log 3 + 1) ^ 2 * (1 + |Real.log ρ|) ^ 3 := by
    rw [mul_pow] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left hcub (sq_nonneg _))
  have hc : 0 ≤ 8 * D / (Real.log 3 * Real.log 2) := by positivity
  exact (logarithmic_factors_upper hρ hρ1 hD hv h).trans (by
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs' hc) hv])

end OAI.Analysis.PDE.Concentration
end WrapFile0753

noncomputable section WrapFile0698
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Module OAI.Analysis.PDE.Dirichlet
open scoped Topology ContDiff

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def splitLatticeShift (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    Submodule.span ℤ (Set.range b) →+ E where
  toFun z := e.symm (z, 0)
  map_zero' := by simp
  map_add' z w := by
    simp only [Submodule.coe_add, ← map_add, Prod.mk_add_mk, add_zero]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_splitLatticeShift_norm (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (R : ℝ) : {z : Submodule.span ℤ (Set.range b) | ‖splitLatticeShift e b z‖ ≤ R}.Finite := by
  let A : E →L[ℝ] P := (ContinuousLinearMap.fst ℝ P V).comp e.toContinuousLinearMap
  have hf := ZSpan.setFinite_inter b (Metric.isBounded_closedBall (x := (0 : P))
    (r := ‖A‖ * R))
  apply (hf.preimage Subtype.val_injective.injOn).subset
  intro z hz
  refine ⟨?_, z.property⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  have hAz : A (splitLatticeShift e b z) = z := by simp [A, splitLatticeShift]
  rw [← hAz]
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg A))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_lattice_extension_near
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {U : Set E} (hU : IsOpen U)
    (hCU : ∀ x, (e x).2 ∈ C → x ∈ U)
    (u : E → ℝ) (hu : ContDiffOn ℝ ∞ u U) (huper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g ∧
      ∀ x, (e x).2 ∈ C → g =ᶠ[𝓝 x] u := by
  let K := e.symm '' (parallelepiped b ×ˢ C)
  have hK : IsCompact K := (b.parallelepiped.isCompact.prod hC).image e.symm.continuous
  have hKU : K ⊆ U := by
    rintro x ⟨⟨p, v⟩, hp, rfl⟩
    exact hCU _ (by simpa only [ContinuousLinearEquiv.apply_symm_apply] using hp.2)
  have hshift (x : E) (z : Submodule.span ℤ (Set.range b)) :
      x + splitLatticeShift e b z = e.symm ((e x).1 + (z : P), (e x).2) := by
    apply e.injective
    simp only [splitLatticeShift, map_add, ContinuousLinearEquiv.apply_symm_apply]
    ext <;> simp
  obtain ⟨g, hg, hgp, hgu⟩ := exists_periodic_extension_near_compact
    (splitLatticeShift e b) (finite_splitLatticeShift_norm e b) hK hU hKU u hu
    (fun x z => by rw [hshift]; exact huper x z)
  refine ⟨g, hg, ?_, ?_⟩
  · intro x z
    rw [← hshift]
    exact hgp x z
  · intro x hx
    apply hgu
    refine ⟨-ZSpan.floor b (e x).1, ?_⟩
    rw [hshift]
    apply mem_image_of_mem
    refine ⟨?_, hx⟩
    simpa only [ZSpan.fract_apply, Submodule.coe_neg, sub_eq_add_neg] using
      ZSpan.fundamentalDomain_subset_parallelepiped b (ZSpan.fract_mem_fundamentalDomain b (e x).1)

end OAI.Analysis.PDE.Concentration
end
end WrapFile0698

noncomputable section WrapFile1840
noncomputable section
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder.HolderMap

variable {X E F G : Type*} [MetricSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def pair (a : HolderMap X E α) (b : HolderMap X F α) : HolderMap X (E × F) α :=
  HolderMap.map (ContinuousLinearMap.inl ℝ E F) a + HolderMap.map (ContinuousLinearMap.inr ℝ E F) b

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem value_pair (a : HolderMap X E α) (b : HolderMap X F α) (x : X) :
    HolderMap.value (HolderMap.pair a b) x = (HolderMap.value a x, HolderMap.value b x) := by
  simp [HolderMap.pair]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_pair_le (hα : 0 ≤ α) (a : HolderMap X E α) (b : HolderMap X F α) :
    ‖HolderMap.pair a b‖ ≤ max ‖a‖ ‖b‖ := by
  apply HolderMap.norm_le_of_bounds hα (le_trans (norm_nonneg a) (le_max_left _ _))
  · intro x
    rw [HolderMap.value_pair, Prod.norm_def]
    exact max_le_max (HolderMap.norm_value_le a x) (HolderMap.norm_value_le b x)
  · intro x y
    rw [HolderMap.value_pair, HolderMap.value_pair, Prod.norm_def]
    apply max_le
    · exact (HolderMap.norm_sub_le a x y).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
    · exact (HolderMap.norm_sub_le b x y).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_pair_le_of_le (hα : 0 ≤ α) {a : HolderMap X E α} {b : HolderMap X F α}
    {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) : ‖HolderMap.pair a b‖ ≤ R :=
  (HolderMap.norm_pair_le hα a b).trans (max_le ha hb)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceHolderOperatorGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceHolderOperatorSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_action_le_of_norm_le (hα : 0 ≤ α) {R : ℝ} (hR : 0 ≤ R)
    (a : HolderMap X (E →L[ℝ] F) α) (v : HolderMap X E α)
    (ha : ‖a‖ ≤ R) (hv : ‖v‖ ≤ R) : ‖HolderMap.action hα a v‖ ≤ 2 * R ^ 2 := by
  calc
    _ ≤ 2 * ‖a‖ * ‖v‖ := HolderMap.norm_action_le hα a v
    _ ≤ 2 * R * R := mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num))
      hv (norm_nonneg _) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_derivative_expression_bound [ProperSpace F]
    {Φ : F → G} (hΦ : ContDiff ℝ 2 Φ) (hα : 0 ≤ α) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : HolderMap X F α)
      (da : HolderMap X (E →L[ℝ] F) α) (v : HolderMap X E α),
      ‖a‖ ≤ R → ∃ b : HolderMap X G α,
        (∀ x, HolderMap.value b x = fderiv ℝ Φ (HolderMap.value a x) (HolderMap.value da x (HolderMap.value v x))) ∧
        ‖b‖ ≤ C * (1 + ‖a‖) * ‖da‖ * ‖v‖ := by
  have hdΦ : ContDiff ℝ 1 (fderiv ℝ Φ) := hΦ.fderiv_right (by norm_num)
  obtain ⟨C, hC, hbound⟩ := HolderMap.exists_compose_contDiff_bound (X := X) hdΦ hα hR
  refine ⟨4 * C, by positivity, ?_⟩
  intro a da v ha
  obtain ⟨D, hD, hDn⟩ := hbound a ha
  refine ⟨HolderMap.action hα D (HolderMap.action hα da v), ?_, ?_⟩
  · intro x
    simp only [HolderMap.value_action, hD]
  · calc
      ‖HolderMap.action hα D (HolderMap.action hα da v)‖ ≤ 2 * ‖D‖ * ‖HolderMap.action hα da v‖ := HolderMap.norm_action_le _ _ _
      _ ≤ 2 * (C * (1 + ‖a‖)) * (2 * ‖da‖ * ‖v‖) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hDn (by norm_num))
          (HolderMap.norm_action_le _ _ _) (norm_nonneg _) (by positivity)
      _ = _ := by ring

end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end WrapFile1840

noncomputable section WrapFile0189
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open FourierTransform
open scoped ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRieszSymbol_nonneg {n : ℕ} (δ R : ℝ) (ξ : Space n) :
    0 ≤ OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ R ξ :=
  Real.rpow_nonneg (le_max_right _ _) _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRieszSymbol_le_one {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (R : ℝ) (ξ : Space n) : OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ R ξ ≤ 1 := by
  apply Real.rpow_le_one (le_max_right _ _) _ hδ
  exact max_le (by nlinarith [sq_nonneg (‖ξ‖ / R)]) zero_le_one

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_bochnerRieszSymbol {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (R : ℝ) : Continuous (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (n := n) δ R) := by
  unfold OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol
  exact (Real.continuous_rpow_const hδ).comp (by fun_prop)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def bochnerRieszCyclesSymbol {n : ℕ} (δ R : ℝ) (ξ : Space n) : ℂ :=
  OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ R ((2 * Real.pi) • ξ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_bochnerRieszCyclesSymbol {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (R : ℝ) : AEStronglyMeasurable (bochnerRieszCyclesSymbol (n := n) δ R) volume := by
  apply Continuous.aestronglyMeasurable
  exact Complex.continuous_ofReal.comp
    ((continuous_bochnerRieszSymbol hδ R).comp (by fun_prop))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_bochnerRieszCyclesSymbol_le {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (R : ℝ) (ξ : Space n) : ‖bochnerRieszCyclesSymbol δ R ξ‖ ≤ 1 := by
  rw [bochnerRieszCyclesSymbol, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (bochnerRieszSymbol_nonneg _ _ _)]
  exact bochnerRieszSymbol_le_one hδ _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def bochnerRieszL2 {n : ℕ} (δ R : ℝ) (hδ : 0 ≤ δ) (f : OAI.Analysis.Fourier.Wave.WaveL2 n) : OAI.Analysis.Fourier.Wave.WaveL2 n :=
  OAI.Analysis.Fourier.Wave.fourierMultiplierL2 (bochnerRieszCyclesSymbol δ R) f
    (OAI.Analysis.Fourier.Wave.memLp_mul_bounded_symbol _ (measurable_bochnerRieszCyclesSymbol hδ R) 1
      (Filter.Eventually.of_forall (norm_bochnerRieszCyclesSymbol_le hδ R))
      ((Lp.fourierTransformₗᵢ (Space n) ℂ) f))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_bochnerRieszL2_le {n : ℕ} (δ R : ℝ) (hδ : 0 ≤ δ) (f : OAI.Analysis.Fourier.Wave.WaveL2 n) :
    ‖bochnerRieszL2 δ R hδ f‖ ≤ ‖f‖ := by
  simpa only [bochnerRieszL2, one_mul] using OAI.Analysis.Fourier.Wave.norm_fourierMultiplierL2_le
    (bochnerRieszCyclesSymbol δ R) f (measurable_bochnerRieszCyclesSymbol hδ R)
    1 zero_le_one (Filter.Eventually.of_forall (norm_bochnerRieszCyclesSymbol_le hδ R))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRiesz_eq_fourierInv {n : ℕ} (δ R : ℝ) (f : Space n → ℂ) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f =
      𝓕⁻ (fun ξ ↦ bochnerRieszCyclesSymbol δ R ξ * 𝓕 f ξ) := by
  funext x
  rw [OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz, OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  apply congrArg (fun g : Space n → ℂ ↦ 𝓕⁻ g x)
  funext ξ
  simp only [OAI.Analysis.Fourier.Wave.angularFourier_scaled, bochnerRieszCyclesSymbol, Complex.real_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_bochnerRieszSymbol_mul {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (R : ℝ) (g : Space n → ℂ) (hg : Integrable g) :
    Integrable (fun ξ ↦ bochnerRieszCyclesSymbol δ R ξ * g ξ) := by
  apply hg.norm.mono'
  · exact (measurable_bochnerRieszCyclesSymbol hδ R).mul hg.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ ↦ by
      simpa only [norm_mul, one_mul] using
        mul_le_mul_of_nonneg_right (norm_bochnerRieszCyclesSymbol_le hδ R ξ) (norm_nonneg (g ξ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRieszL2_schwartz_coe {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (R : ℝ) (f : SchwartzMap (Space n) ℂ) :
    (fun x ↦ bochnerRieszL2 δ R hδ (f.toLp 2) x) =ᵐ[volume] OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f := by
  have hF : (Lp.fourierTransformₗᵢ (Space n) ℂ) (f.toLp 2) = (𝓕 f).toLp 2 := by
    change 𝓕 (f.toLp 2) = (𝓕 f).toLp 2
    exact SchwartzMap.toLp_fourier_eq f
  let hm := OAI.Analysis.Fourier.Wave.memLp_mul_bounded_symbol (bochnerRieszCyclesSymbol δ R)
    (measurable_bochnerRieszCyclesSymbol hδ R) 1
    (Filter.Eventually.of_forall (norm_bochnerRieszCyclesSymbol_le hδ R))
    ((Lp.fourierTransformₗᵢ (Space n) ℂ) (f.toLp 2))
  let g : OAI.Analysis.Fourier.Wave.WaveL2 n := hm.toLp _
  have hcoe : (g : Space n → ℂ) =ᵐ[volume]
      fun ξ ↦ bochnerRieszCyclesSymbol δ R ξ * (𝓕 f) ξ := by
    filter_upwards [hm.coeFn_toLp, (𝓕 f).coeFn_toLp 2 volume] with ξ h₁ h₂
    dsimp only [g]
    rw [h₁, hF, h₂]
  have hg : Integrable (g : Space n → ℂ) :=
    (integrable_bochnerRieszSymbol_mul hδ R (⇑(𝓕 f : SchwartzMap (Space n) ℂ))
      (𝓕 f).integrable).congr hcoe.symm
  have hInv := OAI.Analysis.Fourier.Wave.inverseFourierL2_coe g hg
  have heq : bochnerRieszL2 δ R hδ (f.toLp 2) =
      (Lp.fourierTransformₗᵢ (Space n) ℂ).symm g := rfl
  rw [heq, bochnerRiesz_eq_fourierInv]
  filter_upwards [hInv] with x hx
  rw [hx, Real.fourierInv_congr_ae hcoe x]
  simp only [SchwartzMap.fourier_coe]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRiesz_L2 {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (R : ℝ)
    (f : SchwartzMap (Space n) ℂ) :
    MemLp (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) 2 ∧
    eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) 2 volume ≤ eLpNorm f 2 volume := by
  let u : OAI.Analysis.Fourier.Wave.WaveL2 n := bochnerRieszL2 δ R hδ (f.toLp 2 volume)
  have hcoe : (u : Space n → ℂ) =ᵐ[volume] OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f :=
    bochnerRieszL2_schwartz_coe (n := n) (δ := δ) hδ R f
  constructor
  · have hmem : MemLp (u : Space n → ℂ) 2 := Lp.memLp u
    exact hmem.ae_eq hcoe
  · have hnorm : ‖u‖ ≤ ‖(f.toLp 2 volume : OAI.Analysis.Fourier.Wave.WaveL2 n)‖ := by
      exact norm_bochnerRieszL2_le (n := n) δ R hδ (f.toLp 2 volume)
    have henorm := ENNReal.ofReal_le_ofReal hnorm
    rw [ofReal_norm, ofReal_norm, Lp.enorm_def, Lp.enorm_def] at henorm
    rw [← eLpNorm_congr_ae hcoe]
    exact henorm.trans_eq (eLpNorm_congr_ae (f.coeFn_toLp 2 volume))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem enorm_bochnerRiesz_le_maximal {n : ℕ} (δ : ℝ) {R : ℝ} (hR : 0 < R)
    (f : Space n → ℂ) (x : Space n) :
    ‖OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f x‖ₑ ≤ OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszMaximal δ f x :=
  le_iSup_of_le R (le_iSup_of_le hR le_rfl)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRiesz_bound_of_maximal {n : ℕ} {p : ℝ≥0∞} {δ R C : ℝ}
    (hR : 0 < R) (f : Space n → ℂ)
    (hf : AEStronglyMeasurable (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) volume)
    (hmax : MemLp (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszMaximal δ f) p)
    (hbound : eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszMaximal δ f) p volume ≤
      ENNReal.ofReal C * eLpNorm f p volume) :
    MemLp (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p ∧
    eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume := by
  have hdom : ∀ᵐ x ∂volume,
      ‖OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f x‖ₑ ≤ ‖OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszMaximal δ f x‖ₑ :=
    Filter.Eventually.of_forall (enorm_bochnerRiesz_le_maximal δ hR f)
  exact ⟨hmax.of_le_enorm hf hdom, (eLpNorm_mono_enorm_ae hf hdom).trans hbound⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRieszIndex_of_two_le {n : ℕ} {p : ℝ} (hp : 2 ≤ p) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n (ENNReal.ofReal p) = OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p := by
  have hp0 : 0 < p := by linarith
  have hinv : 1 / p ≤ 1 / 2 := by
    exact one_div_le_one_div_of_le (by norm_num) hp
  unfold OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le]
  rw [← one_div p]
  rw [abs_of_nonpos (sub_nonpos.mpr hinv)]
  have heq : (n : ℝ) * -(1 / p - 1 / 2) - 1 / 2 = ((n : ℝ) - 1) / 2 - n / p := by ring
  rw [heq, max_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem maximalBochnerRiesz_implies_uniform_ge_two (hmax : OAI.Analysis.Fourier.BochnerRiesz.MaximalBochnerRieszConjecture)
    (n : ℕ) (hn : 2 ≤ n) (p δ : ℝ) (hp : 2 ≤ p) (hδ : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) (ENNReal.ofReal p) ∧
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hCf⟩ := hmax n hn p δ hp hδ
  refine ⟨C, hC, fun R hR f ↦ ?_⟩
  have hδ0 : 0 ≤ δ := (le_max_left 0 _).trans hδ.le
  have hm := (bochnerRiesz_L2 hδ0 R f).1.aestronglyMeasurable
  exact bochnerRiesz_bound_of_maximal hR f hm (hCf f).1 (hCf f).2

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0189

noncomputable section WrapFile0190
open OAI.Analysis.Fourier.Wave

open MeasureTheory Metric Set
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRieszSymbol_unit_eq_positivePower {n : ℕ} (p : ℝ) (x : Space n) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 x = positivePower p (1 - ‖x‖ ^ 2) := by
  simp only [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, positivePower, div_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRieszSymbol_unit_zero {n : ℕ} {p : ℝ} (hp : 0 < p)
    {x : Space n} (hx : 1 ≤ ‖x‖) : OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 x = 0 := by
  rw [bochnerRieszSymbol_unit_eq_positivePower]
  have hbase : 1 - ‖x‖ ^ 2 ≤ 0 := by nlinarith
  simp only [positivePower, max_eq_right hbase, Real.zero_rpow hp.ne']

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_bochnerRieszSymbol_unit {n : ℕ} {p : ℝ} (hp : 0 < p) :
    HasCompactSupport (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (n := n) p 1) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space n) 1)
  intro x hx
  apply bochnerRieszSymbol_unit_zero hp
  have h : 1 < ‖x‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hx
  exact h.le

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_bochnerRieszSymbol_unit {n : ℕ} {p : ℝ} (hp : 0 < p) :
    Integrable (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (n := n) p 1) :=
  (OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol hp.le 1).integrable_of_hasCompactSupport
    (hasCompactSupport_bochnerRieszSymbol_unit hp)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_one_bochnerRieszSymbol_unit {n : ℕ} {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (n := n) p 1) := by
  have hs : ContDiff ℝ 1 (fun x : Space n => (1 : ℝ) - ‖x‖ ^ 2) :=
    contDiff_const.sub (contDiff_norm_sq ℝ)
  have H := (contDiff_positivePower hp).comp hs
  simpa only [Function.comp_def, ← bochnerRieszSymbol_unit_eq_positivePower] using H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_bochnerRieszSymbol_unit {n : ℕ} {p : ℝ} (hp : 1 < p)
    (x : Space n) :
    HasFDerivAt (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1)
      ((-2 * p * OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p - 1) 1 x) • innerSL ℝ x) x := by
  have H := (hasDerivAt_positivePower hp (1 - ‖x‖ ^ 2)).comp_hasFDerivAt x
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1)
  convert H using 1
  · funext y
    exact bochnerRieszSymbol_unit_eq_positivePower p y
  · ext v
    simp only [smul_apply, smul_eq_mul, neg_apply, ← bochnerRieszSymbol_unit_eq_positivePower]
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_bochnerRieszSymbol_unit_apply {n : ℕ} {p : ℝ} (hp : 1 < p)
    (x v : Space n) :
    fderiv ℝ (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x v =
      -2 * p * OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p - 1) 1 x * inner ℝ x v := by
  rw [(hasFDerivAt_bochnerRieszSymbol_unit hp x).fderiv]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRieszSymbol_succ {n : ℕ} {p : ℝ} (hp : 0 < p) (x : Space n) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p + 1) 1 x =
      (1 - ‖x‖ ^ 2) * OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 x := by
  by_cases hx : ‖x‖ < 1
  · have hbase : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    simp only [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, div_one, max_eq_left hbase.le,
      Real.rpow_add hbase, Real.rpow_one]
    ring
  · rw [bochnerRieszSymbol_unit_zero (by linarith : 0 < p + 1) (le_of_not_gt hx),
      bochnerRieszSymbol_unit_zero hp (le_of_not_gt hx), mul_zero]

end OAI.Analysis.Fourier.Radial
end
end WrapFile0190

noncomputable section WrapFile0979
open Set Filter Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_of_norming_family
    {F G I : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : I → F →L[ℝ] G) (hL : ∀ i, ‖L i‖ ≤ 1)
    (hnorm : ∀ (v : F) (C : ℝ), 0 ≤ C → (∀ i, ‖L i v‖ ≤ C) → ‖v‖ ≤ C)
    {f g : ℝ → F} {U : Set ℝ} (hU : IsOpen U) {a : ℝ} (ha : a ∈ U)
    (hg : ContinuousAt g a)
    (hd : ∀ t ∈ U, ∀ i, HasDerivAt (fun s => L i (f s)) (L i (g t)) t) :
    HasDerivAt f (g a) a := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hclose : ∀ᶠ t in 𝓝 a, ‖g t-g a‖ < ε :=
    by simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hg) ε hε
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds ha) hclose)
  filter_upwards [Metric.ball_mem_nhds a hδ] with t ht
  apply hnorm _ _ (mul_nonneg hε.le (norm_nonneg _))
  intro i
  let v : ℝ → G := fun s => L i (f s) - (s-a) • L i (g a)
  have hv s (hs : s ∈ ball a δ) : HasDerivAt v (L i (g s-g a)) s := by
    have hlin : HasDerivAt (fun s : ℝ => (s-a) • L i (g a)) (L i (g a)) s := by
      simpa using ((hasDerivAt_id s).sub_const a).smul_const (L i (g a))
    simpa only [v,map_sub,Pi.sub_apply] using! (hd s (hball hs).1 i).sub hlin
  have hb s (hs : s ∈ ball a δ) : ‖L i (g s-g a)‖ ≤ ε :=
    ((L i).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (hL i) (norm_nonneg _)).trans
      (by simpa using (hball hs).2.le))
  have h := (convex_ball a δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hv s hs).hasDerivWithinAt) hb (mem_ball_self hδ) ht
  have heq : L i (f t-f a-(t-a) • g a) = v t-v a := by
    simp only [v,map_sub,map_smul,sub_self,zero_smul,sub_zero]
    abel
  rw [heq]
  exact h

end OAI.Analysis.PDE.Schauder
end
end WrapFile0979

noncomputable section WrapFile0981
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance holderCurveGroup : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.HolderMap X F α) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance holderCurveSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.HolderMap X F α) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def holderNormingEval (i : X ⊕ OAI.Analysis.Normed.Function.Holder.DistinctPairs X) : OAI.Analysis.Normed.Function.Holder.HolderMap X F α →L[ℝ] F :=
  match i with
  | Sum.inl x => (OAI.Analysis.Normed.Function.Holder.boundedEvaluation x).comp OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM
  | Sum.inr q => (OAI.Analysis.Normed.Function.Holder.boundedEvaluation q).comp
      ((ContinuousLinearMap.snd ℝ (X →ᵇ F) (OAI.Analysis.Normed.Function.Holder.DistinctPairs X →ᵇ F)).comp
        (OAI.Analysis.Normed.Function.Holder.holderGraph X F α).subtypeL)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holderNormingEval_bound (i : X ⊕ OAI.Analysis.Normed.Function.Holder.DistinctPairs X) (v : OAI.Analysis.Normed.Function.Holder.HolderMap X F α) :
    ‖holderNormingEval i v‖ ≤ ‖v‖ := by
  cases i with
  | inl x => exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le v x
  | inr q => exact (v.val.2.norm_coe_le_norm q).trans (le_max_right _ _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holderNormingEval_norm (i : X ⊕ OAI.Analysis.Normed.Function.Holder.DistinctPairs X) :
    ‖holderNormingEval (F := F) (α := α) i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simpa only [one_mul] using holderNormingEval_bound i v

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holderNormingEval_norming (v : OAI.Analysis.Normed.Function.Holder.HolderMap X F α) (C : ℝ) (hC : 0 ≤ C)
    (hv : ∀ i, ‖holderNormingEval i v‖ ≤ C) : ‖v‖ ≤ C := by
  change max ‖v.val.1‖ ‖v.val.2‖ ≤ C
  apply max_le
  · exact (BoundedContinuousFunction.norm_le hC).mpr (fun x => hv (Sum.inl x))
  · exact (BoundedContinuousFunction.norm_le hC).mpr (fun q => hv (Sum.inr q))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holder_quotient_value (v : OAI.Analysis.Normed.Function.Holder.HolderMap X F α) (q : OAI.Analysis.Normed.Function.Holder.DistinctPairs X) :
    v.val.2 q = (dist q.val.1 q.val.2 ^ α)⁻¹ •
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value v q.val.1-OAI.Analysis.Normed.Function.Holder.HolderMap.value v q.val.2) := by
  change v.val.2 q = (dist q.val.1 q.val.2 ^ α)⁻¹ •
    (v.val.1 q.val.1-v.val.1 q.val.2)
  rw [← v.property q,smul_smul,inv_mul_cancel₀
    (Real.rpow_pos_of_pos (dist_pos.mpr q.property) α).ne',one_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_holder_of_pointwise
    {f g : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap X F α} {U : Set ℝ} (hU : IsOpen U)
    {a : ℝ} (ha : a ∈ U) (hg : ContinuousAt g a)
    (hd : ∀ t ∈ U, ∀ x, HasDerivAt (fun s => OAI.Analysis.Normed.Function.Holder.HolderMap.value (f s) x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (g t) x) t) : HasDerivAt f (g a) a := by
  have heval : ∀ t ∈ U, ∀ i : X ⊕ OAI.Analysis.Normed.Function.Holder.DistinctPairs X,
      HasDerivAt (fun s => holderNormingEval i (f s)) (holderNormingEval i (g t)) t := by
    intro t ht i
    cases i with
    | inl x => exact hd t ht x
    | inr q =>
        have h := ((hd t ht q.val.1).sub (hd t ht q.val.2)).const_smul
          ((dist q.val.1 q.val.2 ^ α)⁻¹)
        change HasDerivAt (fun s => (f s).val.2 q) ((g t).val.2 q) t
        simpa only [holder_quotient_value,Pi.sub_apply,Pi.smul_apply] using! h
  exact hasDerivAt_of_norming_family (f := f) (g := g)
    (holderNormingEval (X := X) (F := F) (α := α))
    holderNormingEval_norm holderNormingEval_norming hU ha hg heval

end OAI.Analysis.PDE.Schauder
end
end WrapFile0981

noncomputable section WrapFile0980
open Set Filter Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_of_norming_family
    {Z F G I : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : I → F →L[ℝ] G) (hL : ∀ i, ‖L i‖ ≤ 1)
    (hnorm : ∀ (v : F) (C : ℝ), 0 ≤ C → (∀ i, ‖L i v‖ ≤ C) → ‖v‖ ≤ C)
    {f : Z → F} {g : Z → Z →L[ℝ] F} {U : Set Z} (hU : IsOpen U) {a : Z} (ha : a ∈ U)
    (hg : ContinuousAt g a)
    (hd : ∀ t ∈ U, ∀ i, HasFDerivAt (fun s => L i (f s)) ((L i).comp (g t)) t) :
    HasFDerivAt f (g a) a := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hclose : ∀ᶠ t in 𝓝 a, ‖g t-g a‖ < ε :=
    by simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hg) ε hε
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds ha) hclose)
  filter_upwards [Metric.ball_mem_nhds a hδ] with t ht
  apply hnorm _ _ (mul_nonneg hε.le (norm_nonneg _))
  intro i
  let v : Z → G := fun s => L i (f s) - L i (g a (s-a))
  have hv s (hs : s ∈ ball a δ) :
      HasFDerivAt v ((L i).comp (g s-g a)) s := by
    have hlin : HasFDerivAt (fun s : Z => L i (g a (s-a))) ((L i).comp (g a)) s :=
      ((L i).hasFDerivAt.comp s ((g a).hasFDerivAt.comp s ((hasFDerivAt_id s).sub_const a)))
    simpa only [v,ContinuousLinearMap.comp_sub] using! (hd s (hball hs).1 i).sub hlin
  have hb s (hs : s ∈ ball a δ) : ‖(L i).comp (g s-g a)‖ ≤ ε :=
    ((L i).opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_right (hL i) (norm_nonneg _)).trans
      (by simpa using (hball hs).2.le))
  have h := (convex_ball a δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun s hs => (hv s hs).hasFDerivWithinAt) hb (mem_ball_self hδ) ht
  have heq : L i (f t-f a-g a (t-a)) = v t-v a := by
    simp only [v,map_sub,sub_self,sub_zero]
    abel
  rw [heq]
  exact h

end OAI.Analysis.PDE.Schauder
end
end WrapFile0980

noncomputable section WrapFile0982
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {X Z F : Type*} [MetricSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance frechetHolderGroup : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.HolderMap X F α) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance frechetHolderSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.HolderMap X F α) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_holder_of_pointwise
    {f : Z → OAI.Analysis.Normed.Function.Holder.HolderMap X F α} {g : Z → Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap X F α}
    {U : Set Z} (hU : IsOpen U) {a : Z} (ha : a ∈ U) (hg : ContinuousAt g a)
    (hd : ∀ t ∈ U, ∀ x, HasFDerivAt (fun s => OAI.Analysis.Normed.Function.Holder.HolderMap.value (f s) x)
      (((OAI.Analysis.Normed.Function.Holder.boundedEvaluation x).comp OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM).comp (g t)) t) :
    HasFDerivAt f (g a) a := by
  have heval : ∀ t ∈ U, ∀ i : X ⊕ OAI.Analysis.Normed.Function.Holder.DistinctPairs X,
      HasFDerivAt (fun s => holderNormingEval i (f s)) ((holderNormingEval i).comp (g t)) t := by
    intro t ht i
    cases i with
    | inl x => exact hd t ht x
    | inr q =>
      have h := ((hd t ht q.val.1).sub (hd t ht q.val.2)).const_smul
        ((dist q.val.1 q.val.2 ^ α)⁻¹)
      have he : (fun s => holderNormingEval (Sum.inr q) (f s)) =
          (fun s => (dist q.val.1 q.val.2 ^ α)⁻¹ •
            (OAI.Analysis.Normed.Function.Holder.HolderMap.value (f s) q.val.1-OAI.Analysis.Normed.Function.Holder.HolderMap.value (f s) q.val.2)) := by
        funext s
        exact holder_quotient_value (f s) q
      rw [he]
      convert h using 1
      ext z
      exact holder_quotient_value (g t z) q
  exact hasFDerivAt_of_norming_family (f := f) (g := g)
    (holderNormingEval (X := X) (F := F) (α := α))
    holderNormingEval_norm holderNormingEval_norming hU ha hg heval

end OAI.Analysis.PDE.Schauder
end
end WrapFile0982

noncomputable section WrapFile1864
open Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E F I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_lower_bound_of_subsequence_lower_bound
    (A : I → E →L[ℝ] F)
    (hcompact : ∀ i : ℕ → I, ∃ (φ : ℕ → ℕ) (L : E →L[ℝ] F) (C : ℝ),
      StrictMono φ ∧ 0 ≤ C ∧ (∀ x, ‖x‖ ≤ C * ‖L x‖) ∧
        Tendsto (fun k => A (i (φ k))) atTop (𝓝 L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i x, ‖x‖ ≤ C * ‖A i x‖ := by
  by_contra! h
  have hw (k : ℕ) : ∃ i x, ((k : ℝ) + 1) * ‖A i x‖ < ‖x‖ :=
    h ((k : ℝ) + 1) (by positivity)
  choose i x hx using hw
  obtain ⟨φ,L,C,hφ,hC,hlowerC,hlim⟩ := hcompact i
  let B : ℝ := C + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hLB : C ≤ B := by dsimp [B]; linarith
  have he : Tendsto (fun k => ‖L - A (i (φ k))‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => L)
      atTop (𝓝 L)).sub hlim).norm
  have hevent : ∀ᶠ k in atTop,
      ‖L - A (i (φ k))‖ < (2 * B)⁻¹ :=
    (tendsto_order.1 he).2 _ (by positivity)
  have hn : Tendsto (fun k => (φ k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hnevent : ∀ᶠ k in atTop, 2 * B ≤ (φ k : ℝ) + 1 :=
    (hn.eventually (eventually_ge_atTop (2 * B))).mono (fun k hk => by linarith)
  obtain ⟨k,hk,hkn⟩ := (hevent.and hnevent).exists
  let y := x (φ k)
  have hy : 0 < ‖y‖ := lt_of_le_of_lt (by positivity) (hx (φ k))
  have hAy : ‖A (i (φ k)) y‖ < (2 * B)⁻¹ * ‖y‖ := by
    have hh := hx (φ k)
    have hm := mul_le_mul_of_nonneg_right hkn (norm_nonneg (A (i (φ k)) y))
    have hsmall := mul_lt_mul_of_pos_left (hm.trans_lt hh)
      (show 0 < (2 * B)⁻¹ by positivity)
    simpa only [← mul_assoc, inv_mul_cancel₀ (show 2 * B ≠ 0 by positivity), one_mul] using hsmall
  have hLy : ‖L y‖ < B⁻¹ * ‖y‖ := by
    calc
      ‖L y‖ ≤ ‖(L - A (i (φ k))) y‖ + ‖A (i (φ k)) y‖ := by
        simpa using norm_add_le ((L - A (i (φ k))) y)
          (A (i (φ k)) y)
      _ ≤ ‖L - A (i (φ k))‖ * ‖y‖ + ‖A (i (φ k)) y‖ := add_le_add (ContinuousLinearMap.le_opNorm _ y) le_rfl
      _ < (2 * B)⁻¹ * ‖y‖ + (2 * B)⁻¹ * ‖y‖ := add_lt_add (mul_lt_mul_of_pos_right hk hy) hAy
      _ = B⁻¹ * ‖y‖ := by field_simp; ring
  have hlower : ‖y‖ ≤ B * ‖L y‖ := by
    exact (hlowerC y).trans (mul_le_mul_of_nonneg_right hLB (norm_nonneg _))
  have hsmall := mul_lt_mul_of_pos_left hLy hB
  have hi : B * (B⁻¹ * ‖y‖) = ‖y‖ := by
    rw [← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]
  rw [hi] at hsmall
  exact (not_lt_of_ge hlower) hsmall

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_lower_bound_of_subsequence_equiv
    (A : I → E →L[ℝ] F)
    (hcompact : ∀ i : ℕ → I, ∃ (φ : ℕ → ℕ) (L : E ≃L[ℝ] F),
      StrictMono φ ∧ Tendsto (fun k => A (i (φ k))) atTop (𝓝 L.toContinuousLinearMap)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i x, ‖x‖ ≤ C * ‖A i x‖ := by
  apply uniform_lower_bound_of_subsequence_lower_bound A
  intro i
  obtain ⟨φ,L,hφ,hlim⟩ := hcompact i
  refine ⟨φ,L.toContinuousLinearMap,‖L.symm.toContinuousLinearMap‖,hφ,norm_nonneg _,?_,hlim⟩
  intro x
  change ‖x‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖L x‖
  have h := L.symm.toContinuousLinearMap.le_opNorm (L x)
  change ‖L.symm (L x)‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖L x‖ at h
  simpa only [L.symm_apply_apply] using h

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1864

noncomputable section WrapFile0983
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {X Z F : Type*} [MetricSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transposeFunctionGroup : NormedAddCommGroup (Z →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transposeFunctionSpace : NormedSpace ℝ (Z →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transposeHolderGroup : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.HolderMap X F α) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transposeHolderSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.HolderMap X F α) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transposeTargetGroup : NormedAddCommGroup (Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap X F α) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transposeTargetSpace : NormedSpace ℝ (Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap X F α) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def holderTransposeLinear (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Z →L[ℝ] F) α) : Z →ₗ[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap X F α where
  toFun z := OAI.Analysis.Normed.Function.Holder.HolderMap.map (ContinuousLinearMap.apply ℝ F z) A
  map_add' z w := by
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x).map_add z w
  map_smul' c z := by
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x).map_smul c z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_holderTransposeLinear_le (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Z →L[ℝ] F) α) (z : Z) :
    ‖holderTransposeLinear A z‖ ≤ ‖A‖*‖z‖ := by
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le _ A).trans
  rw [mul_comm ‖A‖]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg A)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z)
  intro L
  simpa only [ContinuousLinearMap.apply_apply,mul_comm] using L.le_opNorm z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def holderTranspose (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Z →L[ℝ] F) α) : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap X F α :=
  (holderTransposeLinear A).mkContinuous ‖A‖ (norm_holderTransposeLinear_le A)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem value_holderTranspose (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Z →L[ℝ] F) α) (z : Z) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderTranspose A z) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value A x z := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def holderTransposeOperatorLinear :
    OAI.Analysis.Normed.Function.Holder.HolderMap X (Z →L[ℝ] F) α →ₗ[ℝ] (Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap X F α) where
  toFun := holderTranspose
  map_add' A B := by
    ext z : 1
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    rfl
  map_smul' c A := by
    ext z : 1
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_holderTranspose_le (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Z →L[ℝ] F) α) :
    ‖holderTranspose A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (norm_holderTransposeLinear_le A)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def holderTransposeCLM :
    OAI.Analysis.Normed.Function.Holder.HolderMap X (Z →L[ℝ] F) α →L[ℝ] (Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap X F α) :=
  holderTransposeOperatorLinear.mkContinuous 1 (by
    intro A
    rw [one_mul]
    exact norm_holderTranspose_le A)

end OAI.Analysis.PDE.Schauder
end
end WrapFile0983

noncomputable section WrapFile0179
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_radial_annulus_le {n : ℕ} (hn : 1 ≤ n)
    {F : Space n → ℝ≥0∞} (hF : Measurable F) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫⁻ ω, ∫⁻ t in Icc a b, F (t • ω) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (ENNReal.ofReal (a ^ (n - 1)))⁻¹ * ∫⁻ x, F x := by
  let c := ENNReal.ofReal (a ^ (n - 1))
  have hc : c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos ha _))
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  let L := ∫⁻ ω, ∫⁻ t in Icc a b, F (t • ω) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n
  have hL : c * L ≤ ∫⁻ x, F x := by
    calc
      c * L = ∫⁻ ω, ∫⁻ t in Icc a b, c * F (t • ω) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
        dsimp [L]
        rw [← lintegral_const_mul'' c (by fun_prop)]
        apply lintegral_congr
        intro ω
        exact (lintegral_const_mul'' c (by fun_prop)).symm
      _ ≤ ∫⁻ ω, ∫⁻ t in Icc a b, ENNReal.ofReal (t ^ (n - 1)) * F (t • ω)
          ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
        apply lintegral_mono
        intro ω
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have hpow : a ^ (n - 1) ≤ t ^ (n - 1) := pow_le_pow_left₀ ha.le ht.1 _
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hpow) le_rfl
      _ ≤ ∫⁻ ω, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (n - 1)) * F (t • ω)
          ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
        apply lintegral_mono
        intro ω
        have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun t ht ↦ ha.trans_le ht.1
        exact lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
      _ = ∫⁻ x, F x := (lintegral_polar_sphereMeasure hn hF).symm
  calc
    L = c⁻¹ * (c * L) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc hct, one_mul]
    _ ≤ c⁻¹ * ∫⁻ x, F x := mul_le_mul' le_rfl hL

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0179

noncomputable section WrapFile0150
open OAI.Analysis.Fourier.Wave

open MeasureTheory Metric
open scoped ENNReal

noncomputable section
namespace OAI.OMeasureTheory.Kakeya

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nonempty_ediam_rpow {E : Type*} [EMetricSpace E] {s : ℝ} (hs : 0 < s) (T : Set E) :
    (⨆ _ : T.Nonempty, ediam T ^ s) = ediam T ^ s := by
  by_cases hT : T.Nonempty
  · simp [hT]
  · simp [Set.not_nonempty_iff_eq_empty.mp hT, hs]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hausdorff_null_small_set_cover {E : Type*} [EMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {s : ℝ} (hs : 0 < s) {F : Set E}
    (hF : Measure.hausdorffMeasure s F = 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ T : ℕ → Set E, F ⊆ ⋃ j, T j ∧ (∀ j, ediam (T j) ≤ (1 / 2 : ℝ≥0∞)) ∧
      (∑' j, ediam (T j) ^ s) < ε := by
  have hbound : (⨅ (T : ℕ → Set E) (_ : F ⊆ ⋃ j, T j)
      (_ : ∀ j, ediam (T j) ≤ (1 / 2 : ℝ≥0∞)), ∑' j, ⨆ _ : (T j).Nonempty, ediam (T j) ^ s) ≤
      Measure.hausdorffMeasure s F := by
    rw [Measure.hausdorffMeasure_apply]
    exact le_iSup_of_le (1 / 2 : ℝ≥0∞)
      (le_iSup_of_le (by norm_num : (0 : ℝ≥0∞) < 1 / 2) le_rfl)
  have hlt := hbound.trans_lt (hF ▸ hε)
  obtain ⟨T, hcover, hdiam, hcost⟩ := (by simpa only [iInf_lt_iff] using hlt)
  refine ⟨T, hcover, hdiam, ?_⟩
  simpa only [nonempty_ediam_rpow hs] using hcost

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hausdorff_null_ball_cover {n : ℕ} {s : ℝ} (hs : 0 < s) {F : Set (Space n)}
    (hF : Measure.hausdorffMeasure s F = 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (x : ℕ → Space n) (r : ℕ → ℝ) (Z : Set (Space n)),
      Z.Countable ∧ F ⊆ Z ∪ ⋃ j, Metric.ball (x j) (r j) ∧
      (∀ j, 0 ≤ r j ∧ r j ≤ 1) ∧
      (∑' j, ENNReal.ofReal (r j) ^ s) ≤ (2 : ℝ≥0∞) ^ s * ε := by
  classical
  obtain ⟨T, hcover, hdiam, hcost⟩ := hausdorff_null_small_set_cover hs hF hε
  have hfin (j : ℕ) : ediam (T j) ≠ ∞ := ne_top_of_le_ne_top (by norm_num) (hdiam j)
  let x : ℕ → Space n := fun j ↦ if h : (T j).Nonempty then h.choose else 0
  let r : ℕ → ℝ := fun j ↦ 2 * (ediam (T j)).toReal
  let Z : Set (Space n) := ⋃ j, if ediam (T j) = 0 then T j else ∅
  have hZ : Z.Countable := by
    apply Set.countable_iUnion
    intro j
    by_cases hj : ediam (T j) = 0
    · simpa only [ite_eq_left hj] using (ediam_eq_zero_iff.mp hj).countable
    · simp [hj]
  refine ⟨x, r, Z, hZ, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover hy)
    by_cases hzero : ediam (T j) = 0
    · left
      exact Set.mem_iUnion.mpr ⟨j, by simpa [hzero] using hj⟩
    · right
      have hT : (T j).Nonempty := ⟨y, hj⟩
      have hx : x j ∈ T j := by simpa only [x, dite_eq_left hT] using hT.choose_spec
      have hdpos : 0 < (ediam (T j)).toReal := ENNReal.toReal_pos hzero (hfin j)
      have hd := ENNReal.toReal_mono (hfin j) (edist_le_ediam_of_mem hj hx)
      have hdist : dist y (x j) ≤ (ediam (T j)).toReal := by
        simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using hd
      exact Set.mem_iUnion.mpr ⟨j, by change dist y (x j) < 2 * (ediam (T j)).toReal; linarith⟩
  · intro j
    have h := ENNReal.toReal_mono (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ∞) (hdiam j)
    norm_num at h
    exact ⟨by positivity, by dsimp [r]; linarith⟩
  · have heq (j : ℕ) : ENNReal.ofReal (r j) ^ s = (2 : ℝ≥0∞) ^ s * ediam (T j) ^ s := by
      dsimp only [r]
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_toReal (hfin j), ENNReal.mul_rpow_of_nonneg _ _ hs.le]
    simp_rw [heq]
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl hcost.le

end OAI.OMeasureTheory.Kakeya
end
end WrapFile0150

noncomputable section WrapFile0243
open OAI.Analysis.Fourier.Wave

noncomputable section
open MeasureTheory FourierTransform
open scoped ContDiff ENNReal

namespace OAI.Analysis.Fourier.BesselPotential

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def angularSchwartzMultiplier {n : ℕ} (m : Space n → ℝ)
    (f : SchwartzMap (Space n) ℂ) : SchwartzMap (Space n) ℂ :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun ξ => m ((2*Real.pi) • ξ)) f

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularSchwartzMultiplier_temperate {n : ℕ} {m : Space n → ℝ}
    (hm : m.HasTemperateGrowth) :
    (fun ξ => m ((2*Real.pi) • ξ)).HasTemperateGrowth :=
  hm.comp (by fun_prop)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularSchwartzMultiplier_eq_integral {n : ℕ} {m : Space n → ℝ}
    (hm : m.HasTemperateGrowth) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    angularSchwartzMultiplier m f x =
      OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => m ξ • OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ) x := by
  rw [angularSchwartzMultiplier,SchwartzMap.fourierMultiplierCLM_apply,
    SchwartzMap.fourierInv_coe,OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  apply Real.fourierInv_congr_ae
  exact Filter.Eventually.of_forall fun ξ => by
    rw [SchwartzMap.smulLeftCLM_apply_apply (angularSchwartzMultiplier_temperate hm)]
    dsimp only
    rw [OAI.Analysis.Fourier.Wave.angularFourier_scaled,SchwartzMap.fourier_coe]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularFourier_angularSchwartzMultiplier {n : ℕ} {m : Space n → ℝ}
    (hm : m.HasTemperateGrowth) (f : SchwartzMap (Space n) ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (angularSchwartzMultiplier m f) ξ = m ξ • OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  have hp : (2*Real.pi : ℝ) ≠ 0 := by positivity
  have he : (2*Real.pi) • ((2*Real.pi)⁻¹ • ξ) = ξ := by
    rw [smul_smul,mul_inv_cancel₀ hp,one_smul]
  conv_lhs => rw [← he]
  rw [OAI.Analysis.Fourier.Wave.angularFourier_scaled,
    ← SchwartzMap.fourier_coe (angularSchwartzMultiplier m f)]
  rw [angularSchwartzMultiplier,SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (angularSchwartzMultiplier_temperate hm),he]
  refine congrArg₂ (HSMul.hSMul : ℝ → ℂ → ℂ) rfl ?_
  rw [SchwartzMap.fourier_coe,← OAI.Analysis.Fourier.Wave.angularFourier_scaled,he]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def besselPotentialSchwartz {n : ℕ} (s : ℝ) (f : SchwartzMap (Space n) ℂ) :
    SchwartzMap (Space n) ℂ :=
  angularSchwartzMultiplier (fun ξ => (1+‖ξ‖^2)^(s/2)) f

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem besselPotentialSchwartz_eq {n : ℕ} (s : ℝ)
    (f : SchwartzMap (Space n) ℂ) :
    (besselPotentialSchwartz s f : Space n → ℂ) = OAI.Analysis.Fourier.LocalSmoothing.besselPotential s f := by
  funext x
  exact angularSchwartzMultiplier_eq_integral
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow (Space n) (s/2)) f x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularFourier_besselPotential {n : ℕ} (s : ℝ)
    (f : SchwartzMap (Space n) ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (OAI.Analysis.Fourier.LocalSmoothing.besselPotential s f) ξ =
      ((1+‖ξ‖^2)^(s/2) : ℝ) • OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  rw [← besselPotentialSchwartz_eq]
  exact angularFourier_angularSchwartzMultiplier
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow (Space n) (s/2)) f ξ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem memLp_besselPotential {n : ℕ} (s : ℝ)
    (f : SchwartzMap (Space n) ℂ) (p : ℝ≥0∞) :
    MemLp (OAI.Analysis.Fourier.LocalSmoothing.besselPotential s f) p volume := by
  rw [← besselPotentialSchwartz_eq]
  exact (besselPotentialSchwartz s f).memLp p

end OAI.Analysis.Fourier.BesselPotential
end
end WrapFile0243

noncomputable section WrapFile0245
open OAI.Analysis.Fourier.Wave

noncomputable section
open MeasureTheory FourierTransform
open scoped ContDiff ENNReal

namespace OAI.Analysis.Fourier.BesselPotential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem temperate_log_bessel_weight (s B : ℝ) :
    (fun ξ : H => (1+‖ξ‖^2)^(s/2) *
      Real.log (2+Real.sqrt (1+‖ξ‖^2))^B).HasTemperateGrowth := by
  have hroot : (fun ξ : H => Real.sqrt (1+‖ξ‖^2)).HasTemperateGrowth := by
    simpa only [Real.sqrt_eq_rpow] using
      Function.hasTemperateGrowth_one_add_norm_sq_rpow H (1/2)
  have hbase : (fun ξ : H => 2+Real.sqrt (1+‖ξ‖^2)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const 2).add hroot
  have hthree (ξ : H) : 3 ≤ 2+Real.sqrt (1+‖ξ‖^2) := by
    have h : Real.sqrt 1 ≤ Real.sqrt (1+‖ξ‖^2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ‖ξ‖))
    norm_num only [Real.sqrt_one] at h
    linarith
  have hlog := temperate_log_of_one_le hbase (fun ξ => by linarith [hthree ξ])
  have hlower (ξ : H) : (1:ℝ)/2 < Real.log (2+Real.sqrt (1+‖ξ‖^2)) := by
    have h₁ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<3)
    have h₂ : Real.log 3 ≤ Real.log (2+Real.sqrt (1+‖ξ‖^2)) :=
      Real.strictMonoOn_log.monotoneOn (by norm_num)
        (show 0 < 2+Real.sqrt (1+‖ξ‖^2) by positivity) (hthree ξ)
    norm_num at h₁
    linarith
  exact (Function.hasTemperateGrowth_one_add_norm_sq_rpow H (s/2)).mul
    (temperate_rpow_of_half_lt hlog hlower B)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def logBesselPotentialSchwartz {n : ℕ} (s B : ℝ)
    (f : SchwartzMap (Space n) ℂ) : SchwartzMap (Space n) ℂ :=
  angularSchwartzMultiplier (fun ξ => (1+‖ξ‖^2)^(s/2) *
    Real.log (2+Real.sqrt (1+‖ξ‖^2))^B) f

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem logBesselPotentialSchwartz_eq {n : ℕ} (s B : ℝ)
    (f : SchwartzMap (Space n) ℂ) :
    (logBesselPotentialSchwartz s B f : Space n → ℂ) = OAI.Analysis.Fourier.LocalSmoothing.logBesselPotential s B f := by
  funext x
  exact angularSchwartzMultiplier_eq_integral (temperate_log_bessel_weight s B) f x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularFourier_logBesselPotential {n : ℕ} (s B : ℝ)
    (f : SchwartzMap (Space n) ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (OAI.Analysis.Fourier.LocalSmoothing.logBesselPotential s B f) ξ =
      ((1+‖ξ‖^2)^(s/2) * Real.log (2+Real.sqrt (1+‖ξ‖^2))^B : ℝ) •
        OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  rw [← logBesselPotentialSchwartz_eq]
  exact angularFourier_angularSchwartzMultiplier (temperate_log_bessel_weight s B) f ξ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem memLp_logBesselPotential {n : ℕ} (s B : ℝ)
    (f : SchwartzMap (Space n) ℂ) (p : ℝ≥0∞) :
    MemLp (OAI.Analysis.Fourier.LocalSmoothing.logBesselPotential s B f) p volume := by
  rw [← logBesselPotentialSchwartz_eq]
  exact (logBesselPotentialSchwartz s B f).memLp p

end OAI.Analysis.Fourier.BesselPotential
end
end WrapFile0245

noncomputable section WrapFile0538
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem criticalExponent_gt_two {n : ℕ} (hn : 2 ≤ n) : 2 < OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold OAI.Analysis.Fourier.LocalSmoothing.criticalExponent
  apply (lt_div_iff₀ (by linarith : 0 < (n:ℝ)-1)).mpr
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothingOrder_of_le_critical {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp : 0 < p) (hpq : p ≤ OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n) : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p = 0 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hmul := (le_div_iff₀ (by linarith : 0 < (n:ℝ)-1)).mp hpq
  have hdiv : ((n:ℝ)-1)/2 ≤ n/p := (le_div_iff₀ hp).mpr (by nlinarith)
  exact max_eq_left (sub_nonpos.mpr hdiv)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothingOrder_of_ge_critical {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hqp : OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n ≤ p) : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p = ((n:ℝ)-1)/2-n/p := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < p := lt_trans (by norm_num) ((criticalExponent_gt_two hn).trans_le hqp)
  have hmul := (div_le_iff₀ (by linarith : 0 < (n:ℝ)-1)).mp hqp
  have hdiv : (n:ℝ)/p ≤ (n-1)/2 := (div_le_iff₀ hp).mpr (by nlinarith)
  exact max_eq_right (sub_nonneg.mpr hdiv)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem high_frequency_exponent {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hqp : OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n ≤ p) :
    (-((n:ℝ)-1)/2) * (1-OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n/p) = -OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < p := lt_trans (by norm_num) ((criticalExponent_gt_two hn).trans_le hqp)
  rw [smoothingOrder_of_ge_critical hn hqp]
  unfold OAI.Analysis.Fourier.LocalSmoothing.criticalExponent
  have hn0 : (n:ℝ)-1 ≠ 0 := by linarith
  field_simp [hn0, hp.ne']

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem interpolation_factor_le {C D L h a θ : ℝ} {k : ℕ}
    (hC : 0 < C) (hD : 0 < D) (hL : 1 ≤ L) (hh : 0 < h)
    (_ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (C * L ^ k) ^ θ * (D * h ^ a) ^ (1-θ) ≤
      (C ^ θ * D ^ (1-θ)) * h ^ (a*(1-θ)) * L ^ k := by
  have hL0 : 0 ≤ L := le_trans zero_le_one hL
  rw [Real.mul_rpow hC.le (pow_nonneg hL0 _),
    Real.mul_rpow hD.le (Real.rpow_nonneg hh.le _),
    ← Real.rpow_natCast L k, ← Real.rpow_mul hL0, ← Real.rpow_mul hh.le]
  have hb : L ^ ((k:ℝ)*θ) ≤ L ^ (k:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (mul_le_of_le_one_right (Nat.cast_nonneg k) hθ1)
  calc
    _ = (C^θ * D^(1-θ)) * h^(a*(1-θ)) * L^((k:ℝ)*θ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem logarithm_weight_one_le {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    1 ≤ 1 + Real.log (1/h) := by
  have hi : 1 ≤ 1/h := (le_div_iff₀ hh).mpr (by simpa using h1)
  linarith [Real.log_nonneg hi]

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end WrapFile0538
