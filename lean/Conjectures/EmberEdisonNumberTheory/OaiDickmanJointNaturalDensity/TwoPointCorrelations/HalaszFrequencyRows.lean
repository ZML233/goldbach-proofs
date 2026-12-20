import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.MRTMeanSquare
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.StrongPNT.PNT2_LogDerivative
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.StrongPNT.PNT4_ZeroFreeRegion
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.MRTMeanSquareKernel

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFiveLogDerivative.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Complex Filter
open scoped BigOperators Classical Topology

noncomputable def modFiveNormalizedZeros (χ : DirichletCharacter ℂ 5) (t : ℝ) : Set ℂ :=
  Erdos970.zerosetKfR (7 / 8) (by norm_num) (modFiveNormalizedLFunction χ t)

lemma modFiveNormalizedZeros_finite (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) : (modFiveNormalizedZeros χ t).Finite := by
  apply Erdos970.lem_Contra_finiteKR (7 / 8) (by norm_num) (by norm_num)
    (modFiveNormalizedLFunction χ t)
  · intro z _
    exact (modFiveNormalizedLFunction_differentiable χ hχ t).analyticAt z
  · refine ⟨0, by simp, ?_⟩
    rw [modFiveNormalizedLFunction_zero]
    exact one_ne_zero

noncomputable def modFiveLogDerivativeConstant : ℝ :=
  16 * (4 / 5 : ℝ) ^ 2 / ((4 / 5 : ℝ) - 3 / 4) ^ 3 +
    1 / (((15 / 16 : ℝ) ^ 2 / (7 / 8) - 7 / 8) * Real.log ((15 / 16 : ℝ) / (7 / 8)))

theorem modFiveNormalized_logderiv (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 3 / 4)
    (hn : modFiveNormalizedLFunction χ t z ≠ 0) :
    ‖deriv (modFiveNormalizedLFunction χ t) z / modFiveNormalizedLFunction χ t z -
      ∑ ρ ∈ (modFiveNormalizedZeros_finite χ hχ t).toFinset,
        (analyticOrderAt (modFiveNormalizedLFunction χ t) ρ).toNat / (z - ρ)‖ ≤
      modFiveLogDerivativeConstant *
        Real.log (8 * modFiveInverseConstant * (|t| + 4)) := by
  let f := modFiveNormalizedLFunction χ t
  have hf : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f w := by
    intro w _
    exact (modFiveNormalizedLFunction_differentiable χ hχ t).analyticAt w
  have hf0 : f 0 = 1 := modFiveNormalizedLFunction_zero χ t
  have hfin : (Erdos970.zerosetKfR (7 / 8) (by norm_num) f).Finite :=
    modFiveNormalizedZeros_finite χ hχ t
  have hfactor : ∀ ρ : ℂ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
      (ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f →
        ∀ᶠ w in 𝓝 ρ, f w = (w - ρ) ^ (analyticOrderAt f ρ).toNat * g w) := by
    intro ρ
    by_cases hρ : ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f
    · obtain ⟨g, hg, hgne, heq⟩ := Erdos970.lem_analytic_zero_factor
        (15 / 16) (7 / 8) (by norm_num) (by norm_num) (by norm_num) f hf
        (by rw [hf0]; exact one_ne_zero) ρ hρ
      exact ⟨g, hg, hgne, fun _ => heq⟩
    · exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, fun h => (hρ h).elim⟩
  let g : ℂ → ℂ → ℂ := fun ρ => Classical.choose (hfactor ρ)
  have hg : ∀ ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f,
      AnalyticAt ℂ (g ρ) ρ ∧ g ρ ρ ≠ 0 ∧
        ∀ᶠ w in 𝓝 ρ, f w = (w - ρ) ^ (analyticOrderAt f ρ).toNat * g ρ w := by
    intro ρ hρ
    exact ⟨(Classical.choose_spec (hfactor ρ)).1,
      (Classical.choose_spec (hfactor ρ)).2.1,
      (Classical.choose_spec (hfactor ρ)).2.2 hρ⟩
  have hK : 1 ≤ modFiveInverseConstant := by
    unfold modFiveInverseConstant
    have hsum : 0 ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖ :=
      tsum_nonneg fun _ => norm_nonneg _
    linarith
  have hB : 1 < 8 * modFiveInverseConstant * (|t| + 4) := by
    nlinarith [abs_nonneg t]
  have hbound : ∀ w ∈ Metric.closedBall (0 : ℂ) (15 / 16 : ℝ),
      ‖f w‖ ≤ 8 * modFiveInverseConstant * (|t| + 4) := by
    intro w hw
    apply modFiveNormalizedLFunction_norm χ hχ t
    have hw' : ‖w‖ ≤ 15 / 16 := by simpa using hw
    linarith
  have hz' : z ∈ Metric.closedBall (0 : ℂ) (3 / 4 : ℝ) \
      Erdos970.zerosetKfR (7 / 8) (by norm_num) f := by
    refine ⟨by simpa using hz, ?_⟩
    intro h
    exact hn h.2
  exact Erdos970.final_ineq1 (8 * modFiveInverseConstant * (|t| + 4)) hB
    (3 / 4) (4 / 5) (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    f hf hf0 hfin hg hbound z hz'

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFiveZeroTerms.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Complex Finset
open scoped BigOperators Classical

noncomputable def modFivePhysicalPoint (t : ℝ) (z : ℂ) : ℂ :=
  (2 : ℂ) + Complex.I * (t : ℂ) + (3 / 2 : ℂ) * z

noncomputable def modFiveRealDiskPoint (σ : ℝ) : ℂ :=
  (((2 / 3 : ℝ) * (σ - 2) : ℝ) : ℂ)

lemma modFivePhysicalPoint_real (σ t : ℝ) :
    modFivePhysicalPoint t (modFiveRealDiskPoint σ) =
      (σ : ℂ) + Complex.I * (t : ℂ) := by
  unfold modFivePhysicalPoint modFiveRealDiskPoint
  push_cast
  ring

lemma modFiveNormalizedLFunction_deriv (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) (z : ℂ) :
    deriv (modFiveNormalizedLFunction χ t) z =
      (deriv (DirichletCharacter.LFunction χ) (modFivePhysicalPoint t z) * (3 / 2 : ℂ)) /
        DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ)) := by
  have ha : HasDerivAt (modFivePhysicalPoint t) (3 / 2 : ℂ) z := by
    exact (hasDerivAt_const_mul (3 / 2 : ℂ)).const_add
      ((2 : ℂ) + Complex.I * (t : ℂ))
  exact (((DirichletCharacter.differentiable_LFunction hχ _).hasDerivAt.comp z ha).div_const
    (DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ)))).deriv

lemma modFiveNormalized_logderiv_eq (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) (z : ℂ)
    (hn : DirichletCharacter.LFunction χ (modFivePhysicalPoint t z) ≠ 0) :
    deriv (modFiveNormalizedLFunction χ t) z / modFiveNormalizedLFunction χ t z =
      (3 / 2 : ℂ) *
        (deriv (DirichletCharacter.LFunction χ) (modFivePhysicalPoint t z) /
          DirichletCharacter.LFunction χ (modFivePhysicalPoint t z)) := by
  have hc : DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ)) ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num)
  rw [modFiveNormalizedLFunction_deriv χ hχ]
  change (_ / _) / (DirichletCharacter.LFunction χ (modFivePhysicalPoint t z) / _) = _
  field_simp [hn, hc]

lemma modFiveNormalizedZeros_physical_zero (χ : DirichletCharacter ℂ 5)
    (t : ℝ) {ρ : ℂ} (hρ : ρ ∈ modFiveNormalizedZeros χ t) :
    DirichletCharacter.LFunction χ (modFivePhysicalPoint t ρ) = 0 := by
  have hzero : modFiveNormalizedLFunction χ t ρ = 0 := hρ.2
  have hc : DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ)) ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
      intro h; have := congrArg Complex.re h; norm_num at this)) (by norm_num)
  exact (div_eq_zero_iff.mp hzero).resolve_right hc

lemma modFiveNormalizedZeros_re (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) {ρ : ℂ} (hρ : ρ ∈ modFiveNormalizedZeros χ t) :
    ρ.re < -(2 / 3 : ℝ) := by
  by_contra! h
  have hs : 1 ≤ (modFivePhysicalPoint t ρ).re := by
    norm_num [modFivePhysicalPoint, Complex.mul_re]
    linarith
  exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hs
    (modFiveNormalizedZeros_physical_zero χ t hρ)

lemma modFiveRealDiskPoint_norm {σ : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2) :
    ‖modFiveRealDiskPoint σ‖ ≤ 3 / 4 := by
  rw [modFiveRealDiskPoint, Complex.norm_real, Real.norm_eq_abs]
  apply abs_le.mpr
  constructor <;> linarith

lemma modFive_zeroTerm_re_nonneg (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) {σ : ℝ} (hσ : 1 < σ)
    {ρ : ℂ} (hρ : ρ ∈ modFiveNormalizedZeros χ t) :
    0 ≤ (((analyticOrderAt (modFiveNormalizedLFunction χ t) ρ).toNat : ℂ) /
      (modFiveRealDiskPoint σ - ρ)).re := by
  have hr := modFiveNormalizedZeros_re χ hχ t hρ
  have hd : 0 ≤ (modFiveRealDiskPoint σ - ρ).re := by
    simp only [Complex.sub_re, modFiveRealDiskPoint, Complex.ofReal_re]
    linarith
  rw [Complex.div_re]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hd) (Complex.normSq_nonneg _)


theorem modFive_neg_logderiv_re_le (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) {σ : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2) :
    (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
        (2 / 3 : ℝ) * modFiveLogDerivativeConstant *
          Real.log (8 * modFiveInverseConstant * (|t| + 4)) := by
  let z := modFiveRealDiskPoint σ
  have hp : DirichletCharacter.LFunction χ (modFivePhysicalPoint t z) ≠ 0 := by
    rw [modFivePhysicalPoint_real]
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simpa using hσ.le)
  have hn : modFiveNormalizedLFunction χ t z ≠ 0 := by
    exact div_ne_zero hp (χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num))
  have he := modFiveNormalized_logderiv χ hχ t (modFiveRealDiskPoint_norm hσ hσ2) hn
  have hre := (Complex.abs_re_le_norm _).trans he
  have hs : 0 ≤ ∑ ρ ∈ (modFiveNormalizedZeros_finite χ hχ t).toFinset,
      (((analyticOrderAt (modFiveNormalizedLFunction χ t) ρ).toNat : ℂ) / (z - ρ)).re := by
    apply sum_nonneg
    intro ρ hρ
    exact modFive_zeroTerm_re_nonneg χ hχ t hσ
      ((modFiveNormalizedZeros_finite χ hχ t).mem_toFinset.mp hρ)
  rw [Complex.sub_re, Complex.re_sum] at hre
  have hlow := (abs_le.mp hre).1
  rw [modFiveNormalized_logderiv_eq χ hχ t z hp, modFivePhysicalPoint_real] at hlow
  norm_num [Complex.mul_re] at hlow
  simp only [neg_div, Complex.neg_re]
  nlinarith

lemma modFive_zero_multiplicity_pos (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) {ρ : ℂ} (hρ : ρ ∈ modFiveNormalizedZeros χ t) :
    1 ≤ (analyticOrderAt (modFiveNormalizedLFunction χ t) ρ).toNat := by
  have hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (modFiveNormalizedLFunction χ t) z := by
    intro z _
    exact (modFiveNormalizedLFunction_differentiable χ hχ t).analyticAt z
  have hf0 : modFiveNormalizedLFunction χ t 0 ≠ 0 := by
    rw [modFiveNormalizedLFunction_zero]
    exact one_ne_zero
  have hfinite := Erdos970.lem_m_rho_is_nat (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) (modFiveNormalizedLFunction χ t) hf hf0
    (by norm_num) ρ hρ
  have hpos := Erdos970.lem_m_rho_ge_1 (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) (modFiveNormalizedLFunction χ t) hf hf0
    (by norm_num) ρ hρ
  simpa using ENat.toNat_le_toNat hpos hfinite

lemma modFive_real_zero_mem (χ : DirichletCharacter ℂ 5)
    (t : ℝ) {β : ℝ} (hβ : 3 / 4 ≤ β) (hβ1 : β ≤ 1)
    (hzero : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    modFiveRealDiskPoint β ∈ modFiveNormalizedZeros χ t := by
  have hn : ‖modFiveRealDiskPoint β‖ ≤ 7 / 8 := by
    rw [modFiveRealDiskPoint, Complex.norm_real, Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith
  refine ⟨by simpa using hn, ?_⟩
  change DirichletCharacter.LFunction χ
    (modFivePhysicalPoint t (modFiveRealDiskPoint β)) / _ = 0
  rw [modFivePhysicalPoint_real, hzero, zero_div]


lemma modFive_zero_sum_lower (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    (t : ℝ) {σ β : ℝ} (hσ : 1 < σ) (hβ : 3 / 4 ≤ β) (hβ1 : β ≤ 1)
    (hzero : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    (3 / 2 : ℝ) / (σ - β) ≤
      ∑ ρ ∈ (modFiveNormalizedZeros_finite χ hχ t).toFinset,
        (((analyticOrderAt (modFiveNormalizedLFunction χ t) ρ).toNat : ℂ) /
          (modFiveRealDiskPoint σ - ρ)).re := by
  let w := modFiveRealDiskPoint β
  have hw := modFive_real_zero_mem χ t hβ hβ1 hzero
  have hm := modFive_zero_multiplicity_pos χ hχ t hw
  have hd0 : 0 < σ - β := by linarith
  have hd : 0 < (2 / 3 : ℝ) * (σ - β) := mul_pos (by norm_num) hd0
  have hdiff : modFiveRealDiskPoint σ - w =
      (((2 / 3 : ℝ) * (σ - β) : ℝ) : ℂ) := by
    dsimp [w, modFiveRealDiskPoint]
    push_cast
    ring
  have hterm : (3 / 2 : ℝ) / (σ - β) ≤
      (((analyticOrderAt (modFiveNormalizedLFunction χ t) w).toNat : ℂ) /
        (modFiveRealDiskPoint σ - w)).re := by
    rw [hdiff]
    change (3 / 2 : ℝ) / (σ - β) ≤
      ((((analyticOrderAt (modFiveNormalizedLFunction χ t) w).toNat : ℝ) : ℂ) /
        (((2 / 3 : ℝ) * (σ - β) : ℝ) : ℂ)).re
    rw [← Complex.ofReal_div, Complex.ofReal_re]
    calc
      _ = 1 / ((2 / 3 : ℝ) * (σ - β)) := by field_simp [ne_of_gt hd0]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hm) hd.le
  exact hterm.trans (single_le_sum
    (fun ρ hρ => modFive_zeroTerm_re_nonneg χ hχ t hσ
      ((modFiveNormalizedZeros_finite χ hχ t).mem_toFinset.mp hρ))
    ((modFiveNormalizedZeros_finite χ hχ t).mem_toFinset.mpr hw))

set_option maxHeartbeats 1500000 in
theorem modFive_neg_logderiv_re_le_of_zero (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) {σ β : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2)
    (hβ : 3 / 4 ≤ β) (hβ1 : β ≤ 1)
    (hzero : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
        (2 / 3 : ℝ) * modFiveLogDerivativeConstant *
          Real.log (8 * modFiveInverseConstant * (|t| + 4)) - 1 / (σ - β) := by
  let z := modFiveRealDiskPoint σ
  have hp : DirichletCharacter.LFunction χ (modFivePhysicalPoint t z) ≠ 0 := by
    rw [modFivePhysicalPoint_real]
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simpa using hσ.le)
  have hn : modFiveNormalizedLFunction χ t z ≠ 0 :=
    div_ne_zero hp (χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num))
  have he := modFiveNormalized_logderiv χ hχ t (modFiveRealDiskPoint_norm hσ hσ2) hn
  have hre := (Complex.abs_re_le_norm _).trans he
  have hs := modFive_zero_sum_lower χ hχ t hσ hβ hβ1 hzero
  have hfrac : (3 / 2 : ℝ) / (σ - β) = (3 / 2 : ℝ) * (1 / (σ - β)) := by ring
  rw [hfrac] at hs
  rw [Complex.sub_re, Complex.re_sum] at hre
  have hlow := (abs_le.mp hre).1
  rw [modFiveNormalized_logderiv_eq χ hχ t z hp, modFivePhysicalPoint_real] at hlow
  norm_num [Complex.mul_re] at hlow
  simp only [neg_div, Complex.neg_re]
  linarith only [hlow, hs]

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFiveLogGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

lemma modFiveLogDerivativeConstant_pos : 0 < modFiveLogDerivativeConstant := by
  have hl : 0 < Real.log ((15 / 16 : ℝ) / (7 / 8)) := Real.log_pos (by norm_num)
  unfold modFiveLogDerivativeConstant
  positivity

lemma modFive_log_height_pos (t : ℝ) : 0 < Real.log (|t| + 2) :=
  Real.log_pos (by linarith [abs_nonneg t])

lemma modFive_log_double_height (t : ℝ) :
    Real.log (|2 * t| + 2) ≤ 2 * Real.log (|t| + 2) := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ Real.log ((|t| + 2) ^ 2) := by
      apply Real.log_le_log (by positivity)
      nlinarith [abs_nonneg t, sq_nonneg (|t|)]
    _ = 2 * Real.log (|t| + 2) := by rw [Real.log_pow]; norm_num

lemma modFive_log_disk_growth (t : ℝ) :
    Real.log (8 * modFiveInverseConstant * (|t| + 4)) ≤
      (Real.log (16 * modFiveInverseConstant) / Real.log 2 + 1) *
        Real.log (|t| + 2) := by
  have hK : 1 ≤ modFiveInverseConstant := by
    unfold modFiveInverseConstant
    exact le_add_of_nonneg_right (tsum_nonneg fun _ => norm_nonneg _)
  have hA : 0 < 16 * modFiveInverseConstant := by positivity
  have hlogA : 0 ≤ Real.log (16 * modFiveInverseConstant) :=
    Real.log_nonneg (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hratio : Real.log (16 * modFiveInverseConstant) ≤
      (Real.log (16 * modFiveInverseConstant) / Real.log 2) * Real.log (|t| + 2) := by
    calc
      _ = (Real.log (16 * modFiveInverseConstant) / Real.log 2) * Real.log 2 :=
        (div_mul_cancel₀ _ hlog2.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (div_nonneg hlogA hlog2.le)
  calc
    _ ≤ Real.log ((16 * modFiveInverseConstant) * (|t| + 2)) := by
      apply Real.log_le_log (by positivity)
      nlinarith [mul_nonneg modFiveInverseConstant_pos.le (abs_nonneg t)]
    _ = Real.log (16 * modFiveInverseConstant) + Real.log (|t| + 2) :=
      Real.log_mul hA.ne' (by positivity)
    _ ≤ _ := by nlinarith


theorem modFive_logderiv_growth_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ (t : ℝ) (σ : ℝ),
      1 < σ → σ ≤ 2 →
      (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
          C * Real.log (|t| + 2) ∧
      ∀ β : ℝ, 3 / 4 ≤ β → β ≤ 1 →
        DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0 →
        (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
            C * Real.log (|t| + 2) - 1 / (σ - β) := by
  let C := (2 / 3 : ℝ) * modFiveLogDerivativeConstant *
    (Real.log (16 * modFiveInverseConstant) / Real.log 2 + 1)
  have hC : 0 < C := by
    have hD := modFiveLogDerivativeConstant_pos
    have hK := modFiveInverseConstant_pos
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hK1 : 1 ≤ modFiveInverseConstant := by
      unfold modFiveInverseConstant
      exact le_add_of_nonneg_right (tsum_nonneg fun _ => norm_nonneg _)
    have hlogK : 0 ≤ Real.log (16 * modFiveInverseConstant) :=
      Real.log_nonneg (by linarith)
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro χ hχ t σ hσ hσ2
  have hE : (2 / 3 : ℝ) * modFiveLogDerivativeConstant *
      Real.log (8 * modFiveInverseConstant * (|t| + 4)) ≤ C * Real.log (|t| + 2) := by
    dsimp [C]
    calc
      _ ≤ ((2 / 3 : ℝ) * modFiveLogDerivativeConstant) *
          ((Real.log (16 * modFiveInverseConstant) / Real.log 2 + 1) *
            Real.log (|t| + 2)) :=
        mul_le_mul_of_nonneg_left (modFive_log_disk_growth t)
          (mul_nonneg (by norm_num) modFiveLogDerivativeConstant_pos.le)
      _ = _ := by ring
  refine ⟨(modFive_neg_logderiv_re_le χ hχ t hσ hσ2).trans hE, ?_⟩
  intro β hβ hβ1 hzero
  exact (modFive_neg_logderiv_re_le_of_zero χ hχ t hσ hσ2 hβ hβ1 hzero).trans
    (sub_le_sub_right hE _)

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFiveHighZeros.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Complex
open scoped Classical

lemma modFive_principal_neg_logderiv_re {s : ℂ} (hs : 1 < s.re) :
    (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5)) s /
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) s).re ≤
        (-deriv riemannZeta s / riemannZeta s).re + Real.log 5 / 4 := by
  have h := (Complex.abs_re_le_norm _).trans (modFive_principal_logderiv_error hs)
  rw [Complex.sub_re] at h
  have := (abs_le.mp h).2
  linarith

lemma modFive_square_logderiv_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : DirichletCharacter ℂ 5) (t δ : ℝ), 2 < |t| → 0 < δ → δ < 1 →
      (-deriv (DirichletCharacter.LFunction (χ ^ 2))
          ((1 + δ : ℝ) + Complex.I * ((2 * t : ℝ) : ℂ)) /
        DirichletCharacter.LFunction (χ ^ 2)
          ((1 + δ : ℝ) + Complex.I * ((2 * t : ℝ) : ℂ))).re ≤
            C * Real.log (|t| + 2) := by
  obtain ⟨C, hC, hchar⟩ := modFive_logderiv_growth_constant
  obtain ⟨Z, hZ, hzeta⟩ := Erdos970.lem_Z2bound
  let A := Real.log 5 / (4 * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨2 * C + Z + A + 1, by linarith, ?_⟩
  intro χ t δ ht hδ hδ1
  have hH : 0 < Real.log (|t| + 2) := modFive_log_height_pos t
  by_cases hχ : χ ^ 2 = 1
  · rw [hχ]
    let s : ℂ := ((1 + δ : ℝ) : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)
    have hs : 1 < s.re := by dsimp [s]; norm_num; linarith
    have hp := modFive_principal_neg_logderiv_re hs
    have hz := hzeta t ht δ ⟨hδ, hδ1⟩
    have hpoint : s = (1 : ℂ) + (δ : ℂ) + 2 * (t : ℂ) * Complex.I := by
      dsimp [s]
      push_cast
      ring
    simp only [Erdos970.logDerivZeta, ← neg_div] at hz
    rw [← hpoint] at hz
    have ha : Real.log 5 / 4 ≤ A * Real.log (|t| + 2) := by
      have hl : Real.log 2 ≤ Real.log (|t| + 2) :=
        Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
      have hm := mul_le_mul_of_nonneg_left hl hA
      have he : A * Real.log 2 = Real.log 5 / 4 := by dsimp [A]; field_simp
      rw [he] at hm
      exact hm
    change _ ≤ (2 * C + Z + A + 1) * Real.log (|t| + 2)
    linarith [mul_pos hC hH]
  · have hc := (hchar (χ ^ 2) hχ (2 * t) (1 + δ) (by linarith) (by linarith)).1
    have hd := modFive_log_double_height t
    have hm := mul_le_mul_of_nonneg_left hd hC.le
    linarith [mul_pos (show 0 < Z by linarith) hH, mul_nonneg hA hH.le]

lemma modFive_zero_free_arithmetic {D H δ ε : ℝ} (hD : 0 < D) (hH : 0 < H)
    (hδ : δ = 1 / (10 * D * H)) (hε : 0 ≤ ε) (hεu : ε ≤ δ / 4) :
    3 / δ + D * H - 4 / (δ + ε) < 0 := by
  have hd : 0 < δ := by rw [hδ]; positivity
  have hde : 0 < δ + ε := by linarith
  have hinv : 16 / (5 * δ) ≤ 4 / (δ + ε) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 5 * δ) hde).mpr
    nlinarith
  have heq : 3 / δ + D * H - 16 / (5 * δ) = -(D * H) := by
    rw [hδ]
    field_simp [hD.ne', hH.ne']
    ring
  have hle : 3 / δ + D * H - 4 / (δ + ε) ≤ 3 / δ + D * H - 16 / (5 * δ) := by
    linarith
  rw [heq] at hle
  exact hle.trans_lt (neg_neg_of_pos (mul_pos hD hH))


theorem modFive_nonprincipal_high_zero_free : ∃ c : ℝ, 0 < c ∧ ∃ T : ℝ, 2 < T ∧
    ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ (t β : ℝ), T ≤ |t| →
      1 - c / Real.log (|t| + 2) ≤ β →
      DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
  obtain ⟨C, hC, hchar⟩ := modFive_logderiv_growth_constant
  obtain ⟨S, hS, hsquare⟩ := modFive_square_logderiv_bound
  obtain ⟨δ0, hδ0, Z, hZ, hzeta⟩ := Erdos970.uniform_bound_Z0
  let D := 3 * Z + 4 * C + S + 1
  have hD1 : 1 ≤ D := by dsimp [D]; linarith
  have hD : 0 < D := zero_lt_one.trans_le hD1
  let b := 1 / (10 * D)
  have hb : 0 < b := by dsimp [b]; positivity
  have hbsmall : b ≤ 1 / 10 := by
    dsimp [b]
    apply (div_le_iff₀ (by positivity : 0 < 10 * D)).mpr
    linarith
  let T := Real.exp (1 + b / δ0) + 3
  have hT : 2 < T := by dsimp [T]; linarith [Real.exp_pos (1 + b / δ0)]
  refine ⟨b / 4, by positivity, T, hT, ?_⟩
  intro χ hχ t β ht hβ hzero
  have ht2 : 2 < |t| := hT.trans_le ht
  let H := Real.log (|t| + 2)
  have hHlarge : 1 + b / δ0 < H := by
    apply (Real.lt_log_iff_exp_lt (by positivity : 0 < |t| + 2)).mpr
    dsimp [T] at ht
    linarith
  have hH1 : 1 < H := by have := div_pos hb hδ0; linarith
  have hH : 0 < H := zero_lt_one.trans hH1
  let δ := b / H
  have hd : 0 < δ := div_pos hb hH
  have hdsmall : δ ≤ b := by
    apply (div_le_iff₀ hH).mpr
    nlinarith
  have hd1 : δ < 1 := by linarith
  have hd0 : δ < δ0 := by
    apply (div_lt_iff₀ hH).mpr
    have hm := (div_lt_iff₀ hδ0).mp (show b / δ0 < H by linarith)
    simpa only [mul_comm] using hm
  have hβ1 : β < 1 := by
    by_contra! h
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simpa using h) hzero
  let ε := 1 - β
  have hε : 0 ≤ ε := by dsimp [ε]; linarith
  have hεu : ε ≤ δ / 4 := by
    dsimp [ε, δ, H] at *
    have he : (b / 4) / Real.log (|t| + 2) = (b / Real.log (|t| + 2)) / 4 := by ring
    rw [he] at hβ
    linarith
  have hβlow : 3 / 4 ≤ β := by dsimp [ε] at hεu; linarith
  have hc := (hchar χ hχ t (1 + δ) (by linarith) (by linarith)).2 β hβlow hβ1.le hzero
  have hs := hsquare χ t δ ht2 hd hd1
  have hz := hzeta δ hd hd0
  have hp := modFive_logderiv_positivity χ (σ := 1 + δ) (by linarith) t
  have hpoint : ((1 + δ : ℝ) : ℂ) = (1 : ℂ) + (δ : ℂ) := by push_cast; rfl
  simp only [Erdos970.logDerivZeta, ← neg_div] at hz
  rw [← hpoint] at hz
  have hdist : 1 + δ - β = δ + ε := by dsimp [ε]; ring
  rw [hdist] at hc
  have hcost : 3 * Z + (4 * C + S) * H ≤ D * H := by
    dsimp [D]
    nlinarith [mul_nonneg hZ (show 0 ≤ H - 1 by linarith)]
  have hpos : 0 ≤ 3 / δ + D * H - 4 / (δ + ε) := by
    have hm := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 3))
        (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 4))) hs
    have hexp : 3 * (1 / δ + Z) +
        4 * (C * Real.log (|t| + 2) - 1 / (δ + ε)) + S * Real.log (|t| + 2) =
        3 / δ + (3 * Z + (4 * C + S) * H) - 4 / (δ + ε) := by
      dsimp [H]
      ring
    rw [hexp] at hm
    have hh := hp.trans hm
    linarith only [hh, hcost]
  have hδeq : δ = 1 / (10 * D * H) := by
    change (1 / (10 * D)) / H = 1 / (10 * D * H)
    field_simp
  exact (not_lt_of_ge hpos) (modFive_zero_free_arithmetic hD hH hδeq hε hεu)

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFiveLowZeros.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Complex Set Metric
open scoped Classical

lemma modFive_compact_height_zero_free (T : ℝ) : ∃ r : ℝ, 0 < r ∧
    ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ s : ℂ,
      1 - r ≤ s.re → |s.im| ≤ T → DirichletCharacter.LFunction χ s ≠ 0 := by
  let K : Set ℂ := (fun t : ℝ => (1 : ℂ) + Complex.I * (t : ℂ)) '' Icc (-T) T
  let U : Set ℂ := ⋂ χ : DirichletCharacter ℂ 5,
    if χ = 1 then univ else {s | DirichletCharacter.LFunction χ s ≠ 0}
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hU : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro χ
    by_cases hχ : χ = 1
    · simp only [hχ, ite_true, isOpen_univ]
    · simp only [hχ, ite_false]
      exact isOpen_ne_fun (DirichletCharacter.differentiable_LFunction hχ).continuous
        continuous_const
  have hKU : K ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    apply mem_iInter.mpr
    intro χ
    by_cases hχ : χ = 1
    · simp only [hχ, ite_true, mem_univ]
    · simp only [hχ, ite_false, mem_ofPred_eq]
      exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simp)
  obtain ⟨r, hr, hrU⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro χ hχ s hs ht
  by_cases hs1 : 1 ≤ s.re
  · exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hs1
  · have hs1' : s.re < 1 := lt_of_not_ge hs1
    have hp : (1 : ℂ) + Complex.I * (s.im : ℂ) ∈ K :=
      ⟨s.im, abs_le.mp ht, rfl⟩
    have hdist : dist s ((1 : ℂ) + Complex.I * (s.im : ℂ)) < r := by
      have heq : s - ((1 : ℂ) + Complex.I * (s.im : ℂ)) = ((s.re - 1 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [dist_eq_norm, heq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (sub_neg.mpr hs1')]
      linarith
    have hmem : s ∈ U := hrU (mem_thickening_iff.mpr ⟨_, hp, hdist⟩)
    have h := mem_iInter.mp hmem χ
    simpa only [hχ, ite_false, mem_ofPred_eq] using h


theorem modFive_nonprincipal_zero_free : ∃ c : ℝ, 0 < c ∧
    ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ (t β : ℝ),
      1 - c / Real.log (|t| + 2) ≤ β →
      DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
  obtain ⟨c, hc, T, hT, hhigh⟩ := modFive_nonprincipal_high_zero_free
  obtain ⟨r, hr, hlow⟩ := modFive_compact_height_zero_free T
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min c (r * Real.log 2), lt_min hc (mul_pos hr hlog2), ?_⟩
  intro χ hχ t β hβ
  have hH : 0 < Real.log (|t| + 2) := modFive_log_height_pos t
  by_cases ht : T ≤ |t|
  · apply hhigh χ hχ t β ht
    have hdiv := div_le_div_of_nonneg_right (min_le_left c (r * Real.log 2)) hH.le
    linarith
  · apply hlow χ hχ ((β : ℂ) + Complex.I * (t : ℂ))
    · have hlog : Real.log 2 ≤ Real.log (|t| + 2) :=
        Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
      have hdiv : min c (r * Real.log 2) / Real.log (|t| + 2) ≤ r := by
        apply (div_le_iff₀ hH).mpr
        exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hlog hr.le)
      simpa using (show 1 - r ≤ β by linarith)
    · simpa using (le_of_lt (lt_of_not_ge ht))

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/RetainedDivisorMass.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset
open scoped Classical

def retainedPrimeDivisors (S : Finset ℕ) : Finset ℕ :=
  S.powerset.image (fun U => ∏ p ∈ U, p)

lemma primeSubset_product_injective (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    Set.InjOn (fun U : Finset ℕ => ∏ p ∈ U, p) S.powerset := by
  intro U hU V hV heq
  have hU' : U ⊆ S := mem_powerset.mp hU
  have hV' : V ⊆ S := mem_powerset.mp hV
  have hprimeU : ∀ p ∈ U, Nat.Prime p := fun p hp => hS p (hU' hp)
  have hprimeV : ∀ p ∈ V, Nat.Prime p := fun p hp => hS p (hV' hp)
  have hfactors := congrArg Nat.primeFactors heq
  simpa only [Nat.primeFactors_prod hprimeU, Nat.primeFactors_prod hprimeV] using hfactors

lemma retainedPrimeDivisor_pos (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    {u : ℕ} (hu : u ∈ retainedPrimeDivisors S) : 0 < u := by
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hu
  exact prod_pos (fun p hp => (hS p ((mem_powerset.mp hU) hp)).pos)

lemma retainedPrimeDivisor_factors (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    {u : ℕ} (hu : u ∈ retainedPrimeDivisors S) : u.primeFactors ⊆ S := by
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hu
  have hUS : U ⊆ S := mem_powerset.mp hU
  rw [Nat.primeFactors_prod (fun p hp => hS p (hUS hp))]
  exact hUS

lemma retainedPrimeDivisor_card_factors (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    {u : ℕ} (hu : u ∈ retainedPrimeDivisors S) : u.primeFactors.card ≤ S.card :=
  card_le_card (retainedPrimeDivisor_factors S hS hu)

theorem retainedPrimeDivisors_weighted_mass (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (w : ℕ → ℝ) :
    (∑ u ∈ retainedPrimeDivisors S, (∏ p ∈ u.primeFactors, w p) / (u : ℝ)) =
      ∏ p ∈ S, (1 + w p / (p : ℝ)) := by
  unfold retainedPrimeDivisors
  rw [sum_image (primeSubset_product_injective S hS)]
  calc
    _ = ∑ U ∈ S.powerset, ∏ p ∈ U, (w p / (p : ℝ)) := by
      apply sum_congr rfl
      intro U hU
      have hUS : U ⊆ S := mem_powerset.mp hU
      rw [Nat.primeFactors_prod (fun p hp => hS p (hUS hp)), Nat.cast_prod,
        prod_div_distrib]
    _ = _ := (prod_one_add S).symm

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/CenterBandExpansion.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def natDivisibilityIndicator (d n : ℕ) : ℂ := if d ∣ n then 1 else 0

lemma primeProduct_dvd_iff (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    (∏ p ∈ S, p) ∣ n ↔ ∀ p ∈ S, p ∣ n := by
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem (fun p : ℕ => p) hp).trans h
  · intro h
    by_cases hn : n = 0
    · simp [hn]
    · have hsub : S ⊆ n.primeFactors := fun p hp => (hS p hp).mem_primeFactors (h p hp) hn
      exact (prod_dvd_prod_of_subset S n.primeFactors (fun p : ℕ => p) hsub).trans
        (Nat.prod_primeFactors_dvd n)

lemma natDivisibilityIndicator_product (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    (∏ p ∈ S, natDivisibilityIndicator p n) =
      natDivisibilityIndicator (∏ p ∈ S, p) n := by
  by_cases hd : (∏ p ∈ S, p) ∣ n
  · have hp := (primeProduct_dvd_iff S hS n).mp hd
    unfold natDivisibilityIndicator
    simp only [hd, ite_true]
    exact prod_eq_one (fun p hpS => ite_eq_left (hp p hpS))
  · have hn : ¬∀ p ∈ S, p ∣ n := fun h => hd ((primeProduct_dvd_iff S hS n).mpr h)
    push Not at hn
    obtain ⟨p, hp, hpn⟩ := hn
    have hz : (∏ p ∈ S, natDivisibilityIndicator p n) = 0 :=
      prod_eq_zero hp (by simp [natDivisibilityIndicator, hpn])
    rw [hz]
    simp only [natDivisibilityIndicator, hd, ite_false]

theorem centerBand_expansion (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (θ : ℂ) (n : ℕ) :
    (∏ p ∈ S, (natDivisibilityIndicator p n - θ / (p : ℂ))) =
      ∑ W ∈ S.powerset, ((-θ) ^ W.card / ((∏ p ∈ W, p : ℕ) : ℂ)) *
        natDivisibilityIndicator (∏ p ∈ S \ W, p) n := by
  rw [prod_sub]
  apply sum_congr rfl
  intro W _
  rw [natDivisibilityIndicator_product (S \ W)
    (fun p hp => hS p (mem_sdiff.mp hp).1) n]
  rw [prod_div_distrib, prod_const, ← Nat.cast_prod, neg_pow]
  ring

lemma primeSubset_product_one_lt (W : Finset ℕ) (hW : ∀ p ∈ W, Nat.Prime p)
    (hne : W.Nonempty) : 1 < ∏ p ∈ W, p := by
  obtain ⟨p, hp⟩ := hne
  have hpos : 0 < ∏ p ∈ W, p := prod_pos (fun q hq => (hW q hq).pos)
  have hle : p ≤ ∏ q ∈ W, q := Nat.le_of_dvd hpos (dvd_prod_of_mem (fun q : ℕ => q) hp)
  exact (hW p hp).one_lt.trans_le hle

lemma primeSubset_factorization (S W : Finset ℕ) (hW : W ⊆ S) :
    (∏ p ∈ S \ W, p) * (∏ p ∈ W, p) = ∏ p ∈ S, p := by
  rw [← prod_union sdiff_disjoint, sdiff_union_of_subset hW]

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/DivisibilityPrefix.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma positivePrefix_eq_Icc (F : ℕ → ℂ) (X : ℕ) :
    positivePrefix F X = ∑ n ∈ Icc 1 X, F n := by
  simpa only [Nat.zero_add, positivePrefix] using (sum_Icc_shift F 0 X).symm

theorem divisibility_positivePrefix (F : ℕ → ℂ) (u X : ℕ) (hu : 0 < u) :
    positivePrefix (fun n => natDivisibilityIndicator u n * F n) X =
      positivePrefix (fun z => F (u * z)) (X / u) := by
  calc
    _ = ∑ n ∈ (Icc 1 X).filter (fun n => u ∣ n), F n := by
      rw [positivePrefix_eq_Icc, sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hn : u ∣ n <;> simp only [natDivisibilityIndicator, hn, ite_true, ite_false,
        one_mul, zero_mul]
    _ = ∑ z ∈ Icc 1 (X / u), F (u * z) := by
      symm
      apply sum_bij (fun z _ => u * z)
      · intro z hz
        obtain ⟨hz₁, hzX⟩ := mem_Icc.mp hz
        apply mem_filter.mpr
        refine ⟨mem_Icc.mpr ⟨Nat.mul_pos hu hz₁, ?_⟩, dvd_mul_right u z⟩
        simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hu).mp hzX
      · intro z _ w _ heq
        exact Nat.eq_of_mul_eq_mul_left hu heq
      · intro n hn
        obtain ⟨hnI, hdiv⟩ := mem_filter.mp hn
        obtain ⟨hn₁, hnX⟩ := mem_Icc.mp hnI
        refine ⟨n / u, mem_Icc.mpr ⟨?_, Nat.div_le_div_right hnX⟩, Nat.mul_div_cancel' hdiv⟩
        exact Nat.div_pos (Nat.le_of_dvd hn₁ hdiv) hu
      · intro z _
        rfl
    _ = _ := (positivePrefix_eq_Icc (fun z => F (u * z)) (X / u)).symm

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/MRTRamareIdentity.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma finitePrimeDivisorCount_eq_card (P : Finset ℕ) (n : ℕ) :
    finitePrimeDivisorCount P n = (P.filter (fun p => p ∣ n)).card := by
  simp [finitePrimeDivisorCount, sum_boole]

lemma finitePrimeDivisorCount_insert {P : Finset ℕ} {p : ℕ} (hp : p ∉ P) (n : ℕ) :
    finitePrimeDivisorCount (insert p P) n =
      (if p ∣ n then 1 else 0) + finitePrimeDivisorCount P n := by
  simp only [finitePrimeDivisorCount, sum_insert hp]

lemma finitePrimeDivisorCount_pos_of_mem {P : Finset ℕ} {p n : ℕ}
    (hp : p ∈ P) (hpn : p ∣ n) : 0 < finitePrimeDivisorCount P n := by
  rw [finitePrimeDivisorCount_eq_card, card_pos]
  exact ⟨p, mem_filter.mpr ⟨hp, hpn⟩⟩

theorem mrt_prime_divisor_count_mul (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hp : p ∈ P) (m : ℕ) :
    finitePrimeDivisorCount P (p * m) =
      (if p ∣ m then 0 else 1) + finitePrimeDivisorCount P m := by
  have hc (n : ℕ) : finitePrimeDivisorCount P n =
      (if p ∣ n then 1 else 0) + finitePrimeDivisorCount (P.erase p) n := by
    conv_lhs => rw [← insert_erase hp]
    exact finitePrimeDivisorCount_insert (notMem_erase p P) n
  have he : finitePrimeDivisorCount (P.erase p) (p * m) =
      finitePrimeDivisorCount (P.erase p) m := by
    unfold finitePrimeDivisorCount
    apply sum_congr rfl
    intro q hq
    have hq' := mem_erase.mp hq
    have hqprime := hP q hq'.2
    have hqp : ¬q ∣ p := by
      intro hdiv
      exact hq'.1 ((Nat.prime_dvd_prime_iff_eq hqprime (hP p hp)).mp hdiv)
    simp only [hqprime.dvd_mul, hqp, false_or]
  rw [hc (p * m), hc m, he]
  simp only [dvd_mul_right, ite_true]
  split_ifs <;> omega

lemma mrt_ramare_common_denominator (P : Finset ℕ) (F : ℕ → ℂ) (n : ℕ) :
    (∑ p ∈ P, if p ∣ n then F n / (finitePrimeDivisorCount P n : ℂ) else 0) =
      if finitePrimeDivisorCount P n = 0 then 0 else F n := by
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul, ← finitePrimeDivisorCount_eq_card]
  by_cases hn : finitePrimeDivisorCount P n = 0
  · simp [hn]
  · rw [ite_eq_right hn]
    have hn' : (finitePrimeDivisorCount P n : ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp

theorem mrt_ramare_identity (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (F : ℕ → ℂ) (n : ℕ) :
    (if finitePrimeDivisorCount P n = 0 then 0 else F n) =
      ∑ p ∈ P, if p ∣ n then
        F (p * (n / p)) /
          (((if p ∣ n / p then 0 else 1) + finitePrimeDivisorCount P (n / p) : ℕ) : ℂ)
        else 0 := by
  rw [← mrt_ramare_common_denominator P F n]
  apply sum_congr rfl
  intro p hp
  by_cases hpn : p ∣ n
  · simp only [hpn, ite_true]
    have he := Nat.mul_div_cancel' hpn
    have hc := mrt_prime_divisor_count_mul P hP hp (n / p)
    rw [he] at hc ⊢
    rw [hc]
  · simp only [hpn, ite_false]

theorem mrt_ramare_sum (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (F : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, if finitePrimeDivisorCount P n = 0 then 0 else F n) =
      ∑ p ∈ P, ∑ m ∈ Icc 1 (N / p),
        F (p * m) /
          (((if p ∣ m then 0 else 1) + finitePrimeDivisorCount P m : ℕ) : ℂ) := by
  simp_rw [← mrt_ramare_common_denominator P F]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  have he := divisibility_positivePrefix
    (fun n => F n / (finitePrimeDivisorCount P n : ℂ)) p N (hP p hp).pos
  simp only [positivePrefix_eq_Icc, natDivisibilityIndicator, ite_mul, one_mul, zero_mul] at he
  rw [he]
  apply sum_congr rfl
  intro m _
  rw [mrt_prime_divisor_count_mul P hP hp m]

lemma mrt_inverse_successor_difference {k : ℕ} (hk : 0 < k) :
    ‖(k : ℂ)⁻¹ - ((k + 1 : ℕ) : ℂ)⁻¹‖ ≤ 1 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hk1C : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have he : (k : ℂ)⁻¹ - ((k + 1 : ℕ) : ℂ)⁻¹ =
      ((1 / ((k : ℝ) * (k + 1)) : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  apply (div_le_one (by positivity)).mpr
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith


theorem mrt_ramare_denominator_error (P : Finset ℕ) {p m : ℕ}
    (hp : p ∈ P) (z : ℂ) :
    ‖z / (((if p ∣ m then 0 else 1) + finitePrimeDivisorCount P m : ℕ) : ℂ) -
      z / ((finitePrimeDivisorCount P m + 1 : ℕ) : ℂ)‖ ≤
        if p ∣ m then ‖z‖ else 0 := by
  by_cases hpm : p ∣ m
  · simp only [hpm, ite_true, zero_add]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, norm_mul]
    have hk := finitePrimeDivisorCount_pos_of_mem hp hpm
    exact (mul_le_mul_of_nonneg_left (mrt_inverse_successor_difference hk)
      (norm_nonneg z)).trans_eq (mul_one _)
  · simp only [hpm, ite_false, Nat.add_comm 1, sub_self, norm_zero, le_refl]

theorem mrt_ramare_sum_error (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (F : ℕ → ℂ) (N : ℕ) :
    ‖(∑ n ∈ Icc 1 N, if finitePrimeDivisorCount P n = 0 then 0 else F n) -
      (∑ p ∈ P, ∑ m ∈ Icc 1 (N / p),
        F (p * m) / ((finitePrimeDivisorCount P m + 1 : ℕ) : ℂ))‖ ≤
      ∑ p ∈ P, ∑ m ∈ Icc 1 (N / p), if p ∣ m then ‖F (p * m)‖ else 0 := by
  rw [mrt_ramare_sum P hP F N, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro p hp
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro m _
  exact mrt_ramare_denominator_error P hp _

lemma mrt_count_multiples {p : ℕ} (hp : 0 < p) (N : ℕ) :
    (∑ m ∈ Icc 1 N, if p ∣ m then (1 : ℝ) else 0) = (N / p : ℕ) := by
  have he := divisibility_positivePrefix (fun _ => (1 : ℂ)) p N hp
  simp only [positivePrefix_eq_Icc, natDivisibilityIndicator, mul_one,
    sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at he
  have hr := congrArg Complex.re he
  simpa only [Complex.re_sum, apply_ite, Complex.one_re, Complex.zero_re,
    Complex.natCast_re] using hr


theorem mrt_ramare_error_of_bounded (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (F : ℕ → ℂ) (N : ℕ) (hF : ∀ n, 0 < n → ‖F n‖ ≤ 1) :
    ‖(∑ n ∈ Icc 1 N, if finitePrimeDivisorCount P n = 0 then 0 else F n) -
      (∑ p ∈ P, ∑ m ∈ Icc 1 (N / p),
        F (p * m) / ((finitePrimeDivisorCount P m + 1 : ℕ) : ℂ))‖ ≤
      (N : ℝ) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
  apply (mrt_ramare_sum_error P hP F N).trans
  calc
    _ ≤ ∑ p ∈ P, ∑ m ∈ Icc 1 (N / p), if p ∣ m then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro m hm
      split_ifs
      · exact hF (p * m) (Nat.mul_pos (hP p hp).pos (mem_Icc.mp hm).1)
      · rfl
    _ = ∑ p ∈ P, ((N / (p * p) : ℕ) : ℝ) := by
      apply sum_congr rfl
      intro p hp
      rw [mrt_count_multiples (hP p hp).pos, Nat.div_div_eq_div_mul]
    _ ≤ ∑ p ∈ P, (N : ℝ) * (1 / (p : ℝ) ^ 2) := by
      apply sum_le_sum
      intro p _
      convert (Nat.cast_div_le (m := N) (n := p * p) :
        ((N / (p * p) : ℕ) : ℝ) ≤ (N : ℝ) / (p * p : ℕ)) using 1
      push_cast
      ring
    _ = _ := (mul_sum _ _ _).symm

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/MRTRamareWeights.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def mrtRamareWeight (P : Finset ℕ) (n p : ℕ) : ℝ :=
  if p ∣ n then 1 / ((finitePrimeDivisorCount P (n / p) + 1 : ℕ) : ℝ) else 0

lemma mrtRamareWeight_nonneg (P : Finset ℕ) (n p : ℕ) :
    0 ≤ mrtRamareWeight P n p := by
  unfold mrtRamareWeight
  split_ifs <;> positivity

lemma mrt_ramare_weight_le_count (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {p n : ℕ} (hp : p ∈ P) (hpn : p ∣ n) :
    mrtRamareWeight P n p ≤ 1 / (finitePrimeDivisorCount P n : ℝ) := by
  have hcount := mrt_prime_divisor_count_mul P hP hp (n / p)
  rw [Nat.mul_div_cancel' hpn] at hcount
  have hc : finitePrimeDivisorCount P n ≤ finitePrimeDivisorCount P (n / p) + 1 := by
    rw [hcount]
    split_ifs <;> omega
  have hpos : (0 : ℝ) < finitePrimeDivisorCount P n := by
    exact_mod_cast finitePrimeDivisorCount_pos_of_mem hp hpn
  rw [mrtRamareWeight, ite_eq_left hpn]
  exact one_div_le_one_div_of_le hpos (by exact_mod_cast hc)

theorem mrt_ramare_weight_sum_le_one (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (n : ℕ) :
    (∑ p ∈ P, mrtRamareWeight P n p) ≤ 1 := by
  by_cases hc : finitePrimeDivisorCount P n = 0
  · have hz : ∀ p ∈ P, ¬p ∣ n := by
      intro p hp hpn
      have := finitePrimeDivisorCount_pos_of_mem hp hpn
      omega
    have hs : (∑ p ∈ P, mrtRamareWeight P n p) = 0 := by
      apply sum_eq_zero
      intro p hp
      simp only [mrtRamareWeight, ite_eq_right (hz p hp)]
    rw [hs]
    norm_num
  · calc
      _ ≤ ∑ p ∈ P, if p ∣ n then 1 / (finitePrimeDivisorCount P n : ℝ) else 0 := by
        apply sum_le_sum
        intro p hp
        by_cases hpn : p ∣ n
        · rw [ite_eq_left hpn]
          exact mrt_ramare_weight_le_count P hP hp hpn
        · simp only [mrtRamareWeight, ite_eq_right hpn, le_refl]
      _ = 1 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, ← finitePrimeDivisorCount_eq_card]
        exact mul_one_div_cancel (by exact_mod_cast hc)

theorem mrt_ramare_weighted_contraction (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (n : ℕ) (z : ℕ → ℂ)
    (hz : ∀ p ∈ P, ‖z p‖ ≤ 1) :
    ‖∑ p ∈ P, (mrtRamareWeight P n p : ℂ) * z p‖ ≤ 1 := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ P, mrtRamareWeight P n p := by
      apply sum_le_sum
      intro p hp
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mrtRamareWeight_nonneg P n p)]
      exact (mul_le_mul_of_nonneg_left (hz p hp) (mrtRamareWeight_nonneg P n p)).trans_eq
        (mul_one _)
    _ ≤ 1 := mrt_ramare_weight_sum_le_one P hP n

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFiveZeroCount.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Complex Filter
open scoped BigOperators Classical Topology

theorem modFive_normalized_zero_count (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) :
    (∑ ρ ∈ (modFiveNormalizedZeros_finite χ hχ t).toFinset,
      ((analyticOrderAt (modFiveNormalizedLFunction χ t) ρ).toNat : ℝ)) ≤
        (1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) *
          Real.log (8 * modFiveInverseConstant * (|t| + 4)) := by
  let f := modFiveNormalizedLFunction χ t
  have hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z := by
    intro z _
    exact (modFiveNormalizedLFunction_differentiable χ hχ t).analyticAt z
  have hf0 : f 0 = 1 := modFiveNormalizedLFunction_zero χ t
  have hfactor : ∀ ρ : ℂ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
      (ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f →
        ∀ᶠ w in 𝓝 ρ, f w = (w - ρ) ^ (analyticOrderAt f ρ).toNat * g w) := by
    intro ρ
    by_cases hρ : ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f
    · obtain ⟨g, hg, hgne, heq⟩ := Erdos970.lem_analytic_zero_factor
        (15 / 16) (7 / 8) (by norm_num) (by norm_num) (by norm_num) f hf
        (by rw [hf0]; exact one_ne_zero) ρ hρ
      exact ⟨g, hg, hgne, fun _ => heq⟩
    · exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, fun h => (hρ h).elim⟩
  let g : ℂ → ℂ → ℂ := fun ρ => Classical.choose (hfactor ρ)
  have hg : ∀ ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f,
      AnalyticAt ℂ (g ρ) ρ ∧ g ρ ρ ≠ 0 ∧
        ∀ᶠ w in 𝓝 ρ, f w = (w - ρ) ^ (analyticOrderAt f ρ).toNat * g ρ w := by
    intro ρ hρ
    exact ⟨(Classical.choose_spec (hfactor ρ)).1,
      (Classical.choose_spec (hfactor ρ)).2.1,
      (Classical.choose_spec (hfactor ρ)).2.2 hρ⟩
  have hK : 1 ≤ modFiveInverseConstant := by
    unfold modFiveInverseConstant
    exact le_add_of_nonneg_right (tsum_nonneg fun _ => norm_nonneg _)
  have hB : 1 < 8 * modFiveInverseConstant * (|t| + 4) := by
    nlinarith [abs_nonneg t]
  exact Erdos970.lem_sum_m_rho_bound
    (8 * modFiveInverseConstant * (|t| + 4)) (15 / 16) (7 / 8) hB
    (by norm_num) (by norm_num) (by norm_num) f hf
    (by rw [hf0]; exact one_ne_zero) hf0 (modFiveNormalizedZeros_finite χ hχ t) g
    (fun z hz => modFiveNormalizedLFunction_norm χ hχ t (hz.trans (by norm_num))) hg

theorem modFive_normalized_logderiv_norm (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 3 / 4)
    (hn : modFiveNormalizedLFunction χ t z ≠ 0) {η : ℝ} (hη : 0 < η)
    (hd : ∀ ρ ∈ modFiveNormalizedZeros χ t, η ≤ ‖z - ρ‖) :
    ‖deriv (modFiveNormalizedLFunction χ t) z / modFiveNormalizedLFunction χ t z‖ ≤
      (modFiveLogDerivativeConstant +
        (1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) / η) *
          Real.log (8 * modFiveInverseConstant * (|t| + 4)) := by
  let S := (modFiveNormalizedZeros_finite χ hχ t).toFinset
  let m : ℂ → ℕ := fun ρ => (analyticOrderAt (modFiveNormalizedLFunction χ t) ρ).toNat
  have hsum : ‖∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ)‖ ≤ (∑ ρ ∈ S, (m ρ : ℝ)) / η := by
    calc
      _ ≤ ∑ ρ ∈ S, ‖(m ρ : ℂ) / (z - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ S, (m ρ : ℝ) / η := by
        apply Finset.sum_le_sum
        intro ρ hρ
        rw [norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hη
          (hd ρ ((modFiveNormalizedZeros_finite χ hχ t).mem_toFinset.mp hρ))
      _ = _ := by rw [Finset.sum_div]
  have hcount := div_le_div_of_nonneg_right (modFive_normalized_zero_count χ hχ t) hη.le
  have herr := modFiveNormalized_logderiv χ hχ t hz hn
  have htri := norm_add_le
    (deriv (modFiveNormalizedLFunction χ t) z / modFiveNormalizedLFunction χ t z -
      ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ))
    (∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ))
  rw [sub_add_cancel] at htri
  calc
    _ ≤ modFiveLogDerivativeConstant *
        Real.log (8 * modFiveInverseConstant * (|t| + 4)) +
          ((1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) *
            Real.log (8 * modFiveInverseConstant * (|t| + 4))) / η := by
      exact htri.trans (add_le_add herr (hsum.trans hcount))
    _ = _ := by ring

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFiveZeroDistance.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Complex
open scoped Classical

lemma modFive_log_height_ge_half (t : ℝ) : 1 / 2 ≤ Real.log (|t| + 2) := by
  have hlog : 1 / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  exact hlog.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))

lemma modFive_physical_zero_height (χ : DirichletCharacter ℂ 5) (t : ℝ)
    {ρ : ℂ} (hρ : ρ ∈ modFiveNormalizedZeros χ t) :
    |(modFivePhysicalPoint t ρ).im| ≤ |t| + 2 := by
  have hn : ‖ρ‖ ≤ 7 / 8 := by simpa using hρ.1
  have hi := (Complex.abs_im_le_norm ρ).trans hn
  have he : (modFivePhysicalPoint t ρ).im = t + (3 / 2 : ℝ) * ρ.im := by
    simp [modFivePhysicalPoint, Complex.mul_im]
  rw [he]
  calc
    _ ≤ |t| + |(3 / 2 : ℝ) * ρ.im| := abs_add_le _ _
    _ = |t| + (3 / 2 : ℝ) * |ρ.im| := by rw [abs_mul]; norm_num
    _ ≤ _ := by linarith

lemma modFive_physical_zero_log_height (χ : DirichletCharacter ℂ 5) (t : ℝ)
    {ρ : ℂ} (hρ : ρ ∈ modFiveNormalizedZeros χ t) :
    Real.log (|(modFivePhysicalPoint t ρ).im| + 2) ≤ 2 * Real.log (|t| + 2) := by
  calc
    _ ≤ Real.log ((|t| + 2) ^ 2) := by
      apply Real.log_le_log (by positivity)
      have h := modFive_physical_zero_height χ t hρ
      nlinarith [abs_nonneg t, sq_nonneg (|t|)]
    _ = _ := by rw [Real.log_pow]; norm_num

lemma modFive_zero_distance_of_strip {c : ℝ} (hc : 0 < c)
    (hfree : ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ (t β : ℝ),
      1 - c / Real.log (|t| + 2) ≤ β →
        DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) ≠ 0)
    (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) (t σ : ℝ)
    (hσ : 1 - c / (4 * Real.log (|t| + 2)) ≤ σ)
    {ρ : ℂ} (hρ : ρ ∈ modFiveNormalizedZeros χ t) :
    c / (6 * Real.log (|t| + 2)) ≤ ‖modFiveRealDiskPoint σ - ρ‖ := by
  let v := modFivePhysicalPoint t ρ
  have hzero : DirichletCharacter.LFunction χ ((v.re : ℂ) + Complex.I * (v.im : ℂ)) = 0 := by
    have he : (v.re : ℂ) + Complex.I * (v.im : ℂ) = v := by
      apply Complex.ext <;> simp
    rw [he]
    exact modFiveNormalizedZeros_physical_zero χ t hρ
  have hv : v.re < 1 - c / Real.log (|v.im| + 2) := by
    by_contra! h
    exact hfree χ hχ v.im v.re h hzero
  have hH := modFive_log_height_pos t
  have hvH := modFive_log_height_pos v.im
  have hlog := modFive_physical_zero_log_height χ t hρ
  have hinv : c / (2 * Real.log (|t| + 2)) ≤ c / Real.log (|v.im| + 2) :=
    div_le_div_of_nonneg_left hc.le hvH hlog
  have hgap : c / (4 * Real.log (|t| + 2)) ≤ σ - v.re := by
    have he : c / (2 * Real.log (|t| + 2)) = 2 * (c / (4 * Real.log (|t| + 2))) := by ring
    rw [he] at hinv
    linarith
  have hre : (modFiveRealDiskPoint σ - ρ).re = (2 / 3 : ℝ) * (σ - v.re) := by
    dsimp [modFiveRealDiskPoint, v, modFivePhysicalPoint]
    simp only [Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im]
    norm_num
    ring
  calc
    _ = (2 / 3 : ℝ) * (c / (4 * Real.log (|t| + 2))) := by ring
    _ ≤ (2 / 3 : ℝ) * (σ - v.re) := mul_le_mul_of_nonneg_left hgap (by norm_num)
    _ = (modFiveRealDiskPoint σ - ρ).re := hre.symm
    _ ≤ |(modFiveRealDiskPoint σ - ρ).re| := le_abs_self _
    _ ≤ _ := Complex.abs_re_le_norm _

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFiveStripBound.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Complex
open scoped Classical

theorem modFive_logderiv_strip_bound : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ (t σ : ℝ),
      1 - c / Real.log (|t| + 2) ≤ σ → σ ≤ 2 →
      DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ)) ≠ 0 ∧
      ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤
          C * Real.log (|t| + 2) ^ 2 := by
  obtain ⟨c0, hc0, hfree0⟩ := modFive_nonprincipal_zero_free
  let c := min c0 (1 / 4)
  have hc : 0 < c := lt_min hc0 (by norm_num)
  have hcsmall : c ≤ 1 / 4 := min_le_right _ _
  have hfree : ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ (t β : ℝ),
      1 - c / Real.log (|t| + 2) ≤ β →
      DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
    intro χ hχ t β hβ
    apply hfree0 χ hχ t β
    have hd := div_le_div_of_nonneg_right (min_le_left c0 (1 / 4))
      (modFive_log_height_pos t).le
    linarith
  let P := 1 / Real.log ((15 / 16 : ℝ) / (7 / 8))
  have hP : 0 < P := by dsimp [P]; exact one_div_pos.mpr (Real.log_pos (by norm_num))
  let A := Real.log (16 * modFiveInverseConstant) / Real.log 2 + 1
  have hA : 0 < A := by
    have hK : 1 ≤ modFiveInverseConstant := by
      unfold modFiveInverseConstant
      exact le_add_of_nonneg_right (tsum_nonneg fun _ => norm_nonneg _)
    have hlog : 0 ≤ Real.log (16 * modFiveInverseConstant) := Real.log_nonneg (by linarith)
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [A]
    positivity
  let C := A * (2 * modFiveLogDerivativeConstant + 6 * P / c)
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos hA (add_pos (mul_pos (by norm_num) modFiveLogDerivativeConstant_pos)
      (div_pos (mul_pos (by norm_num) hP) hc))
  refine ⟨c / 4, C, by positivity, hC, ?_⟩
  intro χ hχ t σ hσ hσ2
  let H := Real.log (|t| + 2)
  have hH : 0 < H := modFive_log_height_pos t
  have hHhalf : 1 / 2 ≤ H := modFive_log_height_ge_half t
  have hσ' : 1 - c / (4 * H) ≤ σ := by
    have he : (c / 4) / H = c / (4 * H) := by ring
    change 1 - (c / 4) / H ≤ σ at hσ
    rwa [he] at hσ
  have hsmall : c / (4 * H) ≤ 1 / 8 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * H)).mpr
    nlinarith
  have hσlow : 7 / 8 ≤ σ := by linarith
  have hne : DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
    apply hfree χ hχ t σ
    have hi : c / (4 * H) ≤ c / H :=
      div_le_div_of_nonneg_left hc.le hH (by linarith)
    linarith
  refine ⟨hne, ?_⟩
  let z := modFiveRealDiskPoint σ
  have hz : ‖z‖ ≤ 3 / 4 := by
    rw [show z = modFiveRealDiskPoint σ from rfl, modFiveRealDiskPoint,
      Complex.norm_real, Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith
  have hp : DirichletCharacter.LFunction χ (modFivePhysicalPoint t z) ≠ 0 := by
    rwa [modFivePhysicalPoint_real]
  have hn : modFiveNormalizedLFunction χ t z ≠ 0 :=
    div_ne_zero hp (χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num))
  have hd : ∀ ρ ∈ modFiveNormalizedZeros χ t, c / (6 * H) ≤ ‖z - ρ‖ := by
    intro ρ hρ
    exact modFive_zero_distance_of_strip hc hfree χ hχ t σ hσ' hρ
  have he := modFive_normalized_logderiv_norm χ hχ t hz hn
    (show 0 < c / (6 * H) by positivity) hd
  have hcoef : 0 ≤ modFiveLogDerivativeConstant + P / (c / (6 * H)) := by
    exact add_nonneg modFiveLogDerivativeConstant_pos.le (div_nonneg hP.le (by positivity))
  have hlog := mul_le_mul_of_nonneg_left (modFive_log_disk_growth t) hcoef
  have htotal := he.trans hlog
  have hrecip : P / (c / (6 * H)) = (6 * P / c) * H := by
    field_simp
  change _ ≤ (modFiveLogDerivativeConstant + P / (c / (6 * H))) * (A * H) at htotal
  rw [hrecip] at htotal
  have hlinear : H ≤ 2 * H ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hlinear
    (mul_nonneg hA.le modFiveLogDerivativeConstant_pos.le)
  have htotal' : ‖deriv (modFiveNormalizedLFunction χ t) z /
      modFiveNormalizedLFunction χ t z‖ ≤ C * H ^ 2 := by
    dsimp [C]
    nlinarith only [htotal, hmul]
  rw [modFiveNormalized_logderiv_eq χ hχ t z hp, norm_mul, modFivePhysicalPoint_real] at htotal'
  norm_num at htotal'
  apply (le_mul_of_one_le_left (norm_nonneg _)
    (by norm_num : (1 : ℝ) ≤ 3 / 2)).trans
  simpa only [norm_div] using htotal'

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszWeightedMeanSquare.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Complex MeasureTheory Finset
open scoped BigOperators Classical

lemma halasz_weighted_symmetric_row_bound {ι : Type*} (S : Finset ι)
    (K : ι → ι → ℝ) (w v : ι → ℝ) (C : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hK : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ K i j)
    (hsymm : ∀ i ∈ S, ∀ j ∈ S, K i j = K j i)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, w j * K i j ≤ C) :
    (∑ i ∈ S, ∑ j ∈ S, (v i * w i) * (v j * w j) * K i j) ≤
      C * ∑ i ∈ S, (v i) ^ 2 * w i := by
  have he : (∑ i ∈ S, ∑ j ∈ S,
      ((v i) ^ 2 + (v j) ^ 2) / 2 * (w i * w j * K i j)) =
      ∑ i ∈ S, (v i) ^ 2 * w i * ∑ j ∈ S, w j * K i j := by
    simp only [add_div, add_mul, sum_add_distrib]
    rw [sum_comm (s := S) (t := S)
      (f := fun i j => (v j) ^ 2 / 2 * (w i * w j * K i j))]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [hsymm j hj i hi]
    ring
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S,
        ((v i) ^ 2 + (v j) ^ 2) / 2 * (w i * w j * K i j) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      have hv : v i * v j ≤ ((v i) ^ 2 + (v j) ^ 2) / 2 := by
        nlinarith [sq_nonneg (v i - v j)]
      convert mul_le_mul_of_nonneg_right hv
        (mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (hK i hi j hj)) using 1; ring
    _ = _ := he
    _ ≤ ∑ i ∈ S, (v i) ^ 2 * w i * C := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hrow i hi) (mul_nonneg (sq_nonneg _) (hw i hi))
    _ = _ := by rw [← sum_mul, mul_comm]


theorem halasz_weighted_mean_square_of_rows {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (w freq : ι → ℝ) {T C : ℝ} (hT : 0 < T)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hrow : ∀ i ∈ S,
      ∑ j ∈ S, w j * (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) ≤ C) :
    (∫ t : ℝ, Real.exp (-|t| / T) *
      ‖mrtExponentialPolynomial S (fun i => a i * (w i : ℂ)) freq t‖ ^ 2) ≤
      C * ∑ i ∈ S, ‖a i‖ ^ 2 * w i := by
  apply (mrt_weighted_mean_square_le S _ freq hT).trans
  have hn (i : ι) (hi : i ∈ S) : ‖a i * (w i : ℂ)‖ = ‖a i‖ * w i := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
  have he : (∑ i ∈ S, ∑ j ∈ S, ‖a i * (w i : ℂ)‖ * ‖a j * (w j : ℂ)‖ *
      (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2))) =
      ∑ i ∈ S, ∑ j ∈ S, (‖a i‖ * w i) * (‖a j‖ * w j) *
      (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [hn i hi, hn j hj]
  rw [he]
  apply halasz_weighted_symmetric_row_bound S _ w (fun i => ‖a i‖) C hw
    (fun _ _ _ _ => by positivity) _ hrow
  intro i _ j _
  rw [show (freq i - freq j) ^ 2 = (freq j - freq i) ^ 2 by ring]

theorem halasz_mean_square_of_weighted_rows {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (w freq : ι → ℝ) {T C : ℝ} (hT : 0 < T)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hrow : ∀ i ∈ S,
      ∑ j ∈ S, w j * (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) ≤ C) :
    (∫ t in -T..T,
      ‖mrtExponentialPolynomial S (fun i => a i * (w i : ℂ)) freq t‖ ^ 2) ≤
      Real.exp 1 * C * ∑ i ∈ S, ‖a i‖ ^ 2 * w i := by
  apply (mrt_unweighted_mean_square_le S _ freq hT).trans
  calc
    _ ≤ Real.exp 1 * (C * ∑ i ∈ S, ‖a i‖ ^ 2 * w i) :=
      mul_le_mul_of_nonneg_left
        (halasz_weighted_mean_square_of_rows S a w freq hT hw hrow) (Real.exp_pos _).le
    _ = _ := by ring

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszFrequencyRows.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped BigOperators Classical

noncomputable def halaszFrequencyShell {ι : Type*} (S : Finset ι)
    (freq : ι → ℝ) (T u : ℝ) (k : ℕ) : Finset ι :=
  S.filter (fun i => Nat.floor (T * |freq i - u|) = k)

lemma halasz_quadratic_kernel_sum (M : ℕ) :
    (∑ k ∈ range (M + 1), (1 + (k : ℝ) ^ 2)⁻¹) ≤ 4 := by
  have he : range (M + 1) = insert 0 (Ioc 0 M) := by
    ext k
    simp only [mem_range, mem_insert, mem_Ioc]
    omega
  rw [he, sum_insert (by simp)]
  have hh := mrt_quadratic_gap_sum (R := 1) (by norm_num) M
  norm_num only [div_one] at hh
  norm_num only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), add_zero, inv_one]
  linarith


theorem halasz_frequency_row_of_shells {ι : Type*} (S : Finset ι)
    (freq w : ι → ℝ) (u : ℝ) {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hshell : ∀ k : ℕ, ∑ i ∈ halaszFrequencyShell S freq T u k, w i ≤ B / T) :
    (∑ i ∈ S, w i * (2 * T / (1 + T ^ 2 * (freq i - u) ^ 2))) ≤ 8 * B := by
  classical
  let bin : ι → ℕ := fun i => Nat.floor (T * |freq i - u|)
  let M := S.sup bin
  have hmaps : ∀ i ∈ S, bin i ∈ range (M + 1) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := bin) hi))
  have hpoint (i : ι) :
      2 * T / (1 + T ^ 2 * (freq i - u) ^ 2) ≤
        2 * T * (1 + (bin i : ℝ) ^ 2)⁻¹ := by
    have hfloor : (bin i : ℝ) ≤ T * |freq i - u| :=
      Nat.floor_le (mul_nonneg hT.le (abs_nonneg _))
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (bin i)) hfloor 2
    rw [mul_pow, sq_abs] at hsq
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact inv_anti₀ (by positivity) (add_le_add le_rfl hsq)
  have hgroup : (∑ i ∈ S, w i * (2 * T * (1 + (bin i : ℝ) ^ 2)⁻¹)) =
      ∑ k ∈ range (M + 1), (2 * T * (1 + (k : ℝ) ^ 2)⁻¹) *
        ∑ i ∈ halaszFrequencyShell S freq T u k, w i := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    apply sum_congr rfl
    intro k _
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have he := (mem_filter.mp hi).2
    change bin i = k at he
    rw [he]
    ring
  calc
    _ ≤ ∑ i ∈ S, w i * (2 * T * (1 + (bin i : ℝ) ^ 2)⁻¹) := by
      exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hpoint i) (hw i hi))
    _ = _ := hgroup
    _ ≤ ∑ k ∈ range (M + 1), (2 * T * (1 + (k : ℝ) ^ 2)⁻¹) * (B / T) := by
      exact sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hshell k) (by positivity))
    _ = 2 * B * ∑ k ∈ range (M + 1), (1 + (k : ℝ) ^ 2)⁻¹ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      field_simp
    _ ≤ 2 * B * 4 :=
      mul_le_mul_of_nonneg_left (halasz_quadratic_kernel_sum M) (by positivity)
    _ = _ := by ring


theorem halasz_mean_square_of_frequency_shells {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (w freq : ι → ℝ) {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hshell : ∀ i ∈ S, ∀ k : ℕ,
      ∑ j ∈ halaszFrequencyShell S freq T (freq i) k, w j ≤ B / T) :
    (∫ t in -T..T,
      ‖mrtExponentialPolynomial S (fun i => a i * (w i : ℂ)) freq t‖ ^ 2) ≤
      8 * Real.exp 1 * B * ∑ i ∈ S, ‖a i‖ ^ 2 * w i := by
  have hrow : ∀ i ∈ S,
      ∑ j ∈ S, w j * (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) ≤ 8 * B := by
    intro i hi
    convert halasz_frequency_row_of_shells S freq w (freq i) hT hB hw (hshell i hi) using 1
    apply sum_congr rfl
    intro j _
    rw [show (freq i - freq j) ^ 2 = (freq j - freq i) ^ 2 by ring]
  apply (halasz_mean_square_of_weighted_rows S a w freq hT hw hrow).trans_eq
  ring

lemma halasz_shell_mass_of_windows {ι : Type*} (S : Finset ι)
    (freq w : ι → ℝ) (u : ℝ) {T A : ℝ} (hT : 0 < T)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hwindow : ∀ v : ℝ,
      (∑ i ∈ S.filter (fun i => v ≤ freq i ∧ freq i ≤ v + 1 / T), w i) ≤ A / T)
    (k : ℕ) :
    (∑ i ∈ halaszFrequencyShell S freq T u k, w i) ≤ 2 * A / T := by
  classical
  let Q := halaszFrequencyShell S freq T u k
  let R := Q.filter (fun i => u ≤ freq i)
  let L := Q.filter (fun i => ¬u ≤ freq i)
  have he : Q = R ∪ L := by
    ext i
    simp only [R, L, mem_union, mem_filter]
    tauto
  have hd : Disjoint R L := by
    rw [disjoint_left]
    intro i hi hj
    exact (mem_filter.mp hj).2 (mem_filter.mp hi).2
  have hgap (i : ι) (hi : i ∈ Q) :
      (k : ℝ) / T ≤ |freq i - u| ∧ |freq i - u| ≤ ((k : ℝ) + 1) / T := by
    have heq := (mem_filter.mp hi).2
    change Nat.floor (T * |freq i - u|) = k at heq
    have hlo := Nat.floor_le (mul_nonneg hT.le (abs_nonneg (freq i - u)))
    have hhi := Nat.lt_floor_add_one (T * |freq i - u|)
    rw [heq] at hlo hhi
    constructor
    · exact (div_le_iff₀ hT).mpr (by linarith)
    · exact (le_div_iff₀ hT).mpr (by linarith)
  have hR : R ⊆ S.filter (fun i =>
      u + (k : ℝ) / T ≤ freq i ∧ freq i ≤ u + (k : ℝ) / T + 1 / T) := by
    intro i hi
    obtain ⟨hiQ, hiu⟩ := mem_filter.mp hi
    have hg := hgap i hiQ
    rw [abs_of_nonneg (sub_nonneg.mpr hiu)] at hg
    refine mem_filter.mpr ⟨(mem_filter.mp hiQ).1, ?_⟩
    simp only [add_div] at hg ⊢
    constructor <;> linarith
  have hL : L ⊆ S.filter (fun i =>
      u - ((k : ℝ) + 1) / T ≤ freq i ∧
        freq i ≤ u - ((k : ℝ) + 1) / T + 1 / T) := by
    intro i hi
    obtain ⟨hiQ, hiu⟩ := mem_filter.mp hi
    have hg := hgap i hiQ
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hiu))] at hg
    refine mem_filter.mpr ⟨(mem_filter.mp hiQ).1, ?_⟩
    simp only [add_div] at hg ⊢
    constructor <;> linarith
  have hbR : (∑ i ∈ R, w i) ≤ A / T := by
    apply (sum_le_sum_of_subset_of_nonneg hR ?_).trans (hwindow _)
    intro i hi _
    exact hw i (mem_filter.mp hi).1
  have hbL : (∑ i ∈ L, w i) ≤ A / T := by
    apply (sum_le_sum_of_subset_of_nonneg hL ?_).trans (hwindow _)
    intro i hi _
    exact hw i (mem_filter.mp hi).1
  change (∑ i ∈ Q, w i) ≤ _
  rw [he, sum_union hd]
  calc
    _ ≤ A / T + A / T := add_le_add hbR hbL
    _ = _ := by ring

theorem halasz_frequency_row_of_windows {ι : Type*} (S : Finset ι)
    (freq w : ι → ℝ) (u : ℝ) {T A : ℝ} (hT : 0 < T) (hA : 0 ≤ A)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hwindow : ∀ v : ℝ,
      (∑ i ∈ S.filter (fun i => v ≤ freq i ∧ freq i ≤ v + 1 / T), w i) ≤ A / T) :
    (∑ i ∈ S, w i * (2 * T / (1 + T ^ 2 * (freq i - u) ^ 2))) ≤ 16 * A := by
  have hh := halasz_frequency_row_of_shells S freq w u hT (mul_nonneg (by norm_num) hA)
    hw (halasz_shell_mass_of_windows S freq w u hT hw hwindow)
  convert hh using 1; ring

end TwoPointCorrelations

end OAI

end
