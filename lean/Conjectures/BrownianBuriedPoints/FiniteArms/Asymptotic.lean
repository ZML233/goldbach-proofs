import Conjectures.BrownianBuriedPoints.FiniteArms.Convolution
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules BrownianBuriedPoints.InfiniteArms,
FiniteContact, Excursions, FrozenTargets and Avoidance (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceAnnulusExit AvoidanceRotationalTube
noncomputable section

open Real Finset
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {c : ℝ}

lemma harmonic_sum (n : ℕ) :
    ∑ i ∈ Finset.range n, 1 / ((n-i:ℕ):ℝ) = (harmonic n : ℝ) := by
  rw [harmonic, Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
  rw [← sum_range_reflect (fun j : ℕ => (↑(j+1) : ℝ)⁻¹) n]
  exact sum_congr rfl fun j hj => by
    rw [show n - 1 - j + 1 = n - j by have := mem_range.mp hj; omega]

lemma conv_below (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (hn : 1 ≤ n) :
    log n * prob μ (n+1) ≤ convProb μ n := by
  have h0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hh := log_add_one_le_harmonic n
  rw [Nat.cast_succ] at hh
  have hl := (log_le_log h0 (le_add_of_nonneg_right zero_le_one)).trans hh
  refine (mul_le_mul_of_nonneg_right hl (prob_nn _ _)).trans ?_
  rw [← harmonic_sum, Finset.sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (prob_anti μ
    (Nat.succ_le_succ (mem_range.mp hi).le)) (by positivity)

lemma conv_above (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (hn : 1 ≤ n) :
    convProb μ (n+n) ≤ (n:ℝ)⁻¹ * (∑ i ∈ Finset.range n, prob μ (i+1)) +
      (1+log n)*prob μ (n+1) := by
  rw [convProb,sum_range_add,Finset.mul_sum]
  apply add_le_add
  · refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (prob_nn _ _)
    rw [← one_div]
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hn)
      (Nat.cast_le.mpr (by have := mem_range.mp hi; omega))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (harmonic_le_one_add_log n) (prob_nn _ _))
  rw [← harmonic_sum,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [show n+n-(n+i) = n-i by omega]
  exact mul_le_mul_of_nonneg_left (prob_anti μ (by omega)) (by positivity)

lemma tendsto_log_nat : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma prob_vanish (h : Tendsto (convProb μ) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => prob μ (n+1)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.squeeze' (h.div_atTop tendsto_log_nat)
    (Eventually.of_forall fun _ => prob_nn _ _) ?_
  filter_upwards [eventually_ge_atTop 1, tendsto_log_nat.eventually (eventually_gt_atTop 0)]
    with n hn hl
  rw [le_div_iff₀ hl,mul_comm]
  exact conv_below μ n hn

theorem deconvolve (h : Tendsto (convProb μ) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => log n * prob μ (n+1)) atTop (𝓝 c) := by
  have h0 := prob_vanish h
  have h2 : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  have he := ((h.comp h2).sub h0.cesaro).sub h0
  rw [sub_zero,sub_zero] at he
  refine he.squeeze' h ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply]
    linarith only [conv_above μ n hn]
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact conv_below μ n hn

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
