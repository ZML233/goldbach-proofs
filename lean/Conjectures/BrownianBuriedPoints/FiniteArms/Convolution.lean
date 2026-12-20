import Conjectures.BrownianBuriedPoints.FiniteArms.Joint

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


open Finset
variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {k : ℕ}

/-- The harmonic convolution includes every possible depth of the first
failed test. It absorbs the overshoot into a nonnegative error. -/
def convProb (μ : Measure Ω) (n : ℕ) :=
  ∑ i ∈ Finset.range n, 1 / ((n-i:ℕ):ℝ) * prob μ (i+1)

lemma conv_nn (μ : Measure Ω) (n : ℕ) : 0 ≤ convProb μ n :=
  sum_nonneg fun i _ => mul_nonneg (by positivity) (prob_nn μ _)

lemma conv_step (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    convProb μ (n+1) +
      (∑ i ∈ Finset.range (n+1), 1/(((n-i:ℕ):ℝ)+1) * cost μ i) =
    convProb μ n + 1/((n:ℝ)+1) := by
  unfold convProb
  rw [← sum_add_distrib]
  calc
    _ = ∑ i ∈ Finset.range (n+1), 1 / ((n+1-i:ℕ):ℝ) * prob μ i := by
      apply sum_congr rfl
      intro i hi
      have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [cost,show n+1-i=n-i+1 by omega,Nat.cast_succ]
      ring
    _ = _ := by
      rw [sum_range_succ',prob_zero]
      simp

def buffer (μ : Measure Ω) (k n : ℕ) :=
  1/((n:ℝ)+1) + 1/((n:ℝ)+2) +
    (∑ i ∈ Finset.range (k+2), prob μ (n+i+1)) / (1 - prob μ (k+1))

lemma buffer_step (μ : Measure Ω) (k n : ℕ) :
    buffer μ k n - buffer μ k (n+1) =
    1/((n:ℝ)+1) - 1/((n:ℝ)+3) +
      (prob μ (n+1) - prob μ (n+(k+2)+1)) / (1 - prob μ (k+1)) := by
  have he :
      (∑ i ∈ Finset.range (k+2), prob μ (n+i+1)) -
      (∑ i ∈ Finset.range (k+2), prob μ (n+1+i+1)) =
      prob μ (n+1) - prob μ (n+(k+2)+1) := by
    rw [← sum_sub_distrib]
    simpa only [Nat.add_zero,← Nat.add_assoc,Nat.add_right_comm n 1] using
      sum_range_sub' (fun i => prob μ (n+i+1)) (k+2)
  unfold buffer
  rw [Nat.cast_succ,show (n:ℝ)+1+1=n+2 by ring,show (n:ℝ)+1+2=n+3 by ring,← he]
  ring

omit [IsProbabilityMeasure μ] in
lemma buffer_nn (h : prob μ (k+1) < 1) (n : ℕ) : 0 ≤ buffer μ k n := add_nonneg
    (by positivity) (div_nonneg (sum_nonneg fun i _ => prob_nn μ _) (sub_nonneg.mpr h.le))

lemma buffer_anti (h : prob μ (k+1) < 1) : Antitone (buffer μ k) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [← sub_nonneg,buffer_step]
  exact add_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith)))
    (div_nonneg (sub_nonneg.mpr (prob_anti μ (by omega))) (sub_nonneg.mpr h.le))

lemma corrected_anti (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (h : prob (P.prod P) (k+1) < 1) :
    Antitone (fun n => convProb (P.prod P) n + buffer (P.prod P) k n) := by
  apply antitone_nat_of_succ_le
  intro n
  have hd := (le_div_iff₀ (sub_pos.mpr h)).mpr (by
    rw [mul_comm]
    exact joint_drop hB n k :
    joint (P.prod P) n * (1-prob (P.prod P) (k+1)) ≤
      prob (P.prod P) (n+1) - prob (P.prod P) (n+(k+2)+1))
  linarith only [hd,first_failure hB n,conv_step (P.prod P) n,buffer_step (P.prod P) k n]

/-- It suffices that at one scale the two-arm event has probability below one. -/
theorem conv_limit (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (h : prob (P.prod P) (k+1) < 1) :
    ∃ c : ℝ, Tendsto (convProb (P.prod P)) atTop (𝓝 c) := by
  have h₁ := tendsto_atTop_ciInf (corrected_anti hB h) ⟨0,by
    rintro _ ⟨n,rfl⟩
    exact add_nonneg (conv_nn _ _) (buffer_nn h _)⟩
  have h₂ := tendsto_atTop_ciInf (buffer_anti h) ⟨0,by
    rintro _ ⟨n,rfl⟩
    exact buffer_nn h n⟩
  exact ⟨_,by simpa only [add_sub_cancel_right] using h₁.sub h₂⟩

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
