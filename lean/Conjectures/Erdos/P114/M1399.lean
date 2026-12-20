import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
import Conjectures.Erdos.P114.M0481
section
noncomputable section
open scoped BigOperators
namespace EHP
theorem hasSum_quartic_coarse_row (j N : ℕ) :
    HasSum (fun k : ℕ => (6+2*((j:ℝ)+(k+N:ℕ)))*(4/5:ℝ)^(j+(k+N)))
      ((70+10*(j+N:ℕ))*(4/5:ℝ)^(j+N)) := by
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤4/5) (by norm_num : (4/5:ℝ)<1)
  have hk := hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(4/5:ℝ)‖<1)
  have hh := ((hg.mul_left (6+2*((j+N:ℕ):ℝ))).add (hk.mul_left 2)).mul_left ((4/5:ℝ)^(j+N))
  convert! hh using 1
  · ext k
    rw [show j+(k+N) = j+N+k by omega, pow_add]
    push_cast
    ring
  · norm_num
    ring
theorem quartic_coarse_row_antitone :
    Antitone (fun m : ℕ => (70+10*(m:ℝ))*(4/5:ℝ)^m) := by
  apply antitone_nat_of_succ_le
  intro m
  rw [pow_succ]
  push_cast
  have hm := Nat.cast_nonneg (α := ℝ) m
  have hpow : 0 ≤ (4/5:ℝ)^m := by positivity
  nlinarith
end EHP
end
end
section
noncomputable section
open scoped BigOperators
namespace EHP
set_option maxHeartbeats 4000000 in
theorem quartic_pair_prefix_bound (j : ℕ) (hj : j < 18) :
    (∑ k ∈ Finset.range 40, quarticPairMajorant (j+2) (k+2)) ≤ (14/5:ℝ) := by
  simp only [quarticPairMajorant, ZMod.natCast_eq_natCast_iff']
  interval_cases j <;> norm_num [Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
theorem quartic_pair_row_summable (j : ℕ) :
    Summable (fun k => quarticPairMajorant (j+2) (k+2)) :=
  Summable.of_nonneg_of_le
    (fun k => quarticPairMajorant_nonneg (j+2) (k+2))
    (fun k => quarticPairMajorant_coarse (j+2) (k+2))
    (hasSum_quartic_coarse_row (j+2) 2).summable
set_option maxHeartbeats 4000000 in
theorem quartic_pair_row_bound (j : ℕ) :
    (∑' k, quarticPairMajorant (j+2) (k+2)) ≤ 3 := by
  have hsum := quartic_pair_row_summable j
  by_cases hj : j < 18
  · have ht : (∑' k, quarticPairMajorant (j+2) (k+40+2)) ≤
        (70+10*((j+2+42:ℕ):ℝ))*(4/5:ℝ)^(j+2+42) := by
      have hmajor := hasSum_quartic_coarse_row (j+2) 42
      have hsmall : Summable (fun k => quarticPairMajorant (j+2) (k+40+2)) :=
        (summable_nat_add_iff 40).mpr hsum
      apply (hsmall.tsum_le_tsum (fun k => ?_) hmajor.summable).trans_eq hmajor.tsum_eq
      convert! quarticPairMajorant_coarse (j+2) (k+42) using 1
    have htail : (∑' k, quarticPairMajorant (j+2) (k+40+2)) ≤ (1/5:ℝ) := by
      apply ht.trans
      apply (quartic_coarse_row_antitone (show 44 ≤ j+2+42 by omega)).trans
      norm_num
    have he := hsum.sum_add_tsum_nat_add 40
    have hp := quartic_pair_prefix_bound j hj
    linarith
  · have hm := hasSum_quartic_coarse_row (j+2) 2
    apply (hsum.tsum_le_tsum (fun k => quarticPairMajorant_coarse (j+2) (k+2))
      hm.summable).trans
    rw [hm.tsum_eq]
    apply (quartic_coarse_row_antitone (show 22 ≤ j+2+2 by omega)).trans
    norm_num
set_option maxHeartbeats 4000000 in
theorem quartic_high_pair_rows (s : ℝ) (hs : (625/256:ℝ) ≤ s) :
    (∀ j, Summable (fun k => highPairKernel 4 (1/4) s (j+2) (k+2))) ∧
      (∀ j, (∑' k, highPairKernel 4 (1/4) s (j+2) (k+2)) ≤ 3) := by
  have hs0 : 0 ≤ s := le_trans (by norm_num : (0:ℝ)≤625/256) hs
  have hi (j : ℕ) : Summable (fun k => highPairKernel 4 (1/4) s (j+2) (k+2)) :=
    Summable.of_nonneg_of_le
      (fun k => highPairKernel_nonneg 4 (1/4) s hs0 (j+2) (k+2))
      (fun k => quartic_highPairKernel_le s hs (j+2) (k+2))
      (quartic_pair_row_summable j)
  exact ⟨hi, fun j => ((hi j).tsum_le_tsum
    (fun k => quartic_highPairKernel_le s hs (j+2) (k+2))
    (quartic_pair_row_summable j)).trans (quartic_pair_row_bound j)⟩
end EHP
end
end
