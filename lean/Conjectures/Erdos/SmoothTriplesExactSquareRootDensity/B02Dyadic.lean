import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.B01Mean

/-
SPDX-License-Identifier: Apache-2.0
A doubling-interval criterion for ordinary density.
-/

open Filter Finset Topology
noncomputable section
namespace TripleDensity

/-- A bounded function with a vanishing first-order dyadic difference
tends to zero. At any fixed depth only finitely many errors enter. -/
theorem contraction {f : ℝ → ℝ} {B : ℝ}
    (hb : ∀ᶠ X : ℝ in atTop, |f X| ≤ B)
    (hf : Tendsto (fun X => f X - f (X/2)/2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hdiff : ∀ᶠ X : ℝ in atTop, |f X - f (X/2)/2| < ε/4 := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hf (ε/4) (by positivity)
  have iter (k : ℕ) : ∀ᶠ X : ℝ in atTop, |f X| ≤ ε/2 + (1/2:ℝ)^k * B := by
    induction k with
    | zero =>
      filter_upwards [hb] with X hx
      rw [pow_zero]
      linarith
    | succ k ih =>
      have ht : Tendsto (fun X : ℝ => X/2) atTop atTop :=
        tendsto_id.atTop_div_const (by norm_num)
      filter_upwards [hdiff, ht.eventually ih] with X hd h
      calc
        _ ≤ |f X - f (X/2)/2| + |f (X/2)/2| := by
          simpa only [sub_add_cancel] using abs_add_le (f X - f (X/2)/2) (f (X/2)/2)
        _ ≤ _ := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), pow_succ]; linarith
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const B
  rw [zero_mul] at ht
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds (show (0:ℝ) < ε / 2 by positivity))).exists
  filter_upwards [iter k] with X hx
  rw [Real.dist_eq, sub_zero]
  linarith

def band (X : ℝ) := Ioc ⌊X/2⌋₊ ⌊X⌋₊

def block (X : ℝ) : ℤ :=
  ∑ n ∈ band X, x X n * x X (n-1) * x X (n-2)

lemma initial (m : ℕ) : Icc 1 m = Ioc 0 m := by
  ext n
  rw [mem_Icc, mem_Ioc]
  omega

lemma split_count {X : ℝ} (hX : 0 < X) :
    tripleSum X (X/2) + block X = tripleSum X X := by
  unfold tripleSum block band
  rw [initial, initial]
  exact sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_mono (show X/2 ≤ X by linarith))

theorem density_of_band {c : ℝ}
    (h : Tendsto (fun X : ℝ => (block X : ℝ)/X) atTop (𝓝 (c/2))) :
    Tendsto Q atTop (𝓝 c) := by
  have hb : ∀ᶠ X : ℝ in atTop, |Q X - c| ≤ 1 + |c| := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
    obtain ⟨hl,hu⟩ := Q_bounds hx
    exact (abs_sub _ _).trans (add_le_add (by rwa [abs_of_nonneg hl]) le_rfl)
  have ht : Tendsto (fun X => (Q X - c) - (Q (X/2) - c)/2) atTop (𝓝 0) := by
    have H := (h.add half_error).sub_const (c/2)
    rw [add_zero, sub_self] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
    dsimp [Q]
    rw [← split_count hx, Int.cast_add]
    ring
  have hi := (contraction (f := fun X => Q X - c) hb ht).add_const c
  simpa using hi

end TripleDensity
end
