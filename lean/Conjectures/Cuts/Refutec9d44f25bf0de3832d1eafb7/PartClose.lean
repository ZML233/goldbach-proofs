import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxEnd

noncomputable section
open Finset Filter
open scoped Classical

namespace Mx

private theorem closeBound {k X : ℝ} (hk : 0 < k) (hX : 0 < X) :
    10^38 * (k * Real.log 8)^2 * (2048 * (1 / 10^46) * X) < k * (k * X) := by
  have hlog : Real.log 8 ≤ 8 := by
    exact (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)).trans (by norm_num)
  have hc : 10^38 * (Real.log 8)^2 * (2048 * (1 / 10^46)) < 1 := by
    have hnonneg := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 8)
    calc
      _ ≤ 10^38 * (8 : ℝ)^2 * (2048 * (1 / 10^46)) := by gcongr
      _ < 1 := by norm_num
  calc
    _ = (10^38 * (Real.log 8)^2 * (2048 * (1 / 10^46))) * (k * (k * X)) := by ring
    _ < 1 * (k * (k * X)) := mul_lt_mul_of_pos_right hc (by positivity)
    _ = _ := one_mul _

theorem closeProof (hs : scalesGoal) (hsl : sliceGoal) (hsum : ∀ᶠ k : ℕ in atTop, ∀ u v : V → ℝ,
 (∑ i ∈ range k, ∑ j ∈ range k, slice (ax k i) (bx k j) (px k i) (qx k j) u v) ≤ allCost (8^k) u v)
 (hu : target → ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℕ in atTop, ∃ u v : V → ℝ, allCost Y u v ≤ 2048*ε*(Y:ℝ)^9600) : ¬ target := by
  intro ht
  have hp : Tendsto (fun k : ℕ => (8 : ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨k, hk, htotal, hslice, u, v, hupper⟩ :=
    ((eventually_ge_atTop 20).and (hsum.and
      ((hp.eventually hsl).and (hp.eventually (hu ht (1 / 10^46) (by positivity)))))).exists
  let Y : ℕ := 8^k
  let C := (10 : ℝ)^38 * (logN Y)^2
  have hC : 0 ≤ C := by
    unfold C
    positivity
  have hlog : logN Y = (k : ℝ) * Real.log 8 := by
    unfold logN Y
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 20) hk)
  have hY : 0 < (Y : ℝ) := Nat.cast_pos.mpr (pow_pos (by decide : 0 < (8 : ℕ)) k)
  generalize (9600 : ℕ) = n at hslice hupper
  have hfinal := closeBound hkpos (pow_pos hY n)
  rw [← hlog] at hfinal
  apply lt_irrefl ((k : ℝ) * (k * (Y : ℝ)^n))
  calc
    _ = ∑ _i ∈ range k, ∑ _j ∈ range k, (Y : ℝ)^n := by
      simp only [sum_const, card_range, nsmul_eq_mul]
    _ ≤ C * (∑ i ∈ range k, ∑ j ∈ range k,
        slice (ax k i) (bx k j) (px k i) (qx k j) u v) := by
      simp only [Finset.mul_sum]
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      exact hslice _ _ _ _ (hs hk (mem_range.mp hi) (mem_range.mp hj)) u v
    _ ≤ C * allCost Y u v := mul_le_mul_of_nonneg_left (htotal u v) hC
    _ ≤ C * (2048 * (1 / 10^46) * (Y : ℝ)^n) := mul_le_mul_of_nonneg_left hupper hC
    _ < (k : ℝ) * (k * (Y : ℝ)^n) := hfinal

end Mx
