import Mathlib

open Filter
open scoped Topology Classical

theorem Conjectures.Goldbach.BsdClosureRadcomMatrixTransportGrid : (by classical exact ∀ {ε L C U : ℝ}, 0 < ε → 1 < L → 0 < C → ∃ h : ℝ, 0 < h ∧ ∀ {n : ℕ} {m : ℝ} (F R : ℕ → ℝ → ℝ), 0 < m → n * m = 1 → (∀ j, j ≤ n → ∀ s ∈ Set.Icc 0 L, R j s ∈ Set.Icc 0 U) → (∀ j, j ≤ n → ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, s ≤ t → dist (F j s) (F j t) ≤ (t - s) * C) → (∀ j, j < n → ∀ s ∈ Set.Icc 0 L, s + h ∈ Set.Icc 0 L → dist (F j (s + m)) (F (j + 1) s) ≤ m * (C * (R j s - R j (s + h)) + ε / 8)) → dist (F 0 1) (F n 0) < ε) := by
  classical
  intro ε L C U he hL hC
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (C * U / (ε/8)))
  have hN0 := (max_lt_iff.mp hN).1
  have hN1 := (div_lt_iff₀ (by positivity : 0 < ε/8)).mp (max_lt_iff.mp hN).2
  obtain ⟨h, hh, hL', he'⟩ : ∃ h : ℝ, 0 < h ∧ 1 + N*h < L ∧ N*h*C < ε/4 := by
    have h1 : ∀ᶠ h : ℝ in 𝓝[>] 0, 1 + N*h < L :=
      (show Continuous (fun h : ℝ => 1 + N*h) by fun_prop).continuousWithinAt.eventually
        (gt_mem_nhds (by simpa))
    have h2 : ∀ᶠ h : ℝ in 𝓝[>] 0, N*h*C < ε/4 :=
      (show Continuous (fun h : ℝ => N*h*C) by fun_prop).continuousWithinAt.eventually
        (gt_mem_nhds (by simpa using (show 0 < ε/4 by positivity)))
    exact (Eventually.and (show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin)
      (h1.and h2)).exists
  refine ⟨h, hh, ?_⟩
  intro n m F R hm hnm hR hlip hstep
  let s (j i : ℕ) := 1 - j*m + i*h
  have hs {j i} (hj : j ≤ n) (hi : i ≤ N) : s j i ∈ Set.Icc 0 L := by
    constructor
    · exact add_nonneg (sub_nonneg.mpr (le_trans (by gcongr) hnm.le)) (by positivity)
    unfold s
    exact le_trans (add_le_add (sub_le_self _ (by positivity)) (by gcongr)) hL'.le
  let Y (j : ℕ) := ∑ i ∈ Finset.range N, F j (s j i)
  have hY (j : ℕ) (hj : j < n) : dist (Y j) (Y (j+1)) ≤ m * (N * (ε/4)) := by
    let r (i : ℕ) := R j (s (j+1) i)
    have hb : r 0 - r N ≤ U :=
      sub_le_self _ (hR j hj.le _ (hs hj le_rfl)).1 |>.trans
        (hR j hj.le _ (hs hj (Nat.zero_le _))).2
    calc
      _ ≤ ∑ i ∈ Finset.range N, dist (F j (s j i)) (F (j+1) (s (j+1) i)) :=
        dist_sum_sum_le ..
      _ ≤ ∑ i ∈ Finset.range N, m * (C * (r i - r (i+1)) + ε/8) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi := Finset.mem_range.mp hi
        have e : s (j+1) (i+1) = s (j+1) i + h := by unfold s; push_cast; ring
        unfold r
        rw [e, show s j i = s (j+1) i + m by unfold s; push_cast; ring]
        exact hstep j hj _ (hs hj hi.le) (e ▸ hs hj hi)
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_range_sub', Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_left _ hm.le
        linarith only [hN1, mul_le_mul_of_nonneg_left hb hC.le]
  have htotal : dist (Y 0) (Y n) ≤ N * (ε/4) := by
    apply (dist_le_range_sum_dist Y n).trans
    apply (Finset.sum_le_sum (fun j hj => hY j (Finset.mem_range.mp hj))).trans
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hnm, one_mul]
  have hend (j) (hj : j ≤ n) : dist (N * F j (s j 0)) (Y j) ≤ N * (ε/4) := by
    rw [show (N : ℝ) * F j (s j 0) = ∑ _i ∈ Finset.range N, F j (s j 0) by simp]
    apply (dist_sum_sum_le ..).trans
    rw [show (N : ℝ) * (ε/4) = ∑ _i ∈ Finset.range N, (ε/4) by simp]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi := (Finset.mem_range.mp hi).le
    have hs' : s j 0 ≤ s j i := by unfold s; gcongr; exact Nat.zero_le _
    apply (hlip j hj _ (hs hj (Nat.zero_le _)) _ (hs hj hi) hs').trans
    rw [show s j i - s j 0 = i*h by simp [s]]
    exact le_trans (by gcongr) he'.le
  rw [← show s 0 0 = 1 by simp [s]]
  conv => lhs; arg 2; rw [← show s n 0 = 0 by simp [s, hnm]]
  apply (mul_lt_mul_iff_right₀ hN0).mp
  rw [Real.dist_eq, ← abs_of_pos hN0, ← abs_mul, abs_of_pos hN0, mul_sub, ← Real.dist_eq]
  apply lt_of_le_of_lt (dist_triangle4 _ (Y 0) (Y n) _)
  rw [dist_comm (Y n)]
  linarith only [hend 0 (Nat.zero_le _), hend n le_rfl, htotal, mul_pos hN0 he]
