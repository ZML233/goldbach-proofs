import Mathlib
import Conjectures.TriangleLogSaving.X05.Tents
import Conjectures.TriangleLogSaving.X05.Queue
import Conjectures.TriangleLogSaving.X05.MacroBase


-- SPDX-License-Identifier: Apache-2.0

noncomputable section

namespace X05TentRealize

open Finset X05Tents X05Queue X05Macro
open scoped Classical

/-! ### 1. Converting `E05` into `errSq` and Checking Tent Positions -/

/-- From `E05 B₀ (N05 n) (a05 (N05 n) (m05 n) A₀)`, recover `errSq` for `A₀` at all scales `1 ≤ m ≤ N`. -/
lemma errSq_of_E05 {n m : ℕ} {B₀ : ℝ} {A₀ : Finset ℕ}
    (hn : 10 ≤ n) (hB0 : 0 ≤ B₀) (hm1 : 1 ≤ m) (hmN : m ≤ N05 n)
    (hA0_sub : A₀ ⊆ Icc 1 (N05 n)) (hA0_card : A₀.card = m05 n)
    (hE05 : E05 B₀ (N05 n) (a05 (N05 n) (m05 n) A₀)) :
    errSq (uBool A₀) ((m05 n : ℝ) / (N05 n : ℝ)) (N05 n) m ≤ B₀ * (m : ℝ) * (N05 n : ℝ) := by
  obtain ⟨_, hm_hi, hmpos⟩ := m05_bounds hn
  have hLpos := L05_pos hn
  have hNpos : (0 : ℝ) < (N05 n : ℝ) := by exact_mod_cast N05_pos n
  have hm0pos : (0 : ℝ) < (m05 n : ℝ) := by exact_mod_cast hmpos
  have hNm_pos : 0 < (N05 n : ℝ) / (m05 n : ℝ) := div_pos hNpos hm0pos
  have hE := hE05 m (mem_Icc.mpr ⟨hm1, hmN⟩)
  have hsub : Icc m (N05 n) ⊆ Icc 1 (N05 n + m) := Icc_subset_Icc hm1 (by omega)
  have hterm : ∀ x ∈ Icc m (N05 n),
      (((N05 n : ℝ) / (m05 n : ℝ)) ^ 2) *
        ((((Ioc (x - m) x).filter (fun i => uBool A₀ i = true)).card : ℝ) -
          ((m05 n : ℝ) / (N05 n : ℝ)) * (m : ℝ)) ^ 2 =
      (∑ j ∈ range m, if x - j ∈ Icc 1 (N05 n) then a05 (N05 n) (m05 n) A₀ (x - j) else 0) ^ 2 := by
    intro x hx
    have hxm : m ≤ x := (mem_Icc.mp hx).1
    have hxN : x ≤ N05 n := (mem_Icc.mp hx).2
    rw [window_eq_D, D_a05_eq_prefix_diff hmpos hA0_sub hA0_card, ← mul_pow]
    congr 1; congr 1
    rw [min_eq_left hxN, min_eq_left (by omega : x - m ≤ N05 n), card_filter_uBool]
    have hpart : A₀ ∩ Icc 1 x = (A₀ ∩ Icc 1 (x - m)) ∪ (A₀ ∩ Ioc (x - m) x) := by
      ext i; simp only [mem_union, mem_inter, mem_Icc, mem_Ioc]
      constructor
      · intro ⟨hiA, hi1, hi2⟩
        by_cases hle : i ≤ x - m
        · exact Or.inl ⟨hiA, hi1, hle⟩
        · exact Or.inr ⟨hiA, by omega, hi2⟩
      · rintro (⟨hiA, hi1, hi2⟩ | ⟨hiA, _, hi2⟩)
        · exact ⟨hiA, hi1, by omega⟩
        · exact ⟨hiA, (mem_Icc.mp (hA0_sub hiA)).1, hi2⟩
    have hdisj : Disjoint (A₀ ∩ Icc 1 (x - m)) (A₀ ∩ Ioc (x - m) x) := by
      rw [disjoint_left]; intro i h1 h2; simp only [mem_inter, mem_Icc, mem_Ioc] at h1 h2; omega
    have hc : ((A₀ ∩ Ioc (x - m) x).card : ℝ) =
        ((A₀ ∩ Icc 1 x).card : ℝ) - ((A₀ ∩ Icc 1 (x - m)).card : ℝ) := by
      have := card_union_of_disjoint hdisj; rw [← hpart] at this
      have hcast : ((A₀ ∩ Icc 1 x).card : ℝ) =
          ((A₀ ∩ Icc 1 (x - m)).card : ℝ) + ((A₀ ∩ Ioc (x - m) x).card : ℝ) := by exact_mod_cast this
      linarith
    dsimp only
    rw [hc, Nat.cast_sub hxm]; ring
  have hmul_le : ((N05 n : ℝ) / (m05 n : ℝ)) ^ 2 * errSq (uBool A₀) ((m05 n : ℝ) / (N05 n : ℝ)) (N05 n) m ≤
      B₀ * (m : ℝ) * (N05 n : ℝ) * (Real.log (2 * (N05 n : ℝ) / (m : ℝ))) ^ 2 := by
    unfold errSq
    rw [mul_sum]
    calc
      _ = ∑ x ∈ Icc m (N05 n),
          (∑ j ∈ range m, if x - j ∈ Icc 1 (N05 n) then a05 (N05 n) (m05 n) A₀ (x - j) else 0) ^ 2 :=
            sum_congr rfl hterm
      _ ≤ ∑ x ∈ Icc 1 (N05 n + m),
          (∑ j ∈ range m, if x - j ∈ Icc 1 (N05 n) then a05 (N05 n) (m05 n) A₀ (x - j) else 0) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ ≤ B₀ * (m : ℝ) * (N05 n : ℝ) * (Real.log (2 * (N05 n : ℝ) / (m : ℝ))) ^ 2 := hE
  have hlog_le : Real.log (2 * (N05 n : ℝ) / (m : ℝ)) ≤ 2 * L05 n := by
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hdiv : 2 * (N05 n : ℝ) / (m : ℝ) ≤ 2 * (N05 n : ℝ) := div_le_self (by positivity) hmR
    have h1 := Real.log_le_log (by positivity) hdiv
    rw [Real.log_mul (by norm_num) hNpos.ne'] at h1
    have h2 : Real.log 2 ≤ L05 n := by
      have hlo := (L05_bounds hn).1
      have hn' : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlt := Real.log_two_lt_d9
      linarith
    unfold L05 at h2 ⊢; linarith
  have hlog_nn : 0 ≤ Real.log (2 * (N05 n : ℝ) / (m : ℝ)) := by
    have := log_ratio_large_h hm1 hmN; linarith
  have hNm_lo : 3 * L05 n ≤ (N05 n : ℝ) / (m05 n : ℝ) := (N_div_m05_bounds hn).1
  have hratio : (Real.log (2 * (N05 n : ℝ) / (m : ℝ))) ^ 2 ≤ ((N05 n : ℝ) / (m05 n : ℝ)) ^ 2 := by
    have h1 : Real.log (2 * (N05 n : ℝ) / (m : ℝ)) ≤ (N05 n : ℝ) / (m05 n : ℝ) := by linarith
    exact pow_le_pow_left₀ hlog_nn h1 2
  have hsq_pos : 0 < ((N05 n : ℝ) / (m05 n : ℝ)) ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hsq_pos
  calc
    ((N05 n : ℝ) / (m05 n : ℝ)) ^ 2 * errSq (uBool A₀) ((m05 n : ℝ) / (N05 n : ℝ)) (N05 n) m
      ≤ B₀ * (m : ℝ) * (N05 n : ℝ) * (Real.log (2 * (N05 n : ℝ) / (m : ℝ))) ^ 2 := hmul_le
    _ ≤ B₀ * (m : ℝ) * (N05 n : ℝ) * ((N05 n : ℝ) / (m05 n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = ((N05 n : ℝ) / (m05 n : ℝ)) ^ 2 * (B₀ * (m : ℝ) * (N05 n : ℝ)) := by ring

/-- Every tent of `tents05 n s₀` for `s₀ ∈ Icc (2^(17*n)) (2^(18*n))` lies strictly inside the
forward half of block `0` or block `2^n - 1`, at distance `≥ 2^(17*n)` from the block's left edge
and at least `2^(16*n + 1)` before the block's right edge. -/
lemma tents05_in_fwd_half {n s₀ : ℕ} (hn : 20 ≤ n)
    (hs₀_lo : 2 ^ (17 * n) ≤ s₀) (hs₀_hi : s₀ ≤ 2 ^ (18 * n))
    {b : TH.Addr} (hb : b ∈ allAddr05 n) :
    let p := tents05 n s₀ b
    let blk := if b.2 then 2 ^ n - 1 else 0
    blk < 2 ^ n ∧
    blk * w05 n + 2 ^ (17 * n) ≤ p.c - p.w ∧
    p.c + p.w ≤ (blk + 1) * w05 n - 2 ^ (16 * n + 1) ∧
    p.w < 2 ^ (16 * n) ∧
    2 ^ (17 * n) ≤ p.c - p.w ∧
    p.c + p.w ≤ N05 n := by
  intro p blk
  have hn10 : 10 ≤ n := by omega
  have hslot : b.1 ∈ slots05 n := (mem_product.mp hb).1
  have hi : b.1.1 < n := mem_range.mp (mem_sigma.mp hslot).1
  have hj : b.1.2 < rep n b.1.1 := mem_range.mp (mem_sigma.mp hslot).2
  have hw_lt : wid n b.1.1 < 2 ^ (16 * n) := by
    unfold wid; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hpos_lo : 4 * wid n b.1.1 ≤ pos0 n b.1 := by unfold pos0; omega
  have hpos_hi : pos0 n b.1 + 4 * wid n b.1.1 ≤ 2 ^ (18 * n) := by
    have h1 : (b.1.2 + 1) * wid n b.1.1 ≤ per n := by
      rw [← per_eq hi]; exact Nat.mul_le_mul_right _ hj
    have h2 : (b.1.1 + 1) * per n ≤ n * per n := Nat.mul_le_mul_right _ hi
    have h3 : 8 * n * per n ≤ 2 ^ (18 * n) := span_le_half_w hn10
    unfold pos0
    calc
      8 * (b.1.1 * per n + b.1.2 * wid n b.1.1) + 4 * wid n b.1.1 + 4 * wid n b.1.1
        = 8 * (b.1.1 * per n + (b.1.2 + 1) * wid n b.1.1) := by ring
      _ ≤ 8 * (b.1.1 * per n + per n) := Nat.mul_le_mul_left 8 (Nat.add_le_add_left h1 _)
      _ = 8 * ((b.1.1 + 1) * per n) := by ring
      _ ≤ 8 * (n * per n) := Nat.mul_le_mul_left 8 h2
      _ = 8 * n * per n := by ring
      _ ≤ 2 ^ (18 * n) := h3
  have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
  have hN_eq : 2 ^ n * w05 n = N05 n := N05_eq_mul_w05 n
  have h16_17 : 2 ^ (16 * n + 1) ≤ 2 ^ (17 * n) := Nat.pow_le_pow_right (by decide) (by omega)
  have h17_18 : 2 ^ (17 * n) ≤ 2 ^ (18 * n) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3_18_w : 3 * 2 ^ (18 * n) ≤ w05 n := by
    unfold w05
    have : 4 * 2 ^ (18 * n) ≤ 2 ^ (19 * n) := by
      rw [show 4 = 2 ^ 2 by norm_num, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h16_0 : 0 ≤ 2 ^ (16 * n) := Nat.zero_le _
  have h17_0 : 0 ≤ 2 ^ (17 * n) := Nat.zero_le _
  cases hbf : b.2
  · have hp : p = ⟨s₀ + pos0 n b.1, wid n b.1.1, amp05 n b.1.1⟩ := by
      simp [p, tents05, hbf, posShift]
    have hblk0 : blk = 0 := by simp [blk, hbf]
    rw [hp, hblk0]; dsimp only
    simp only [zero_mul, zero_add, one_mul]
    have hw_le_N : w05 n ≤ N05 n := by rw [← hN_eq]; exact Nat.le_mul_of_pos_left _ h2n_pos
    exact ⟨by omega, by omega, by omega, hw_lt, by omega, by omega⟩
  · have hp : p = ⟨N05 n - (s₀ + pos0 n b.1) + wid n b.1.1, wid n b.1.1, amp05 n b.1.1⟩ := by
      simp [p, tents05, hbf, posShift]
    have hblk1 : blk = 2 ^ n - 1 := by simp [blk, hbf]
    have hend : (2 ^ n - 1 + 1) * w05 n = N05 n := by rw [Nat.sub_add_cancel h2n_pos, hN_eq]
    have hstart : (2 ^ n - 1) * w05 n + w05 n = N05 n := by
      rw [← hN_eq, Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h2n_pos)]
    rw [hp, hblk1, hend]; dsimp only
    exact ⟨by omega, by omega, by omega, hw_lt, by omega, by omega⟩

/-- Total support size of all tents in `allAddr05 n` is `4 * n * 2^(17*n)`. -/
lemma sum_tents05_width (n s₀ : ℕ) :
    (∑ b ∈ allAddr05 n, 2 * ((tents05 n s₀ b).w : ℝ)) = 4 * (n : ℝ) * (2 : ℝ) ^ (17 * n) := by
  have h1 : (∑ b ∈ allAddr05 n, 2 * ((tents05 n s₀ b).w : ℝ)) =
      ∑ i ∈ range n, 2 * (rep n i : ℝ) * (2 * (wid n i : ℝ)) := by
    exact addr05_sum n (fun i => 2 * (wid n i : ℝ))
  rw [h1]
  have h2 : ∀ i ∈ range n, 2 * (rep n i : ℝ) * (2 * (wid n i : ℝ)) = 4 * (2 : ℝ) ^ (17 * n) := by
    intro i hi
    have hp : (rep n i : ℝ) * (wid n i : ℝ) = (per n : ℝ) := by exact_mod_cast per_eq (mem_range.mp hi)
    have hper : (per n : ℝ) = (2 : ℝ) ^ (17 * n) := by unfold per; push_cast; rfl
    calc
      2 * (rep n i : ℝ) * (2 * (wid n i : ℝ)) = 4 * ((rep n i : ℝ) * (wid n i : ℝ)) := by ring
      _ = 4 * (2 : ℝ) ^ (17 * n) := by rw [hp, hper]
  rw [sum_congr rfl h2, sum_const, card_range, nsmul_eq_mul]; ring

/-! ### 2. Demand Rate Bounds and Pigeonhole Shift Selection -/

def dMax05 (n : ℕ) : ℝ := 1 / (32 * (2 : ℝ) ^ (6 * n))
def r0Tent (n : ℕ) : ℕ := 16 * 2 ^ (6 * n)

lemma tent_demand_le_dMax {n : ℕ} (hn : 20 ≤ n) (i : ℕ) :
    ((m05 n : ℝ) / (N05 n : ℝ)) * amp05 n i ≤ dMax05 n := by
  have hn10 : 10 ≤ n := by omega
  have hLpos := L05_pos hn10
  have hNpos : (0 : ℝ) < (N05 n : ℝ) := by exact_mod_cast N05_pos n
  have hm_hi := (m05_bounds hn10).2.1
  have hdens : (m05 n : ℝ) / (N05 n : ℝ) ≤ 1 / (3 * L05 n) := by
    rw [div_le_div_iff₀ hNpos (by positivity)]
    have := (le_div_iff₀ (by positivity : 0 < 3 * L05 n)).mp hm_hi
    linarith
  have h3L : 32 * (n : ℝ) ≤ 3 * L05 n := by
    rw [L05_eq]
    have hlog2 : (3 / 5 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hdens2 : (m05 n : ℝ) / (N05 n : ℝ) ≤ 1 / (32 * (n : ℝ)) :=
    hdens.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) h3L)
  have hamp := amp05_le n i
  calc
    ((m05 n : ℝ) / (N05 n : ℝ)) * amp05 n i
      ≤ (1 / (32 * (n : ℝ))) * ((n : ℝ) / (2 : ℝ) ^ (6 * n)) :=
          mul_le_mul hdens2 hamp (amp05_nonneg n i) (by positivity)
    _ = 1 / (32 * (2 : ℝ) ^ (6 * n)) := by field_simp [hnpos.ne']

lemma r0Tent_mul_dMax (n : ℕ) : (r0Tent n : ℝ) * dMax05 n = 1 / 2 := by
  unfold r0Tent dMax05; push_cast
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (6 * n) := by positivity
  field_simp [hpos.ne']; ring

lemma dMax_tiny {n : ℕ} (hn : 20 ≤ n) :
    (9 / 8 : ℝ) * dMax05 n ≤ (1 / 10 : ℝ) / L05 n := by
  have hn10 : 10 ≤ n := by omega
  have hLpos := L05_pos hn10
  have hLhi := (L05_bounds hn10).2
  have hpow : 400 * n ≤ 2 ^ (6 * n) := by
    have h1 : 8 * n ≤ 2 ^ n := eight_mul_le_pow hn10
    have h2 : 50 ≤ 2 ^ (5 * n) := Nat.le_trans (by decide : 50 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega))
    calc
      400 * n = 50 * (8 * n) := by ring
      _ ≤ 2 ^ (5 * n) * 2 ^ n := Nat.mul_le_mul h2 h1
      _ = 2 ^ (6 * n) := by rw [← pow_add]; congr 1; omega
  have hpowR : (20 : ℝ) * L05 n ≤ (2 : ℝ) ^ (6 * n) := by
    have hcast : (400 : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ (6 * n) := by exact_mod_cast hpow
    linarith
  unfold dMax05
  rw [mul_one_div, div_le_div_iff₀ (by positivity) hLpos]
  linarith

private lemma sum_exc_ind_bound {n r_max K : ℕ} {μ C : ℝ} {U : Finset ℕ}
    (hn : 20 ≤ n) (hC : 0 ≤ C)
    (hdiff : (1 / 10 : ℝ) / L05 n ≤ μ - (9 / 8 : ℝ) * dMax05 n)
    (hl2U : ∀ m : ℕ, 1 ≤ m → m ≤ 4 * r_max → errSq (uBool U) μ (N05 n) m ≤ C * (m : ℝ) * (N05 n : ℝ)) :
    (∑ x ∈ Icc 1 (N05 n), ∑ k ∈ range (K + 1),
      if gSeq (r0Tent n) k ≤ min x (4 * r_max) ∧ 0 < exc (uBool U) (dMax05 n) (r0Tent n) k x then (1 : ℝ) else 0) ≤
    1700 * C * (L05 n) ^ 2 * (N05 n : ℝ) / (r0Tent n : ℝ) := by
  have hn10 : 10 ≤ n := by omega
  have hLpos := L05_pos hn10
  have hr0_16 : 16 ≤ r0Tent n := by unfold r0Tent; exact Nat.le_mul_of_pos_right 16 (by positivity)
  have hd_pos : 0 < dMax05 n := by unfold dMax05; positivity
  have hgapU : (9 / 8 : ℝ) * dMax05 n < μ := by
    have : 0 < (1 / 10 : ℝ) / L05 n := by positivity
    linarith
  rw [sum_comm]
  have hper_k : ∀ k ∈ range (K + 1),
      (∑ x ∈ Icc 1 (N05 n),
        if gSeq (r0Tent n) k ≤ min x (4 * r_max) ∧ 0 < exc (uBool U) (dMax05 n) (r0Tent n) k x then (1 : ℝ) else 0) ≤
      (100 * (L05 n) ^ 2) * (if gSeq (r0Tent n) k ≤ 4 * r_max then
        errSq (uBool U) μ (N05 n) (gSeq (r0Tent n) k) / (gSeq (r0Tent n) k : ℝ) ^ 2 else 0) := by
    intro k _
    split_ifs with hk
    · have hsub : (Icc 1 (N05 n)).filter (fun x => gSeq (r0Tent n) k ≤ x) ⊆ Icc (gSeq (r0Tent n) k) (N05 n) := by
        intro x hx; simp only [mem_filter, mem_Icc] at hx ⊢; omega
      have h1 : (∑ x ∈ Icc 1 (N05 n),
          if gSeq (r0Tent n) k ≤ min x (4 * r_max) ∧ 0 < exc (uBool U) (dMax05 n) (r0Tent n) k x then (1 : ℝ) else 0) ≤
          ∑ x ∈ Icc (gSeq (r0Tent n) k) (N05 n), if 0 < exc (uBool U) (dMax05 n) (r0Tent n) k x then (1 : ℝ) else 0 := by
        calc
          _ = ∑ x ∈ (Icc 1 (N05 n)).filter (fun x => gSeq (r0Tent n) k ≤ x),
                if 0 < exc (uBool U) (dMax05 n) (r0Tent n) k x then (1 : ℝ) else 0 := by
                  rw [sum_filter]; refine sum_congr rfl fun x _ => ?_
                  have hiff : (gSeq (r0Tent n) k ≤ min x (4 * r_max) ∧ 0 < exc (uBool U) (dMax05 n) (r0Tent n) k x) ↔
                      (gSeq (r0Tent n) k ≤ x ∧ 0 < exc (uBool U) (dMax05 n) (r0Tent n) k x) := by
                    constructor
                    · intro h; exact ⟨le_trans h.1 (min_le_left _ _), h.2⟩
                    · intro h; exact ⟨le_min h.1 hk, h.2⟩
                  simp only [hiff]; split_ifs <;> tauto
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> norm_num
      have h2 := h1.trans (sum_exc_pos_le_err (sup := uBool U) (W := N05 n) hr0_16 hd_pos hgapU)
      have hsq_diff : ((1 / 10 : ℝ) / L05 n) ^ 2 ≤ (μ - (9 / 8 : ℝ) * dMax05 n) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdiff 2
      have hrk_pos : (0 : ℝ) < (gSeq (r0Tent n) k : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by decide : 0 < 16) (le_trans hr0_16 (gSeq_ge_r0 k))
      have hden_le : ((1 / 10 : ℝ) / L05 n) ^ 2 * (gSeq (r0Tent n) k : ℝ) ^ 2 ≤
          (μ - (9 / 8 : ℝ) * dMax05 n) ^ 2 * (gSeq (r0Tent n) k : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hsq_diff (sq_nonneg _)
      refine h2.trans ((div_le_div_of_nonneg_left (errSq_nonneg ..) (by positivity) hden_le).trans_eq ?_)
      field_simp [hLpos.ne', hrk_pos.ne']; ring
    · rw [mul_zero]
      refine (sum_eq_zero fun x _ => ?_).le
      split_ifs with hc
      · exact False.elim (hk (le_trans hc.1 (min_le_right _ _)))
      · rfl
  have hsum1 := (sum_le_sum hper_k).trans_eq (mul_sum _ _ _).symm
  have hcol := sum_gSeq_inv_sq_all_le_of_linear
    (f := fun m => errSq (uBool U) μ (N05 n) m) (A := C * (N05 n : ℝ))
    (r₀ := r0Tent n) (r_max := 4 * r_max) (K := K) hr0_16 (by positivity)
    (fun m hm1 hm2 => (hl2U m hm1 hm2).trans_eq (by ring))
  calc
    _ ≤ (100 * (L05 n) ^ 2) * (17 * (C * (N05 n : ℝ)) / (r0Tent n : ℝ)) :=
        hsum1.trans (mul_le_mul_of_nonneg_left hcol (by positivity))
    _ = 1700 * C * (L05 n) ^ 2 * (N05 n : ℝ) / (r0Tent n : ℝ) := by ring

/-- Pigeonhole selection of shift `s₀ ∈ Icc (2^(17*n)) (2^(18*n))` at which EVERY tent endpoint
(`p.c` and `p.c + p.w`) has zero dyadic excess for BOTH `P_odd` and `A₀` at rate `dMax05 n`. -/
lemma pick_good_shift {n r_max K : ℕ} {μ_odd C_U B₀ : ℝ} {A₀ P_odd : Finset ℕ}
    (hn : 20 ≤ n) (hCU : 1 ≤ C_U) (hB0 : 1 ≤ B₀)
    (hrm_17 : 4 * r_max ≤ 2 ^ (17 * n))
    (_hK : 4 * r_max < gSeq (r0Tent n) (K + 1))
    (hn_large : 10 ^ 12 * (C_U + B₀) * (n : ℝ) ^ 4 ≤ (2 : ℝ) ^ n)
    (hA0_sub : A₀ ⊆ Icc 1 (N05 n)) (hA0_card : A₀.card = m05 n)
    (hA0_E05 : E05 B₀ (N05 n) (a05 (N05 n) (m05 n) A₀))
    (hμ_odd : (1 / 5 : ℝ) / L05 n ≤ μ_odd)
    (hPodd_l2 : ∀ m : ℕ, 1 ≤ m → m ≤ 4 * r_max →
      errSq (uBool P_odd) μ_odd (N05 n) m ≤ C_U * (m : ℝ) * (N05 n : ℝ)) :
    ∃ s₀ ∈ Icc (2 ^ (17 * n)) (2 ^ (18 * n)),
      ∀ b ∈ allAddr05 n, ∀ k ∈ range (K + 1), gSeq (r0Tent n) k ≤ 4 * r_max →
        exc (uBool P_odd) (dMax05 n) (r0Tent n) k (tents05 n s₀ b).c = 0 ∧
        exc (uBool P_odd) (dMax05 n) (r0Tent n) k ((tents05 n s₀ b).c + (tents05 n s₀ b).w) = 0 ∧
        exc (uBool A₀) (dMax05 n) (r0Tent n) k (tents05 n s₀ b).c = 0 ∧
        exc (uBool A₀) (dMax05 n) (r0Tent n) k ((tents05 n s₀ b).c + (tents05 n s₀ b).w) = 0 := by
  have hn10 : 10 ≤ n := by omega
  have hLpos := L05_pos hn10
  have hLhi := (L05_bounds hn10).2
  have htiny := dMax_tiny hn
  have h15 : (1 / 5 : ℝ) / L05 n = 2 * ((1 / 10 : ℝ) / L05 n) := by ring
  set μ₀ : ℝ := (m05 n : ℝ) / (N05 n : ℝ)
  have hμ₀_lo : (1 / 5 : ℝ) / L05 n ≤ μ₀ := by
    have hlo := (m05_bounds hn10).1
    have hNpos : (0 : ℝ) < (N05 n : ℝ) := by exact_mod_cast N05_pos n
    have h1 : (1 / 4 : ℝ) / L05 n ≤ μ₀ := by
      dsimp only [μ₀]; rw [div_le_div_iff₀ hLpos hNpos]
      have := (div_le_iff₀ (by positivity : 0 < 4 * L05 n)).mp hlo
      linarith
    have h2 : (1 / 5 : ℝ) / L05 n ≤ (1 / 4 : ℝ) / L05 n :=
      div_le_div_of_nonneg_right (by norm_num) hLpos.le
    linarith
  have hdiff_odd : (1 / 10 : ℝ) / L05 n ≤ μ_odd - (9 / 8 : ℝ) * dMax05 n := by linarith
  have hdiff_A0 : (1 / 10 : ℝ) / L05 n ≤ μ₀ - (9 / 8 : ℝ) * dMax05 n := by linarith
  have hA0_l2 : ∀ m : ℕ, 1 ≤ m → m ≤ 4 * r_max →
      errSq (uBool A₀) μ₀ (N05 n) m ≤ B₀ * (m : ℝ) * (N05 n : ℝ) := by
    intro m hm1 hm2
    by_cases hmN : m ≤ N05 n
    · exact errSq_of_E05 hn10 (by linarith) hm1 hmN hA0_sub hA0_card hA0_E05
    · push Not at hmN; unfold errSq; rw [Icc_eq_empty (by omega), sum_empty]; positivity
  let bad : ℕ → ℝ := fun x =>
    (∑ k ∈ range (K + 1), if gSeq (r0Tent n) k ≤ min x (4 * r_max) ∧ 0 < exc (uBool P_odd) (dMax05 n) (r0Tent n) k x then (1 : ℝ) else 0) +
    (∑ k ∈ range (K + 1), if gSeq (r0Tent n) k ≤ min x (4 * r_max) ∧ 0 < exc (uBool A₀) (dMax05 n) (r0Tent n) k x then (1 : ℝ) else 0)
  have hbad_nn : ∀ x, 0 ≤ bad x := fun x => add_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  have hbad_sum : (∑ x ∈ Icc 1 (N05 n), bad x) ≤
      50000 * (C_U + B₀) * (n : ℝ) ^ 2 * (2 : ℝ) ^ (14 * n) := by
    dsimp only [bad]; rw [sum_add_distrib]
    have h1 := sum_exc_ind_bound (K := K) hn (by linarith) hdiff_odd hPodd_l2
    have h2 := sum_exc_ind_bound (K := K) hn (by linarith) hdiff_A0 hA0_l2
    have hNr0 : (N05 n : ℝ) / (r0Tent n : ℝ) = (2 : ℝ) ^ (14 * n) / 16 := by
      unfold N05 r0Tent; push_cast
      have hpow : (2 : ℝ) ^ (20 * n) = (2 : ℝ) ^ (14 * n) * (2 : ℝ) ^ (6 * n) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]; field_simp
    have hLsq : (L05 n) ^ 2 ≤ 400 * (n : ℝ) ^ 2 := by nlinarith
    have hcomb : 1700 * C_U * (L05 n) ^ 2 * (N05 n : ℝ) / (r0Tent n : ℝ) +
        1700 * B₀ * (L05 n) ^ 2 * (N05 n : ℝ) / (r0Tent n : ℝ) =
        (1700 / 16 : ℝ) * (C_U + B₀) * (L05 n) ^ 2 * (2 : ℝ) ^ (14 * n) := by
      have heq1 : 1700 * C_U * (L05 n) ^ 2 * (N05 n : ℝ) / (r0Tent n : ℝ) =
          1700 * C_U * (L05 n) ^ 2 * ((N05 n : ℝ) / (r0Tent n : ℝ)) := by ring
      have heq2 : 1700 * B₀ * (L05 n) ^ 2 * (N05 n : ℝ) / (r0Tent n : ℝ) =
          1700 * B₀ * (L05 n) ^ 2 * ((N05 n : ℝ) / (r0Tent n : ℝ)) := by ring
      rw [heq1, heq2, hNr0]; ring
    have hstep : (1700 / 16 : ℝ) * (C_U + B₀) * (L05 n) ^ 2 * (2 : ℝ) ^ (14 * n) ≤
        50000 * (C_U + B₀) * (n : ℝ) ^ 2 * (2 : ℝ) ^ (14 * n) := by
      have hnn : 0 ≤ (C_U + B₀) * (2 : ℝ) ^ (14 * n) := by positivity
      have h400 : (1700 / 16 : ℝ) * 400 ≤ 50000 := by norm_num
      have h1' : (1700 / 16 : ℝ) * (L05 n) ^ 2 ≤ 50000 * (n : ℝ) ^ 2 := by nlinarith
      have h2' := mul_le_mul_of_nonneg_right h1' hnn
      linarith
    linarith
  set S₀ := Icc (2 ^ (17 * n)) (2 ^ (18 * n))
  have hS0_card : 2 ^ (17 * n) ≤ S₀.card := by
    rw [Nat.card_Icc]
    have h2 : 2 * 2 ^ (17 * n) ≤ 2 ^ (18 * n) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hS0_ne : S₀.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) hS0_card)
  let totBad : ℕ → ℝ := fun s₀ =>
    ∑ b ∈ allAddr05 n, (bad (tents05 n s₀ b).c + bad ((tents05 n s₀ b).c + (tents05 n s₀ b).w))
  have hlt_2n : 400000 * (C_U + B₀) * (n : ℝ) ^ 2 < (2 : ℝ) ^ n := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn24 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
      have : (n : ℝ) ^ 2 * 1 ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      linarith
    have hpos : 0 < (C_U + B₀) * (n : ℝ) ^ 2 := mul_pos (by linarith) (by positivity)
    have hmul : (C_U + B₀) * (n : ℝ) ^ 2 ≤ (C_U + B₀) * (n : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_left hn24 (by linarith)
    linarith
  have htot_sum : (∑ s₀ ∈ S₀, totBad s₀) < (S₀.card : ℝ) := by
    dsimp only [totBad]
    rw [sum_comm]
    have hper_b : ∀ b ∈ allAddr05 n,
        (∑ s₀ ∈ S₀, (bad (tents05 n s₀ b).c + bad ((tents05 n s₀ b).c + (tents05 n s₀ b).w))) ≤
        2 * ∑ x ∈ Icc 1 (N05 n), bad x := by
      intro b hb
      rw [sum_add_distrib]
      have hbd_in : ∀ s₀ ∈ S₀, (tents05 n s₀ b).c ∈ Icc 1 (N05 n) ∧
          (tents05 n s₀ b).c + (tents05 n s₀ b).w ∈ Icc 1 (N05 n) := by
        intro s₀ hs₀
        have ht := tents05_in_fwd_half hn (mem_Icc.mp hs₀).1 (mem_Icc.mp hs₀).2 hb
        have hpos : 1 ≤ 2 ^ (17 * n) := Nat.one_le_pow _ _ (by decide)
        exact ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, ht.2.2.2.2.2⟩⟩
      have hinj1 : Set.InjOn (fun s₀ => (tents05 n s₀ b).c) (S₀ : Set ℕ) := by
        intro s₁ hs₁ s₂ hs₂ heq
        have h1 := tents05_in_fwd_half hn (mem_Icc.mp hs₁).1 (mem_Icc.mp hs₁).2 hb
        have h2 := tents05_in_fwd_half hn (mem_Icc.mp hs₂).1 (mem_Icc.mp hs₂).2 hb
        dsimp only [tents05, posShift] at heq
        cases hbf : b.2 <;> simp only [hbf, Bool.false_eq_true, ↓reduceIte] at heq
        · omega
        · have hle1 : s₁ + pos0 n b.1 ≤ N05 n := by
            have := h1.2.2.2.2.1; simp only [tents05, hbf, ↓reduceIte, posShift] at this
            have hpos : 1 ≤ 2 ^ (17 * n) := Nat.one_le_pow _ _ (by decide); omega
          have hle2 : s₂ + pos0 n b.1 ≤ N05 n := by
            have := h2.2.2.2.2.1; simp only [tents05, hbf, ↓reduceIte, posShift] at this
            have hpos : 1 ≤ 2 ^ (17 * n) := Nat.one_le_pow _ _ (by decide); omega
          omega
      have hinj2 : Set.InjOn (fun s₀ => (tents05 n s₀ b).c + (tents05 n s₀ b).w) (S₀ : Set ℕ) := by
        intro s₁ hs₁ s₂ hs₂ heq
        exact hinj1 hs₁ hs₂ (by dsimp only [tents05] at heq ⊢; omega)
      have h1 : (∑ s₀ ∈ S₀, bad (tents05 n s₀ b).c) ≤ ∑ x ∈ Icc 1 (N05 n), bad x := by
        calc
          _ = ∑ x ∈ S₀.image (fun s₀ => (tents05 n s₀ b).c), bad x := (sum_image hinj1).symm
          _ ≤ ∑ x ∈ Icc 1 (N05 n), bad x :=
              sum_le_sum_of_subset_of_nonneg (fun x hx => by rcases mem_image.mp hx with ⟨s₀, hs₀, rfl⟩; exact (hbd_in s₀ hs₀).1)
                fun _ _ _ => hbad_nn _
      have h2 : (∑ s₀ ∈ S₀, bad ((tents05 n s₀ b).c + (tents05 n s₀ b).w)) ≤ ∑ x ∈ Icc 1 (N05 n), bad x := by
        calc
          _ = ∑ x ∈ S₀.image (fun s₀ => (tents05 n s₀ b).c + (tents05 n s₀ b).w), bad x := (sum_image hinj2).symm
          _ ≤ ∑ x ∈ Icc 1 (N05 n), bad x :=
              sum_le_sum_of_subset_of_nonneg (fun x hx => by rcases mem_image.mp hx with ⟨s₀, hs₀, rfl⟩; exact (hbd_in s₀ hs₀).2)
                fun _ _ _ => hbad_nn _
      linarith
    have hcard_addr : ((allAddr05 n).card : ℝ) ≤ 4 * (2 : ℝ) ^ (2 * n) := by exact_mod_cast card_allAddr05_le n
    have hS0_R : (2 : ℝ) ^ (17 * n) ≤ (S₀.card : ℝ) := by exact_mod_cast hS0_card
    have hpow16 : (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (14 * n) = (2 : ℝ) ^ (16 * n) := by
      rw [← pow_add]; congr 1; omega
    have hpow17 : (2 : ℝ) ^ n * (2 : ℝ) ^ (16 * n) = (2 : ℝ) ^ (17 * n) := by
      rw [← pow_add]; congr 1; omega
    calc
      (∑ b ∈ allAddr05 n, ∑ s₀ ∈ S₀, (bad (tents05 n s₀ b).c + bad ((tents05 n s₀ b).c + (tents05 n s₀ b).w)))
        ≤ ∑ _b ∈ allAddr05 n, (2 * ∑ x ∈ Icc 1 (N05 n), bad x) := sum_le_sum hper_b
      _ = ((allAddr05 n).card : ℝ) * (2 * ∑ x ∈ Icc 1 (N05 n), bad x) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (4 * (2 : ℝ) ^ (2 * n)) * (2 * (50000 * (C_U + B₀) * (n : ℝ) ^ 2 * (2 : ℝ) ^ (14 * n))) :=
            mul_le_mul hcard_addr (mul_le_mul_of_nonneg_left hbad_sum (by norm_num))
              (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => hbad_nn _)) (by positivity)
      _ = (400000 * (C_U + B₀) * (n : ℝ) ^ 2) * ((2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (14 * n)) := by ring
      _ = (400000 * (C_U + B₀) * (n : ℝ) ^ 2) * (2 : ℝ) ^ (16 * n) := by rw [hpow16]
      _ < (2 : ℝ) ^ n * (2 : ℝ) ^ (16 * n) := mul_lt_mul_of_pos_right hlt_2n (by positivity)
      _ = (2 : ℝ) ^ (17 * n) := hpow17
      _ ≤ (S₀.card : ℝ) := hS0_R
  obtain ⟨s₀, hs₀, hmin⟩ := exists_mul_card_le_sum hS0_ne totBad
  have hS0_pos : (0 : ℝ) < (S₀.card : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by positivity : 0 < 2 ^ (17 * n)) hS0_card
  have htot_lt1 : totBad s₀ < 1 := by
    have : totBad s₀ * (S₀.card : ℝ) < 1 * (S₀.card : ℝ) := by linarith
    exact lt_of_mul_lt_mul_right this hS0_pos.le
  refine ⟨s₀, hs₀, fun b hb k hk hkle => ?_⟩
  have hbad_lt1 : bad (tents05 n s₀ b).c < 1 ∧ bad ((tents05 n s₀ b).c + (tents05 n s₀ b).w) < 1 := by
    have hsingle : bad (tents05 n s₀ b).c + bad ((tents05 n s₀ b).c + (tents05 n s₀ b).w) ≤ totBad s₀ :=
      single_le_sum (f := fun c => bad (tents05 n s₀ c).c + bad ((tents05 n s₀ c).c + (tents05 n s₀ c).w))
        (fun c _ => add_nonneg (hbad_nn _) (hbad_nn _)) hb
    have hnn1 := hbad_nn (tents05 n s₀ b).c
    have hnn2 := hbad_nn ((tents05 n s₀ b).c + (tents05 n s₀ b).w)
    exact ⟨by linarith, by linarith⟩
  have hzero_of_lt1 : ∀ (U : Finset ℕ) (x : ℕ), 4 * r_max ≤ x →
      (∑ j ∈ range (K + 1), if gSeq (r0Tent n) j ≤ min x (4 * r_max) ∧ 0 < exc (uBool U) (dMax05 n) (r0Tent n) j x then (1 : ℝ) else 0) < 1 →
      exc (uBool U) (dMax05 n) (r0Tent n) k x = 0 := by
    intro U x hx hlt
    have hs1 : (if gSeq (r0Tent n) k ≤ min x (4 * r_max) ∧ 0 < exc (uBool U) (dMax05 n) (r0Tent n) k x then (1 : ℝ) else 0) < 1 :=
      lt_of_le_of_lt (single_le_sum (f := fun j => if gSeq (r0Tent n) j ≤ min x (4 * r_max) ∧ 0 < exc (uBool U) (dMax05 n) (r0Tent n) j x then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hk) hlt
    have hnot : ¬ (gSeq (r0Tent n) k ≤ min x (4 * r_max) ∧ 0 < exc (uBool U) (dMax05 n) (r0Tent n) k x) := by
      intro h; simp [h] at hs1
    have hle_min : gSeq (r0Tent n) k ≤ min x (4 * r_max) := le_min (le_trans hkle hx) hkle
    have hle0 : exc (uBool U) (dMax05 n) (r0Tent n) k x ≤ 0 := by
      by_contra hpos; push Not at hpos; exact hnot ⟨hle_min, hpos⟩
    exact le_antisymm hle0 (exc_nonneg ..)
  have ht := tents05_in_fwd_half hn (mem_Icc.mp hs₀).1 (mem_Icc.mp hs₀).2 hb
  have hbc : 4 * r_max ≤ (tents05 n s₀ b).c := by omega
  have hbcw : 4 * r_max ≤ (tents05 n s₀ b).c + (tents05 n s₀ b).w := by omega
  have hsum_nn : ∀ (U : Finset ℕ) (x : ℕ),
      0 ≤ ∑ j ∈ range (K + 1), if gSeq (r0Tent n) j ≤ min x (4 * r_max) ∧ 0 < exc (uBool U) (dMax05 n) (r0Tent n) j x then (1 : ℝ) else 0 :=
    fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hzero_of_lt1 P_odd _ hbc (by dsimp only [bad] at hbad_lt1; linarith [hsum_nn A₀ (tents05 n s₀ b).c])
  · exact hzero_of_lt1 P_odd _ hbcw (by dsimp only [bad] at hbad_lt1; linarith [hsum_nn A₀ ((tents05 n s₀ b).c + (tents05 n s₀ b).w)])
  · exact hzero_of_lt1 A₀ _ hbc (by dsimp only [bad] at hbad_lt1; linarith [hsum_nn P_odd (tents05 n s₀ b).c])
  · exact hzero_of_lt1 A₀ _ hbcw (by dsimp only [bad] at hbad_lt1; linarith [hsum_nn P_odd ((tents05 n s₀ b).c + (tents05 n s₀ b).w)])

/-! ### 3. Modular Tent Realization Structure & Helpers -/

private def eqLeft (A B : Finset ℕ) : Finset ℕ :=
  if h : B.card < A.card then A.erase (A.min' (card_pos.mp (by omega))) else A

private def eqRight (A B : Finset ℕ) : Finset ℕ :=
  if h : A.card < B.card then B.erase (B.min' (card_pos.mp (by omega))) else B

private lemma eqLR_props {A B : Finset ℕ} (h1 : A.card ≤ B.card + 1) (h2 : B.card ≤ A.card + 1) :
    eqLeft A B ⊆ A ∧ eqRight A B ⊆ B ∧ (eqLeft A B).card = (eqRight A B).card ∧
    (∀ t : ℕ, (A ∩ Icc 1 t).card ≤ (eqLeft A B ∩ Icc 1 t).card + 1 ∧
              (eqLeft A B ∩ Icc 1 t).card ≤ (A ∩ Icc 1 t).card) ∧
    (∀ t : ℕ, (B ∩ Icc 1 t).card ≤ (eqRight A B ∩ Icc 1 t).card + 1 ∧
              (eqRight A B ∩ Icc 1 t).card ≤ (B ∩ Icc 1 t).card) := by
  have hsubL : eqLeft A B ⊆ A := by unfold eqLeft; split_ifs; exact erase_subset _ _; exact Subset.rfl
  have hsubR : eqRight A B ⊆ B := by unfold eqRight; split_ifs; exact erase_subset _ _; exact Subset.rfl
  have hcard : (eqLeft A B).card = (eqRight A B).card := by
    unfold eqLeft eqRight
    split_ifs with hlt1 hlt2 hlt3
    · omega
    · rw [card_erase_of_mem (min'_mem _ _)]; omega
    · rw [card_erase_of_mem (min'_mem _ _)]; omega
    · omega
  have hpref_erase : ∀ (X : Finset ℕ) (x : ℕ) (t : ℕ),
      (X ∩ Icc 1 t).card ≤ (X.erase x ∩ Icc 1 t).card + 1 := by
    intro X x t
    have hsub : X ∩ Icc 1 t ⊆ insert x (X.erase x ∩ Icc 1 t) := by
      intro y hy; simp only [mem_inter, mem_insert, mem_erase] at hy ⊢
      by_cases hyx : y = x
      · exact Or.inl hyx
      · exact Or.inr ⟨⟨hyx, hy.1⟩, hy.2⟩
    exact (card_le_card hsub).trans (card_insert_le _ _)
  refine ⟨hsubL, hsubR, hcard, ?_, ?_⟩
  · intro t
    refine ⟨?_, card_le_card (fun x hx => mem_inter.mpr ⟨hsubL (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩)⟩
    unfold eqLeft; split_ifs; exact hpref_erase _ _ _; omega
  · intro t
    refine ⟨?_, card_le_card (fun x hx => mem_inter.mpr ⟨hsubR (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩)⟩
    unfold eqRight; split_ifs; exact hpref_erase _ _ _; omega

private lemma card_filter_shift (U : Finset ℕ) (base a c : ℕ) :
    ((Ioc a c).filter (fun k => uBool U (base + k) = true)).card =
      (U ∩ Ioc (base + a) (base + c)).card := by
  refine card_bij (fun k _ => base + k) ?_ ?_ ?_
  · intro k hk; simp only [mem_filter, mem_Ioc, uBool, decide_eq_true_eq] at hk
    exact mem_inter.mpr ⟨hk.2, mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  · intro k₁ _ k₂ _ h; omega
  · intro x hx; simp only [mem_inter, mem_Ioc] at hx
    refine ⟨x - base, ?_, by omega⟩
    simp only [mem_filter, mem_Ioc, uBool, decide_eq_true_eq]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Nat.add_sub_cancel' (by omega)]; exact hx.1

private structure TentBuild where
  sgn : Bool
  n : ℕ
  r_max : ℕ
  K : ℕ
  s₀ : ℕ
  μ_odd : ℝ
  C_U : ℝ
  C_r : ℝ
  B₀ : ℝ
  A₀ : Finset ℕ
  P_odd : Finset ℕ
  hn : 20 ≤ n
  hCU : 1 ≤ C_U
  hCr : 1 ≤ C_r
  hB0 : 1 ≤ B₀
  hr_hi : (r_max : ℝ) ≤ C_r * (2 : ℝ) ^ (10 * n) * L05 n
  hK : 4 * r_max < gSeq (r0Tent n) (K + 1)
  hn_large : 10 ^ 12 * (C_U + B₀) * C_r ^ 2 * (n : ℝ) ^ 6 ≤ (2 : ℝ) ^ n
  hs₀_lo : 2 ^ (17 * n) ≤ s₀
  hs₀_hi : s₀ ≤ 2 ^ (18 * n)
  hA0_sub : A₀ ⊆ Icc 1 (N05 n)
  hPodd_sub : P_odd ⊆ Icc 1 (N05 n)
  hdisj : Disjoint A₀ P_odd
  hA0_blk : ∀ j < 2 ^ n, (A₀ ∩ Ioc (j * w05 n) ((j + 1) * w05 n)).card = mBlk n j
  hA0_card : A₀.card = m05 n
  hA0_E05 : E05 B₀ (N05 n) (a05 (N05 n) (m05 n) A₀)
  hA0_gap : ∀ j < 2 ^ n, ∀ u r : ℕ,
    4 * r_max ≤ r → r ≤ u - j * w05 n → u ≤ (j + 1) * w05 n - 2 ^ (16 * n + 1) →
    (1 / 10 : ℝ) / L05 n * (r : ℝ) ≤ ((A₀ ∩ Ioc (u - r) u).card : ℝ)
  hPodd_gap : ∀ u r : ℕ, r_max ≤ r → r ≤ u → u ≤ N05 n →
    (2 / 5 : ℝ) / L05 n * (r : ℝ) ≤ ((P_odd ∩ Ioc (u - r) u).card : ℝ)
  hμ_odd : (1 / 5 : ℝ) / L05 n ≤ μ_odd
  hPodd_l2 : ∀ m : ℕ, 1 ≤ m → m ≤ 4 * r_max →
    errSq (uBool P_odd) μ_odd (N05 n) m ≤ C_U * (m : ℝ) * (N05 n : ℝ)
  hgood : ∀ b ∈ allAddr05 n, ∀ k ∈ range (K + 1), gSeq (r0Tent n) k ≤ 4 * r_max →
    exc (uBool P_odd) (dMax05 n) (r0Tent n) k (tents05 n s₀ b).c = 0 ∧
    exc (uBool P_odd) (dMax05 n) (r0Tent n) k ((tents05 n s₀ b).c + (tents05 n s₀ b).w) = 0 ∧
    exc (uBool A₀) (dMax05 n) (r0Tent n) k (tents05 n s₀ b).c = 0 ∧
    exc (uBool A₀) (dMax05 n) (r0Tent n) k ((tents05 n s₀ b).c + (tents05 n s₀ b).w) = 0

namespace TentBuild

private def signR (T : TentBuild) : ℝ := if T.sgn then 1 else -1
private def μ₀ (T : TentBuild) : ℝ := (m05 T.n : ℝ) / (N05 T.n : ℝ)
private def U_L (T : TentBuild) : Finset ℕ := if T.sgn then T.P_odd else T.A₀
private def U_R (T : TentBuild) : Finset ℕ := if T.sgn then T.A₀ else T.P_odd
private def μ_L (T : TentBuild) : ℝ := if T.sgn then T.μ_odd else T.μ₀
private def μ_R (T : TentBuild) : ℝ := if T.sgn then T.μ₀ else T.μ_odd
private def C_L (T : TentBuild) : ℝ := if T.sgn then T.C_U else T.B₀
private def C_R (T : TentBuild) : ℝ := if T.sgn then T.B₀ else T.C_U
private def dB (T : TentBuild) (b : TH.Addr) : ℝ := T.μ₀ * (tents05 T.n T.s₀ b).a
private def supL (T : TentBuild) (b : TH.Addr) (k : ℕ) : Bool :=
  uBool T.U_L ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + k)
private def supR (T : TentBuild) (b : TH.Addr) (k : ℕ) : Bool :=
  uBool T.U_R ((tents05 T.n T.s₀ b).c + k)
private def rawL (T : TentBuild) (b : TH.Addr) : Finset ℕ :=
  ((Icc 1 (tents05 T.n T.s₀ b).w).filter (fun k => qPick (T.supL b) (T.dB b) k = true)).image
    (fun k => (tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + k)
private def rawR (T : TentBuild) (b : TH.Addr) : Finset ℕ :=
  ((Icc 1 (tents05 T.n T.s₀ b).w).filter (fun k => qPick (T.supR b) (T.dB b) k = true)).image
    (fun k => (tents05 T.n T.s₀ b).c + k)
private def pickL (T : TentBuild) (b : TH.Addr) : Finset ℕ := eqLeft (T.rawL b) (T.rawR b)
private def pickR (T : TentBuild) (b : TH.Addr) : Finset ℕ := eqRight (T.rawL b) (T.rawR b)
private def addB (T : TentBuild) (b : TH.Addr) : Finset ℕ := if T.sgn then T.pickL b else T.pickR b
private def remB (T : TentBuild) (b : TH.Addr) : Finset ℕ := if T.sgn then T.pickR b else T.pickL b
private def AddAll (T : TentBuild) : Finset ℕ := (allAddr05 T.n).biUnion T.addB
private def RemAll (T : TentBuild) : Finset ℕ := (allAddr05 T.n).biUnion T.remB
private def A (T : TentBuild) : Finset ℕ := (T.A₀ \ T.RemAll) ∪ T.AddAll
private def R (T : TentBuild) (t : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 t, (a05 (N05 T.n) (m05 T.n) T.A i - a05 (N05 T.n) (m05 T.n) T.A₀ i - T.signR * profile T.n T.s₀ i)
private def termB (T : TentBuild) (b : TH.Addr) (t : ℕ) : ℝ :=
  ((N05 T.n : ℝ) / (m05 T.n : ℝ)) * (((T.addB b ∩ Icc 1 t).card : ℝ) - ((T.remB b ∩ Icc 1 t).card : ℝ)) -
  T.signR * TH.ht (tents05 T.n T.s₀ b) t

private lemma card_filter_supL (T : TentBuild) (b : TH.Addr) (a c : ℕ) :
    ((Ioc a c).filter (fun k => T.supL b k = true)).card =
      (T.U_L ∩ Ioc ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + a)
                   ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + c)).card :=
  card_filter_shift T.U_L ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w) a c

private lemma card_filter_supR (T : TentBuild) (b : TH.Addr) (a c : ℕ) :
    ((Ioc a c).filter (fun k => T.supR b k = true)).card =
      (T.U_R ∩ Ioc ((tents05 T.n T.s₀ b).c + a) ((tents05 T.n T.s₀ b).c + c)).card :=
  card_filter_shift T.U_R (tents05 T.n T.s₀ b).c a c

private lemma hn10 (T : TentBuild) : 10 ≤ T.n := by have := T.hn; omega
private lemma hr0_16 (T : TentBuild) : 16 ≤ r0Tent T.n := by unfold r0Tent; exact Nat.le_mul_of_pos_right 16 (by positivity)
private lemma hLay (T : TentBuild) : TH.Layout (N05 T.n) (allAddr05 T.n) (tents05 T.n T.s₀) :=
  tents05_layout T.hn10 T.hs₀_hi

private lemma dB_pos (T : TentBuild) (b : TH.Addr) : 0 < T.dB b := by
  obtain ⟨_, _, hmpos⟩ := m05_bounds T.hn10
  have hNpos : (0 : ℝ) < (N05 T.n : ℝ) := by exact_mod_cast N05_pos T.n
  have hm0pos : (0 : ℝ) < (m05 T.n : ℝ) := by exact_mod_cast hmpos
  have hnpos : (0 : ℝ) < (T.n : ℝ) := by exact_mod_cast (by have := T.hn; omega : 0 < T.n)
  have hwpos : (0 : ℝ) < (wid T.n b.1.1 : ℝ) := by exact_mod_cast wid_pos T.n b.1.1
  have hsqrt : 0 < Real.sqrt ((2 : ℝ) ^ (3 * T.n) / (wid T.n b.1.1 : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  dsimp only [dB, μ₀, tents05, amp05]
  exact mul_pos (div_pos hm0pos hNpos) (mul_pos hnpos hsqrt)

private lemma dB_le (T : TentBuild) (b : TH.Addr) : T.dB b ≤ dMax05 T.n :=
  tent_demand_le_dMax T.hn b.1.1

private lemma dB_le_10 (T : TentBuild) (b : TH.Addr) : T.dB b ≤ (1 / 10 : ℝ) / L05 T.n := by
  have h1 := T.dB_le b; have h2 := dMax_tiny T.hn; have h3 := (T.dB_pos b).le; linarith

private lemma μ₀_lo (T : TentBuild) : (1 / 5 : ℝ) / L05 T.n ≤ T.μ₀ := by
  have hLpos := L05_pos T.hn10
  have hNpos : (0 : ℝ) < (N05 T.n : ℝ) := by exact_mod_cast N05_pos T.n
  have hlo := (m05_bounds T.hn10).1
  have h1 : (1 / 4 : ℝ) / L05 T.n ≤ T.μ₀ := by
    dsimp only [μ₀]; rw [div_le_div_iff₀ hLpos hNpos]
    have := (div_le_iff₀ (by positivity : 0 < 4 * L05 T.n)).mp hlo; linarith
  have h2 : (1 / 5 : ℝ) / L05 T.n ≤ (1 / 4 : ℝ) / L05 T.n :=
    div_le_div_of_nonneg_right (by norm_num) hLpos.le
  linarith

private lemma μL_lo (T : TentBuild) : (1 / 5 : ℝ) / L05 T.n ≤ T.μ_L := by
  unfold μ_L; cases T.sgn; exact T.μ₀_lo; exact T.hμ_odd

private lemma μR_lo (T : TentBuild) : (1 / 5 : ℝ) / L05 T.n ≤ T.μ_R := by
  unfold μ_R; cases T.sgn; exact T.hμ_odd; exact T.μ₀_lo

private lemma U_gap (T : TentBuild) {U : Finset ℕ} (hU : U = T.P_odd ∨ U = T.A₀)
    {b : TH.Addr} (hb : b ∈ allAddr05 T.n) {u r : ℕ}
    (hr : 4 * T.r_max ≤ r) (hru : r ≤ u - ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w))
    (hu : u ≤ (tents05 T.n T.s₀ b).c + (tents05 T.n T.s₀ b).w) :
    (1 / 10 : ℝ) / L05 T.n * (r : ℝ) ≤ ((U ∩ Ioc (u - r) u).card : ℝ) := by
  have ht := tents05_in_fwd_half T.hn T.hs₀_lo T.hs₀_hi hb
  have hLpos := L05_pos T.hn10
  have h17_0 : 0 ≤ 2 ^ (17 * T.n) := Nat.zero_le _
  have hblk_le : (if b.2 then 2 ^ T.n - 1 else 0) * w05 T.n ≤ (tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w :=
    le_trans (Nat.le_add_right _ _) ht.2.1
  rcases hU with rfl | rfl
  · have h1 := T.hPodd_gap u r (by omega) (by omega) (by omega)
    have hcoeff : (1 / 10 : ℝ) / L05 T.n ≤ (2 / 5 : ℝ) / L05 T.n :=
      div_le_div_of_nonneg_right (by norm_num) hLpos.le
    exact (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg r)).trans h1
  · exact T.hA0_gap (if b.2 then 2 ^ T.n - 1 else 0) ht.1 u r hr (by omega) (by omega)

private lemma raw_close (T : TentBuild) {b : TH.Addr} (hb : b ∈ allAddr05 T.n) :
    qState (T.supL b) (T.dB b) (tents05 T.n T.s₀ b).w ≤ 3 / 2 ∧
    qState (T.supR b) (T.dB b) (tents05 T.n T.s₀ b).w ≤ 3 / 2 ∧
    (T.rawL b).card ≤ (T.rawR b).card + 1 ∧ (T.rawR b).card ≤ (T.rawL b).card + 1 := by
  have ht := tents05_in_fwd_half T.hn T.hs₀_lo T.hs₀_hi hb
  have h17_0 : 0 ≤ 2 ^ (17 * T.n) := Nat.zero_le _
  have hwc : (tents05 T.n T.s₀ b).w ≤ (tents05 T.n T.s₀ b).c := by
    have := (T.hLay.box b hb).1; exact this
  have hUL_or : T.U_L = T.P_odd ∨ T.U_L = T.A₀ := by unfold U_L; cases T.sgn <;> simp
  have hUR_or : T.U_R = T.P_odd ∨ T.U_R = T.A₀ := by unfold U_R; cases T.sgn <;> simp
  have hqL : qState (T.supL b) (T.dB b) (tents05 T.n T.s₀ b).w ≤ 3 / 2 := by
    have h1 := qState_le_of_exc_zero (sup := T.supL b) (d := T.dB b) (r₀ := r0Tent T.n)
      (r_max := 4 * T.r_max) (K := T.K) (b := (tents05 T.n T.s₀ b).w)
      (T.dB_pos b).le T.hr0_16 T.hK
      (fun r hr hrw => by
        rw [T.card_filter_supL]
        have heq1 : (tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + (tents05 T.n T.s₀ b).w = (tents05 T.n T.s₀ b).c := by omega
        have heq2 : (tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + ((tents05 T.n T.s₀ b).w - r) = (tents05 T.n T.s₀ b).c - r := by omega
        rw [heq1, heq2]
        exact (mul_le_mul_of_nonneg_right (T.dB_le_10 b) (Nat.cast_nonneg r)).trans
          (T.U_gap hUL_or hb hr (by omega) (by omega)))
      (fun k hk hkle => by
        have hk4 : gSeq (r0Tent T.n) k ≤ 4 * T.r_max := le_trans hkle (min_le_right _ _)
        have hkw : gSeq (r0Tent T.n) k ≤ (tents05 T.n T.s₀ b).w := le_trans hkle (min_le_left _ _)
        have hg := T.hgood b hb k hk hk4
        have hgU : exc (uBool T.U_L) (dMax05 T.n) (r0Tent T.n) k (tents05 T.n T.s₀ b).c = 0 := by
          unfold U_L; cases T.sgn; exact hg.2.2.1; exact hg.1
        have hex_le : exc (T.supL b) (T.dB b) (r0Tent T.n) k (tents05 T.n T.s₀ b).w ≤
            exc (uBool T.U_L) (dMax05 T.n) (r0Tent T.n) k (tents05 T.n T.s₀ b).c := by
          unfold exc; apply max_le (le_max_left _ _); apply le_max_of_le_right
          rw [T.card_filter_supL, card_filter_uBool]
          have heq1 : (tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + (tents05 T.n T.s₀ b).w = (tents05 T.n T.s₀ b).c := by omega
          have heq2 : (tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + ((tents05 T.n T.s₀ b).w - gSeq (r0Tent T.n) k) =
              (tents05 T.n T.s₀ b).c - gSeq (r0Tent T.n) k := by omega
          rw [heq1, heq2]
          have hmul := mul_le_mul_of_nonneg_left (T.dB_le b) (Nat.cast_nonneg (α := ℝ) (gSeq (r0Tent T.n) (k + 1)))
          linarith
        exact le_antisymm (hex_le.trans hgU.le) (exc_nonneg ..))
    have hprod : (r0Tent T.n : ℝ) * T.dB b ≤ 1 / 2 := by
      rw [← r0Tent_mul_dMax T.n]; exact mul_le_mul_of_nonneg_left (T.dB_le b) (Nat.cast_nonneg _)
    linarith
  have hqR : qState (T.supR b) (T.dB b) (tents05 T.n T.s₀ b).w ≤ 3 / 2 := by
    have h1 := qState_le_of_exc_zero (sup := T.supR b) (d := T.dB b) (r₀ := r0Tent T.n)
      (r_max := 4 * T.r_max) (K := T.K) (b := (tents05 T.n T.s₀ b).w)
      (T.dB_pos b).le T.hr0_16 T.hK
      (fun r hr hrw => by
        rw [T.card_filter_supR]
        have heq2 : (tents05 T.n T.s₀ b).c + ((tents05 T.n T.s₀ b).w - r) = (tents05 T.n T.s₀ b).c + (tents05 T.n T.s₀ b).w - r := by omega
        rw [heq2]
        exact (mul_le_mul_of_nonneg_right (T.dB_le_10 b) (Nat.cast_nonneg r)).trans
          (T.U_gap hUR_or hb hr (by omega) le_rfl))
      (fun k hk hkle => by
        have hk4 : gSeq (r0Tent T.n) k ≤ 4 * T.r_max := le_trans hkle (min_le_right _ _)
        have hkw : gSeq (r0Tent T.n) k ≤ (tents05 T.n T.s₀ b).w := le_trans hkle (min_le_left _ _)
        have hg := T.hgood b hb k hk hk4
        have hgU : exc (uBool T.U_R) (dMax05 T.n) (r0Tent T.n) k ((tents05 T.n T.s₀ b).c + (tents05 T.n T.s₀ b).w) = 0 := by
          unfold U_R; cases T.sgn; exact hg.2.1; exact hg.2.2.2
        have hex_le : exc (T.supR b) (T.dB b) (r0Tent T.n) k (tents05 T.n T.s₀ b).w ≤
            exc (uBool T.U_R) (dMax05 T.n) (r0Tent T.n) k ((tents05 T.n T.s₀ b).c + (tents05 T.n T.s₀ b).w) := by
          unfold exc; apply max_le (le_max_left _ _); apply le_max_of_le_right
          rw [T.card_filter_supR, card_filter_uBool]
          have heq2 : (tents05 T.n T.s₀ b).c + ((tents05 T.n T.s₀ b).w - gSeq (r0Tent T.n) k) =
              (tents05 T.n T.s₀ b).c + (tents05 T.n T.s₀ b).w - gSeq (r0Tent T.n) k := by omega
          rw [heq2]
          have hmul := mul_le_mul_of_nonneg_left (T.dB_le b) (Nat.cast_nonneg (α := ℝ) (gSeq (r0Tent T.n) (k + 1)))
          linarith
        exact le_antisymm (hex_le.trans hgU.le) (exc_nonneg ..))
    have hprod : (r0Tent T.n : ℝ) * T.dB b ≤ 1 / 2 := by
      rw [← r0Tent_mul_dMax T.n]; exact mul_le_mul_of_nonneg_left (T.dB_le b) (Nat.cast_nonneg _)
    linarith
  have hcL : ((T.rawL b).card : ℝ) = ((tents05 T.n T.s₀ b).w : ℝ) * T.dB b - qState (T.supL b) (T.dB b) (tents05 T.n T.s₀ b).w := by
    have h1 : (T.rawL b).card = ((Icc 1 (tents05 T.n T.s₀ b).w).filter (fun k => qPick (T.supL b) (T.dB b) k = true)).card := by
      unfold rawL; exact card_image_of_injective _ (fun _ _ h => by omega)
    rw [h1]; linarith [qState_conservation (T.supL b) (T.dB b) (tents05 T.n T.s₀ b).w]
  have hcR : ((T.rawR b).card : ℝ) = ((tents05 T.n T.s₀ b).w : ℝ) * T.dB b - qState (T.supR b) (T.dB b) (tents05 T.n T.s₀ b).w := by
    have h1 : (T.rawR b).card = ((Icc 1 (tents05 T.n T.s₀ b).w).filter (fun k => qPick (T.supR b) (T.dB b) k = true)).card := by
      unfold rawR; exact card_image_of_injective _ (fun _ _ h => by omega)
    rw [h1]; linarith [qState_conservation (T.supR b) (T.dB b) (tents05 T.n T.s₀ b).w]
  have hnnL : 0 ≤ qState (T.supL b) (T.dB b) (tents05 T.n T.s₀ b).w := qState_nonneg _ (T.dB_pos b).le _
  have hnnR : 0 ≤ qState (T.supR b) (T.dB b) (tents05 T.n T.s₀ b).w := qState_nonneg _ (T.dB_pos b).le _
  have hnat1 : (T.rawL b).card < (T.rawR b).card + 2 := by exact_mod_cast (by linarith : ((T.rawL b).card : ℝ) < ((T.rawR b).card : ℝ) + 2)
  have hnat2 : (T.rawR b).card < (T.rawL b).card + 2 := by exact_mod_cast (by linarith : ((T.rawR b).card : ℝ) < ((T.rawL b).card : ℝ) + 2)
  exact ⟨hqL, hqR, by omega, by omega⟩

private lemma rawL_sub (T : TentBuild) {b : TH.Addr} (hb : b ∈ allAddr05 T.n) :
    T.rawL b ⊆ T.U_L ∩ Ioc ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w) (tents05 T.n T.s₀ b).c := by
  intro x hx; rcases mem_image.mp hx with ⟨k, hk, rfl⟩
  simp only [mem_filter, mem_Icc] at hk
  have hsup := qPick_subset _ _ hk.2
  simp only [supL, uBool, decide_eq_true_eq] at hsup
  have hle : (tents05 T.n T.s₀ b).w ≤ (tents05 T.n T.s₀ b).c := (T.hLay.box b hb).1
  exact mem_inter.mpr ⟨hsup, mem_Ioc.mpr ⟨by omega, by omega⟩⟩

private lemma rawR_sub (T : TentBuild) (b : TH.Addr) :
    T.rawR b ⊆ T.U_R ∩ Ioc (tents05 T.n T.s₀ b).c ((tents05 T.n T.s₀ b).c + (tents05 T.n T.s₀ b).w) := by
  intro x hx; rcases mem_image.mp hx with ⟨k, hk, rfl⟩
  simp only [mem_filter, mem_Icc] at hk
  have hsup := qPick_subset _ _ hk.2
  simp only [supR, uBool, decide_eq_true_eq] at hsup
  exact mem_inter.mpr ⟨hsup, mem_Ioc.mpr ⟨by omega, by omega⟩⟩

private lemma pick_props (T : TentBuild) {b : TH.Addr} (hb : b ∈ allAddr05 T.n) :
    T.addB b ⊆ T.P_odd ∧ T.remB b ⊆ T.A₀ ∧
    T.addB b ⊆ Ioc ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w) ((tents05 T.n T.s₀ b).c + (tents05 T.n T.s₀ b).w) ∧
    T.remB b ⊆ Ioc ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w) ((tents05 T.n T.s₀ b).c + (tents05 T.n T.s₀ b).w) ∧
    (T.addB b).card = (T.remB b).card := by
  obtain ⟨_, _, h1, h2⟩ := T.raw_close hb
  obtain ⟨hL, hR, hcard, _, _⟩ := eqLR_props h1 h2
  have hL' : T.pickL b ⊆ T.U_L ∩ Ioc ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w) (tents05 T.n T.s₀ b).c :=
    hL.trans (T.rawL_sub hb)
  have hR' : T.pickR b ⊆ T.U_R ∩ Ioc (tents05 T.n T.s₀ b).c ((tents05 T.n T.s₀ b).c + (tents05 T.n T.s₀ b).w) :=
    hR.trans (T.rawR_sub b)
  unfold U_L at hL'
  unfold U_R at hR'
  unfold addB remB
  cases hsgn : T.sgn
  · simp only [hsgn, Bool.false_eq_true, ↓reduceIte] at hL' hR' ⊢
    refine ⟨hR'.trans inter_subset_left, hL'.trans inter_subset_left, ?_, ?_, hcard.symm⟩
    · intro x hx; have := mem_Ioc.mp (mem_inter.mp (hR' hx)).2; exact mem_Ioc.mpr ⟨by omega, this.2⟩
    · intro x hx; have := mem_Ioc.mp (mem_inter.mp (hL' hx)).2; exact mem_Ioc.mpr ⟨this.1, by omega⟩
  · simp only [hsgn, ↓reduceIte] at hL' hR' ⊢
    refine ⟨hL'.trans inter_subset_left, hR'.trans inter_subset_left, ?_, ?_, hcard⟩
    · intro x hx; have := mem_Ioc.mp (mem_inter.mp (hL' hx)).2; exact mem_Ioc.mpr ⟨this.1, by omega⟩
    · intro x hx; have := mem_Ioc.mp (mem_inter.mp (hR' hx)).2; exact mem_Ioc.mpr ⟨by omega, this.2⟩

private lemma tent_disj (T : TentBuild) :
    Set.PairwiseDisjoint (allAddr05 T.n : Set TH.Addr)
      (fun b => Ioc ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w) ((tents05 T.n T.s₀ b).c + (tents05 T.n T.s₀ b).w)) := by
  intro b₁ hb₁ b₂ hb₂ hne
  rw [Function.onFun, disjoint_left]; intro x h1 h2
  have hI1 := mem_Ioc.mp h1; have hI2 := mem_Ioc.mp h2
  exact hne (T.hLay.sep b₁ hb₁ b₂ hb₂ x ⟨by omega, hI1.2⟩ ⟨by omega, hI2.2⟩)

private lemma Add_sub_Podd (T : TentBuild) : T.AddAll ⊆ T.P_odd := fun _ hx => by
  rcases mem_biUnion.mp hx with ⟨b, hb, hxb⟩; exact (T.pick_props hb).1 hxb

private lemma Rem_sub_A0 (T : TentBuild) : T.RemAll ⊆ T.A₀ := fun _ hx => by
  rcases mem_biUnion.mp hx with ⟨b, hb, hxb⟩; exact (T.pick_props hb).2.1 hxb

private lemma A_sub (T : TentBuild) : T.A ⊆ T.A₀ ∪ T.P_odd := fun _ hx => by
  rcases mem_union.mp hx with h1 | h2
  · exact mem_union_left _ (mem_sdiff.mp h1).1
  · exact mem_union_right _ (T.Add_sub_Podd h2)

private lemma addB_disj (T : TentBuild) : Set.PairwiseDisjoint (allAddr05 T.n : Set TH.Addr) T.addB :=
  fun _ hb₁ _ hb₂ hne => (T.tent_disj hb₁ hb₂ hne).mono (T.pick_props hb₁).2.2.1 (T.pick_props hb₂).2.2.1

private lemma remB_disj (T : TentBuild) : Set.PairwiseDisjoint (allAddr05 T.n : Set TH.Addr) T.remB :=
  fun _ hb₁ _ hb₂ hne => (T.tent_disj hb₁ hb₂ hne).mono (T.pick_props hb₁).2.2.2.1 (T.pick_props hb₂).2.2.2.1

private lemma A_card (T : TentBuild) : T.A.card = m05 T.n := by
  have hAdd_eq : T.AddAll.card = T.RemAll.card := by
    unfold AddAll RemAll
    rw [card_biUnion T.addB_disj, card_biUnion T.remB_disj]
    exact sum_congr rfl fun b hb => (T.pick_props hb).2.2.2.2
  have hA_disj : Disjoint (T.A₀ \ T.RemAll) T.AddAll := T.hdisj.mono sdiff_subset T.Add_sub_Podd
  unfold A
  rw [card_union_of_disjoint hA_disj, card_sdiff_of_subset T.Rem_sub_A0, hAdd_eq]
  have hle : T.RemAll.card ≤ T.A₀.card := card_le_card T.Rem_sub_A0
  have hc := T.hA0_card; omega

private lemma tent_in_or_disj_blk (T : TentBuild) {j : ℕ} {b : TH.Addr} (hb : b ∈ allAddr05 T.n) :
    ((if b.2 then 2 ^ T.n - 1 else 0) = j →
      Ioc ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w) ((tents05 T.n T.s₀ b).c + (tents05 T.n T.s₀ b).w) ⊆
      Ioc (j * w05 T.n) ((j + 1) * w05 T.n)) ∧
    ((if b.2 then 2 ^ T.n - 1 else 0) ≠ j →
      Disjoint (Ioc ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w) ((tents05 T.n T.s₀ b).c + (tents05 T.n T.s₀ b).w))
        (Ioc (j * w05 T.n) ((j + 1) * w05 T.n))) := by
  have ht := tents05_in_fwd_half T.hn T.hs₀_lo T.hs₀_hi hb
  have hlo_blk : (if b.2 then 2 ^ T.n - 1 else 0) * w05 T.n ≤ (tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w :=
    le_trans (Nat.le_add_right _ _) ht.2.1
  have hhi_blk : (tents05 T.n T.s₀ b).c + (tents05 T.n T.s₀ b).w ≤ ((if b.2 then 2 ^ T.n - 1 else 0) + 1) * w05 T.n :=
    le_trans ht.2.2.1 (Nat.sub_le _ _)
  have hsub_blk : Ioc ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w) ((tents05 T.n T.s₀ b).c + (tents05 T.n T.s₀ b).w) ⊆
      Ioc ((if b.2 then 2 ^ T.n - 1 else 0) * w05 T.n) (((if b.2 then 2 ^ T.n - 1 else 0) + 1) * w05 T.n) := by
    intro x hx; simp only [mem_Ioc] at hx ⊢; exact ⟨lt_of_le_of_lt hlo_blk hx.1, le_trans hx.2 hhi_blk⟩
  constructor
  · intro heq; rw [← heq]; exact hsub_blk
  · intro hne
    rw [disjoint_left]; intro x hx1 hx2
    have hx1' := mem_Ioc.mp (hsub_blk hx1); have hx2' := mem_Ioc.mp hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((if b.2 then 2 ^ T.n - 1 else 0) + 1) * w05 T.n ≤ j * w05 T.n := Nat.mul_le_mul_right _ hlt; omega
    · have : (j + 1) * w05 T.n ≤ (if b.2 then 2 ^ T.n - 1 else 0) * w05 T.n := Nat.mul_le_mul_right _ hgt; omega

private lemma card_swap_inter {α : Type*} [DecidableEq α] {A₀ Rem Add I : Finset α}
    (hRem : Rem ⊆ A₀) (hDisj : Disjoint A₀ Add) (hEq : (Add ∩ I).card = (Rem ∩ I).card) :
    (((A₀ \ Rem) ∪ Add) ∩ I).card = (A₀ ∩ I).card := by
  have hsplit : ((A₀ \ Rem) ∪ Add) ∩ I = ((A₀ ∩ I) \ (Rem ∩ I)) ∪ (Add ∩ I) := by
    ext x; simp only [mem_inter, mem_union, mem_sdiff]; tauto
  have hRemI : Rem ∩ I ⊆ A₀ ∩ I := inter_subset_inter_right hRem
  have hDisjI : Disjoint ((A₀ ∩ I) \ (Rem ∩ I)) (Add ∩ I) :=
    hDisj.mono (sdiff_subset.trans inter_subset_left) inter_subset_left
  rw [hsplit, card_union_of_disjoint hDisjI, card_sdiff_of_subset hRemI, hEq]
  exact Nat.sub_add_cancel (card_le_card hRemI)

private lemma A_blk (T : TentBuild) {j : ℕ} (hj : j < 2 ^ T.n) :
    (T.A ∩ Ioc (j * w05 T.n) ((j + 1) * w05 T.n)).card = mBlk T.n j := by
  set I := Ioc (j * w05 T.n) ((j + 1) * w05 T.n)
  set F := (allAddr05 T.n).filter (fun b => (if b.2 then 2 ^ T.n - 1 else 0) = j)
  have hAdd_Ij : T.AddAll ∩ I = F.biUnion T.addB := by
    ext x; simp only [AddAll, F, mem_inter, mem_biUnion, mem_filter]
    constructor
    · rintro ⟨⟨b, hb, hxb⟩, hxI⟩
      refine ⟨b, ⟨hb, ?_⟩, hxb⟩
      by_contra hne; exact disjoint_left.mp ((T.tent_in_or_disj_blk hb).2 hne) ((T.pick_props hb).2.2.1 hxb) hxI
    · rintro ⟨b, ⟨hb, heq⟩, hxb⟩
      exact ⟨⟨b, hb, hxb⟩, (T.tent_in_or_disj_blk hb).1 heq ((T.pick_props hb).2.2.1 hxb)⟩
  have hRem_Ij : T.RemAll ∩ I = F.biUnion T.remB := by
    ext x; simp only [RemAll, F, mem_inter, mem_biUnion, mem_filter]
    constructor
    · rintro ⟨⟨b, hb, hxb⟩, hxI⟩
      refine ⟨b, ⟨hb, ?_⟩, hxb⟩
      by_contra hne; exact disjoint_left.mp ((T.tent_in_or_disj_blk hb).2 hne) ((T.pick_props hb).2.2.2.1 hxb) hxI
    · rintro ⟨b, ⟨hb, heq⟩, hxb⟩
      exact ⟨⟨b, hb, hxb⟩, (T.tent_in_or_disj_blk hb).1 heq ((T.pick_props hb).2.2.2.1 hxb)⟩
  have hJsub : (F : Set TH.Addr) ⊆ (allAddr05 T.n : Set TH.Addr) :=
    coe_subset.mpr (filter_subset _ _)
  have hcard_Ij : (T.AddAll ∩ I).card = (T.RemAll ∩ I).card := by
    rw [hAdd_Ij, hRem_Ij, card_biUnion (T.addB_disj.subset hJsub), card_biUnion (T.remB_disj.subset hJsub)]
    exact sum_congr rfl fun b hb => (T.pick_props (mem_filter.mp hb).1).2.2.2.2
  exact (card_swap_inter T.Rem_sub_A0 (T.hdisj.mono_right T.Add_sub_Podd) hcard_Ij).trans (T.hA0_blk j hj)

private lemma R_zero (T : TentBuild) : T.R 0 = 0 := by simp [R]

private lemma R_eq_sum (T : TentBuild) (t : ℕ) : T.R t = ∑ b ∈ allAddr05 T.n, T.termB b t := by
  have hdiff_pt : ∀ i : ℕ, a05 (N05 T.n) (m05 T.n) T.A i - a05 (N05 T.n) (m05 T.n) T.A₀ i =
      ((N05 T.n : ℝ) / (m05 T.n : ℝ)) * ((if i ∈ T.AddAll then (1 : ℝ) else 0) - (if i ∈ T.RemAll then (1 : ℝ) else 0)) := by
    intro i; unfold a05
    have hi_disj : ¬ (i ∈ T.A₀ ∧ i ∈ T.AddAll) := fun h => disjoint_left.mp T.hdisj h.1 (T.Add_sub_Podd h.2)
    have hi_memA : i ∈ T.A ↔ (i ∈ T.A₀ ∧ i ∉ T.RemAll) ∨ i ∈ T.AddAll := by
      change i ∈ (T.A₀ \ T.RemAll) ∪ T.AddAll ↔ _; simp only [mem_union, mem_sdiff]
    by_cases hAdd : i ∈ T.AddAll
    · have hnotA0 : i ∉ T.A₀ := fun h => hi_disj ⟨h, hAdd⟩
      have hnotRem : i ∉ T.RemAll := fun h => hnotA0 (T.Rem_sub_A0 h)
      have hInA : i ∈ T.A := hi_memA.mpr (Or.inr hAdd)
      simp [hAdd, hnotA0, hnotRem, hInA]
    · by_cases hRem : i ∈ T.RemAll
      · have hInA0 : i ∈ T.A₀ := T.Rem_sub_A0 hRem
        have hnotA : i ∉ T.A := by rw [hi_memA]; tauto
        simp [hAdd, hRem, hInA0, hnotA]; ring
      · by_cases hInA0 : i ∈ T.A₀
        · have hInA : i ∈ T.A := hi_memA.mpr (Or.inl ⟨hInA0, hRem⟩)
          simp [hAdd, hRem, hInA0, hInA]
        · have hnotA : i ∉ T.A := by rw [hi_memA]; tauto
          simp [hAdd, hRem, hInA0, hnotA]
  have hsum_A : (∑ i ∈ Icc 1 t, (a05 (N05 T.n) (m05 T.n) T.A i - a05 (N05 T.n) (m05 T.n) T.A₀ i)) =
      ((N05 T.n : ℝ) / (m05 T.n : ℝ)) * (((T.AddAll ∩ Icc 1 t).card : ℝ) - ((T.RemAll ∩ Icc 1 t).card : ℝ)) := by
    simp_rw [hdiff_pt]; rw [← mul_sum, sum_sub_distrib]; congr 1
    have hc1 : (∑ i ∈ Icc 1 t, if i ∈ T.AddAll then (1 : ℝ) else 0) = ((T.AddAll ∩ Icc 1 t).card : ℝ) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; congr 2; ext i; simp only [mem_filter, mem_inter]; tauto
    have hc2 : (∑ i ∈ Icc 1 t, if i ∈ T.RemAll then (1 : ℝ) else 0) = ((T.RemAll ∩ Icc 1 t).card : ℝ) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; congr 2; ext i; simp only [mem_filter, mem_inter]; tauto
    rw [hc1, hc2]
  have hAdd_sum : ((T.AddAll ∩ Icc 1 t).card : ℝ) = ∑ b ∈ allAddr05 T.n, ((T.addB b ∩ Icc 1 t).card : ℝ) := by
    have heq : T.AddAll ∩ Icc 1 t = (allAddr05 T.n).biUnion (fun b => T.addB b ∩ Icc 1 t) := by
      ext x; simp only [AddAll, mem_inter, mem_biUnion]
      exact ⟨fun ⟨⟨b, hb, hxb⟩, hxt⟩ => ⟨b, hb, hxb, hxt⟩, fun ⟨b, hb, hxb, hxt⟩ => ⟨⟨b, hb, hxb⟩, hxt⟩⟩
    have hpw : Set.PairwiseDisjoint (allAddr05 T.n : Set TH.Addr) (fun b => T.addB b ∩ Icc 1 t) :=
      fun b₁ hb₁ b₂ hb₂ hne => (T.addB_disj hb₁ hb₂ hne).mono inter_subset_left inter_subset_left
    rw [heq, card_biUnion hpw, Nat.cast_sum]
  have hRem_sum : ((T.RemAll ∩ Icc 1 t).card : ℝ) = ∑ b ∈ allAddr05 T.n, ((T.remB b ∩ Icc 1 t).card : ℝ) := by
    have heq : T.RemAll ∩ Icc 1 t = (allAddr05 T.n).biUnion (fun b => T.remB b ∩ Icc 1 t) := by
      ext x; simp only [RemAll, mem_inter, mem_biUnion]
      exact ⟨fun ⟨⟨b, hb, hxb⟩, hxt⟩ => ⟨b, hb, hxb, hxt⟩, fun ⟨b, hb, hxb, hxt⟩ => ⟨⟨b, hb, hxb⟩, hxt⟩⟩
    have hpw : Set.PairwiseDisjoint (allAddr05 T.n : Set TH.Addr) (fun b => T.remB b ∩ Icc 1 t) :=
      fun b₁ hb₁ b₂ hb₂ hne => (T.remB_disj hb₁ hb₂ hne).mono inter_subset_left inter_subset_left
    rw [heq, card_biUnion hpw, Nat.cast_sum]
  have hprof_sum : (∑ i ∈ Icc 1 t, T.signR * profile T.n T.s₀ i) =
      ∑ b ∈ allAddr05 T.n, T.signR * TH.ht (tents05 T.n T.s₀ b) t := by
    rw [← mul_sum]
    have hs := TH.sheet_sum T.hLay t
    change T.signR * (∑ i ∈ Icc 1 t, TH.sheet (allAddr05 T.n) (tents05 T.n T.s₀) i) = _
    rw [hs, TH.roof, mul_sum]
  unfold R termB
  rw [sum_sub_distrib, hsum_A, hAdd_sum, hRem_sum, hprof_sum, ← sum_sub_distrib, mul_sum, ← sum_sub_distrib]

private lemma termB_zero (T : TentBuild) {b : TH.Addr} (hb : b ∈ allAddr05 T.n) {t : ℕ}
    (hnot : t ∉ Ioc ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w) ((tents05 T.n T.s₀ b).c + (tents05 T.n T.s₀ b).w)) :
    T.termB b t = 0 := by
  have h1 := T.pick_props hb
  have hwc := (T.hLay.box b hb).1
  simp only [mem_Ioc, not_and_or, not_lt, not_le] at hnot
  have hht0 : TH.ht (tents05 T.n T.s₀ b) t = 0 := by
    unfold TH.ht Nat.dist
    have : (tents05 T.n T.s₀ b).w - ((tents05 T.n T.s₀ b).c - t + (t - (tents05 T.n T.s₀ b).c)) = 0 := by omega
    simp [this]
  unfold termB; rw [hht0, mul_zero, sub_zero]
  rcases hnot with hle | hgt
  · have ha0 : T.addB b ∩ Icc 1 t = ∅ := by
      ext x; simp only [mem_inter, mem_Icc, notMem_empty, iff_false]; rintro ⟨hxa, _, hxt⟩
      have := mem_Ioc.mp (h1.2.2.1 hxa); omega
    have hr0 : T.remB b ∩ Icc 1 t = ∅ := by
      ext x; simp only [mem_inter, mem_Icc, notMem_empty, iff_false]; rintro ⟨hxr, _, hxt⟩
      have := mem_Ioc.mp (h1.2.2.2.1 hxr); omega
    rw [ha0, hr0, card_empty]; ring
  · have ha_sub : T.addB b ⊆ Icc 1 t := fun x hx => by
      have := mem_Ioc.mp (h1.2.2.1 hx); exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hr_sub : T.remB b ⊆ Icc 1 t := fun x hx => by
      have := mem_Ioc.mp (h1.2.2.2.1 hx); exact mem_Icc.mpr ⟨by omega, by omega⟩
    rw [inter_eq_left.mpr ha_sub, inter_eq_left.mpr hr_sub, h1.2.2.2.2]; ring

private lemma R_N (T : TentBuild) : T.R (N05 T.n) = 0 := by
  rw [T.R_eq_sum]
  refine sum_eq_zero fun b hb => ?_
  have h1 := T.pick_props hb
  have hbox := T.hLay.box b hb
  have ha_sub : T.addB b ⊆ Icc 1 (N05 T.n) := h1.1.trans T.hPodd_sub
  have hr_sub : T.remB b ⊆ Icc 1 (N05 T.n) := h1.2.1.trans T.hA0_sub
  have hht0 : TH.ht (tents05 T.n T.s₀ b) (N05 T.n) = 0 := by
    unfold TH.ht Nat.dist
    have : (tents05 T.n T.s₀ b).w - ((tents05 T.n T.s₀ b).c - N05 T.n + (N05 T.n - (tents05 T.n T.s₀ b).c)) = 0 := by omega
    simp [this]
  unfold termB
  rw [inter_eq_left.mpr ha_sub, inter_eq_left.mpr hr_sub, h1.2.2.2.2, hht0]; ring

private lemma rawL_pref (T : TentBuild) {b : TH.Addr} (hb : b ∈ allAddr05 T.n)
    {u : ℕ} (hu : u ∈ Icc 1 (tents05 T.n T.s₀ b).w) :
    ((T.rawL b ∩ Icc 1 ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + u)).card : ℝ) =
    (u : ℝ) * T.dB b - qState (T.supL b) (T.dB b) u := by
  have hu1 : 1 ≤ u := (mem_Icc.mp hu).1
  have huw : u ≤ (tents05 T.n T.s₀ b).w := (mem_Icc.mp hu).2
  have hcard : (T.rawL b ∩ Icc 1 ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + u)).card =
      ((Icc 1 u).filter (fun k => qPick (T.supL b) (T.dB b) k = true)).card := by
    refine card_bij (fun x _ => x - ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w)) ?_ ?_ ?_
    · intro x hx
      rcases mem_image.mp (mem_inter.mp hx).1 with ⟨k, hk, rfl⟩
      have hxI := mem_Icc.mp (mem_inter.mp hx).2
      simp only [mem_filter, mem_Icc] at hk ⊢
      rw [Nat.add_sub_cancel_left]; exact ⟨⟨hk.1.1, by omega⟩, hk.2⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := mem_Ioc.mp (mem_inter.mp (T.rawL_sub hb (mem_inter.mp hx₁).1)).2
      have h2 := mem_Ioc.mp (mem_inter.mp (T.rawL_sub hb (mem_inter.mp hx₂).1)).2
      omega
    · intro k hk; simp only [mem_filter, mem_Icc] at hk
      refine ⟨(tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + k,
        mem_inter.mpr ⟨?_, mem_Icc.mpr ⟨by omega, by omega⟩⟩, Nat.add_sub_cancel_left _ _⟩
      exact mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨hk.1.1, by omega⟩, hk.2⟩, rfl⟩
  rw [hcard]; linarith [qState_conservation (T.supL b) (T.dB b) u]

private lemma rawR_pref (T : TentBuild) {b : TH.Addr} (_hb : b ∈ allAddr05 T.n)
    {v : ℕ} (hv : v ∈ Icc 1 (tents05 T.n T.s₀ b).w) :
    ((T.rawR b ∩ Icc 1 ((tents05 T.n T.s₀ b).c + v)).card : ℝ) =
    (v : ℝ) * T.dB b - qState (T.supR b) (T.dB b) v := by
  have hv1 : 1 ≤ v := (mem_Icc.mp hv).1
  have hvw : v ≤ (tents05 T.n T.s₀ b).w := (mem_Icc.mp hv).2
  have hcard : (T.rawR b ∩ Icc 1 ((tents05 T.n T.s₀ b).c + v)).card =
      ((Icc 1 v).filter (fun k => qPick (T.supR b) (T.dB b) k = true)).card := by
    refine card_bij (fun x _ => x - (tents05 T.n T.s₀ b).c) ?_ ?_ ?_
    · intro x hx
      rcases mem_image.mp (mem_inter.mp hx).1 with ⟨k, hk, rfl⟩
      have hxI := mem_Icc.mp (mem_inter.mp hx).2
      simp only [mem_filter, mem_Icc] at hk ⊢
      rw [Nat.add_sub_cancel_left]; exact ⟨⟨hk.1.1, by omega⟩, hk.2⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := mem_Ioc.mp (mem_inter.mp (T.rawR_sub b (mem_inter.mp hx₁).1)).2
      have h2 := mem_Ioc.mp (mem_inter.mp (T.rawR_sub b (mem_inter.mp hx₂).1)).2
      omega
    · intro k hk; simp only [mem_filter, mem_Icc] at hk
      refine ⟨(tents05 T.n T.s₀ b).c + k,
        mem_inter.mpr ⟨?_, mem_Icc.mpr ⟨by omega, by omega⟩⟩, Nat.add_sub_cancel_left _ _⟩
      exact mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨hk.1.1, by omega⟩, hk.2⟩, rfl⟩
  rw [hcard]; linarith [qState_conservation (T.supR b) (T.dB b) v]

private lemma termB_sq_L (T : TentBuild) {b : TH.Addr} (hb : b ∈ allAddr05 T.n)
    {u : ℕ} (hu : u ∈ Icc 1 (tents05 T.n T.s₀ b).w) :
    (T.termB b ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + u)) ^ 2 ≤
    ((N05 T.n : ℝ) / (m05 T.n : ℝ)) ^ 2 * (2 * (qState (T.supL b) (T.dB b) u) ^ 2 + 32) := by
  obtain ⟨_, _, hmpos⟩ := m05_bounds T.hn10
  have hNpos : (0 : ℝ) < (N05 T.n : ℝ) := by exact_mod_cast N05_pos T.n
  have hm0pos : (0 : ℝ) < (m05 T.n : ℝ) := by exact_mod_cast hmpos
  have hwc := (T.hLay.box b hb).1
  have hu1 : 1 ≤ u := (mem_Icc.mp hu).1
  have huw : u ≤ (tents05 T.n T.s₀ b).w := (mem_Icc.mp hu).2
  obtain ⟨_, _, h1, h2⟩ := T.raw_close hb
  obtain ⟨_, hsubR, _, hprefL, _⟩ := eqLR_props h1 h2
  have hsign : T.termB b ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + u) =
      T.signR * (((N05 T.n : ℝ) / (m05 T.n : ℝ)) *
        (((T.pickL b ∩ Icc 1 ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + u)).card : ℝ) -
         ((T.pickR b ∩ Icc 1 ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + u)).card : ℝ)) -
        TH.ht (tents05 T.n T.s₀ b) ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + u)) := by
    unfold termB addB remB signR
    cases T.sgn
    · simp; ring
    · simp
  have hsign_sq : T.signR ^ 2 = 1 := by unfold signR; cases T.sgn <;> norm_num
  have hR0 : T.pickR b ∩ Icc 1 ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + u) = ∅ := by
    ext x; simp only [mem_inter, mem_Icc, notMem_empty, iff_false]; rintro ⟨hxr, _, hxu⟩
    have := mem_Ioc.mp (mem_inter.mp (T.rawR_sub b (hsubR hxr))).2; omega
  have hht : TH.ht (tents05 T.n T.s₀ b) ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + u) =
      ((N05 T.n : ℝ) / (m05 T.n : ℝ)) * ((u : ℝ) * T.dB b) := by
    unfold TH.ht Nat.dist
    have hd : (tents05 T.n T.s₀ b).w - ((tents05 T.n T.s₀ b).c - ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + u) +
        ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + u - (tents05 T.n T.s₀ b).c)) = u := by omega
    rw [hd]; unfold dB μ₀; field_simp [hNpos.ne', hm0pos.ne']
  rw [hsign, mul_pow, hsign_sq, one_mul, hR0, card_empty, Nat.cast_zero, sub_zero, hht, ← mul_sub, mul_pow]
  have hL1 : ((T.rawL b ∩ Icc 1 ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + u)).card : ℝ) ≤
      ((T.pickL b ∩ Icc 1 ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + u)).card : ℝ) + 1 := by
    exact_mod_cast (hprefL ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + u)).1
  have hL2 : ((T.pickL b ∩ Icc 1 ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + u)).card : ℝ) ≤
      ((T.rawL b ∩ Icc 1 ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + u)).card : ℝ) := by
    exact_mod_cast (hprefL ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + u)).2
  have hraw := T.rawL_pref hb hu
  have hqnn : 0 ≤ qState (T.supL b) (T.dB b) u := qState_nonneg _ (T.dB_pos b).le _
  have habs : |((T.pickL b ∩ Icc 1 ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + u)).card : ℝ) - (u : ℝ) * T.dB b| ≤
      qState (T.supL b) (T.dB b) u + 1 := by rw [abs_le]; constructor <;> linarith
  have hsq : (((T.pickL b ∩ Icc 1 ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + u)).card : ℝ) - (u : ℝ) * T.dB b) ^ 2 ≤
      2 * (qState (T.supL b) (T.dB b) u) ^ 2 + 32 := by
    have h1' : (((T.pickL b ∩ Icc 1 ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + u)).card : ℝ) - (u : ℝ) * T.dB b) ^ 2 ≤
        (qState (T.supL b) (T.dB b) u + 1) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    nlinarith [sq_nonneg (qState (T.supL b) (T.dB b) u - 1)]
  exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)

private lemma termB_sq_R (T : TentBuild) {b : TH.Addr} (hb : b ∈ allAddr05 T.n)
    {v : ℕ} (hv : v ∈ Icc 1 (tents05 T.n T.s₀ b).w) :
    (T.termB b ((tents05 T.n T.s₀ b).c + v)) ^ 2 ≤
    ((N05 T.n : ℝ) / (m05 T.n : ℝ)) ^ 2 * (2 * (qState (T.supR b) (T.dB b) v) ^ 2 + 32) := by
  obtain ⟨_, _, hmpos⟩ := m05_bounds T.hn10
  have hNpos : (0 : ℝ) < (N05 T.n : ℝ) := by exact_mod_cast N05_pos T.n
  have hm0pos : (0 : ℝ) < (m05 T.n : ℝ) := by exact_mod_cast hmpos
  have hwc := (T.hLay.box b hb).1
  have hv1 : 1 ≤ v := (mem_Icc.mp hv).1
  have hvw : v ≤ (tents05 T.n T.s₀ b).w := (mem_Icc.mp hv).2
  obtain ⟨hqL_end, _, h1, h2⟩ := T.raw_close hb
  obtain ⟨hsubL, _, _, hprefL, hprefR⟩ := eqLR_props h1 h2
  have hsign : T.termB b ((tents05 T.n T.s₀ b).c + v) =
      T.signR * (((N05 T.n : ℝ) / (m05 T.n : ℝ)) *
        (((T.pickL b ∩ Icc 1 ((tents05 T.n T.s₀ b).c + v)).card : ℝ) -
         ((T.pickR b ∩ Icc 1 ((tents05 T.n T.s₀ b).c + v)).card : ℝ)) -
        TH.ht (tents05 T.n T.s₀ b) ((tents05 T.n T.s₀ b).c + v)) := by
    unfold termB addB remB signR
    cases T.sgn
    · simp; ring
    · simp
  have hsign_sq : T.signR ^ 2 = 1 := by unfold signR; cases T.sgn <;> norm_num
  have hL_full : T.rawL b ∩ Icc 1 ((tents05 T.n T.s₀ b).c + v) =
      T.rawL b ∩ Icc 1 ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + (tents05 T.n T.s₀ b).w) := by
    have hsub1 : T.rawL b ⊆ Icc 1 ((tents05 T.n T.s₀ b).c + v) := fun x hx => by
      have := mem_Ioc.mp (mem_inter.mp (T.rawL_sub hb hx)).2; exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hsub2 : T.rawL b ⊆ Icc 1 ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + (tents05 T.n T.s₀ b).w) := fun x hx => by
      have := mem_Ioc.mp (mem_inter.mp (T.rawL_sub hb hx)).2; exact mem_Icc.mpr ⟨by omega, by omega⟩
    rw [inter_eq_left.mpr hsub1, inter_eq_left.mpr hsub2]
  have hrawL_end : ((T.rawL b ∩ Icc 1 ((tents05 T.n T.s₀ b).c + v)).card : ℝ) =
      ((tents05 T.n T.s₀ b).w : ℝ) * T.dB b - qState (T.supL b) (T.dB b) (tents05 T.n T.s₀ b).w := by
    rw [hL_full]; exact T.rawL_pref hb (mem_Icc.mpr ⟨wid_pos T.n b.1.1, le_rfl⟩)
  have hrawR_v := T.rawR_pref hb hv
  have hht : TH.ht (tents05 T.n T.s₀ b) ((tents05 T.n T.s₀ b).c + v) =
      ((N05 T.n : ℝ) / (m05 T.n : ℝ)) * ((((tents05 T.n T.s₀ b).w : ℝ) - (v : ℝ)) * T.dB b) := by
    unfold TH.ht Nat.dist
    have hd : (tents05 T.n T.s₀ b).w - ((tents05 T.n T.s₀ b).c - ((tents05 T.n T.s₀ b).c + v) +
        ((tents05 T.n T.s₀ b).c + v - (tents05 T.n T.s₀ b).c)) = (tents05 T.n T.s₀ b).w - v := by omega
    rw [hd, Nat.cast_sub hvw]; unfold dB μ₀; field_simp [hNpos.ne', hm0pos.ne']
  rw [hsign, mul_pow, hsign_sq, one_mul, hht, ← mul_sub, mul_pow]
  have hL1 : ((T.rawL b ∩ Icc 1 ((tents05 T.n T.s₀ b).c + v)).card : ℝ) ≤
      ((T.pickL b ∩ Icc 1 ((tents05 T.n T.s₀ b).c + v)).card : ℝ) + 1 := by exact_mod_cast (hprefL _).1
  have hL2 : ((T.pickL b ∩ Icc 1 ((tents05 T.n T.s₀ b).c + v)).card : ℝ) ≤
      ((T.rawL b ∩ Icc 1 ((tents05 T.n T.s₀ b).c + v)).card : ℝ) := by exact_mod_cast (hprefL _).2
  have hR1 : ((T.rawR b ∩ Icc 1 ((tents05 T.n T.s₀ b).c + v)).card : ℝ) ≤
      ((T.pickR b ∩ Icc 1 ((tents05 T.n T.s₀ b).c + v)).card : ℝ) + 1 := by exact_mod_cast (hprefR _).1
  have hR2 : ((T.pickR b ∩ Icc 1 ((tents05 T.n T.s₀ b).c + v)).card : ℝ) ≤
      ((T.rawR b ∩ Icc 1 ((tents05 T.n T.s₀ b).c + v)).card : ℝ) := by exact_mod_cast (hprefR _).2
  have hqL_nn : 0 ≤ qState (T.supL b) (T.dB b) (tents05 T.n T.s₀ b).w := qState_nonneg _ (T.dB_pos b).le _
  have hqR_nn : 0 ≤ qState (T.supR b) (T.dB b) v := qState_nonneg _ (T.dB_pos b).le _
  have habs : |((T.pickL b ∩ Icc 1 ((tents05 T.n T.s₀ b).c + v)).card : ℝ) -
      ((T.pickR b ∩ Icc 1 ((tents05 T.n T.s₀ b).c + v)).card : ℝ) -
      (((tents05 T.n T.s₀ b).w : ℝ) - (v : ℝ)) * T.dB b| ≤ qState (T.supR b) (T.dB b) v + 4 := by
    rw [abs_le]; constructor <;> linarith
  have hsq : (((T.pickL b ∩ Icc 1 ((tents05 T.n T.s₀ b).c + v)).card : ℝ) -
      ((T.pickR b ∩ Icc 1 ((tents05 T.n T.s₀ b).c + v)).card : ℝ) -
      (((tents05 T.n T.s₀ b).w : ℝ) - (v : ℝ)) * T.dB b) ^ 2 ≤
      2 * (qState (T.supR b) (T.dB b) v) ^ 2 + 32 := by
    have h1' : (((T.pickL b ∩ Icc 1 ((tents05 T.n T.s₀ b).c + v)).card : ℝ) -
        ((T.pickR b ∩ Icc 1 ((tents05 T.n T.s₀ b).c + v)).card : ℝ) -
        (((tents05 T.n T.s₀ b).w : ℝ) - (v : ℝ)) * T.dB b) ^ 2 ≤
        (qState (T.supR b) (T.dB b) v + 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    nlinarith [sq_nonneg (qState (T.supR b) (T.dB b) v - 4)]
  exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)

private lemma sum_errSq_L (T : TentBuild) {m : ℕ} (hm1 : 1 ≤ m) :
    (∑ b ∈ allAddr05 T.n, errSq (T.supL b) T.μ_L (tents05 T.n T.s₀ b).w m) ≤
    errSq (uBool T.U_L) T.μ_L (N05 T.n) m := by
  unfold errSq
  have hper_b : ∀ b ∈ allAddr05 T.n,
      (∑ x ∈ Icc m (tents05 T.n T.s₀ b).w,
        ((((Ioc (x - m) x).filter (fun i => T.supL b i = true)).card : ℝ) - T.μ_L * (m : ℝ)) ^ 2) =
      ∑ y ∈ (Icc m (tents05 T.n T.s₀ b).w).image (fun x => (tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + x),
        ((((Ioc (y - m) y).filter (fun i => uBool T.U_L i = true)).card : ℝ) - T.μ_L * (m : ℝ)) ^ 2 := by
    intro b _
    symm; rw [sum_image (fun _ _ _ _ heq => by omega)]
    refine sum_congr rfl fun x hx => ?_
    have hxm : m ≤ x := (mem_Icc.mp hx).1
    rw [T.card_filter_supL, card_filter_uBool]
    have heq : (tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + (x - m) =
        (tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + x - m := by omega
    rw [heq]
  rw [sum_congr rfl hper_b]
  have hpw : Set.PairwiseDisjoint (allAddr05 T.n : Set TH.Addr)
      (fun b => (Icc m (tents05 T.n T.s₀ b).w).image (fun x => (tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + x)) := by
    intro b₁ hb₁ b₂ hb₂ hne
    have hwc1 := (T.hLay.box b₁ hb₁).1; have hwc2 := (T.hLay.box b₂ hb₂).1
    refine (T.tent_disj hb₁ hb₂ hne).mono ?_ ?_
    · intro y hy; rcases mem_image.mp hy with ⟨x, hx, rfl⟩; have := mem_Icc.mp hx; exact mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro y hy; rcases mem_image.mp hy with ⟨x, hx, rfl⟩; have := mem_Icc.mp hx; exact mem_Ioc.mpr ⟨by omega, by omega⟩
  rw [← sum_biUnion hpw]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
  intro y hy; rcases mem_biUnion.mp hy with ⟨b, hb, hyb⟩
  rcases mem_image.mp hyb with ⟨x, hx, rfl⟩
  have hxI := mem_Icc.mp hx; have hbox := T.hLay.box b hb
  exact mem_Icc.mpr ⟨by omega, by omega⟩

private lemma sum_errSq_R (T : TentBuild) {m : ℕ} (hm1 : 1 ≤ m) :
    (∑ b ∈ allAddr05 T.n, errSq (T.supR b) T.μ_R (tents05 T.n T.s₀ b).w m) ≤
    errSq (uBool T.U_R) T.μ_R (N05 T.n) m := by
  unfold errSq
  have hper_b : ∀ b ∈ allAddr05 T.n,
      (∑ x ∈ Icc m (tents05 T.n T.s₀ b).w,
        ((((Ioc (x - m) x).filter (fun i => T.supR b i = true)).card : ℝ) - T.μ_R * (m : ℝ)) ^ 2) =
      ∑ y ∈ (Icc m (tents05 T.n T.s₀ b).w).image (fun x => (tents05 T.n T.s₀ b).c + x),
        ((((Ioc (y - m) y).filter (fun i => uBool T.U_R i = true)).card : ℝ) - T.μ_R * (m : ℝ)) ^ 2 := by
    intro b _
    symm; rw [sum_image (fun _ _ _ _ heq => by omega)]
    refine sum_congr rfl fun x hx => ?_
    have hxm : m ≤ x := (mem_Icc.mp hx).1
    rw [T.card_filter_supR, card_filter_uBool]
    have heq : (tents05 T.n T.s₀ b).c + (x - m) = (tents05 T.n T.s₀ b).c + x - m := by omega
    rw [heq]
  rw [sum_congr rfl hper_b]
  have hpw : Set.PairwiseDisjoint (allAddr05 T.n : Set TH.Addr)
      (fun b => (Icc m (tents05 T.n T.s₀ b).w).image (fun x => (tents05 T.n T.s₀ b).c + x)) := by
    intro b₁ hb₁ b₂ hb₂ hne
    refine (T.tent_disj hb₁ hb₂ hne).mono ?_ ?_
    · intro y hy; rcases mem_image.mp hy with ⟨x, hx, rfl⟩; have := mem_Icc.mp hx; exact mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro y hy; rcases mem_image.mp hy with ⟨x, hx, rfl⟩; have := mem_Icc.mp hx; exact mem_Ioc.mpr ⟨by omega, by omega⟩
  rw [← sum_biUnion hpw]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
  intro y hy; rcases mem_biUnion.mp hy with ⟨b, hb, hyb⟩
  rcases mem_image.mp hyb with ⟨x, hx, rfl⟩
  have hxI := mem_Icc.mp hx; have hbox := T.hLay.box b hb
  exact mem_Icc.mpr ⟨by omega, by omega⟩

private lemma R_sq_split (T : TentBuild) :
    (∑ t ∈ Icc 1 (N05 T.n), (T.R t) ^ 2) ≤
    ((N05 T.n : ℝ) / (m05 T.n : ℝ)) ^ 2 *
    (∑ b ∈ allAddr05 T.n,
      ((∑ u ∈ Icc 1 (tents05 T.n T.s₀ b).w, (2 * (qState (T.supL b) (T.dB b) u) ^ 2 + 32)) +
       (∑ v ∈ Icc 1 (tents05 T.n T.s₀ b).w, (2 * (qState (T.supR b) (T.dB b) v) ^ 2 + 32)))) := by
  have hpt_sq : ∀ t ∈ Icc 1 (N05 T.n), (T.R t) ^ 2 =
      ∑ b ∈ allAddr05 T.n,
        if t ∈ Ioc ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w) ((tents05 T.n T.s₀ b).c + (tents05 T.n T.s₀ b).w)
        then (T.termB b t) ^ 2 else 0 := by
    intro t _
    by_cases hex : ∃ b ∈ allAddr05 T.n,
        t ∈ Ioc ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w) ((tents05 T.n T.s₀ b).c + (tents05 T.n T.s₀ b).w)
    · obtain ⟨b, hb, htb⟩ := hex
      have hR1 : T.R t = T.termB b t := by
        rw [T.R_eq_sum]
        refine sum_eq_single b (fun c hc hne => T.termB_zero hc fun htc => disjoint_left.mp (T.tent_disj hc hb hne) htc htb)
          (fun h => (h hb).elim)
      have hsum : (∑ c ∈ allAddr05 T.n,
          if t ∈ Ioc ((tents05 T.n T.s₀ c).c - (tents05 T.n T.s₀ c).w) ((tents05 T.n T.s₀ c).c + (tents05 T.n T.s₀ c).w)
          then (T.termB c t) ^ 2 else 0) =
          if t ∈ Ioc ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w) ((tents05 T.n T.s₀ b).c + (tents05 T.n T.s₀ b).w)
          then (T.termB b t) ^ 2 else 0 := by
        refine sum_eq_single b (fun c hc hne => ?_) (fun h => (h hb).elim)
        have hnot : t ∉ Ioc ((tents05 T.n T.s₀ c).c - (tents05 T.n T.s₀ c).w) ((tents05 T.n T.s₀ c).c + (tents05 T.n T.s₀ c).w) :=
          fun htc => disjoint_left.mp (T.tent_disj hc hb hne) htc htb
        simp only [hnot, ↓reduceIte]
      rw [hR1, hsum, ite_eq_left htb]
    · push Not at hex
      have hR0 : T.R t = 0 := by rw [T.R_eq_sum]; exact sum_eq_zero fun b hb => T.termB_zero hb (hex b hb)
      rw [hR0, zero_pow (by decide : 2 ≠ 0)]; symm
      exact sum_eq_zero fun b hb => by simp only [hex b hb, ↓reduceIte]
  rw [sum_congr rfl hpt_sq, sum_comm, mul_sum]
  refine sum_le_sum fun b hb => ?_
  have hbox := T.hLay.box b hb
  have hwc := hbox.1
  have hsubN : Ioc ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w) ((tents05 T.n T.s₀ b).c + (tents05 T.n T.s₀ b).w) ⊆
      Icc 1 (N05 T.n) := fun t htm => by have := mem_Ioc.mp htm; exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hrew1 : (∑ t ∈ Icc 1 (N05 T.n),
      if t ∈ Ioc ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w) ((tents05 T.n T.s₀ b).c + (tents05 T.n T.s₀ b).w)
      then (T.termB b t) ^ 2 else 0) =
      ∑ t ∈ Ioc ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w) ((tents05 T.n T.s₀ b).c + (tents05 T.n T.s₀ b).w), (T.termB b t) ^ 2 := by
    rw [← sum_filter]; congr 1; ext t; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsubN h, h⟩⟩
  have hpart : Ioc ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w) ((tents05 T.n T.s₀ b).c + (tents05 T.n T.s₀ b).w) =
      Ioc ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w) (tents05 T.n T.s₀ b).c ∪
      Ioc (tents05 T.n T.s₀ b).c ((tents05 T.n T.s₀ b).c + (tents05 T.n T.s₀ b).w) := by
    ext t; simp only [mem_union, mem_Ioc]; omega
  have hdj : Disjoint (Ioc ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w) (tents05 T.n T.s₀ b).c)
      (Ioc (tents05 T.n T.s₀ b).c ((tents05 T.n T.s₀ b).c + (tents05 T.n T.s₀ b).w)) := by
    rw [disjoint_left]; intro t h1 h2; simp only [mem_Ioc] at h1 h2; omega
  have hL_rew : (∑ t ∈ Ioc ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w) (tents05 T.n T.s₀ b).c, (T.termB b t) ^ 2) =
      ∑ u ∈ Icc 1 (tents05 T.n T.s₀ b).w, (T.termB b ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + u)) ^ 2 := by
    refine sum_bij (fun t _ => t - ((tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w)) ?_ ?_ ?_ ?_
    · intro t htm; simp only [mem_Ioc, mem_Icc] at htm ⊢; omega
    · intro t₁ ht₁ t₂ ht₂ heq; simp only [mem_Ioc] at ht₁ ht₂; omega
    · intro u hu; simp only [mem_Icc] at hu
      exact ⟨(tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + u, mem_Ioc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel_left _ _⟩
    · intro t htm; simp only [mem_Ioc] at htm; congr 2; omega
  have hR_rew : (∑ t ∈ Ioc (tents05 T.n T.s₀ b).c ((tents05 T.n T.s₀ b).c + (tents05 T.n T.s₀ b).w), (T.termB b t) ^ 2) =
      ∑ v ∈ Icc 1 (tents05 T.n T.s₀ b).w, (T.termB b ((tents05 T.n T.s₀ b).c + v)) ^ 2 := by
    refine sum_bij (fun t _ => t - (tents05 T.n T.s₀ b).c) ?_ ?_ ?_ ?_
    · intro t htm; simp only [mem_Ioc, mem_Icc] at htm ⊢; omega
    · intro t₁ ht₁ t₂ ht₂ heq; simp only [mem_Ioc] at ht₁ ht₂; omega
    · intro v hv; simp only [mem_Icc] at hv
      exact ⟨(tents05 T.n T.s₀ b).c + v, mem_Ioc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel_left _ _⟩
    · intro t htm; simp only [mem_Ioc] at htm; congr 2; omega
  rw [hrew1, hpart, sum_union hdj, hL_rew, hR_rew, mul_add, mul_sum, mul_sum]
  exact add_le_add (sum_le_sum fun u hu => T.termB_sq_L hb hu) (sum_le_sum fun v hv => T.termB_sq_R hb hv)

private lemma sum_q_all_b (T : TentBuild) :
    (∑ b ∈ allAddr05 T.n,
      ((∑ u ∈ Icc 1 (tents05 T.n T.s₀ b).w, (2 * (qState (T.supL b) (T.dB b) u) ^ 2 + 32)) +
       (∑ v ∈ Icc 1 (tents05 T.n T.s₀ b).w, (2 * (qState (T.supR b) (T.dB b) v) ^ 2 + 32)))) ≤
    168 * (T.n : ℝ) * (2 : ℝ) ^ (17 * T.n) +
    (400 * (T.n : ℝ) ^ 2 / (2 : ℝ) ^ (12 * T.n)) * (68 * (T.C_U + T.B₀) * (T.r_max : ℝ) * (N05 T.n : ℝ)) := by
  have hLpos := L05_pos T.hn10
  have hLhi := (L05_bounds T.hn10).2
  have h15 : (1 / 5 : ℝ) / L05 T.n = 2 * ((1 / 10 : ℝ) / L05 T.n) := by ring
  have hγ_bound : ∀ (b : TH.Addr) (μ : ℝ), (1 / 5 : ℝ) / L05 T.n ≤ μ →
      ((9 / 8 : ℝ) * T.dB b / (μ - (9 / 8 : ℝ) * T.dB b)) ^ 2 ≤
      100 * (T.n : ℝ) ^ 2 / (2 : ℝ) ^ (12 * T.n) := by
    intro b μ hμ
    have hdle := T.dB_le b; have htiny := dMax_tiny T.hn
    have hdiff : (1 / 10 : ℝ) / L05 T.n ≤ μ - (9 / 8 : ℝ) * T.dB b := by linarith
    have hnum : (9 / 8 : ℝ) * T.dB b ≤ (9 / 8 : ℝ) * dMax05 T.n := by linarith
    have hnum_nn : 0 ≤ (9 / 8 : ℝ) * T.dB b := mul_nonneg (by norm_num) (T.dB_pos b).le
    have hdMax_nn : 0 ≤ dMax05 T.n := by unfold dMax05; positivity
    have hrat : (9 / 8 : ℝ) * T.dB b / (μ - (9 / 8 : ℝ) * T.dB b) ≤ 10 * (T.n : ℝ) / (2 : ℝ) ^ (6 * T.n) := by
      have h1 : (9 / 8 : ℝ) * T.dB b / (μ - (9 / 8 : ℝ) * T.dB b) ≤
          ((9 / 8 : ℝ) * dMax05 T.n) / ((1 / 10 : ℝ) / L05 T.n) :=
        div_le_div₀ (by positivity) hnum (by positivity) hdiff
      have h2 : ((9 / 8 : ℝ) * dMax05 T.n) / ((1 / 10 : ℝ) / L05 T.n) =
          (90 / 256 : ℝ) * L05 T.n / (2 : ℝ) ^ (6 * T.n) := by
        unfold dMax05; field_simp [hLpos.ne']; ring
      have h3 : (90 / 256 : ℝ) * L05 T.n / (2 : ℝ) ^ (6 * T.n) ≤ 10 * (T.n : ℝ) / (2 : ℝ) ^ (6 * T.n) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      exact h1.trans (h2.le.trans h3)
    have hsq := pow_le_pow_left₀ (div_nonneg hnum_nn (by linarith [div_pos (by norm_num : (0 : ℝ) < 1 / 10) hLpos])) hrat 2
    have hrhs : (10 * (T.n : ℝ) / (2 : ℝ) ^ (6 * T.n)) ^ 2 = 100 * (T.n : ℝ) ^ 2 / (2 : ℝ) ^ (12 * T.n) := by
      rw [div_pow, mul_pow, ← pow_mul]; ring_nf
    linarith
  have hUL_or : T.U_L = T.P_odd ∨ T.U_L = T.A₀ := by unfold U_L; cases T.sgn <;> simp
  have hUR_or : T.U_R = T.P_odd ∨ T.U_R = T.A₀ := by unfold U_R; cases T.sgn <;> simp
  have hq_per_b : ∀ b ∈ allAddr05 T.n,
      (∑ u ∈ Icc 1 (tents05 T.n T.s₀ b).w, (2 * (qState (T.supL b) (T.dB b) u) ^ 2 + 32)) +
      (∑ v ∈ Icc 1 (tents05 T.n T.s₀ b).w, (2 * (qState (T.supR b) (T.dB b) v) ^ 2 + 32)) ≤
      42 * (2 * ((tents05 T.n T.s₀ b).w : ℝ)) +
      (400 * (T.n : ℝ) ^ 2 / (2 : ℝ) ^ (12 * T.n)) *
        ∑ k ∈ range (T.K + 1), if gSeq (r0Tent T.n) k ≤ 4 * T.r_max then
          errSq (T.supL b) T.μ_L (tents05 T.n T.s₀ b).w (gSeq (r0Tent T.n) k) +
          errSq (T.supR b) T.μ_R (tents05 T.n T.s₀ b).w (gSeq (r0Tent T.n) k) else 0 := by
    intro b hb
    have hbox := T.hLay.box b hb
    have hgapL : (9 / 8 : ℝ) * T.dB b < T.μ_L := by
      have := T.dB_le b; have := dMax_tiny T.hn; have := T.μL_lo
      linarith [div_pos (by norm_num : (0 : ℝ) < 1 / 10) hLpos]
    have hgapR : (9 / 8 : ℝ) * T.dB b < T.μ_R := by
      have := T.dB_le b; have := dMax_tiny T.hn; have := T.μR_lo
      linarith [div_pos (by norm_num : (0 : ℝ) < 1 / 10) hLpos]
    have hqL := qState_prefix_l2_le_err_tight (sup := T.supL b) (d := T.dB b) (μ := T.μ_L)
      (T := (tents05 T.n T.s₀ b).w) (W := (tents05 T.n T.s₀ b).w) (r₀ := r0Tent T.n) (r_max := 4 * T.r_max) (K := T.K)
      (T.dB_pos b) hgapL T.hr0_16 le_rfl T.hK
      (fun u r hr hru hu => by
        rw [T.card_filter_supL]
        have heq : (tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + (u - r) =
            (tents05 T.n T.s₀ b).c - (tents05 T.n T.s₀ b).w + u - r := by omega
        rw [heq]
        exact (mul_le_mul_of_nonneg_right (T.dB_le_10 b) (Nat.cast_nonneg r)).trans
          (T.U_gap hUL_or hb hr (by omega) (by omega)))
    have hqR := qState_prefix_l2_le_err_tight (sup := T.supR b) (d := T.dB b) (μ := T.μ_R)
      (T := (tents05 T.n T.s₀ b).w) (W := (tents05 T.n T.s₀ b).w) (r₀ := r0Tent T.n) (r_max := 4 * T.r_max) (K := T.K)
      (T.dB_pos b) hgapR T.hr0_16 le_rfl T.hK
      (fun u r hr hru hu => by
        rw [T.card_filter_supR]
        have heq : (tents05 T.n T.s₀ b).c + (u - r) = (tents05 T.n T.s₀ b).c + u - r := by omega
        rw [heq]
        exact (mul_le_mul_of_nonneg_right (T.dB_le_10 b) (Nat.cast_nonneg r)).trans
          (T.U_gap hUR_or hb hr (by omega) (by omega)))
    dsimp only at hqL hqR
    have h1r0 : (1 + (r0Tent T.n : ℝ) * T.dB b) ^ 2 ≤ 5 / 2 := by
      have hprod : (r0Tent T.n : ℝ) * T.dB b ≤ 1 / 2 := by
        rw [← r0Tent_mul_dMax T.n]; exact mul_le_mul_of_nonneg_left (T.dB_le b) (Nat.cast_nonneg _)
      have hnn : 0 ≤ (r0Tent T.n : ℝ) * T.dB b := mul_nonneg (Nat.cast_nonneg _) (T.dB_pos b).le
      nlinarith
    have hγL := hγ_bound b T.μ_L T.μL_lo
    have hγR := hγ_bound b T.μ_R T.μR_lo
    have hdrop_min : ∀ (sup : ℕ → Bool) (μ : ℝ),
        (∑ k ∈ range (T.K + 1), if gSeq (r0Tent T.n) k ≤ min (tents05 T.n T.s₀ b).w (4 * T.r_max) then errSq sup μ (tents05 T.n T.s₀ b).w (gSeq (r0Tent T.n) k) else 0) ≤
        ∑ k ∈ range (T.K + 1), if gSeq (r0Tent T.n) k ≤ 4 * T.r_max then errSq sup μ (tents05 T.n T.s₀ b).w (gSeq (r0Tent T.n) k) else 0 := by
      intro sup μ; refine sum_le_sum fun k _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 (le_trans h1 (min_le_right _ _))
      · exact errSq_nonneg ..
      · exact le_rfl
    have hcw : ((Icc 1 (tents05 T.n T.s₀ b).w).card : ℝ) = ((tents05 T.n T.s₀ b).w : ℝ) := by
      exact_mod_cast (by rw [Nat.card_Icc]; omega : (Icc 1 (tents05 T.n T.s₀ b).w).card = (tents05 T.n T.s₀ b).w)
    have hL2 : (∑ u ∈ Icc 1 (tents05 T.n T.s₀ b).w, (2 * (qState (T.supL b) (T.dB b) u) ^ 2 + 32)) ≤
        42 * ((tents05 T.n T.s₀ b).w : ℝ) + (400 * (T.n : ℝ) ^ 2 / (2 : ℝ) ^ (12 * T.n)) *
          ∑ k ∈ range (T.K + 1), if gSeq (r0Tent T.n) k ≤ 4 * T.r_max then errSq (T.supL b) T.μ_L (tents05 T.n T.s₀ b).w (gSeq (r0Tent T.n) k) else 0 := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcw]
      have hterm1 : 4 * ((tents05 T.n T.s₀ b).w : ℝ) * (1 + (r0Tent T.n : ℝ) * T.dB b) ^ 2 ≤ 10 * ((tents05 T.n T.s₀ b).w : ℝ) := by
        have hw0 : (0 : ℝ) ≤ ((tents05 T.n T.s₀ b).w : ℝ) := Nat.cast_nonneg _; nlinarith
      have hterm2 : 4 * ((9 / 8 : ℝ) * T.dB b / (T.μ_L - (9 / 8 : ℝ) * T.dB b)) ^ 2 *
          (∑ k ∈ range (T.K + 1), if gSeq (r0Tent T.n) k ≤ min (tents05 T.n T.s₀ b).w (4 * T.r_max) then errSq (T.supL b) T.μ_L (tents05 T.n T.s₀ b).w (gSeq (r0Tent T.n) k) else 0) ≤
          (400 * (T.n : ℝ) ^ 2 / (2 : ℝ) ^ (12 * T.n)) *
          (∑ k ∈ range (T.K + 1), if gSeq (r0Tent T.n) k ≤ 4 * T.r_max then errSq (T.supL b) T.μ_L (tents05 T.n T.s₀ b).w (gSeq (r0Tent T.n) k) else 0) :=
        mul_le_mul (by linarith [hγL, show 4 * (100 * (T.n : ℝ) ^ 2 / (2 : ℝ) ^ (12 * T.n)) = 400 * (T.n : ℝ) ^ 2 / (2 : ℝ) ^ (12 * T.n) by ring])
          (hdrop_min (T.supL b) T.μ_L)
          (sum_nonneg fun _ _ => by split_ifs; exact errSq_nonneg ..; exact le_rfl) (by positivity)
      linarith
    have hR2 : (∑ v ∈ Icc 1 (tents05 T.n T.s₀ b).w, (2 * (qState (T.supR b) (T.dB b) v) ^ 2 + 32)) ≤
        42 * ((tents05 T.n T.s₀ b).w : ℝ) + (400 * (T.n : ℝ) ^ 2 / (2 : ℝ) ^ (12 * T.n)) *
          ∑ k ∈ range (T.K + 1), if gSeq (r0Tent T.n) k ≤ 4 * T.r_max then errSq (T.supR b) T.μ_R (tents05 T.n T.s₀ b).w (gSeq (r0Tent T.n) k) else 0 := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcw]
      have hterm1 : 4 * ((tents05 T.n T.s₀ b).w : ℝ) * (1 + (r0Tent T.n : ℝ) * T.dB b) ^ 2 ≤ 10 * ((tents05 T.n T.s₀ b).w : ℝ) := by
        have hw0 : (0 : ℝ) ≤ ((tents05 T.n T.s₀ b).w : ℝ) := Nat.cast_nonneg _; nlinarith
      have hterm2 : 4 * ((9 / 8 : ℝ) * T.dB b / (T.μ_R - (9 / 8 : ℝ) * T.dB b)) ^ 2 *
          (∑ k ∈ range (T.K + 1), if gSeq (r0Tent T.n) k ≤ min (tents05 T.n T.s₀ b).w (4 * T.r_max) then errSq (T.supR b) T.μ_R (tents05 T.n T.s₀ b).w (gSeq (r0Tent T.n) k) else 0) ≤
          (400 * (T.n : ℝ) ^ 2 / (2 : ℝ) ^ (12 * T.n)) *
          (∑ k ∈ range (T.K + 1), if gSeq (r0Tent T.n) k ≤ 4 * T.r_max then errSq (T.supR b) T.μ_R (tents05 T.n T.s₀ b).w (gSeq (r0Tent T.n) k) else 0) :=
        mul_le_mul (by linarith [hγR, show 4 * (100 * (T.n : ℝ) ^ 2 / (2 : ℝ) ^ (12 * T.n)) = 400 * (T.n : ℝ) ^ 2 / (2 : ℝ) ^ (12 * T.n) by ring])
          (hdrop_min (T.supR b) T.μ_R)
          (sum_nonneg fun _ _ => by split_ifs; exact errSq_nonneg ..; exact le_rfl) (by positivity)
      linarith
    have hcomb_if :
        (∑ k ∈ range (T.K + 1), if gSeq (r0Tent T.n) k ≤ 4 * T.r_max then errSq (T.supL b) T.μ_L (tents05 T.n T.s₀ b).w (gSeq (r0Tent T.n) k) else 0) +
        (∑ k ∈ range (T.K + 1), if gSeq (r0Tent T.n) k ≤ 4 * T.r_max then errSq (T.supR b) T.μ_R (tents05 T.n T.s₀ b).w (gSeq (r0Tent T.n) k) else 0) =
        ∑ k ∈ range (T.K + 1), if gSeq (r0Tent T.n) k ≤ 4 * T.r_max then
          errSq (T.supL b) T.μ_L (tents05 T.n T.s₀ b).w (gSeq (r0Tent T.n) k) +
          errSq (T.supR b) T.μ_R (tents05 T.n T.s₀ b).w (gSeq (r0Tent T.n) k) else 0 := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun k _ => by split_ifs <;> ring
    have hmul_comb : (400 * (T.n : ℝ) ^ 2 / (2 : ℝ) ^ (12 * T.n)) *
        (∑ k ∈ range (T.K + 1), if gSeq (r0Tent T.n) k ≤ 4 * T.r_max then errSq (T.supL b) T.μ_L (tents05 T.n T.s₀ b).w (gSeq (r0Tent T.n) k) else 0) +
        (400 * (T.n : ℝ) ^ 2 / (2 : ℝ) ^ (12 * T.n)) *
        (∑ k ∈ range (T.K + 1), if gSeq (r0Tent T.n) k ≤ 4 * T.r_max then errSq (T.supR b) T.μ_R (tents05 T.n T.s₀ b).w (gSeq (r0Tent T.n) k) else 0) =
        (400 * (T.n : ℝ) ^ 2 / (2 : ℝ) ^ (12 * T.n)) *
        (∑ k ∈ range (T.K + 1), if gSeq (r0Tent T.n) k ≤ 4 * T.r_max then
          errSq (T.supL b) T.μ_L (tents05 T.n T.s₀ b).w (gSeq (r0Tent T.n) k) +
          errSq (T.supR b) T.μ_R (tents05 T.n T.s₀ b).w (gSeq (r0Tent T.n) k) else 0) := by
      rw [← mul_add, hcomb_if]
    linarith [hL2, hR2, hmul_comb]
  have hA0_l2 : ∀ m : ℕ, 1 ≤ m → m ≤ 4 * T.r_max →
      errSq (uBool T.A₀) T.μ₀ (N05 T.n) m ≤ T.B₀ * (m : ℝ) * (N05 T.n : ℝ) := by
    intro m hm1 _
    by_cases hmN : m ≤ N05 T.n
    · exact errSq_of_E05 T.hn10 (by linarith [T.hB0]) hm1 hmN T.hA0_sub T.hA0_card T.hA0_E05
    · push Not at hmN; unfold errSq; rw [Icc_eq_empty (by omega), sum_empty]; have := T.hB0; positivity
  have hUL_l2 : ∀ m : ℕ, 1 ≤ m → m ≤ 4 * T.r_max →
      errSq (uBool T.U_L) T.μ_L (N05 T.n) m ≤ T.C_L * (m : ℝ) * (N05 T.n : ℝ) := by
    unfold U_L μ_L C_L; cases T.sgn; exact hA0_l2; exact T.hPodd_l2
  have hUR_l2 : ∀ m : ℕ, 1 ≤ m → m ≤ 4 * T.r_max →
      errSq (uBool T.U_R) T.μ_R (N05 T.n) m ≤ T.C_R * (m : ℝ) * (N05 T.n : ℝ) := by
    unfold U_R μ_R C_R; cases T.sgn; exact T.hPodd_l2; exact hA0_l2
  have hCL_add_CR : T.C_L + T.C_R = T.C_U + T.B₀ := by
    unfold C_L C_R
    cases T.sgn
    · simp; ring
    · simp
  have hCB0 : 0 ≤ T.C_U + T.B₀ := by linarith [T.hCU, T.hB0]
  have h2 : (∑ k ∈ range (T.K + 1), ∑ b ∈ allAddr05 T.n,
      if gSeq (r0Tent T.n) k ≤ 4 * T.r_max then
        errSq (T.supL b) T.μ_L (tents05 T.n T.s₀ b).w (gSeq (r0Tent T.n) k) +
        errSq (T.supR b) T.μ_R (tents05 T.n T.s₀ b).w (gSeq (r0Tent T.n) k) else 0) ≤
      68 * (T.C_U + T.B₀) * (T.r_max : ℝ) * (N05 T.n : ℝ) := by
    have hstep : ∀ k ∈ range (T.K + 1),
        (∑ b ∈ allAddr05 T.n,
          if gSeq (r0Tent T.n) k ≤ 4 * T.r_max then
            errSq (T.supL b) T.μ_L (tents05 T.n T.s₀ b).w (gSeq (r0Tent T.n) k) +
            errSq (T.supR b) T.μ_R (tents05 T.n T.s₀ b).w (gSeq (r0Tent T.n) k) else 0) ≤
        if gSeq (r0Tent T.n) k ≤ 4 * T.r_max then
          errSq (uBool T.U_L) T.μ_L (N05 T.n) (gSeq (r0Tent T.n) k) +
          errSq (uBool T.U_R) T.μ_R (N05 T.n) (gSeq (r0Tent T.n) k) else 0 := by
      intro k _
      split_ifs with hk
      · rw [sum_add_distrib]
        have hm1 : 1 ≤ gSeq (r0Tent T.n) k := le_trans (by decide : 1 ≤ 16) (le_trans T.hr0_16 (gSeq_ge_r0 k))
        exact add_le_add (T.sum_errSq_L hm1) (T.sum_errSq_R hm1)
      · simp
    have hcol := sum_gSeq_le_of_linear
      (f := fun m => errSq (uBool T.U_L) T.μ_L (N05 T.n) m + errSq (uBool T.U_R) T.μ_R (N05 T.n) m)
      (A := (T.C_U + T.B₀) * (N05 T.n : ℝ)) (r₀ := r0Tent T.n) (r_max := 4 * T.r_max) (K := T.K) (B := 4 * T.r_max)
      T.hr0_16 (by positivity) le_rfl
      (fun m hm1 hm2 => by
        have ha := hUL_l2 m hm1 hm2; have hb := hUR_l2 m hm1 hm2
        have : T.C_L * (m : ℝ) * (N05 T.n : ℝ) + T.C_R * (m : ℝ) * (N05 T.n : ℝ) =
            ((T.C_U + T.B₀) * (N05 T.n : ℝ)) * (m : ℝ) := by rw [← hCL_add_CR]; ring
        linarith)
    have h3 := (sum_le_sum hstep).trans hcol
    push_cast at h3; linarith
  calc
    (∑ b ∈ allAddr05 T.n,
      ((∑ u ∈ Icc 1 (tents05 T.n T.s₀ b).w, (2 * (qState (T.supL b) (T.dB b) u) ^ 2 + 32)) +
       (∑ v ∈ Icc 1 (tents05 T.n T.s₀ b).w, (2 * (qState (T.supR b) (T.dB b) v) ^ 2 + 32))))
      ≤ ∑ b ∈ allAddr05 T.n,
          (42 * (2 * ((tents05 T.n T.s₀ b).w : ℝ)) +
           (400 * (T.n : ℝ) ^ 2 / (2 : ℝ) ^ (12 * T.n)) *
             ∑ k ∈ range (T.K + 1), if gSeq (r0Tent T.n) k ≤ 4 * T.r_max then
               errSq (T.supL b) T.μ_L (tents05 T.n T.s₀ b).w (gSeq (r0Tent T.n) k) +
               errSq (T.supR b) T.μ_R (tents05 T.n T.s₀ b).w (gSeq (r0Tent T.n) k) else 0) :=
          sum_le_sum hq_per_b
    _ = 42 * (∑ b ∈ allAddr05 T.n, 2 * ((tents05 T.n T.s₀ b).w : ℝ)) +
        (400 * (T.n : ℝ) ^ 2 / (2 : ℝ) ^ (12 * T.n)) *
          (∑ k ∈ range (T.K + 1), ∑ b ∈ allAddr05 T.n, if gSeq (r0Tent T.n) k ≤ 4 * T.r_max then
            errSq (T.supL b) T.μ_L (tents05 T.n T.s₀ b).w (gSeq (r0Tent T.n) k) +
            errSq (T.supR b) T.μ_R (tents05 T.n T.s₀ b).w (gSeq (r0Tent T.n) k) else 0) := by
          rw [sum_add_distrib]
          congr 1
          · rw [← mul_sum]
          · rw [← mul_sum, sum_comm]
    _ ≤ 168 * (T.n : ℝ) * (2 : ℝ) ^ (17 * T.n) +
        (400 * (T.n : ℝ) ^ 2 / (2 : ℝ) ^ (12 * T.n)) * (68 * (T.C_U + T.B₀) * (T.r_max : ℝ) * (N05 T.n : ℝ)) := by
          rw [sum_tents05_width]
          have hcoeff : 42 * (4 * (T.n : ℝ) * (2 : ℝ) ^ (17 * T.n)) = 168 * (T.n : ℝ) * (2 : ℝ) ^ (17 * T.n) := by ring
          have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 400 * (T.n : ℝ) ^ 2 / (2 : ℝ) ^ (12 * T.n))
          linarith

private lemma R_l2 (T : TentBuild) : (∑ t ∈ Icc 1 (N05 T.n), (T.R t) ^ 2) ≤ (N05 T.n : ℝ) := by
  have hLhi := (L05_bounds T.hn10).2
  have hCB0 : 0 ≤ T.C_U + T.B₀ := by linarith [T.hCU, T.hB0]
  have hNm_sq : ((N05 T.n : ℝ) / (m05 T.n : ℝ)) ^ 2 ≤ 6400 * (T.n : ℝ) ^ 2 := by
    have h1 := (N_div_m05_bounds T.hn10).2
    have h2 : (N05 T.n : ℝ) / (m05 T.n : ℝ) ≤ 80 * (T.n : ℝ) := by linarith
    have h3 := pow_le_pow_left₀ (by positivity) h2 2; linarith
  have hstep1 := T.R_sq_split.trans (mul_le_mul hNm_sq T.sum_q_all_b
    (sum_nonneg fun _ _ => add_nonneg (sum_nonneg fun _ _ => by positivity) (sum_nonneg fun _ _ => by positivity))
    (by positivity))
  have hn1 : (1 : ℝ) ≤ (T.n : ℝ) := by exact_mod_cast (by have := T.hn; omega : 1 ≤ T.n)
  have hCr0 : 0 ≤ T.C_r := by linarith [T.hCr]
  have hT1 : 6400 * (T.n : ℝ) ^ 2 * (168 * (T.n : ℝ) * (2 : ℝ) ^ (17 * T.n)) ≤ (1 / 2 : ℝ) * (N05 T.n : ℝ) := by
    have hpow : (2 : ℝ) ^ (3 * T.n) * (2 : ℝ) ^ (17 * T.n) = (N05 T.n : ℝ) := by
      unfold N05; push_cast; rw [← pow_add]; congr 1; omega
    have h2le : (2 : ℝ) ^ T.n ≤ (2 : ℝ) ^ (3 * T.n) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : T.n ≤ 3 * T.n)
    have hn36 : (T.n : ℝ) ^ 3 ≤ (T.n : ℝ) ^ 6 := by
      have : (T.n : ℝ) ^ 3 * 1 ≤ (T.n : ℝ) ^ 3 * (T.n : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ hn1) (by positivity)
      linarith
    have h1cb : (1 : ℝ) ≤ (T.C_U + T.B₀) * T.C_r ^ 2 := by
      have hcb : (1 : ℝ) ≤ T.C_U + T.B₀ := by linarith [T.hCU, T.hB0]
      have hcr : (1 : ℝ) ≤ T.C_r ^ 2 := by nlinarith [T.hCr]
      nlinarith
    have hsmall : 2 * 6400 * 168 * (T.n : ℝ) ^ 3 ≤ (2 : ℝ) ^ (3 * T.n) := by
      have hcb : (T.n : ℝ) ^ 3 ≤ (T.C_U + T.B₀) * T.C_r ^ 2 * (T.n : ℝ) ^ 6 := by
        have h1 : (T.n : ℝ) ^ 6 ≤ (T.C_U + T.B₀) * T.C_r ^ 2 * (T.n : ℝ) ^ 6 := by
          have := mul_le_mul_of_nonneg_right h1cb (pow_nonneg (Nat.cast_nonneg (α := ℝ) T.n) 6); linarith
        linarith
      have h12 := T.hn_large
      nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) T.n) 3]
    calc
      6400 * (T.n : ℝ) ^ 2 * (168 * (T.n : ℝ) * (2 : ℝ) ^ (17 * T.n))
        = (1 / 2 : ℝ) * ((2 * 6400 * 168 * (T.n : ℝ) ^ 3) * (2 : ℝ) ^ (17 * T.n)) := by ring
      _ ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ (3 * T.n) * (2 : ℝ) ^ (17 * T.n)) := by gcongr
      _ = (1 / 2 : ℝ) * (N05 T.n : ℝ) := by rw [hpow]
  have hT2 : 6400 * (T.n : ℝ) ^ 2 * ((400 * (T.n : ℝ) ^ 2 / (2 : ℝ) ^ (12 * T.n)) *
      (68 * (T.C_U + T.B₀) * (T.r_max : ℝ) * (N05 T.n : ℝ))) ≤ (1 / 2 : ℝ) * (N05 T.n : ℝ) := by
    have hrm_le : (T.r_max : ℝ) ≤ 20 * T.C_r * (T.n : ℝ) * (2 : ℝ) ^ (10 * T.n) := by
      have := mul_le_mul_of_nonneg_left hLhi (by positivity : 0 ≤ T.C_r * (2 : ℝ) ^ (10 * T.n))
      linarith [T.hr_hi]
    have hpow12 : (2 : ℝ) ^ (12 * T.n) = (2 : ℝ) ^ (2 * T.n) * (2 : ℝ) ^ (10 * T.n) := by
      rw [← pow_add]; congr 1; omega
    have h2le : (2 : ℝ) ^ T.n ≤ (2 : ℝ) ^ (2 * T.n) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : T.n ≤ 2 * T.n)
    have hCr_le : T.C_r ≤ T.C_r ^ 2 := by nlinarith [T.hCr]
    have hn56 : (T.n : ℝ) ^ 5 ≤ (T.n : ℝ) ^ 6 := by
      have : (T.n : ℝ) ^ 5 * 1 ≤ (T.n : ℝ) ^ 5 * (T.n : ℝ) := mul_le_mul_of_nonneg_left hn1 (by positivity)
      linarith
    have hsmall : 2 * 6400 * 400 * 68 * 20 * (T.C_U + T.B₀) * T.C_r * (T.n : ℝ) ^ 5 ≤ (2 : ℝ) ^ (2 * T.n) := by
      have h1 : (T.C_U + T.B₀) * T.C_r * (T.n : ℝ) ^ 5 ≤ (T.C_U + T.B₀) * T.C_r ^ 2 * (T.n : ℝ) ^ 6 := by
        have hb : T.C_r * (T.n : ℝ) ^ 5 ≤ T.C_r ^ 2 * (T.n : ℝ) ^ 6 :=
          mul_le_mul hCr_le hn56 (by positivity) (by positivity)
        have := mul_le_mul_of_nonneg_left hb hCB0; linarith
      have h2 : (2 * 6400 * 400 * 68 * 20 : ℝ) ≤ 10 ^ 12 := by norm_num
      have h12 := T.hn_large
      nlinarith [mul_nonneg (by positivity : 0 ≤ (T.C_U + T.B₀) * T.C_r ^ 2) (by positivity : 0 ≤ (T.n : ℝ) ^ 6)]
    have h10pos : (0 : ℝ) < (2 : ℝ) ^ (10 * T.n) := by positivity
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * T.n) := by positivity
    calc
      6400 * (T.n : ℝ) ^ 2 * ((400 * (T.n : ℝ) ^ 2 / (2 : ℝ) ^ (12 * T.n)) *
          (68 * (T.C_U + T.B₀) * (T.r_max : ℝ) * (N05 T.n : ℝ)))
        ≤ 6400 * (T.n : ℝ) ^ 2 * ((400 * (T.n : ℝ) ^ 2 / (2 : ℝ) ^ (12 * T.n)) *
          (68 * (T.C_U + T.B₀) * (20 * T.C_r * (T.n : ℝ) * (2 : ℝ) ^ (10 * T.n)) * (N05 T.n : ℝ))) := by gcongr
      _ = ((1 / 2 : ℝ) * (2 * 6400 * 400 * 68 * 20 * (T.C_U + T.B₀) * T.C_r * (T.n : ℝ) ^ 5) / (2 : ℝ) ^ (2 * T.n)) * (N05 T.n : ℝ) := by
          rw [hpow12]; field_simp [h10pos.ne', h2pos.ne']
      _ ≤ ((1 / 2 : ℝ) * (2 : ℝ) ^ (2 * T.n) / (2 : ℝ) ^ (2 * T.n)) * (N05 T.n : ℝ) := by gcongr
      _ = (1 / 2 : ℝ) * (N05 T.n : ℝ) := by field_simp [h2pos.ne']
  linarith

private lemma A_E05 (T : TentBuild) :
    E05 (3 * T.B₀ + 1200) (N05 T.n) (a05 (N05 T.n) (m05 T.n) T.A) := by
  intro h hh
  obtain ⟨hh1, hhN⟩ := mem_Icc.mp hh
  have hE0 := T.hA0_E05 h hh
  have hEp := profile_energy T.hn10 T.hs₀_hi h hh
  have hsign_sq : T.signR ^ 2 = 1 := by unfold signR; cases T.sgn <;> norm_num
  let Dr : ℕ → ℝ := fun x =>
    ∑ j ∈ range h, if x - j ∈ Icc 1 (N05 T.n) then
      (a05 (N05 T.n) (m05 T.n) T.A (x - j) - a05 (N05 T.n) (m05 T.n) T.A₀ (x - j) - T.signR * profile T.n T.s₀ (x - j)) else 0
  have hDr_eq : ∀ x : ℕ, Dr x = T.R (min x (N05 T.n)) - T.R (min (x - h) (N05 T.n)) := by
    intro x
    dsimp only [Dr, R]
    rw [window_eq_D (fun i => a05 (N05 T.n) (m05 T.n) T.A i - a05 (N05 T.n) (m05 T.n) T.A₀ i - T.signR * profile T.n T.s₀ i) (N05 T.n) h x]
    unfold TH.D
    set f : ℕ → ℝ := fun i => a05 (N05 T.n) (m05 T.n) T.A i - a05 (N05 T.n) (m05 T.n) T.A₀ i - T.signR * profile T.n T.s₀ i
    have hpart : Icc 1 (min x (N05 T.n)) =
        Icc 1 (min (x - h) (N05 T.n)) ∪ Ioc (x - h) (min x (N05 T.n)) := by
      ext i; simp only [mem_union, mem_Icc, mem_Ioc]; omega
    have hdj : Disjoint (Icc 1 (min (x - h) (N05 T.n))) (Ioc (x - h) (min x (N05 T.n))) := by
      rw [disjoint_left]; intro i h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
    have hsum := sum_union (f := f) hdj; rw [← hpart] at hsum; linarith
  have hDr_l2 : (∑ x ∈ Icc 1 (N05 T.n + h), (Dr x) ^ 2) ≤ 4 * (N05 T.n : ℝ) := by
    have h1 : (∑ x ∈ Icc 1 (N05 T.n + h), (T.R (min x (N05 T.n))) ^ 2) = ∑ t ∈ Icc 1 (N05 T.n), (T.R t) ^ 2 := by
      have hsp : Icc 1 (N05 T.n + h) = Icc 1 (N05 T.n) ∪ Icc (N05 T.n + 1) (N05 T.n + h) := by
        ext x; simp only [mem_Icc, mem_union]; omega
      have hdj : Disjoint (Icc 1 (N05 T.n)) (Icc (N05 T.n + 1) (N05 T.n + h)) := by
        rw [disjoint_left]; intro x h1 h2; simp only [mem_Icc] at h1 h2; omega
      rw [hsp, sum_union hdj]
      have hz : (∑ x ∈ Icc (N05 T.n + 1) (N05 T.n + h), (T.R (min x (N05 T.n))) ^ 2) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        rw [min_eq_right (by have := (mem_Icc.mp hx).1; omega), T.R_N]; norm_num
      rw [hz, add_zero]
      exact sum_congr rfl fun x hx => by rw [min_eq_left (mem_Icc.mp hx).2]
    have h2 : (∑ x ∈ Icc 1 (N05 T.n + h), (T.R (min (x - h) (N05 T.n))) ^ 2) = ∑ t ∈ Icc 1 (N05 T.n), (T.R t) ^ 2 := by
      have hsp : Icc 1 (N05 T.n + h) = Icc 1 h ∪ Icc (h + 1) (N05 T.n + h) := by
        ext x; simp only [mem_Icc, mem_union]; omega
      have hdj : Disjoint (Icc 1 h) (Icc (h + 1) (N05 T.n + h)) := by
        rw [disjoint_left]; intro x h1 h2; simp only [mem_Icc] at h1 h2; omega
      rw [hsp, sum_union hdj]
      have hz : (∑ x ∈ Icc 1 h, (T.R (min (x - h) (N05 T.n))) ^ 2) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        rw [Nat.sub_eq_zero_of_le (mem_Icc.mp hx).2, min_eq_left (Nat.zero_le _), T.R_zero]; norm_num
      rw [hz, zero_add]
      refine sum_bij (fun x _ => x - h) ?_ ?_ ?_ ?_
      · intro x hx; simp only [mem_Icc] at hx ⊢; omega
      · intro x₁ hx₁ x₂ hx₂ heq; simp only [mem_Icc] at hx₁ hx₂; omega
      · intro t ht; simp only [mem_Icc] at ht
        exact ⟨t + h, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro x hx; simp only [mem_Icc] at hx; rw [min_eq_left (by omega)]
    have hpt : ∀ x ∈ Icc 1 (N05 T.n + h), (Dr x) ^ 2 ≤
        2 * (T.R (min x (N05 T.n))) ^ 2 + 2 * (T.R (min (x - h) (N05 T.n))) ^ 2 := by
      intro x _; rw [hDr_eq x]
      nlinarith [sq_nonneg (T.R (min x (N05 T.n)) + T.R (min (x - h) (N05 T.n)))]
    calc
      _ ≤ ∑ x ∈ Icc 1 (N05 T.n + h), (2 * (T.R (min x (N05 T.n))) ^ 2 + 2 * (T.R (min (x - h) (N05 T.n))) ^ 2) :=
          sum_le_sum hpt
      _ = 2 * (∑ x ∈ Icc 1 (N05 T.n + h), (T.R (min x (N05 T.n))) ^ 2) +
          2 * (∑ x ∈ Icc 1 (N05 T.n + h), (T.R (min (x - h) (N05 T.n))) ^ 2) := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ = 4 * ∑ t ∈ Icc 1 (N05 T.n), (T.R t) ^ 2 := by rw [h1, h2]; ring
      _ ≤ 4 * (N05 T.n : ℝ) := by linarith [T.R_l2]
  have hpt_E : ∀ x ∈ Icc 1 (N05 T.n + h),
      (∑ j ∈ range h, if x - j ∈ Icc 1 (N05 T.n) then a05 (N05 T.n) (m05 T.n) T.A (x - j) else 0) ^ 2 ≤
      3 * (∑ j ∈ range h, if x - j ∈ Icc 1 (N05 T.n) then a05 (N05 T.n) (m05 T.n) T.A₀ (x - j) else 0) ^ 2 +
      3 * (∑ j ∈ range h, if x - j ∈ Icc 1 (N05 T.n) then profile T.n T.s₀ (x - j) else 0) ^ 2 +
      3 * (Dr x) ^ 2 := by
    intro x _
    have hsplit : (∑ j ∈ range h, if x - j ∈ Icc 1 (N05 T.n) then a05 (N05 T.n) (m05 T.n) T.A (x - j) else 0) =
        (∑ j ∈ range h, if x - j ∈ Icc 1 (N05 T.n) then a05 (N05 T.n) (m05 T.n) T.A₀ (x - j) else 0) +
        T.signR * (∑ j ∈ range h, if x - j ∈ Icc 1 (N05 T.n) then profile T.n T.s₀ (x - j) else 0) + Dr x := by
      dsimp only [Dr]; rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hsplit]
    have h3 : ∀ u v w : ℝ, (u + T.signR * v + w) ^ 2 ≤ 3 * u ^ 2 + 3 * v ^ 2 + 3 * w ^ 2 := by
      intro u v w
      have h1 : (u + T.signR * v + w) ^ 2 ≤ 3 * u ^ 2 + 3 * (T.signR * v) ^ 2 + 3 * w ^ 2 := by
        nlinarith [sq_nonneg (u - T.signR * v), sq_nonneg (u - w), sq_nonneg (T.signR * v - w)]
      rw [mul_pow, hsign_sq, one_mul] at h1; exact h1
    exact h3 _ _ _
  have hlog : (1 / 4 : ℝ) ≤ (Real.log (2 * (N05 T.n : ℝ) / (h : ℝ))) ^ 2 := by
    have := log_ratio_large_h hh1 hhN; nlinarith
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
  have hDr_abs : 12 * (N05 T.n : ℝ) ≤ 48 * (h : ℝ) * (N05 T.n : ℝ) * (Real.log (2 * (N05 T.n : ℝ) / (h : ℝ))) ^ 2 := by
    have h1 : (1 / 4 : ℝ) ≤ (h : ℝ) * (Real.log (2 * (N05 T.n : ℝ) / (h : ℝ))) ^ 2 := by nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) (N05 T.n)]
  calc
    (∑ x ∈ Icc 1 (N05 T.n + h), (∑ j ∈ range h, if x - j ∈ Icc 1 (N05 T.n) then a05 (N05 T.n) (m05 T.n) T.A (x - j) else 0) ^ 2)
      ≤ ∑ x ∈ Icc 1 (N05 T.n + h),
          (3 * (∑ j ∈ range h, if x - j ∈ Icc 1 (N05 T.n) then a05 (N05 T.n) (m05 T.n) T.A₀ (x - j) else 0) ^ 2 +
           3 * (∑ j ∈ range h, if x - j ∈ Icc 1 (N05 T.n) then profile T.n T.s₀ (x - j) else 0) ^ 2 +
           3 * (Dr x) ^ 2) := sum_le_sum hpt_E
    _ = 3 * (∑ x ∈ Icc 1 (N05 T.n + h), (∑ j ∈ range h, if x - j ∈ Icc 1 (N05 T.n) then a05 (N05 T.n) (m05 T.n) T.A₀ (x - j) else 0) ^ 2) +
        3 * (∑ x ∈ Icc 1 (N05 T.n + h), (∑ j ∈ range h, if x - j ∈ Icc 1 (N05 T.n) then profile T.n T.s₀ (x - j) else 0) ^ 2) +
        3 * (∑ x ∈ Icc 1 (N05 T.n + h), (Dr x) ^ 2) := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    _ ≤ 3 * (T.B₀ * (h : ℝ) * (N05 T.n : ℝ) * (Real.log (2 * (N05 T.n : ℝ) / (h : ℝ))) ^ 2) +
        3 * (384 * (h : ℝ) * (N05 T.n : ℝ) * (Real.log (2 * (N05 T.n : ℝ) / (h : ℝ))) ^ 2) +
        3 * (4 * (N05 T.n : ℝ)) := by linarith
    _ ≤ (3 * T.B₀ + 1200) * (h : ℝ) * (N05 T.n : ℝ) * (Real.log (2 * (N05 T.n : ℝ) / (h : ℝ))) ^ 2 := by linarith

end TentBuild

/-! ### 4. Main Theorem: `coupled_tents_realize` -/

/-- Main coupled tent realization theorem: given large-balanced `A₀` and disjoint `P_odd`, selects a
good shift `s₀ ∈ Icc (2^(17*n)) (2^(18*n))` and constructs BOTH `A₊` and `A₋` simultaneously with
exact large-block counts `mBlk n j`, `E05 (3 * B₀ + 1200)`, and `L²` initial-sum tracking error `≤ N05 n`. -/
theorem coupled_tents_realize {n r_max : ℕ} {μ_odd C_U C_r B₀ : ℝ} {A₀ P_odd : Finset ℕ}
    (hn : 20 ≤ n) (hCU : 1 ≤ C_U) (hCr : 1 ≤ C_r) (hB0 : 1 ≤ B₀)
    (hr_hi : (r_max : ℝ) ≤ C_r * (2 : ℝ) ^ (10 * n) * L05 n)
    (hn_large : 10 ^ 12 * (C_U + B₀) * C_r ^ 2 * (n : ℝ) ^ 6 ≤ (2 : ℝ) ^ n)
    (hA0_sub : A₀ ⊆ Icc 1 (N05 n)) (hPodd_sub : P_odd ⊆ Icc 1 (N05 n)) (hdisj : Disjoint A₀ P_odd)
    (hA0_blk : ∀ j < 2 ^ n, (A₀ ∩ Ioc (j * w05 n) ((j + 1) * w05 n)).card = mBlk n j)
    (hA0_card : A₀.card = m05 n)
    (hA0_E05 : E05 B₀ (N05 n) (a05 (N05 n) (m05 n) A₀))
    (hA0_gap : ∀ j < 2 ^ n, ∀ u r : ℕ,
      4 * r_max ≤ r → r ≤ u - j * w05 n → u ≤ (j + 1) * w05 n - 2 ^ (16 * n + 1) →
      (1 / 10 : ℝ) / L05 n * (r : ℝ) ≤ ((A₀ ∩ Ioc (u - r) u).card : ℝ))
    (hPodd_gap : ∀ u r : ℕ, r_max ≤ r → r ≤ u → u ≤ N05 n →
      (2 / 5 : ℝ) / L05 n * (r : ℝ) ≤ ((P_odd ∩ Ioc (u - r) u).card : ℝ))
    (hμ_odd : (1 / 5 : ℝ) / L05 n ≤ μ_odd)
    (hPodd_l2 : ∀ m : ℕ, 1 ≤ m → m ≤ 4 * r_max →
      errSq (uBool P_odd) μ_odd (N05 n) m ≤ C_U * (m : ℝ) * (N05 n : ℝ)) :
    ∃ s₀ ∈ Icc (2 ^ (17 * n)) (2 ^ (18 * n)),
    ∃ A_pos A_neg : Finset ℕ,
      A_pos ⊆ A₀ ∪ P_odd ∧ A_neg ⊆ A₀ ∪ P_odd ∧
      (∀ j < 2 ^ n, (A_pos ∩ Ioc (j * w05 n) ((j + 1) * w05 n)).card = mBlk n j) ∧
      (∀ j < 2 ^ n, (A_neg ∩ Ioc (j * w05 n) ((j + 1) * w05 n)).card = mBlk n j) ∧
      A_pos.card = m05 n ∧ A_neg.card = m05 n ∧
      E05 (3 * B₀ + 1200) (N05 n) (a05 (N05 n) (m05 n) A_pos) ∧
      E05 (3 * B₀ + 1200) (N05 n) (a05 (N05 n) (m05 n) A_neg) ∧
      (∑ t ∈ Icc 1 (N05 n),
        (∑ i ∈ Icc 1 t, (a05 (N05 n) (m05 n) A_pos i - a05 (N05 n) (m05 n) A₀ i - profile n s₀ i)) ^ 2) ≤ (N05 n : ℝ) ∧
      (∑ t ∈ Icc 1 (N05 n),
        (∑ i ∈ Icc 1 t, (a05 (N05 n) (m05 n) A_neg i - a05 (N05 n) (m05 n) A₀ i + profile n s₀ i)) ^ 2) ≤ (N05 n : ℝ) := by
  have hn10 : 10 ≤ n := by omega
  have hr0_16 : 16 ≤ r0Tent n := by unfold r0Tent; exact Nat.le_mul_of_pos_right 16 (by positivity)
  have hrm_17 : 4 * r_max ≤ 2 ^ (17 * n) := by
    have hLhi := (L05_bounds hn10).2
    have hCr0 : 0 ≤ C_r := by linarith
    have h1 : (4 * r_max : ℝ) ≤ 80 * C_r * (n : ℝ) * (2 : ℝ) ^ (10 * n) := by
      have := mul_le_mul_of_nonneg_left hLhi (by positivity : 0 ≤ C_r * (2 : ℝ) ^ (10 * n))
      linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hCB1 : (1 : ℝ) ≤ C_U + B₀ := by linarith
    have hCr_le : C_r ≤ C_r ^ 2 := by nlinarith
    have hn16 : (n : ℝ) ≤ (n : ℝ) ^ 6 := by
      have : (n : ℝ) * 1 ≤ (n : ℝ) * (n : ℝ) ^ 5 := mul_le_mul_of_nonneg_left (one_le_pow₀ hn1) (by positivity)
      linarith
    have h2le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (7 * n) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n ≤ 7 * n)
    have hsmall : 80 * C_r * (n : ℝ) ≤ (2 : ℝ) ^ (7 * n) := by
      have hstep : C_r * (n : ℝ) ≤ (C_U + B₀) * C_r ^ 2 * (n : ℝ) ^ 6 := by
        have hcn : C_r * (n : ℝ) ≤ C_r ^ 2 * (n : ℝ) ^ 6 := mul_le_mul hCr_le hn16 (by positivity) (by positivity)
        nlinarith [mul_nonneg (by positivity : 0 ≤ C_r ^ 2) (by positivity : 0 ≤ (n : ℝ) ^ 6)]
      nlinarith
    have hpow17 : (2 : ℝ) ^ (7 * n) * (2 : ℝ) ^ (10 * n) = (2 : ℝ) ^ (17 * n) := by
      rw [← pow_add]; congr 1; omega
    have hR : ((4 * r_max : ℕ) : ℝ) ≤ ((2 ^ (17 * n) : ℕ) : ℝ) := by
      push_cast
      calc
        4 * (r_max : ℝ) ≤ 80 * C_r * (n : ℝ) * (2 : ℝ) ^ (10 * n) := h1
        _ ≤ (2 : ℝ) ^ (7 * n) * (2 : ℝ) ^ (10 * n) := mul_le_mul_of_nonneg_right hsmall (by positivity)
        _ = (2 : ℝ) ^ (17 * n) := hpow17
    exact_mod_cast hR
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 4 * r_max < gSeq (r0Tent n) (K + 1) := by
    refine ⟨4 * r_max, ?_⟩
    have hmono := gSeq_strict_mono (by omega : 8 ≤ r0Tent n)
    have hge : ∀ k, r0Tent n + k ≤ gSeq (r0Tent n) k := by
      intro k; induction k with
      | zero => simp [gSeq]
      | succ k ih => have := hmono k; omega
    have := hge (4 * r_max + 1); omega
  have hn_shift : 10 ^ 12 * (C_U + B₀) * (n : ℝ) ^ 4 ≤ (2 : ℝ) ^ n := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hCr1 : (1 : ℝ) ≤ C_r ^ 2 := by nlinarith
    have hn46 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 6 := by
      have : (n : ℝ) ^ 4 * 1 ≤ (n : ℝ) ^ 4 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hn1) (by positivity)
      linarith
    have h1 : (C_U + B₀) * (n : ℝ) ^ 4 ≤ (C_U + B₀) * C_r ^ 2 * (n : ℝ) ^ 6 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ C_U + B₀) (by positivity : 0 ≤ (n : ℝ) ^ 6)]
    linarith
  obtain ⟨s₀, hs₀, hgood⟩ := pick_good_shift hn hCU hB0 hrm_17 hK hn_shift hA0_sub hA0_card hA0_E05 hμ_odd hPodd_l2
  obtain ⟨hs₀_lo, hs₀_hi⟩ := mem_Icc.mp hs₀
  let Tpos : TentBuild :=
    { sgn := true, n := n, r_max := r_max, K := K, s₀ := s₀, μ_odd := μ_odd, C_U := C_U, C_r := C_r, B₀ := B₀,
      A₀ := A₀, P_odd := P_odd, hn := hn, hCU := hCU, hCr := hCr, hB0 := hB0, hr_hi := hr_hi, hK := hK,
      hn_large := hn_large, hs₀_lo := hs₀_lo, hs₀_hi := hs₀_hi, hA0_sub := hA0_sub, hPodd_sub := hPodd_sub,
      hdisj := hdisj, hA0_blk := hA0_blk, hA0_card := hA0_card, hA0_E05 := hA0_E05, hA0_gap := hA0_gap,
      hPodd_gap := hPodd_gap, hμ_odd := hμ_odd, hPodd_l2 := hPodd_l2, hgood := hgood }
  let Tneg : TentBuild :=
    { sgn := false, n := n, r_max := r_max, K := K, s₀ := s₀, μ_odd := μ_odd, C_U := C_U, C_r := C_r, B₀ := B₀,
      A₀ := A₀, P_odd := P_odd, hn := hn, hCU := hCU, hCr := hCr, hB0 := hB0, hr_hi := hr_hi, hK := hK,
      hn_large := hn_large, hs₀_lo := hs₀_lo, hs₀_hi := hs₀_hi, hA0_sub := hA0_sub, hPodd_sub := hPodd_sub,
      hdisj := hdisj, hA0_blk := hA0_blk, hA0_card := hA0_card, hA0_E05 := hA0_E05, hA0_gap := hA0_gap,
      hPodd_gap := hPodd_gap, hμ_odd := hμ_odd, hPodd_l2 := hPodd_l2, hgood := hgood }
  have hAp_R := Tpos.R_l2
  have hAn_R := Tneg.R_l2
  dsimp only [TentBuild.R, TentBuild.signR, Tpos, Tneg] at hAp_R hAn_R
  simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, sub_neg_eq_add] at hAp_R hAn_R
  exact ⟨s₀, hs₀, Tpos.A, Tneg.A, Tpos.A_sub, Tneg.A_sub, fun j hj => Tpos.A_blk hj, fun j hj => Tneg.A_blk hj,
    Tpos.A_card, Tneg.A_card, Tpos.A_E05, Tneg.A_E05, hAp_R, hAn_R⟩

end X05TentRealize
