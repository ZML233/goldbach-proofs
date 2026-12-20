import Mathlib
import Conjectures.TriangleLogSaving.X05.MacroBase


-- SPDX-License-Identifier: Apache-2.0

noncomputable section

namespace X05Macro

open Finset X05Tents X05Queue
open scoped Classical

/-! ### 5. Block Partition & Bundled Macro-Block Context -/

lemma blocks_pairwiseDisjoint (n : ℕ) :
    Set.PairwiseDisjoint (range (2 ^ n) : Set ℕ) (fun j => Ioc (j * w05 n) ((j + 1) * w05 n)) := by
  intro j₁ _ j₂ _ hne
  rw [Function.onFun, disjoint_left]; intro x h1 h2
  simp only [mem_Ioc] at h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (j₁ + 1) * w05 n ≤ j₂ * w05 n := Nat.mul_le_mul_right _ hlt; omega
  · have : (j₂ + 1) * w05 n ≤ j₁ * w05 n := Nat.mul_le_mul_right _ hgt; omega

lemma Icc_N05_eq_biUnion_blocks (n : ℕ) :
    Icc 1 (N05 n) = (range (2 ^ n)).biUnion (fun j => Ioc (j * w05 n) ((j + 1) * w05 n)) := by
  ext x; simp only [mem_Icc, mem_biUnion, mem_range, mem_Ioc]
  constructor
  · intro ⟨hx1, hxN⟩
    refine ⟨(x - 1) / w05 n, ?_, ?_, ?_⟩
    · have : x - 1 < 2 ^ n * w05 n := by rw [N05_eq_mul_w05]; omega
      exact (Nat.div_lt_iff_lt_mul (w05_pos n)).mpr this
    · have := Nat.div_mul_le_self (x - 1) (w05 n); omega
    · have hdiv := Nat.div_add_mod (x - 1) (w05 n)
      have hmod := Nat.mod_lt (x - 1) (w05_pos n)
      have hcomm : ((x - 1) / w05 n + 1) * w05 n = w05 n * ((x - 1) / w05 n) + w05 n := by ring
      omega
  · rintro ⟨j, hj, hlo, hhi⟩
    have : (j + 1) * w05 n ≤ N05 n := by rw [← N05_eq_mul_w05]; exact Nat.mul_le_mul_right _ hj
    omega

lemma sum_Icc_N05_eq_blocks (n : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ Icc 1 (N05 n), f x) = ∑ j ∈ range (2 ^ n), ∑ t ∈ Icc 1 (w05 n), f (j * w05 n + t) := by
  rw [Icc_N05_eq_biUnion_blocks n, sum_biUnion (blocks_pairwiseDisjoint n)]
  refine sum_congr rfl fun j _ => ?_
  refine (sum_bij (fun t _ => j * w05 n + t) ?_ ?_ ?_ ?_).symm
  · intro t ht; simp only [mem_Icc, mem_Ioc] at ht ⊢
    have : (j + 1) * w05 n = j * w05 n + w05 n := by ring
    omega
  · intro t₁ _ t₂ _ h; omega
  · intro x hx; simp only [mem_Ioc] at hx
    have : (j + 1) * w05 n = j * w05 n + w05 n := by ring
    exact ⟨x - j * w05 n, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _; rfl

/-- Bundled large-block realization state for modular `E05` proofs. -/
private structure MacroBuild where
  n : ℕ
  r_max : ℕ
  μ : ℝ
  C_U : ℝ
  C_r : ℝ
  U : Finset ℕ
  s : ℕ
  top : ℕ → Finset ℕ
  hn : 20 ≤ n
  hCU : 1 ≤ C_U
  hCr : 1 ≤ C_r
  hr_lo : (40 : ℝ) * L05 n ≤ (r_max : ℝ)
  hr_hi : (r_max : ℝ) ≤ C_r * (2 : ℝ) ^ (10 * n) * L05 n
  hn_large : 10 ^ 12 * C_U * C_r ^ 3 * (n : ℝ) ^ 4 ≤ (2 : ℝ) ^ n
  hUsub : U ⊆ Icc 1 (N05 n)
  hμ : (9 / 20 : ℝ) / L05 n ≤ μ
  hgap : ∀ u r : ℕ, r_max ≤ r → r ≤ u → u ≤ N05 n →
    (2 / 5 : ℝ) / L05 n * (r : ℝ) ≤ ((U ∩ Ioc (u - r) u).card : ℝ)
  hl2 : ∀ m : ℕ, 1 ≤ m → m ≤ r_max →
    errSq (uBool U) μ (N05 n) m ≤ C_U * (m : ℝ) * (N05 n : ℝ)
  hs_lo : 2 ^ (16 * n) ≤ s
  hs_hi : s ≤ 2 ^ (16 * n + 1)
  hPhi0 : (∑ j ∈ range (2 ^ n), ((qFwd U n j (w05 n - s)) ^ 2 + (qBwd U n j s) ^ 2)) ≤
    8736 * C_U * (r_max : ℝ) * (N05 n : ℝ) / (2 : ℝ) ^ (16 * n)
  hOsc : ∀ r ≤ 15 * n,
    (∑ u ∈ Icc 1 (2 ^ r), ∑ j ∈ range (2 ^ n),
      ((qFwd U n j (w05 n - s) - qFwd U n j (w05 n - s - u)) ^ 2 +
       (qBwd U n j s - qBwd U n j (s - u)) ^ 2)) ≤
    104736 * C_U * (2 : ℝ) ^ r * (N05 n : ℝ) / (2 : ℝ) ^ n
  hQfit : ∀ j < 2 ^ n, (mBlk n j - ((blkFwd U n s j).card + (blkBwd U n s j).card)) * (20 * r_max) ≤ 2 ^ (18 * n)
  htop_spec : ∀ j < 2 ^ n,
    let Q := mBlk n j - ((blkFwd U n s j).card + (blkBwd U n s j).card)
    let mid := (j + 1) * w05 n - s
    let M := 2 ^ (18 * n)
    let step := if Q = 0 then M else M / Q
    top j ⊆ (U ∩ Ioc (mid - M) mid) \ blkFwd U n s j ∧
    (top j).card = Q ∧
    (∀ r < Q, (top j ∩ Ioc ((mid - M) + r * step) ((mid - M) + (r + 1) * step)).card ≤ 1) ∧
    top j ⊆ Ioc (mid - M) ((mid - M) + Q * step)

namespace MacroBuild

private def M (B : MacroBuild) : ℕ := 2 ^ (18 * B.n)
private def Q (B : MacroBuild) (j : ℕ) : ℕ :=
  mBlk B.n j - ((blkFwd B.U B.n B.s j).card + (blkBwd B.U B.n B.s j).card)
private def blkSet (B : MacroBuild) (j : ℕ) : Finset ℕ :=
  blkFwd B.U B.n B.s j ∪ blkBwd B.U B.n B.s j ∪ B.top j
private def S (B : MacroBuild) : Finset ℕ := (range (2 ^ B.n)).biUnion B.blkSet
private def P (B : MacroBuild) (x : ℕ) : ℝ :=
  ((B.S ∩ Icc 1 x).card : ℝ) - (x : ℝ) * ((m05 B.n : ℝ) / (N05 B.n : ℝ))

private lemma hn10 (B : MacroBuild) : 10 ≤ B.n := by have := B.hn; omega

private lemma hr16 (B : MacroBuild) : 16 ≤ B.r_max := by
  have h1 := (L05_bounds B.hn10).1
  have h2 : (20 : ℝ) ≤ (B.n : ℝ) := by exact_mod_cast B.hn
  have h3 := B.hr_lo
  have h4 : (16 : ℝ) ≤ (B.r_max : ℝ) := by linarith
  exact_mod_cast h4

private lemma hs_le_w (B : MacroBuild) : B.s ≤ w05 B.n := by
  unfold w05; exact le_trans B.hs_hi (Nat.pow_le_pow_right (by decide) (by have := B.hn; omega))

private lemma hw_big (B : MacroBuild) : B.M + B.s + 2 ^ (15 * B.n) < w05 B.n := by
  unfold M w05
  have hn := B.hn
  have hs := B.hs_hi
  have h1 : 2 ^ (16 * B.n + 1) < 2 ^ (18 * B.n - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have h2 : 2 ^ (15 * B.n) < 2 ^ (18 * B.n - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have h3 : 2 ^ (18 * B.n - 1) + 2 ^ (18 * B.n - 1) = 2 ^ (18 * B.n) := by
    rw [← two_mul, ← pow_succ']; congr 1; omega
  have h4 : 2 ^ (18 * B.n) + 2 ^ (18 * B.n) ≤ 2 ^ (19 * B.n) := by
    rw [← two_mul, ← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

private lemma Q_sq_sum (B : MacroBuild) :
    (∑ j ∈ range (2 ^ B.n), (B.Q j : ℝ) ^ 2) ≤
      349440 * B.C_U * B.C_r * (B.n : ℝ) * (2 : ℝ) ^ (14 * B.n) := by
  have h1 : (∑ j ∈ range (2 ^ B.n), (B.Q j : ℝ) ^ 2) ≤
      17472 * B.C_U * (B.r_max : ℝ) * (N05 B.n : ℝ) / (2 : ℝ) ^ (16 * B.n) := by
    have hpt : ∀ j ∈ range (2 ^ B.n), (B.Q j : ℝ) ^ 2 ≤
        2 * ((qFwd B.U B.n j (w05 B.n - B.s)) ^ 2 + (qBwd B.U B.n j B.s) ^ 2) := by
      intro j _
      have hdef := (blk_deficit_eq B.U B.n B.s j B.hs_le_w).2
      unfold Q; rw [hdef]
      nlinarith [sq_nonneg (qFwd B.U B.n j (w05 B.n - B.s) - qBwd B.U B.n j B.s)]
    calc
      (∑ j ∈ range (2 ^ B.n), (B.Q j : ℝ) ^ 2)
        ≤ 2 * ∑ j ∈ range (2 ^ B.n), ((qFwd B.U B.n j (w05 B.n - B.s)) ^ 2 + (qBwd B.U B.n j B.s) ^ 2) := by
            rw [mul_sum]; exact sum_le_sum hpt
      _ ≤ 2 * (8736 * B.C_U * (B.r_max : ℝ) * (N05 B.n : ℝ) / (2 : ℝ) ^ (16 * B.n)) :=
            mul_le_mul_of_nonneg_left B.hPhi0 (by norm_num)
      _ = 17472 * B.C_U * (B.r_max : ℝ) * (N05 B.n : ℝ) / (2 : ℝ) ^ (16 * B.n) := by ring
  refine h1.trans ?_
  have hLhi := (L05_bounds B.hn10).2
  have hNdiv : (N05 B.n : ℝ) / (2 : ℝ) ^ (16 * B.n) = (2 : ℝ) ^ (4 * B.n) := by
    unfold N05; push_cast
    have : (2 : ℝ) ^ (20 * B.n) = (2 : ℝ) ^ (4 * B.n) * (2 : ℝ) ^ (16 * B.n) := by
      rw [← pow_add]; congr 1; omega
    rw [this]; field_simp
  have hrm_le : (B.r_max : ℝ) ≤ 20 * B.C_r * (B.n : ℝ) * (2 : ℝ) ^ (10 * B.n) := by
    have hCU0 : 0 ≤ B.C_r := by linarith [B.hCr]
    calc
      (B.r_max : ℝ) ≤ B.C_r * (2 : ℝ) ^ (10 * B.n) * L05 B.n := B.hr_hi
      _ ≤ B.C_r * (2 : ℝ) ^ (10 * B.n) * (20 * (B.n : ℝ)) := by gcongr
      _ = 20 * B.C_r * (B.n : ℝ) * (2 : ℝ) ^ (10 * B.n) := by ring
  have hpow14 : (2 : ℝ) ^ (10 * B.n) * (2 : ℝ) ^ (4 * B.n) = (2 : ℝ) ^ (14 * B.n) := by
    rw [← pow_add]; congr 1; omega
  have hCU0 : 0 ≤ B.C_U := by linarith [B.hCU]
  calc
    17472 * B.C_U * (B.r_max : ℝ) * (N05 B.n : ℝ) / (2 : ℝ) ^ (16 * B.n)
      = 17472 * B.C_U * (B.r_max : ℝ) * ((N05 B.n : ℝ) / (2 : ℝ) ^ (16 * B.n)) := by ring
    _ = 17472 * B.C_U * (B.r_max : ℝ) * (2 : ℝ) ^ (4 * B.n) := by rw [hNdiv]
    _ ≤ 17472 * B.C_U * (20 * B.C_r * (B.n : ℝ) * (2 : ℝ) ^ (10 * B.n)) * (2 : ℝ) ^ (4 * B.n) := by gcongr
    _ = 349440 * B.C_U * B.C_r * (B.n : ℝ) * ((2 : ℝ) ^ (10 * B.n) * (2 : ℝ) ^ (4 * B.n)) := by ring
    _ = 349440 * B.C_U * B.C_r * (B.n : ℝ) * (2 : ℝ) ^ (14 * B.n) := by rw [hpow14]

private lemma blk_sub_I (B : MacroBuild) {j : ℕ} (hj : j < 2 ^ B.n) :
    B.blkSet j ⊆ B.U ∩ Ioc (j * w05 B.n) ((j + 1) * w05 B.n) := by
  intro x hx
  have hjb : (j + 1) * w05 B.n = j * w05 B.n + w05 B.n := by ring
  have hw := B.hw_big
  have hsw := B.hs_le_w
  have hmid_eq : (j + 1) * w05 B.n - B.s = j * w05 B.n + (w05 B.n - B.s) := by
    rw [hjb]; exact Nat.add_sub_assoc hsw _
  have hsp := B.htop_spec j hj
  simp only [blkSet, mem_union] at hx
  rcases hx with (hf | hb) | ht
  · have h1 := blkFwd_subset B.U B.n B.s j hf
    simp only [mem_inter, mem_Ioc] at h1 ⊢; exact ⟨h1.1, by omega, by omega⟩
  · have h1 := blkBwd_subset B.U B.n B.s j B.hs_le_w hb
    simp only [mem_inter, mem_Ioc] at h1 ⊢
    rw [hmid_eq] at h1
    exact ⟨h1.1, by omega, by omega⟩
  · have h1 := (mem_sdiff.mp (hsp.1 ht)).1
    simp only [mem_inter, mem_Ioc] at h1 ⊢
    have hM_le : 2 ^ (18 * B.n) ≤ w05 B.n - B.s :=
      Nat.le_sub_of_add_le (le_trans (Nat.le_add_right (B.M + B.s) (2 ^ (15 * B.n))) hw.le)
    have hsub_ge : j * w05 B.n ≤ (j + 1) * w05 B.n - B.s - 2 ^ (18 * B.n) := by
      rw [hmid_eq]
      exact Nat.le_sub_of_add_le (Nat.add_le_add_left hM_le _)
    exact ⟨h1.1, lt_of_le_of_lt hsub_ge h1.2.1, by rw [hmid_eq] at h1; omega⟩

private lemma blk_disj3 (B : MacroBuild) {j : ℕ} (hj : j < 2 ^ B.n) :
    Disjoint (blkFwd B.U B.n B.s j) (blkBwd B.U B.n B.s j) ∧
    Disjoint (blkFwd B.U B.n B.s j ∪ blkBwd B.U B.n B.s j) (B.top j) := by
  have hjb : (j + 1) * w05 B.n = j * w05 B.n + w05 B.n := by ring
  have hw := B.hw_big
  have hsp := B.htop_spec j hj
  constructor
  · rw [disjoint_left]; intro x hf hb
    have h1 := mem_Ioc.mp (mem_inter.mp (blkFwd_subset B.U B.n B.s j hf)).2
    have h2 := mem_Ioc.mp (mem_inter.mp (blkBwd_subset B.U B.n B.s j B.hs_le_w hb)).2
    omega
  · rw [disjoint_left]; intro x hfb ht
    have h1 := mem_sdiff.mp (hsp.1 ht)
    have h1I := mem_Ioc.mp (mem_inter.mp h1.1).2
    rcases mem_union.mp hfb with hf | hb
    · exact h1.2 hf
    · have h2I := mem_Ioc.mp (mem_inter.mp (blkBwd_subset B.U B.n B.s j B.hs_le_w hb)).2
      omega

private lemma blk_card (B : MacroBuild) {j : ℕ} (hj : j < 2 ^ B.n) :
    (B.blkSet j).card = mBlk B.n j := by
  obtain ⟨hd1, hd2⟩ := B.blk_disj3 hj
  have hsp := B.htop_spec j hj
  have hdef := (blk_deficit_eq B.U B.n B.s j B.hs_le_w).1
  unfold blkSet
  rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, hsp.2.1]
  omega

private lemma S_inter_blk (B : MacroBuild) {j : ℕ} (hj : j < 2 ^ B.n) :
    B.S ∩ Ioc (j * w05 B.n) ((j + 1) * w05 B.n) = B.blkSet j := by
  ext x
  simp only [S, mem_inter, mem_biUnion, mem_range]
  constructor
  · rintro ⟨⟨j', hj', hxj'⟩, hxI⟩
    have hI' := mem_Ioc.mp (mem_inter.mp (B.blk_sub_I hj' hxj')).2
    have hI := mem_Ioc.mp hxI
    have hjj : j' = j := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (j' + 1) * w05 B.n ≤ j * w05 B.n := Nat.mul_le_mul_right _ hlt; omega
      · have : (j + 1) * w05 B.n ≤ j' * w05 B.n := Nat.mul_le_mul_right _ hgt; omega
    subst hjj; exact hxj'
  · intro hx
    exact ⟨⟨j, hj, hx⟩, (mem_inter.mp (B.blk_sub_I hj hx)).2⟩

private lemma S_sub_U (B : MacroBuild) : B.S ⊆ B.U := by
  intro x hx; rcases mem_biUnion.mp hx with ⟨j, hj, hxj⟩
  exact (mem_inter.mp (B.blk_sub_I (mem_range.mp hj) hxj)).1

private lemma S_blk_card (B : MacroBuild) {j : ℕ} (hj : j < 2 ^ B.n) :
    (B.S ∩ Ioc (j * w05 B.n) ((j + 1) * w05 B.n)).card = mBlk B.n j := by
  rw [B.S_inter_blk hj, B.blk_card hj]

private lemma blkSet_disj (B : MacroBuild) :
    Set.PairwiseDisjoint (range (2 ^ B.n) : Set ℕ) B.blkSet := by
  intro j₁ hj₁ j₂ hj₂ hne
  rw [Function.onFun, disjoint_left]; intro x h1 h2
  have hI1 := mem_Ioc.mp (mem_inter.mp (B.blk_sub_I (mem_range.mp hj₁) h1)).2
  have hI2 := mem_Ioc.mp (mem_inter.mp (B.blk_sub_I (mem_range.mp hj₂) h2)).2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (j₁ + 1) * w05 B.n ≤ j₂ * w05 B.n := Nat.mul_le_mul_right _ hlt; omega
  · have : (j₂ + 1) * w05 B.n ≤ j₁ * w05 B.n := Nat.mul_le_mul_right _ hgt; omega

private lemma S_card (B : MacroBuild) : B.S.card = m05 B.n := by
  unfold S
  rw [card_biUnion B.blkSet_disj]
  calc
    _ = ∑ j ∈ range (2 ^ B.n), mBlk B.n j := sum_congr rfl fun j hj => B.blk_card (mem_range.mp hj)
    _ = m05 B.n := mBlk_sum_all B.n

private lemma P_zero (B : MacroBuild) : B.P 0 = 0 := by simp [P]

private lemma P_N (B : MacroBuild) : B.P (N05 B.n) = 0 := by
  unfold P
  rw [inter_eq_left.mpr (B.S_sub_U.trans B.hUsub), B.S_card]
  have hNpos : (0 : ℝ) < (N05 B.n : ℝ) := by exact_mod_cast N05_pos B.n
  field_simp [hNpos.ne']; ring

private lemma S_gap (B : MacroBuild) {j : ℕ} (hj : j < 2 ^ B.n) {u r : ℕ}
    (hr : 4 * B.r_max ≤ r) (hru : r ≤ u - j * w05 B.n)
    (hu : u ≤ (j + 1) * w05 B.n - 2 ^ (16 * B.n + 1)) :
    (1 / 10 : ℝ) / L05 B.n * (r : ℝ) ≤ ((B.S ∩ Ioc (u - r) u).card : ℝ) := by
  have hjb : (j + 1) * w05 B.n = j * w05 B.n + w05 B.n := by ring
  have hs := B.hs_hi
  have hw := B.hw_big
  have hFsub : blkFwd B.U B.n B.s j ⊆ B.S := fun x hx =>
    mem_biUnion.mpr ⟨j, mem_range.mpr hj, mem_union_left _ (mem_union_left _ hx)⟩
  have hcard_ge : (blkFwd B.U B.n B.s j ∩ Ioc (u - r) u).card ≤ (B.S ∩ Ioc (u - r) u).card :=
    card_le_card fun x hx => mem_inter.mpr ⟨hFsub (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
  have hrpos : 1 ≤ r := by have := B.hr16; omega
  have ha : u - r = j * w05 B.n + (u - r - j * w05 B.n) := by omega
  have hb : u = j * w05 B.n + (u - j * w05 B.n) := by omega
  have hle_ws : u - j * w05 B.n ≤ w05 B.n - B.s := by
    have hsw := B.hs_le_w
    have h216_le : 2 ^ (16 * B.n + 1) ≤ w05 B.n := by
      unfold w05; exact Nat.pow_le_pow_right (by decide) (by have := B.hn; omega)
    have hsub1 : (j + 1) * w05 B.n - 2 ^ (16 * B.n + 1) = j * w05 B.n + (w05 B.n - 2 ^ (16 * B.n + 1)) := by
      rw [hjb]; exact Nat.add_sub_assoc h216_le _
    omega
  have hcard_eq := blkFwd_inter_Ioc_card B.U B.n B.s j (u - r - j * w05 B.n) (u - j * w05 B.n) hle_ws
  rw [← ha, ← hb] at hcard_eq
  have hsub := qState_sub_eq (fwdSup B.U B.n j) (dBlk B.n j) (a := u - r - j * w05 B.n) (b := u - j * w05 B.n) (by omega)
  have hlen : (u - j * w05 B.n) - (u - r - j * w05 B.n) = r := by omega
  rw [hlen] at hsub
  have hLpos := L05_pos B.hn10
  have hd_lo := (dBlk_bounds B.hn10 j).1
  have hd_hi := (dBlk_bounds B.hn10 j).2
  have hd_le_25 : dBlk B.n j ≤ (2 / 5 : ℝ) / L05 B.n := by
    refine hd_hi.trans ?_; rw [div_le_div_iff₀ (by positivity) hLpos]; linarith
  have hqa_nn : 0 ≤ qState (fwdSup B.U B.n j) (dBlk B.n j) (u - r - j * w05 B.n) :=
    qState_nonneg _ (by unfold dBlk; positivity) _
  have hqb_le : qState (fwdSup B.U B.n j) (dBlk B.n j) (u - j * w05 B.n) ≤ 1 + (B.r_max : ℝ) * dBlk B.n j :=
    qState_le_one_add (by unfold dBlk; positivity)
      (fun r' hr' hrb => (mul_le_mul_of_nonneg_right hd_le_25 (Nat.cast_nonneg r')).trans
        (fwdSup_gap B.hgap hj hr' hrb (by omega)))
  have hrR : 4 * (B.r_max : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrm_d : (8 : ℝ) ≤ (B.r_max : ℝ) * dBlk B.n j := by
    have : (40 : ℝ) * L05 B.n * ((1 : ℝ) / (5 * L05 B.n)) = 8 := by field_simp [hLpos.ne']; ring
    have hmul := mul_le_mul B.hr_lo hd_lo (by positivity) (by positivity)
    linarith
  have hgeR : ((blkFwd B.U B.n B.s j ∩ Ioc (u - r) u).card : ℝ) ≤ ((B.S ∩ Ioc (u - r) u).card : ℝ) := by
    exact_mod_cast hcard_ge
  rw [hcard_eq] at hgeR
  have h1 : (1 / 2 : ℝ) * ((r : ℝ) * dBlk B.n j) ≤ (r : ℝ) * dBlk B.n j - (1 + (B.r_max : ℝ) * dBlk B.n j) := by
    have hd0 : 0 ≤ dBlk B.n j := by unfold dBlk; positivity
    have h4r : 4 * (B.r_max : ℝ) * dBlk B.n j ≤ (r : ℝ) * dBlk B.n j := mul_le_mul_of_nonneg_right hrR hd0
    linarith
  have h2 : (1 / 10 : ℝ) / L05 B.n * (r : ℝ) ≤ (1 / 2 : ℝ) * ((r : ℝ) * dBlk B.n j) := by
    have : (1 / 2 : ℝ) * ((r : ℝ) * ((1 : ℝ) / (5 * L05 B.n))) = (1 / 10 : ℝ) / L05 B.n * (r : ℝ) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hd_lo (Nat.cast_nonneg (α := ℝ) r)]
  linarith

private lemma P_formula (B : MacroBuild) {j : ℕ} (hj : j < 2 ^ B.n) {t : ℕ} (ht : t ≤ w05 B.n) :
    let drift := (((j * m05 B.n) / 2 ^ B.n : ℕ) : ℝ) + (t : ℝ) * dBlk B.n j -
      ((j * w05 B.n + t : ℕ) : ℝ) * ((m05 B.n : ℝ) / (N05 B.n : ℝ))
    (t ≤ w05 B.n - B.s →
      B.P (j * w05 B.n + t) = drift - qFwd B.U B.n j t + ((B.top j ∩ Ioc (j * w05 B.n) (j * w05 B.n + t)).card : ℝ)) ∧
    (w05 B.n - B.s ≤ t →
      B.P (j * w05 B.n + t) = drift + qBwd B.U B.n j (w05 B.n - t)) := by
  intro drift
  have hjb : (j + 1) * w05 B.n = j * w05 B.n + w05 B.n := by ring
  have hwpos : (0 : ℝ) < (w05 B.n : ℝ) := by exact_mod_cast w05_pos B.n
  have hpref_blk : (B.S ∩ Icc 1 (j * w05 B.n)).card = (j * m05 B.n) / 2 ^ B.n := by
    have heq : B.S ∩ Icc 1 (j * w05 B.n) = (range j).biUnion B.blkSet := by
      ext x; simp only [S, mem_inter, mem_biUnion, mem_range, mem_Icc]
      constructor
      · rintro ⟨⟨i, hi, hxi⟩, _, hxle⟩
        have hIi := mem_Ioc.mp (mem_inter.mp (B.blk_sub_I hi hxi)).2
        have hij : i < j := by
          by_contra hge; push Not at hge
          have : j * w05 B.n ≤ i * w05 B.n := Nat.mul_le_mul_right _ hge; omega
        exact ⟨i, hij, hxi⟩
      · rintro ⟨i, hij, hxi⟩
        have hIi := mem_Ioc.mp (mem_inter.mp (B.blk_sub_I (lt_trans hij hj) hxi)).2
        have : (i + 1) * w05 B.n ≤ j * w05 B.n := Nat.mul_le_mul_right _ hij
        exact ⟨⟨i, lt_trans hij hj, hxi⟩, by omega, by omega⟩
    have hpw : Set.PairwiseDisjoint (range j : Set ℕ) B.blkSet :=
      B.blkSet_disj.subset (range_mono hj.le)
    rw [heq, card_biUnion hpw]
    calc
      _ = ∑ i ∈ range j, mBlk B.n i := sum_congr rfl fun i hi => B.blk_card (lt_trans (mem_range.mp hi) hj)
      _ = (j * m05 B.n) / 2 ^ B.n := mBlk_sum B.n j
  have hsplit_t : (B.S ∩ Icc 1 (j * w05 B.n + t)).card =
      (j * m05 B.n) / 2 ^ B.n + (B.blkSet j ∩ Ioc (j * w05 B.n) (j * w05 B.n + t)).card := by
    have hunion : B.S ∩ Icc 1 (j * w05 B.n + t) =
        (B.S ∩ Icc 1 (j * w05 B.n)) ∪ (B.S ∩ Ioc (j * w05 B.n) (j * w05 B.n + t)) := by
      ext x; simp only [mem_union, mem_inter, mem_Icc, mem_Ioc]
      constructor
      · intro ⟨hxS, hx1, hx2⟩
        by_cases hle : x ≤ j * w05 B.n
        · exact Or.inl ⟨hxS, hx1, hle⟩
        · exact Or.inr ⟨hxS, by omega, hx2⟩
      · rintro (⟨hxS, hx1, hx2⟩ | ⟨hxS, hx1, hx2⟩) <;> exact ⟨hxS, by omega, by omega⟩
    have hdisj : Disjoint (B.S ∩ Icc 1 (j * w05 B.n)) (B.S ∩ Ioc (j * w05 B.n) (j * w05 B.n + t)) := by
      rw [disjoint_left]; intro x h1 h2; simp only [mem_inter, mem_Icc, mem_Ioc] at h1 h2; omega
    have hloc : B.S ∩ Ioc (j * w05 B.n) (j * w05 B.n + t) = B.blkSet j ∩ Ioc (j * w05 B.n) (j * w05 B.n + t) := by
      have hsubI : Ioc (j * w05 B.n) (j * w05 B.n + t) ⊆ Ioc (j * w05 B.n) ((j + 1) * w05 B.n) :=
        Ioc_subset_Ioc le_rfl (by omega)
      calc
        B.S ∩ Ioc (j * w05 B.n) (j * w05 B.n + t)
          = (B.S ∩ Ioc (j * w05 B.n) ((j + 1) * w05 B.n)) ∩ Ioc (j * w05 B.n) (j * w05 B.n + t) := by
              rw [inter_assoc, inter_eq_right.mpr hsubI]
        _ = B.blkSet j ∩ Ioc (j * w05 B.n) (j * w05 B.n + t) := by rw [B.S_inter_blk hj]
    rw [hunion, card_union_of_disjoint hdisj, hpref_blk, hloc]
  obtain ⟨hd1, hd2⟩ := B.blk_disj3 hj
  constructor
  · intro htle
    have hb_empty : blkBwd B.U B.n B.s j ∩ Ioc (j * w05 B.n) (j * w05 B.n + t) = ∅ := by
      ext x; simp only [mem_inter, mem_Ioc, notMem_empty, iff_false]; rintro ⟨hb, hI⟩
      have h1 := mem_Ioc.mp (mem_inter.mp (blkBwd_subset B.U B.n B.s j B.hs_le_w hb)).2; omega
    have hblk_t : (B.blkSet j ∩ Ioc (j * w05 B.n) (j * w05 B.n + t)).card =
        (blkFwd B.U B.n B.s j ∩ Ioc (j * w05 B.n) (j * w05 B.n + t)).card +
        (B.top j ∩ Ioc (j * w05 B.n) (j * w05 B.n + t)).card := by
      unfold blkSet
      rw [union_inter_distrib_right, union_inter_distrib_right, hb_empty, union_empty,
        card_union_of_disjoint (hd2.mono (inter_subset_left.trans subset_union_left) inter_subset_left)]
    have hfc : ((blkFwd B.U B.n B.s j ∩ Ioc (j * w05 B.n) (j * w05 B.n + t)).card : ℝ) =
        (t : ℝ) * dBlk B.n j - qFwd B.U B.n j t := by
      have h1 := blkFwd_inter_Ioc_card B.U B.n B.s j 0 t htle
      simp only [add_zero] at h1
      rw [h1]
      have hIoc : Ioc 0 t = Icc 1 t := by ext i; simp only [mem_Ioc, mem_Icc]; omega
      rw [hIoc]
      have hc := qState_conservation (fwdSup B.U B.n j) (dBlk B.n j) t
      unfold qFwd; linarith
    dsimp only [P, drift]
    rw [hsplit_t, hblk_t]; push_cast; linarith
  · intro htge
    have hpart : B.blkSet j = (B.blkSet j ∩ Ioc (j * w05 B.n) (j * w05 B.n + t)) ∪
        (B.blkSet j ∩ Ioc (j * w05 B.n + t) ((j + 1) * w05 B.n)) := by
      ext x; simp only [mem_union, mem_inter, mem_Ioc]
      constructor
      · intro hx; have hI := mem_Ioc.mp (mem_inter.mp (B.blk_sub_I hj hx)).2
        by_cases hle : x ≤ j * w05 B.n + t
        · exact Or.inl ⟨hx, hI.1, hle⟩
        · exact Or.inr ⟨hx, by omega, hI.2⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hdisj_p : Disjoint (B.blkSet j ∩ Ioc (j * w05 B.n) (j * w05 B.n + t))
        (B.blkSet j ∩ Ioc (j * w05 B.n + t) ((j + 1) * w05 B.n)) := by
      rw [disjoint_left]; intro x h1 h2; simp only [mem_inter, mem_Ioc] at h1 h2; omega
    have hright_eq : B.blkSet j ∩ Ioc (j * w05 B.n + t) ((j + 1) * w05 B.n) =
        blkBwd B.U B.n B.s j ∩ Ioc (j * w05 B.n + t) ((j + 1) * w05 B.n) := by
      have hsp := B.htop_spec j hj
      ext x; simp only [blkSet, mem_inter, mem_union, mem_Ioc]
      constructor
      · rintro ⟨(hf | hb) | ht', hI⟩
        · exfalso; have := mem_Ioc.mp (mem_inter.mp (blkFwd_subset B.U B.n B.s j hf)).2; omega
        · exact ⟨hb, hI⟩
        · exfalso; have := mem_Ioc.mp (mem_inter.mp (mem_sdiff.mp (hsp.1 ht')).1).2; omega
      · rintro ⟨hb, hI⟩; exact ⟨Or.inl (Or.inr hb), hI⟩
    have hbc : ((blkBwd B.U B.n B.s j ∩ Ioc (j * w05 B.n + t) ((j + 1) * w05 B.n)).card : ℝ) =
        ((w05 B.n - t : ℕ) : ℝ) * dBlk B.n j - qBwd B.U B.n j (w05 B.n - t) := by
      have h1 := blkBwd_inter_Ioc_card B.U B.n B.s j 0 (w05 B.n - t) B.hs_le_w (by omega)
      have ha : (j + 1) * w05 B.n - (w05 B.n - t) = j * w05 B.n + t := by omega
      have hb : (j + 1) * w05 B.n - 0 = (j + 1) * w05 B.n := Nat.sub_zero _
      rw [ha, hb] at h1
      rw [h1]
      have hIoc : Ioc 0 (w05 B.n - t) = Icc 1 (w05 B.n - t) := by ext i; simp only [mem_Ioc, mem_Icc]; omega
      rw [hIoc]
      have hc := qState_conservation (bwdSup B.U B.n j) (dBlk B.n j) (w05 B.n - t)
      unfold qBwd; linarith
    have hcard_blk : ((B.blkSet j ∩ Ioc (j * w05 B.n) (j * w05 B.n + t)).card : ℝ) +
        ((blkBwd B.U B.n B.s j ∩ Ioc (j * w05 B.n + t) ((j + 1) * w05 B.n)).card : ℝ) = (mBlk B.n j : ℝ) := by
      have hc := card_union_of_disjoint hdisj_p
      rw [← hpart, B.blk_card hj, hright_eq] at hc
      exact_mod_cast hc.symm
    have hwt : ((w05 B.n - t : ℕ) : ℝ) * dBlk B.n j + (t : ℝ) * dBlk B.n j = (mBlk B.n j : ℝ) := by
      rw [Nat.cast_sub ht]
      have hmd : (w05 B.n : ℝ) * dBlk B.n j = (mBlk B.n j : ℝ) := by unfold dBlk; exact mul_div_cancel₀ _ hwpos.ne'
      linarith
    dsimp only [P, drift]
    rw [hsplit_t]; push_cast; linarith

private lemma global_l2 (B : MacroBuild) :
    (∑ x ∈ Icc 1 (N05 B.n), (B.P x) ^ 2) ≤
      2 * 10 ^ 6 * B.C_U * B.C_r * (B.n : ℝ) * (2 : ℝ) ^ (32 * B.n) := by
  rw [sum_Icc_N05_eq_blocks]
  have hper_j : ∀ j ∈ range (2 ^ B.n),
      (∑ t ∈ Icc 1 (w05 B.n), (B.P (j * w05 B.n + t)) ^ 2) ≤
      12 * (w05 B.n : ℝ) +
      3 * (∑ t ∈ Icc 1 (w05 B.n), ((qFwd B.U B.n j t) ^ 2 + (qBwd B.U B.n j t) ^ 2)) +
      3 * (B.M : ℝ) * (B.Q j : ℝ) ^ 2 := by
    intro j hj
    have hjlt : j < 2 ^ B.n := mem_range.mp hj
    have hsp := B.htop_spec j hjlt
    have hjb : (j + 1) * w05 B.n = j * w05 B.n + w05 B.n := by ring
    have hw := B.hw_big
    have hpt : ∀ t ∈ Icc 1 (w05 B.n), (B.P (j * w05 B.n + t)) ^ 2 ≤
        12 + 3 * (if t ≤ w05 B.n - B.s then (qFwd B.U B.n j t) ^ 2 else (qBwd B.U B.n j (w05 B.n - t)) ^ 2) +
        3 * (if w05 B.n - B.s - B.M < t ∧ t ≤ w05 B.n - B.s then (B.Q j : ℝ) ^ 2 else 0) := by
      intro t ht
      have htw : t ≤ w05 B.n := (mem_Icc.mp ht).2
      have hdr := prefix_drift_le B.n j t htw
      obtain ⟨hf, hb⟩ := B.P_formula hjlt htw
      by_cases htle : t ≤ w05 B.n - B.s
      · simp only [htle, ↓reduceIte, and_true]
        rw [hf htle]
        have htop_le : ((B.top j ∩ Ioc (j * w05 B.n) (j * w05 B.n + t)).card : ℝ) ≤
            if w05 B.n - B.s - B.M < t then (B.Q j : ℝ) else 0 := by
          split_ifs with hc
          · have : (B.top j ∩ Ioc (j * w05 B.n) (j * w05 B.n + t)).card ≤ (B.top j).card :=
              card_le_card inter_subset_left
            rw [hsp.2.1] at this; exact_mod_cast this
          · have hemp : B.top j ∩ Ioc (j * w05 B.n) (j * w05 B.n + t) = ∅ := by
              ext x; simp only [mem_inter, mem_Ioc, notMem_empty, iff_false]; rintro ⟨hxt, hxI⟩
              have h1 := mem_Ioc.mp (mem_inter.mp (mem_sdiff.mp (hsp.1 hxt)).1).2
              have hsw := B.hs_le_w
              have hmid_eq : (j + 1) * w05 B.n - B.s = j * w05 B.n + (w05 B.n - B.s) := by
                rw [hjb]; exact Nat.add_sub_assoc hsw _
              have hM_eq : B.M = 2 ^ (18 * B.n) := rfl
              rw [hmid_eq] at h1
              dsimp only [M] at hw; omega
            rw [hemp, card_empty]; simp
        have htop_sq : ((B.top j ∩ Ioc (j * w05 B.n) (j * w05 B.n + t)).card : ℝ) ^ 2 ≤
            if w05 B.n - B.s - B.M < t then (B.Q j : ℝ) ^ 2 else 0 := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg _) htop_le 2
          split_ifs at this ⊢ <;> simpa using this
        set dr := (((j * m05 B.n) / 2 ^ B.n : ℕ) : ℝ) + (t : ℝ) * dBlk B.n j -
          ((j * w05 B.n + t : ℕ) : ℝ) * ((m05 B.n : ℝ) / (N05 B.n : ℝ))
        have hdr2 : dr ^ 2 ≤ 4 := by have := abs_le.mp hdr; nlinarith
        have h3sq : ∀ a b c : ℝ, (a - b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
          intro a b c; nlinarith [sq_nonneg (a + b), sq_nonneg (a - c), sq_nonneg (b + c)]
        linarith [h3sq dr (qFwd B.U B.n j t) ((B.top j ∩ Ioc (j * w05 B.n) (j * w05 B.n + t)).card : ℝ)]
      · simp only [htle, ↓reduceIte, and_false, mul_zero, add_zero]
        rw [hb (by omega)]
        set dr := (((j * m05 B.n) / 2 ^ B.n : ℕ) : ℝ) + (t : ℝ) * dBlk B.n j -
          ((j * w05 B.n + t : ℕ) : ℝ) * ((m05 B.n : ℝ) / (N05 B.n : ℝ))
        have hdr2 : dr ^ 2 ≤ 4 := by have := abs_le.mp hdr; nlinarith
        nlinarith [sq_nonneg (dr - qBwd B.U B.n j (w05 B.n - t)), sq_nonneg (qBwd B.U B.n j (w05 B.n - t))]
    calc
      (∑ t ∈ Icc 1 (w05 B.n), (B.P (j * w05 B.n + t)) ^ 2)
        ≤ ∑ t ∈ Icc 1 (w05 B.n), (12 +
            3 * (if t ≤ w05 B.n - B.s then (qFwd B.U B.n j t) ^ 2 else (qBwd B.U B.n j (w05 B.n - t)) ^ 2) +
            3 * (if w05 B.n - B.s - B.M < t ∧ t ≤ w05 B.n - B.s then (B.Q j : ℝ) ^ 2 else 0)) := sum_le_sum hpt
      _ = (∑ _t ∈ Icc 1 (w05 B.n), (12 : ℝ)) +
          3 * (∑ t ∈ Icc 1 (w05 B.n), if t ≤ w05 B.n - B.s then (qFwd B.U B.n j t) ^ 2 else (qBwd B.U B.n j (w05 B.n - t)) ^ 2) +
          3 * (∑ t ∈ Icc 1 (w05 B.n), if w05 B.n - B.s - B.M < t ∧ t ≤ w05 B.n - B.s then (B.Q j : ℝ) ^ 2 else 0) := by
            rw [sum_add_distrib, sum_add_distrib]
            congr 1
            · congr 1
              rw [← mul_sum]
            · rw [← mul_sum]
      _ ≤ 12 * (w05 B.n : ℝ) +
          3 * (∑ t ∈ Icc 1 (w05 B.n), ((qFwd B.U B.n j t) ^ 2 + (qBwd B.U B.n j t) ^ 2)) +
          3 * (B.M : ℝ) * (B.Q j : ℝ) ^ 2 := by
            have hA : (∑ _t ∈ Icc 1 (w05 B.n), (12 : ℝ)) = 12 * (w05 B.n : ℝ) := by
              rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp [mul_comm]
            have hB : (∑ t ∈ Icc 1 (w05 B.n), if t ≤ w05 B.n - B.s then (qFwd B.U B.n j t) ^ 2 else (qBwd B.U B.n j (w05 B.n - t)) ^ 2) ≤
                ∑ t ∈ Icc 1 (w05 B.n), ((qFwd B.U B.n j t) ^ 2 + (qBwd B.U B.n j t) ^ 2) := by
              rw [sum_add_distrib]
              have hsplit : Icc 1 (w05 B.n) = Icc 1 (w05 B.n - B.s) ∪ Icc (w05 B.n - B.s + 1) (w05 B.n) := by
                ext t; simp only [mem_Icc, mem_union]; omega
              have hdisj_t : Disjoint (Icc 1 (w05 B.n - B.s)) (Icc (w05 B.n - B.s + 1) (w05 B.n)) := by
                rw [disjoint_left]; intro t h1 h2; simp only [mem_Icc] at h1 h2; omega
              have hsw := B.hs_le_w
              have hsplit_lhs : (∑ t ∈ Icc 1 (w05 B.n), if t ≤ w05 B.n - B.s then (qFwd B.U B.n j t) ^ 2 else (qBwd B.U B.n j (w05 B.n - t)) ^ 2) =
                  (∑ t ∈ Icc 1 (w05 B.n - B.s), if t ≤ w05 B.n - B.s then (qFwd B.U B.n j t) ^ 2 else (qBwd B.U B.n j (w05 B.n - t)) ^ 2) +
                  (∑ t ∈ Icc (w05 B.n - B.s + 1) (w05 B.n), if t ≤ w05 B.n - B.s then (qFwd B.U B.n j t) ^ 2 else (qBwd B.U B.n j (w05 B.n - t)) ^ 2) := by
                rw [hsplit, sum_union hdisj_t]
              rw [hsplit_lhs]
              refine add_le_add ?_ ?_
              · calc
                  _ = ∑ t ∈ Icc 1 (w05 B.n - B.s), (qFwd B.U B.n j t) ^ 2 :=
                      sum_congr rfl fun t ht => by simp [(mem_Icc.mp ht).2]
                  _ ≤ ∑ t ∈ Icc 1 (w05 B.n), (qFwd B.U B.n j t) ^ 2 :=
                      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.sub_le _ _)) fun _ _ _ => sq_nonneg _
              · have hrew : (∑ t ∈ Icc (w05 B.n - B.s + 1) (w05 B.n),
                    if t ≤ w05 B.n - B.s then (qFwd B.U B.n j t) ^ 2 else (qBwd B.U B.n j (w05 B.n - t)) ^ 2) =
                    ∑ u ∈ Icc 0 (B.s - 1), (qBwd B.U B.n j u) ^ 2 := by
                  refine sum_bij (fun t _ => w05 B.n - t) ?_ ?_ ?_ ?_
                  · intro t ht; simp only [mem_Icc] at ht ⊢; omega
                  · intro t₁ ht₁ t₂ ht₂ h; simp only [mem_Icc] at ht₁ ht₂; omega
                  · intro u hu; simp only [mem_Icc] at hu
                    have := B.hs_lo; have : 1 ≤ 2 ^ (16 * B.n) := Nat.one_le_pow _ _ (by decide)
                    exact ⟨w05 B.n - u, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                  · intro t ht; simp only [mem_Icc] at ht
                    have hnot : ¬ t ≤ w05 B.n - B.s := by omega
                    simp only [hnot, ↓reduceIte]
                rw [hrew]
                have h0 : (0 : ℕ) ∈ Icc 0 (B.s - 1) := mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
                have herase : (Icc 0 (B.s - 1)).erase 0 = Icc 1 (B.s - 1) := by
                  ext u; simp only [mem_erase, mem_Icc]; omega
                rw [← add_sum_erase _ _ h0, herase]
                have hq0 : qBwd B.U B.n j 0 = 0 := rfl
                rw [hq0, zero_pow (by decide : 2 ≠ 0), zero_add]
                exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (by have := B.hs_le_w; omega)) fun _ _ _ => sq_nonneg _
            have hC : (∑ t ∈ Icc 1 (w05 B.n), if w05 B.n - B.s - B.M < t ∧ t ≤ w05 B.n - B.s then (B.Q j : ℝ) ^ 2 else 0) ≤
                (B.M : ℝ) * (B.Q j : ℝ) ^ 2 := by
              rw [← sum_filter, sum_const, nsmul_eq_mul]
              have hsub : (Icc 1 (w05 B.n)).filter (fun t => w05 B.n - B.s - B.M < t ∧ t ≤ w05 B.n - B.s) ⊆
                  Ioc (w05 B.n - B.s - B.M) (w05 B.n - B.s) := fun t ht => mem_Ioc.mpr (mem_filter.mp ht).2
              have hc : ((Icc 1 (w05 B.n)).filter (fun t => w05 B.n - B.s - B.M < t ∧ t ≤ w05 B.n - B.s)).card ≤ B.M := by
                have := card_le_card hsub; rw [Nat.card_Ioc] at this; omega
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
            linarith
  have hsum_all := sum_le_sum hper_j
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← mul_sum] at hsum_all
  have hN : (2 : ℝ) ^ B.n * (w05 B.n : ℝ) = (N05 B.n : ℝ) := by exact_mod_cast N05_eq_mul_w05 B.n
  have hpref := blocks_prefix_l2 (T := w05 B.n) B.hn10 (by linarith [B.hCU]) B.hr16 le_rfl B.hμ B.hgap B.hl2
  have hLhi := (L05_bounds B.hn10).2
  have hCr0 : 0 ≤ B.C_r := by linarith [B.hCr]
  have hCU0 : 0 ≤ B.C_U := by linarith [B.hCU]
  have hrm_le : (min (w05 B.n) B.r_max : ℝ) ≤ 20 * B.C_r * (B.n : ℝ) * (2 : ℝ) ^ (10 * B.n) := by
    refine (min_le_right _ _).trans (B.hr_hi.trans ?_)
    have := mul_le_mul_of_nonneg_left hLhi (by positivity : 0 ≤ B.C_r * (2 : ℝ) ^ (10 * B.n))
    linarith
  have hMQ : 3 * (B.M : ℝ) * ∑ j ∈ range (2 ^ B.n), (B.Q j : ℝ) ^ 2 ≤
      1048320 * B.C_U * B.C_r * (B.n : ℝ) * (2 : ℝ) ^ (32 * B.n) := by
    have hpow : (2 : ℝ) ^ (18 * B.n) * (2 : ℝ) ^ (14 * B.n) = (2 : ℝ) ^ (32 * B.n) := by
      rw [← pow_add]; congr 1; omega
    have hMcast : (B.M : ℝ) = (2 : ℝ) ^ (18 * B.n) := by unfold M; push_cast; rfl
    calc
      3 * (B.M : ℝ) * ∑ j ∈ range (2 ^ B.n), (B.Q j : ℝ) ^ 2
        ≤ 3 * (2 : ℝ) ^ (18 * B.n) * (349440 * B.C_U * B.C_r * (B.n : ℝ) * (2 : ℝ) ^ (14 * B.n)) := by
            rw [hMcast]; exact mul_le_mul_of_nonneg_left B.Q_sq_sum (by positivity)
      _ = 1048320 * B.C_U * B.C_r * (B.n : ℝ) * ((2 : ℝ) ^ (18 * B.n) * (2 : ℝ) ^ (14 * B.n)) := by ring
      _ = _ := by rw [hpow]
  have hpow30 : (2 : ℝ) ^ (10 * B.n) * (N05 B.n : ℝ) = (2 : ℝ) ^ (30 * B.n) := by
    unfold N05; push_cast; rw [← pow_add]; congr 1; omega
  have hpow_le1 : (N05 B.n : ℝ) ≤ (2 : ℝ) ^ (32 * B.n) := by
    unfold N05; exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 20 * B.n ≤ 32 * B.n)
  have hpow_le2 : (2 : ℝ) ^ (30 * B.n) ≤ (2 : ℝ) ^ (32 * B.n) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 30 * B.n ≤ 32 * B.n)
  have hn1 : (1 : ℝ) ≤ (B.n : ℝ) := by exact_mod_cast (by have := B.hn; omega : 1 ≤ B.n)
  have hCC : (1 : ℝ) ≤ B.C_U * B.C_r * (B.n : ℝ) := by
    have h1 : (1 : ℝ) ≤ B.C_U * B.C_r := by nlinarith [B.hCU, B.hCr]
    nlinarith
  have hpref1 : 4352 * B.C_U * (min (w05 B.n) B.r_max : ℝ) * (N05 B.n : ℝ) ≤
      87040 * B.C_U * B.C_r * (B.n : ℝ) * (2 : ℝ) ^ (32 * B.n) := by
    calc
      4352 * B.C_U * (min (w05 B.n) B.r_max : ℝ) * (N05 B.n : ℝ)
        ≤ 4352 * B.C_U * (20 * B.C_r * (B.n : ℝ) * (2 : ℝ) ^ (10 * B.n)) * (N05 B.n : ℝ) := by gcongr
      _ = 87040 * B.C_U * B.C_r * (B.n : ℝ) * ((2 : ℝ) ^ (10 * B.n) * (N05 B.n : ℝ)) := by ring
      _ = 87040 * B.C_U * B.C_r * (B.n : ℝ) * (2 : ℝ) ^ (30 * B.n) := by rw [hpow30]
      _ ≤ 87040 * B.C_U * B.C_r * (B.n : ℝ) * (2 : ℝ) ^ (32 * B.n) := by gcongr
  have hNle : (N05 B.n : ℝ) ≤ B.C_U * B.C_r * (B.n : ℝ) * (2 : ℝ) ^ (32 * B.n) := by
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (32 * B.n)]
  have hsum_all' : (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc 1 (w05 B.n), (B.P (j * w05 B.n + t)) ^ 2) ≤
      12 * (N05 B.n : ℝ) +
      3 * (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc 1 (w05 B.n), ((qFwd B.U B.n j t) ^ 2 + (qBwd B.U B.n j t) ^ 2)) +
      3 * (B.M : ℝ) * ∑ j ∈ range (2 ^ B.n), (B.Q j : ℝ) ^ 2 := by
    have h12 : ((2 ^ B.n : ℕ) : ℝ) * (12 * (w05 B.n : ℝ)) = 12 * (N05 B.n : ℝ) := by
      push_cast; linarith
    rw [h12] at hsum_all
    exact hsum_all
  have hpref2 : 16 * (2 ^ B.n : ℝ) * (w05 B.n : ℝ) = 16 * (N05 B.n : ℝ) := by linarith
  have h232 : 0 ≤ B.C_U * B.C_r * (B.n : ℝ) * (2 : ℝ) ^ (32 * B.n) := by positivity
  linarith

private lemma topup_win_l2 (B : MacroBuild) {h : ℕ} (hh1 : 1 ≤ h) (hh15 : h ≤ 2 ^ (15 * B.n)) :
    (∑ j ∈ range (2 ^ B.n), ∑ x ∈ Ioc (j * w05 B.n) ((j + 1) * w05 B.n),
      ((B.top j ∩ Ioc (x - h) x).card : ℝ) ^ 2) ≤ 2 * B.C_U * (h : ℝ) * (N05 B.n : ℝ) := by
  have hper_j : ∀ j ∈ range (2 ^ B.n),
      (∑ x ∈ Ioc (j * w05 B.n) ((j + 1) * w05 B.n), ((B.top j ∩ Ioc (x - h) x).card : ℝ) ^ 2) ≤
      16 * (h : ℝ) * (B.Q j : ℝ) ^ 2 + 16 * (B.M : ℝ) := by
    intro j hj
    have hjlt : j < 2 ^ B.n := mem_range.mp hj
    have hsp := B.htop_spec j hjlt
    set mid := (j + 1) * w05 B.n - B.s
    have hjb : (j + 1) * w05 B.n = j * w05 B.n + w05 B.n := by ring
    have hw := B.hw_big
    have hactive_sub : ∀ x ∈ Ioc (j * w05 B.n) ((j + 1) * w05 B.n),
        x ∉ Ioc (mid - B.M) (mid + h) → B.top j ∩ Ioc (x - h) x = ∅ := by
      intro x _ hnot
      ext y; simp only [mem_inter, mem_Ioc, notMem_empty, iff_false]; rintro ⟨hyt, hyI⟩
      have hyM := mem_Ioc.mp (mem_inter.mp (mem_sdiff.mp (hsp.1 hyt)).1).2
      simp only [mem_Ioc] at hnot
      have hM_eq : B.M = 2 ^ (18 * B.n) := rfl
      omega
    have hpt : ∀ x ∈ Ioc (mid - B.M) (mid + h),
        ((B.top j ∩ Ioc (x - h) x).card : ℝ) ^ 2 ≤
        8 * (B.Q j : ℝ) ^ 2 * (h : ℝ) ^ 2 / (B.M : ℝ) ^ 2 + 8 := by
      intro x _
      by_cases hQ0 : B.Q j = 0
      · have hemp : B.top j = ∅ := card_eq_zero.mp (by rw [hsp.2.1]; exact hQ0)
        rw [hemp, empty_inter, card_empty]; simp; positivity
      · have hQpos : 1 ≤ B.Q j := Nat.pos_of_ne_zero hQ0
        set step := B.M / B.Q j
        have hstep_ge : 20 * B.r_max ≤ step :=
          (Nat.le_div_iff_mul_le hQpos).mpr (by rw [mul_comm]; exact B.hQfit j hjlt)
        have hstep1 : 1 ≤ step := by have := B.hr16; omega
        have hstep_eq : (if B.Q j = 0 then B.M else B.M / B.Q j) = step := by
          simp only [hQ0, ↓reduceIte]; rfl
        have hfit : B.Q j * step ≤ mid - (mid - B.M) := by
          have hmd := Nat.mul_div_le B.M (B.Q j)
          change B.Q j * step ≤ B.M at hmd
          have hleM : B.M ≤ mid := by omega
          omega
        have hsp4 : B.top j ⊆ Ioc (mid - B.M) ((mid - B.M) + B.Q j * step) := by
          have := hsp.2.2.2; unfold Q M; rw [← hstep_eq]; exact this
        have hsp3 : ∀ r < B.Q j, (B.top j ∩ Ioc ((mid - B.M) + r * step) ((mid - B.M) + (r + 1) * step)).card ≤ 1 := by
          intro r hr; have := hsp.2.2.1 r hr; unfold Q M at *; rw [← hstep_eq]; exact this
        have hcard := spaced_topup_window_le (a := mid - B.M) (b := mid) (q := B.Q j) (step := step)
          (h := h) (x := x) hstep1 hfit hsp4 hsp3
        have h2Qs : (B.M : ℝ) ≤ 2 * (B.Q j : ℝ) * (step : ℝ) := by
          have hlt : B.M < B.Q j * (step + 1) := Nat.lt_mul_div_succ B.M hQpos
          have h1 : B.Q j * (step + 1) ≤ 2 * B.Q j * step := by nlinarith
          exact_mod_cast (le_trans hlt.le h1)
        have hMpos : (0 : ℝ) < (B.M : ℝ) := by unfold M; positivity
        have hspos : (0 : ℝ) < (step : ℝ) := by exact_mod_cast hstep1
        have hdiv_le : ((h / step : ℕ) : ℝ) ≤ 2 * (B.Q j : ℝ) * (h : ℝ) / (B.M : ℝ) := by
          have h1 : ((h / step : ℕ) : ℝ) * (step : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.div_mul_le_self h step
          have h2 : ((h / step : ℕ) : ℝ) ≤ (h : ℝ) / (step : ℝ) := (le_div_iff₀ hspos).mpr h1
          have h3 : (h : ℝ) / (step : ℝ) ≤ 2 * (B.Q j : ℝ) * (h : ℝ) / (B.M : ℝ) := by
            rw [div_le_div_iff₀ hspos hMpos]; nlinarith [Nat.cast_nonneg (α := ℝ) h]
          exact h2.trans h3
        have hcardR : ((B.top j ∩ Ioc (x - h) x).card : ℝ) ≤ 2 * (B.Q j : ℝ) * (h : ℝ) / (B.M : ℝ) + 2 := by
          have h1 : ((B.top j ∩ Ioc (x - h) x).card : ℝ) ≤ ((h / step : ℕ) : ℝ) + 2 := by exact_mod_cast hcard
          linarith
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hcardR 2
        have h2sq : (2 * (B.Q j : ℝ) * (h : ℝ) / (B.M : ℝ) + 2) ^ 2 ≤
            8 * (B.Q j : ℝ) ^ 2 * (h : ℝ) ^ 2 / (B.M : ℝ) ^ 2 + 8 := by
          have h1 : ∀ y : ℝ, (y + 2) ^ 2 ≤ 2 * y ^ 2 + 8 := fun y => by nlinarith [sq_nonneg (y - 2)]
          have h2 := h1 (2 * (B.Q j : ℝ) * (h : ℝ) / (B.M : ℝ))
          have h3 : 2 * (2 * (B.Q j : ℝ) * (h : ℝ) / (B.M : ℝ)) ^ 2 + 8 =
              8 * (B.Q j : ℝ) ^ 2 * (h : ℝ) ^ 2 / (B.M : ℝ) ^ 2 + 8 := by ring
          linarith
        linarith
    have hact_le : (∑ x ∈ Ioc (j * w05 B.n) ((j + 1) * w05 B.n), ((B.top j ∩ Ioc (x - h) x).card : ℝ) ^ 2) ≤
        ∑ x ∈ Ioc (mid - B.M) (mid + h), ((B.top j ∩ Ioc (x - h) x).card : ℝ) ^ 2 := by
      calc
        _ = ∑ x ∈ (Ioc (j * w05 B.n) ((j + 1) * w05 B.n)) ∩ Ioc (mid - B.M) (mid + h),
              ((B.top j ∩ Ioc (x - h) x).card : ℝ) ^ 2 := by
              refine (sum_subset inter_subset_left fun x hx hnot => ?_).symm
              have hno : x ∉ Ioc (mid - B.M) (mid + h) := fun h' => hnot (mem_inter.mpr ⟨hx, h'⟩)
              rw [hactive_sub x hx hno, card_empty]; simp
        _ ≤ ∑ x ∈ Ioc (mid - B.M) (mid + h), ((B.top j ∩ Ioc (x - h) x).card : ℝ) ^ 2 :=
              sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => sq_nonneg _
    have hcard_act : ((Ioc (mid - B.M) (mid + h)).card : ℝ) ≤ 2 * (B.M : ℝ) := by
      have hleM : B.M ≤ mid := by unfold M at hw ⊢; omega
      have h1 : (Ioc (mid - B.M) (mid + h)).card = B.M + h := by rw [Nat.card_Ioc]; omega
      have h2 : h ≤ B.M := le_trans hh15 (Nat.pow_le_pow_right (by decide) (by omega))
      rw [h1]; exact_mod_cast (by omega : B.M + h ≤ 2 * B.M)
    have hMpos : (0 : ℝ) < (B.M : ℝ) := by unfold M; positivity
    have hhM : (h : ℝ) ≤ (B.M : ℝ) := by
      exact_mod_cast (le_trans hh15 (Nat.pow_le_pow_right (by decide) (by omega)))
    calc
      _ ≤ ∑ _x ∈ Ioc (mid - B.M) (mid + h), (8 * (B.Q j : ℝ) ^ 2 * (h : ℝ) ^ 2 / (B.M : ℝ) ^ 2 + 8) :=
          hact_le.trans (sum_le_sum hpt)
      _ = ((Ioc (mid - B.M) (mid + h)).card : ℝ) * (8 * (B.Q j : ℝ) ^ 2 * (h : ℝ) ^ 2 / (B.M : ℝ) ^ 2 + 8) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * (B.M : ℝ)) * (8 * (B.Q j : ℝ) ^ 2 * (h : ℝ) ^ 2 / (B.M : ℝ) ^ 2 + 8) :=
          mul_le_mul_of_nonneg_right hcard_act (by positivity)
      _ = 16 * (B.Q j : ℝ) ^ 2 * (h : ℝ) * ((h : ℝ) / (B.M : ℝ)) + 16 * (B.M : ℝ) := by
          field_simp [hMpos.ne']; ring
      _ ≤ 16 * (B.Q j : ℝ) ^ 2 * (h : ℝ) * 1 + 16 * (B.M : ℝ) := by
          have hdiv1 : (h : ℝ) / (B.M : ℝ) ≤ 1 := (div_le_one hMpos).mpr hhM
          gcongr
      _ = 16 * (h : ℝ) * (B.Q j : ℝ) ^ 2 + 16 * (B.M : ℝ) := by ring
  have hsum := sum_le_sum hper_j
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hsum
  have hT1 : 16 * (h : ℝ) * ∑ j ∈ range (2 ^ B.n), (B.Q j : ℝ) ^ 2 ≤ B.C_U * (h : ℝ) * (N05 B.n : ℝ) := by
    have hsmall : 16 * (349440 * B.C_r * (B.n : ℝ)) ≤ (2 : ℝ) ^ (6 * B.n) := by
      have h2le : (2 : ℝ) ^ B.n ≤ (2 : ℝ) ^ (6 * B.n) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : B.n ≤ 6 * B.n)
      have hn1 : (1 : ℝ) ≤ (B.n : ℝ) := by exact_mod_cast (by have := B.hn; omega : 1 ≤ B.n)
      have hCr1 := B.hCr
      have hCU1 := B.hCU
      have h3 : B.C_r ≤ B.C_U * B.C_r ^ 3 := by
        have : B.C_r * 1 ≤ B.C_r * (B.C_r ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
        have : B.C_r ^ 3 * 1 ≤ B.C_r ^ 3 * B.C_U := mul_le_mul_of_nonneg_left hCU1 (by positivity)
        linarith
      have h4 : (B.n : ℝ) ≤ (B.n : ℝ) ^ 4 := by
        have : (B.n : ℝ) * 1 ≤ (B.n : ℝ) * (B.n : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hn1) (by positivity)
        linarith
      have h5 : B.C_r * (B.n : ℝ) ≤ B.C_U * B.C_r ^ 3 * (B.n : ℝ) ^ 4 :=
        mul_le_mul h3 h4 (by positivity) (by positivity)
      have h6 := B.hn_large
      nlinarith
    have hpow20 : (2 : ℝ) ^ (6 * B.n) * (2 : ℝ) ^ (14 * B.n) = (N05 B.n : ℝ) := by
      unfold N05; push_cast; rw [← pow_add]; congr 1; omega
    have hCU0 : 0 ≤ B.C_U := by linarith [B.hCU]
    calc
      16 * (h : ℝ) * ∑ j ∈ range (2 ^ B.n), (B.Q j : ℝ) ^ 2
        ≤ 16 * (h : ℝ) * (349440 * B.C_U * B.C_r * (B.n : ℝ) * (2 : ℝ) ^ (14 * B.n)) :=
            mul_le_mul_of_nonneg_left B.Q_sq_sum (by positivity)
      _ = B.C_U * (h : ℝ) * ((16 * (349440 * B.C_r * (B.n : ℝ))) * (2 : ℝ) ^ (14 * B.n)) := by ring
      _ ≤ B.C_U * (h : ℝ) * ((2 : ℝ) ^ (6 * B.n) * (2 : ℝ) ^ (14 * B.n)) := by gcongr
      _ = B.C_U * (h : ℝ) * (N05 B.n : ℝ) := by rw [hpow20]
  have hT2 : (2 ^ B.n : ℝ) * (16 * (B.M : ℝ)) ≤ B.C_U * (h : ℝ) * (N05 B.n : ℝ) := by
    have hpow19 : 16 * (2 ^ B.n * B.M) ≤ N05 B.n := by
      unfold M N05
      have h1 : 16 ≤ 2 ^ B.n := Nat.le_trans (by decide : 16 ≤ 2 ^ 20) (Nat.pow_le_pow_right (by decide) B.hn)
      calc
        16 * (2 ^ B.n * 2 ^ (18 * B.n)) ≤ 2 ^ B.n * (2 ^ B.n * 2 ^ (18 * B.n)) := Nat.mul_le_mul_right _ h1
        _ = 2 ^ (20 * B.n) := by rw [← pow_add, ← pow_add]; congr 1; omega
    have hcast : (2 ^ B.n : ℝ) * (16 * (B.M : ℝ)) ≤ (N05 B.n : ℝ) := by
      have : ((16 * (2 ^ B.n * B.M) : ℕ) : ℝ) ≤ (N05 B.n : ℝ) := Nat.cast_le.mpr hpow19
      push_cast at this; linarith
    have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
    have h1 : (1 : ℝ) ≤ B.C_U * (h : ℝ) := by nlinarith [B.hCU]
    nlinarith [Nat.cast_nonneg (α := ℝ) (N05 B.n)]
  have hsum' : (∑ j ∈ range (2 ^ B.n), ∑ x ∈ Ioc (j * w05 B.n) ((j + 1) * w05 B.n),
      ((B.top j ∩ Ioc (x - h) x).card : ℝ) ^ 2) ≤
      16 * (h : ℝ) * ∑ j ∈ range (2 ^ B.n), (B.Q j : ℝ) ^ 2 + (2 ^ B.n : ℝ) * (16 * (B.M : ℝ)) := by
    simpa [Nat.cast_pow] using hsum
  linarith

private lemma energy_large_h (B : MacroBuild) {h : ℕ} (hh1 : 1 ≤ h) (hhN : h ≤ N05 B.n)
    (hbig : 2 ^ (15 * B.n) < h) :
    ((N05 B.n : ℝ) / (m05 B.n : ℝ)) ^ 2 *
      ∑ x ∈ Icc 1 (N05 B.n + h), (B.P (min x (N05 B.n)) - B.P (min (x - h) (N05 B.n))) ^ 2 ≤
    (10 ^ 8 * B.C_U) * (h : ℝ) * (N05 B.n : ℝ) * (Real.log (2 * (N05 B.n : ℝ) / (h : ℝ))) ^ 2 := by
  have hNm_le : ((N05 B.n : ℝ) / (m05 B.n : ℝ)) ^ 2 ≤ 16 * (L05 B.n) ^ 2 := by
    have h1 := (N_div_m05_bounds B.hn10).2
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith
  have hsum_P : (∑ x ∈ Icc 1 (N05 B.n + h), (B.P (min x (N05 B.n)) - B.P (min (x - h) (N05 B.n))) ^ 2) ≤
      4 * ∑ t ∈ Icc 1 (N05 B.n), (B.P t) ^ 2 := by
    have hpt : ∀ x ∈ Icc 1 (N05 B.n + h),
        (B.P (min x (N05 B.n)) - B.P (min (x - h) (N05 B.n))) ^ 2 ≤
        2 * (B.P (min x (N05 B.n))) ^ 2 + 2 * (B.P (min (x - h) (N05 B.n))) ^ 2 := fun x _ => by
      nlinarith [sq_nonneg (B.P (min x (N05 B.n)) + B.P (min (x - h) (N05 B.n)))]
    have h1 : (∑ x ∈ Icc 1 (N05 B.n + h), (B.P (min x (N05 B.n))) ^ 2) =
        ∑ t ∈ Icc 1 (N05 B.n), (B.P t) ^ 2 := by
      have hsp : Icc 1 (N05 B.n + h) = Icc 1 (N05 B.n) ∪ Icc (N05 B.n + 1) (N05 B.n + h) := by
        ext x; simp only [mem_Icc, mem_union]; omega
      have hdj : Disjoint (Icc 1 (N05 B.n)) (Icc (N05 B.n + 1) (N05 B.n + h)) := by
        rw [disjoint_left]; intro x h1 h2; simp only [mem_Icc] at h1 h2; omega
      rw [hsp, sum_union hdj]
      have hz : (∑ x ∈ Icc (N05 B.n + 1) (N05 B.n + h), (B.P (min x (N05 B.n))) ^ 2) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        have : min x (N05 B.n) = N05 B.n := min_eq_right (by have := (mem_Icc.mp hx).1; omega)
        rw [this, B.P_N]; norm_num
      rw [hz, add_zero]
      refine sum_congr rfl fun x hx => ?_
      rw [min_eq_left (mem_Icc.mp hx).2]
    have h2 : (∑ x ∈ Icc 1 (N05 B.n + h), (B.P (min (x - h) (N05 B.n))) ^ 2) =
        ∑ t ∈ Icc 1 (N05 B.n), (B.P t) ^ 2 := by
      have hsp : Icc 1 (N05 B.n + h) = Icc 1 h ∪ Icc (h + 1) (N05 B.n + h) := by
        ext x; simp only [mem_Icc, mem_union]; omega
      have hdj : Disjoint (Icc 1 h) (Icc (h + 1) (N05 B.n + h)) := by
        rw [disjoint_left]; intro x h1 h2; simp only [mem_Icc] at h1 h2; omega
      rw [hsp, sum_union hdj]
      have hz : (∑ x ∈ Icc 1 h, (B.P (min (x - h) (N05 B.n))) ^ 2) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        have : x - h = 0 := Nat.sub_eq_zero_of_le (mem_Icc.mp hx).2
        rw [this, min_eq_left (Nat.zero_le _), B.P_zero]; norm_num
      rw [hz, zero_add]
      refine sum_bij (fun x _ => x - h) ?_ ?_ ?_ ?_
      · intro x hx; simp only [mem_Icc] at hx ⊢; omega
      · intro x₁ hx₁ x₂ hx₂ heq; simp only [mem_Icc] at hx₁ hx₂; omega
      · intro t ht; simp only [mem_Icc] at ht
        exact ⟨t + h, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro x hx; simp only [mem_Icc] at hx
        rw [min_eq_left (by omega)]
    calc
      _ ≤ ∑ x ∈ Icc 1 (N05 B.n + h), (2 * (B.P (min x (N05 B.n))) ^ 2 + 2 * (B.P (min (x - h) (N05 B.n))) ^ 2) :=
          sum_le_sum hpt
      _ = 2 * (∑ x ∈ Icc 1 (N05 B.n + h), (B.P (min x (N05 B.n))) ^ 2) +
          2 * (∑ x ∈ Icc 1 (N05 B.n + h), (B.P (min (x - h) (N05 B.n))) ^ 2) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ = 4 * ∑ t ∈ Icc 1 (N05 B.n), (B.P t) ^ 2 := by rw [h1, h2]; ring
  have hlog : (1 / 4 : ℝ) ≤ (Real.log (2 * (N05 B.n : ℝ) / (h : ℝ))) ^ 2 := by
    have := log_ratio_large_h hh1 hhN; nlinarith
  have hh_ge : (2 : ℝ) ^ (15 * B.n) ≤ (h : ℝ) := by exact_mod_cast hbig.le
  have hLhi := (L05_bounds B.hn10).2
  have hLsq : (L05 B.n) ^ 2 ≤ 400 * (B.n : ℝ) ^ 2 := by nlinarith [L05_pos B.hn10]
  have hpow35 : (2 : ℝ) ^ (15 * B.n) * (N05 B.n : ℝ) = (2 : ℝ) ^ (3 * B.n) * (2 : ℝ) ^ (32 * B.n) := by
    unfold N05; push_cast; rw [← pow_add, ← pow_add]; congr 1; omega
  have hsmall : 51200 * 10 ^ 6 * B.C_r * (B.n : ℝ) ^ 3 ≤ (2 : ℝ) ^ (3 * B.n) := by
    have h2le : (2 : ℝ) ^ B.n ≤ (2 : ℝ) ^ (3 * B.n) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : B.n ≤ 3 * B.n)
    have hn1 : (1 : ℝ) ≤ (B.n : ℝ) := by exact_mod_cast (by have := B.hn; omega : 1 ≤ B.n)
    have hCr0 : 0 ≤ B.C_r := by linarith [B.hCr]
    have hCU0 : 0 ≤ B.C_U := by linarith [B.hCU]
    have h3 : B.C_r ≤ B.C_U * B.C_r ^ 3 := by
      have : B.C_r * 1 ≤ B.C_r * (B.C_r ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith [B.hCr]) hCr0
      have : B.C_r ^ 3 * 1 ≤ B.C_r ^ 3 * B.C_U := mul_le_mul_of_nonneg_left B.hCU (by positivity)
      linarith
    have h4 : (B.n : ℝ) ^ 3 ≤ (B.n : ℝ) ^ 4 := by
      have : (B.n : ℝ) ^ 3 * 1 ≤ (B.n : ℝ) ^ 3 * (B.n : ℝ) := mul_le_mul_of_nonneg_left hn1 (by positivity)
      linarith
    have h5 : B.C_r * (B.n : ℝ) ^ 3 ≤ B.C_U * B.C_r ^ 3 * (B.n : ℝ) ^ 4 :=
      mul_le_mul h3 h4 (by positivity) (by positivity)
    have h6 := B.hn_large
    have h7 : (51200 * 10 ^ 6 : ℝ) ≤ 10 ^ 12 := by norm_num
    nlinarith [mul_nonneg hCU0 (by positivity : 0 ≤ B.C_r ^ 3 * (B.n : ℝ) ^ 4)]
  have hCU0 : 0 ≤ B.C_U := by linarith [B.hCU]
  calc
    ((N05 B.n : ℝ) / (m05 B.n : ℝ)) ^ 2 *
        ∑ x ∈ Icc 1 (N05 B.n + h), (B.P (min x (N05 B.n)) - B.P (min (x - h) (N05 B.n))) ^ 2
      ≤ (16 * (400 * (B.n : ℝ) ^ 2)) * (4 * (2 * 10 ^ 6 * B.C_U * B.C_r * (B.n : ℝ) * (2 : ℝ) ^ (32 * B.n))) :=
          mul_le_mul (hNm_le.trans (by linarith))
            (hsum_P.trans (mul_le_mul_of_nonneg_left B.global_l2 (by norm_num)))
            (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = B.C_U * ((51200 * 10 ^ 6 * B.C_r * (B.n : ℝ) ^ 3) * (2 : ℝ) ^ (32 * B.n)) := by ring
    _ ≤ B.C_U * ((2 : ℝ) ^ (3 * B.n) * (2 : ℝ) ^ (32 * B.n)) := by gcongr
    _ = B.C_U * ((2 : ℝ) ^ (15 * B.n) * (N05 B.n : ℝ)) := by rw [← hpow35]
    _ ≤ B.C_U * ((h : ℝ) * (N05 B.n : ℝ)) := by gcongr
    _ ≤ (10 ^ 8 * B.C_U) * (h : ℝ) * (N05 B.n : ℝ) * (Real.log (2 * (N05 B.n : ℝ) / (h : ℝ))) ^ 2 := by
        have : (1 : ℝ) ≤ 10 ^ 8 * (Real.log (2 * (N05 B.n : ℝ) / (h : ℝ))) ^ 2 := by linarith
        nlinarith [mul_nonneg hCU0 (mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (Nat.cast_nonneg (α := ℝ) (N05 B.n)))]

private lemma pieceRight (B : MacroBuild) {h : ℕ} (hh1 : 1 ≤ h) (hh15 : h ≤ 2 ^ (15 * B.n)) :
    (∑ x ∈ Icc (N05 B.n + 1) (N05 B.n + h), (B.P (min x (N05 B.n)) - B.P (min (x - h) (N05 B.n))) ^ 2) ≤
      (40 + 8704 * B.C_U) * (h : ℝ) * (N05 B.n : ℝ) := by
  have hh_lt_s : h ≤ B.s := le_trans hh15 (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) B.hs_lo)
  have hhw : h ≤ w05 B.n := le_trans hh_lt_s B.hs_le_w
  have hrew : (∑ x ∈ Icc (N05 B.n + 1) (N05 B.n + h), (B.P (min x (N05 B.n)) - B.P (min (x - h) (N05 B.n))) ^ 2) =
      ∑ u ∈ Icc 0 (h - 1), (B.P (N05 B.n - u)) ^ 2 := by
    refine sum_bij (fun x _ => N05 B.n + h - x) ?_ ?_ ?_ ?_
    · intro x hx; simp only [mem_Icc] at hx ⊢; omega
    · intro x₁ hx₁ x₂ hx₂ heq; simp only [mem_Icc] at hx₁ hx₂; omega
    · intro u hu; simp only [mem_Icc] at hu
      exact ⟨N05 B.n + h - u, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro x hx; simp only [mem_Icc] at hx
      rw [min_eq_right (by omega), min_eq_left (by omega), B.P_N, zero_sub, neg_sq]
      congr 2; omega
  rw [hrew]
  have h0 : (0 : ℕ) ∈ Icc 0 (h - 1) := mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
  have herase : (Icc 0 (h - 1)).erase 0 = Icc 1 (h - 1) := by ext u; simp only [mem_erase, mem_Icc]; omega
  rw [← add_sum_erase _ _ h0, herase, Nat.sub_zero, B.P_N, zero_pow (by decide : 2 ≠ 0), zero_add]
  have hlast : 2 ^ B.n - 1 < 2 ^ B.n := Nat.sub_lt (by positivity) (by decide)
  have hNlast : (2 ^ B.n - 1) * w05 B.n + w05 B.n = N05 B.n := by
    rw [← N05_eq_mul_w05, Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by positivity))]
  have hpt : ∀ u ∈ Icc 1 (h - 1), (B.P (N05 B.n - u)) ^ 2 ≤ 8 + 2 * (qBwd B.U B.n (2 ^ B.n - 1) u) ^ 2 := by
    intro u hu
    have hu2 : u ≤ h - 1 := (mem_Icc.mp hu).2
    have heq : N05 B.n - u = (2 ^ B.n - 1) * w05 B.n + (w05 B.n - u) := by omega
    rw [heq, (B.P_formula hlast (Nat.sub_le _ _)).2 (by omega), Nat.sub_sub_self (by omega)]
    have hdr := abs_le.mp (prefix_drift_le B.n (2 ^ B.n - 1) (w05 B.n - u) (Nat.sub_le _ _))
    set dr := ((((2 ^ B.n - 1) * m05 B.n) / 2 ^ B.n : ℕ) : ℝ) + ((w05 B.n - u : ℕ) : ℝ) * dBlk B.n (2 ^ B.n - 1) -
      (((2 ^ B.n - 1) * w05 B.n + (w05 B.n - u) : ℕ) : ℝ) * ((m05 B.n : ℝ) / (N05 B.n : ℝ))
    have hdr2 : dr ^ 2 ≤ 4 := by nlinarith
    nlinarith [sq_nonneg (dr - qBwd B.U B.n (2 ^ B.n - 1) u)]
  have hpref := blocks_prefix_l2 (T := h) B.hn10 (by linarith [B.hCU]) B.hr16 hhw B.hμ B.hgap B.hl2
  have hq_le : (∑ u ∈ Icc 1 (h - 1), (qBwd B.U B.n (2 ^ B.n - 1) u) ^ 2) ≤
      ∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc 1 h, ((qFwd B.U B.n j t) ^ 2 + (qBwd B.U B.n j t) ^ 2) := by
    calc
      _ ≤ ∑ t ∈ Icc 1 h, ((qFwd B.U B.n (2 ^ B.n - 1) t) ^ 2 + (qBwd B.U B.n (2 ^ B.n - 1) t) ^ 2) :=
          (sum_le_sum fun t _ => le_add_of_nonneg_left (sq_nonneg _)).trans
            (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.sub_le h 1))
              fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      _ ≤ _ := single_le_sum (fun _ _ => sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
          (mem_range.mpr hlast)
  have hcard : ((Icc 1 (h - 1)).card : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast (by rw [Nat.card_Icc]; omega : (Icc 1 (h - 1)).card ≤ h)
  have h2n_le_N : (2 : ℝ) ^ B.n ≤ (N05 B.n : ℝ) := by
    unfold N05; exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : B.n ≤ 20 * B.n)
  have hN1 : (1 : ℝ) ≤ (N05 B.n : ℝ) := by exact_mod_cast N05_pos B.n
  have hmin_le : (min h B.r_max : ℝ) ≤ (h : ℝ) := min_le_left _ _
  have hCU0 : 0 ≤ B.C_U := by linarith [B.hCU]
  calc
    (∑ u ∈ Icc 1 (h - 1), (B.P (N05 B.n - u)) ^ 2)
      ≤ ∑ u ∈ Icc 1 (h - 1), (8 + 2 * (qBwd B.U B.n (2 ^ B.n - 1) u) ^ 2) := sum_le_sum hpt
    _ = ((Icc 1 (h - 1)).card : ℝ) * 8 + 2 * ∑ u ∈ Icc 1 (h - 1), (qBwd B.U B.n (2 ^ B.n - 1) u) ^ 2 := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    _ ≤ 8 * (h : ℝ) + 2 * (16 * (2 ^ B.n : ℝ) * (h : ℝ) + 4352 * B.C_U * (min h B.r_max : ℝ) * (N05 B.n : ℝ)) := by
        have := hq_le.trans hpref; linarith
    _ ≤ (40 + 8704 * B.C_U) * (h : ℝ) * (N05 B.n : ℝ) := by
        have h1 : 4352 * B.C_U * (min h B.r_max : ℝ) * (N05 B.n : ℝ) ≤
            4352 * B.C_U * (h : ℝ) * (N05 B.n : ℝ) := by gcongr
        nlinarith [Nat.cast_nonneg (α := ℝ) h, Nat.cast_nonneg (α := ℝ) (N05 B.n)]

private lemma pieceA (B : MacroBuild) {h : ℕ} (hh1 : 1 ≤ h) (hh15 : h ≤ 2 ^ (15 * B.n)) :
    (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc 1 (h - 1),
      (B.P (j * w05 B.n + t) - B.P (j * w05 B.n + t - h)) ^ 2) ≤
      (144 + 13056 * B.C_U) * (h : ℝ) * (N05 B.n : ℝ) := by
  have hh_lt_s : h ≤ B.s := le_trans hh15 (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) B.hs_lo)
  have hhw : h ≤ w05 B.n := le_trans hh_lt_s B.hs_le_w
  have hw := B.hw_big
  have hpt : ∀ j ∈ range (2 ^ B.n), ∀ t ∈ Icc 1 (h - 1),
      (B.P (j * w05 B.n + t) - B.P (j * w05 B.n + t - h)) ^ 2 ≤
      48 + 3 * (qFwd B.U B.n j t) ^ 2 +
      3 * (if j = 0 then (0 : ℝ) else (qBwd B.U B.n (j - 1) (h - t)) ^ 2) := by
    intro j hj t ht
    have hjlt : j < 2 ^ B.n := mem_range.mp hj
    have ht2 : t ≤ h - 1 := (mem_Icc.mp ht).2
    have hsp := B.htop_spec j hjlt
    have hjb : (j + 1) * w05 B.n = j * w05 B.n + w05 B.n := by ring
    have htop0 : B.top j ∩ Ioc (j * w05 B.n) (j * w05 B.n + t) = ∅ := by
      ext x; simp only [mem_inter, mem_Ioc, notMem_empty, iff_false]; rintro ⟨hxt, hxI⟩
      have h1 := mem_Ioc.mp (mem_inter.mp (mem_sdiff.mp (hsp.1 hxt)).1).2
      have hsw := B.hs_le_w
      have hmid_eq : (j + 1) * w05 B.n - B.s = j * w05 B.n + (w05 B.n - B.s) := by
        rw [hjb]; exact Nat.add_sub_assoc hsw _
      rw [hmid_eq] at h1
      dsimp only [M] at hw; omega
    have hPf := (B.P_formula hjlt (t := t) (by omega)).1 (by omega)
    rw [htop0, card_empty, Nat.cast_zero, add_zero] at hPf
    have hdr1 := abs_le.mp (prefix_drift_le B.n j t (by omega))
    by_cases hj0 : j = 0
    · subst hj0
      simp only [zero_mul, zero_add, ↓reduceIte, mul_zero, add_zero] at hPf hdr1 ⊢
      rw [Nat.sub_eq_zero_of_le (by omega), B.P_zero, sub_zero, hPf]
      set d1 := (((0 / 2 ^ B.n : ℕ) : ℝ)) + (t : ℝ) * dBlk B.n 0 -
        (t : ℝ) * ((m05 B.n : ℝ) / (N05 B.n : ℝ))
      have hd12 : d1 ^ 2 ≤ 4 := by nlinarith
      nlinarith [sq_nonneg (qFwd B.U B.n 0 t), sq_nonneg (d1 + qFwd B.U B.n 0 t)]
    · simp only [hj0, ↓reduceIte]
      have hprev : j * w05 B.n + t - h = (j - 1) * w05 B.n + (w05 B.n - (h - t)) := by
        have hjm : j * w05 B.n = (j - 1) * w05 B.n + w05 B.n := by
          have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
          conv_lhs => rw [← Nat.sub_add_cancel hj1]
          rw [Nat.add_mul, one_mul]
        omega
      rw [hprev]
      have hPb := (B.P_formula (by omega : j - 1 < 2 ^ B.n) (t := w05 B.n - (h - t)) (Nat.sub_le _ _)).2 (by omega)
      rw [Nat.sub_sub_self (by omega)] at hPb
      have hdr2 := abs_le.mp (prefix_drift_le B.n (j - 1) (w05 B.n - (h - t)) (Nat.sub_le _ _))
      rw [hPf, hPb]
      set d1 := (((j * m05 B.n) / 2 ^ B.n : ℕ) : ℝ) + (t : ℝ) * dBlk B.n j -
        ((j * w05 B.n + t : ℕ) : ℝ) * ((m05 B.n : ℝ) / (N05 B.n : ℝ))
      set d2 := ((((j - 1) * m05 B.n) / 2 ^ B.n : ℕ) : ℝ) + ((w05 B.n - (h - t) : ℕ) : ℝ) * dBlk B.n (j - 1) -
        (((j - 1) * w05 B.n + (w05 B.n - (h - t)) : ℕ) : ℝ) * ((m05 B.n : ℝ) / (N05 B.n : ℝ))
      have hd12 : (d1 - d2) ^ 2 ≤ 16 := by nlinarith
      have h3sq : ∀ a b c : ℝ, (a - b - c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
        intro a b c; nlinarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (b - c)]
      have heq : (d1 - qFwd B.U B.n j t) - (d2 + qBwd B.U B.n (j - 1) (h - t)) =
          (d1 - d2) - qFwd B.U B.n j t - qBwd B.U B.n (j - 1) (h - t) := by ring
      rw [heq]; linarith [h3sq (d1 - d2) (qFwd B.U B.n j t) (qBwd B.U B.n (j - 1) (h - t))]
  have hsum_A := sum_le_sum fun j hj => sum_le_sum (hpt j hj)
  have hpref := blocks_prefix_l2 (T := h) B.hn10 (by linarith [B.hCU]) B.hr16 hhw B.hμ B.hgap B.hl2
  have hcomb : (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc 1 (h - 1), (qFwd B.U B.n j t) ^ 2) +
      (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc 1 (h - 1),
        if j = 0 then (0 : ℝ) else (qBwd B.U B.n (j - 1) (h - t)) ^ 2) ≤
      ∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc 1 h, ((qFwd B.U B.n j t) ^ 2 + (qBwd B.U B.n j t) ^ 2) := by
    have hb2 : (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc 1 (h - 1),
        if j = 0 then (0 : ℝ) else (qBwd B.U B.n (j - 1) (h - t)) ^ 2) ≤
        ∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc 1 h, (qBwd B.U B.n j t) ^ 2 := by
      have h0 : (0 : ℕ) ∈ range (2 ^ B.n) := mem_range.mpr (by positivity)
      have her : (range (2 ^ B.n)).erase 0 = Ico 1 (2 ^ B.n) := by
        ext j; simp only [mem_erase, mem_range, mem_Ico]; omega
      rw [← add_sum_erase _ _ h0, her]
      simp only [↓reduceIte, sum_const_zero, zero_add]
      have h1 : (∑ j ∈ Ico 1 (2 ^ B.n), ∑ t ∈ Icc 1 (h - 1),
          if j = 0 then (0 : ℝ) else (qBwd B.U B.n (j - 1) (h - t)) ^ 2) =
          ∑ j ∈ range (2 ^ B.n - 1), ∑ u ∈ Icc 1 (h - 1), (qBwd B.U B.n j u) ^ 2 := by
        refine sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [mem_Ico, mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ heq; simp only [mem_Ico] at hj₁ hj₂; omega
        · intro j hj; simp only [mem_range] at hj
          exact ⟨j + 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          have hj0 : j ≠ 0 := by have := (mem_Ico.mp hj).1; omega
          simp only [hj0, ↓reduceIte]
          refine sum_bij (fun t _ => h - t) ?_ ?_ ?_ ?_
          · intro t ht; simp only [mem_Icc] at ht ⊢; omega
          · intro t₁ ht₁ t₂ ht₂ heq; simp only [mem_Icc] at ht₁ ht₂; omega
          · intro u hu; simp only [mem_Icc] at hu
            exact ⟨h - u, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
      rw [h1]
      exact (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
        fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans
        (sum_le_sum fun j _ => sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.sub_le h 1))
          fun _ _ _ => sq_nonneg _)
    have hf2 : (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc 1 (h - 1), (qFwd B.U B.n j t) ^ 2) ≤
        ∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc 1 h, (qFwd B.U B.n j t) ^ 2 :=
      sum_le_sum fun j _ => sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.sub_le h 1))
        fun _ _ _ => sq_nonneg _
    have heq : (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc 1 h, (qFwd B.U B.n j t) ^ 2) +
        (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc 1 h, (qBwd B.U B.n j t) ^ 2) =
        ∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc 1 h, ((qFwd B.U B.n j t) ^ 2 + (qBwd B.U B.n j t) ^ 2) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => (sum_add_distrib).symm
    linarith
  have hrew_A : (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc 1 (h - 1),
      (48 + 3 * (qFwd B.U B.n j t) ^ 2 +
       3 * (if j = 0 then (0 : ℝ) else (qBwd B.U B.n (j - 1) (h - t)) ^ 2))) =
      48 * ((2 ^ B.n : ℝ) * ((Icc 1 (h - 1)).card : ℝ)) +
      3 * ((∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc 1 (h - 1), (qFwd B.U B.n j t) ^ 2) +
        (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc 1 (h - 1),
          if j = 0 then (0 : ℝ) else (qBwd B.U B.n (j - 1) (h - t)) ^ 2)) := by
    simp_rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    push_cast; ring
  rw [hrew_A] at hsum_A
  have hcard : ((Icc 1 (h - 1)).card : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast (by rw [Nat.card_Icc]; omega : (Icc 1 (h - 1)).card ≤ h)
  have h2n_le_N : (2 : ℝ) ^ B.n ≤ (N05 B.n : ℝ) := by
    unfold N05; exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : B.n ≤ 20 * B.n)
  have hmin_le : (min h B.r_max : ℝ) ≤ (h : ℝ) := min_le_left _ _
  have hCU0 : 0 ≤ B.C_U := by linarith [B.hCU]
  have h1 : 4352 * B.C_U * (min h B.r_max : ℝ) * (N05 B.n : ℝ) ≤ 4352 * B.C_U * (h : ℝ) * (N05 B.n : ℝ) := by gcongr
  have h2 : (2 : ℝ) ^ B.n * ((Icc 1 (h - 1)).card : ℝ) ≤ (h : ℝ) * (N05 B.n : ℝ) := by
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) B.n, Nat.cast_nonneg (α := ℝ) h]
  have h3 : (2 : ℝ) ^ B.n * (h : ℝ) ≤ (h : ℝ) * (N05 B.n : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) h]
  have h3' : 3 * (16 * (2 : ℝ) ^ B.n * (h : ℝ)) ≤ 48 * (h : ℝ) * (N05 B.n : ℝ) := by linarith
  have hhn : 0 ≤ (h : ℝ) * (N05 B.n : ℝ) := by positivity
  have htot := hcomb.trans hpref
  linarith

private lemma pieceB (B : MacroBuild) {h : ℕ} (hh1 : 1 ≤ h) (hh15 : h ≤ 2 ^ (15 * B.n)) :
    (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc h (w05 B.n - B.s),
      (B.P (j * w05 B.n + t) - B.P (j * w05 B.n + t - h)) ^ 2) ≤
      (99 + 39186 * B.C_U) * (h : ℝ) * (N05 B.n : ℝ) := by
  have hh_lt_s : h ≤ B.s := le_trans hh15 (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) B.hs_lo)
  have hhw : h ≤ w05 B.n := le_trans hh_lt_s B.hs_le_w
  have hpt : ∀ j ∈ range (2 ^ B.n), ∀ t ∈ Icc h (w05 B.n - B.s),
      (B.P (j * w05 B.n + t) - B.P (j * w05 B.n + t - h)) ^ 2 ≤
      3 + 3 * (qFwd B.U B.n j t - qFwd B.U B.n j (t - h)) ^ 2 +
      3 * ((B.top j ∩ Ioc (j * w05 B.n + t - h) (j * w05 B.n + t)).card : ℝ) ^ 2 := by
    intro j hj t ht
    have hjlt : j < 2 ^ B.n := mem_range.mp hj
    have hth : h ≤ t := (mem_Icc.mp ht).1
    have htw : t ≤ w05 B.n - B.s := (mem_Icc.mp ht).2
    have hsub : j * w05 B.n + t - h = j * w05 B.n + (t - h) := by omega
    rw [hsub]
    have hP1 := (B.P_formula hjlt (t := t) (by omega)).1 htw
    have hP2 := (B.P_formula hjlt (t := t - h) (by omega)).1 (by omega)
    have htop_diff :
        ((B.top j ∩ Ioc (j * w05 B.n) (j * w05 B.n + t)).card : ℝ) -
        ((B.top j ∩ Ioc (j * w05 B.n) (j * w05 B.n + (t - h))).card : ℝ) =
        ((B.top j ∩ Ioc (j * w05 B.n + (t - h)) (j * w05 B.n + t)).card : ℝ) := by
      have hu : B.top j ∩ Ioc (j * w05 B.n) (j * w05 B.n + t) =
          (B.top j ∩ Ioc (j * w05 B.n) (j * w05 B.n + (t - h))) ∪
          (B.top j ∩ Ioc (j * w05 B.n + (t - h)) (j * w05 B.n + t)) := by
        ext x; simp only [mem_union, mem_inter, mem_Ioc]
        constructor
        · rintro ⟨hx, h1, h2⟩
          by_cases hle : x ≤ j * w05 B.n + (t - h)
          · exact Or.inl ⟨hx, h1, hle⟩
          · exact Or.inr ⟨hx, by omega, h2⟩
        · rintro (⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩) <;> exact ⟨hx, by omega, by omega⟩
      have hd : Disjoint (B.top j ∩ Ioc (j * w05 B.n) (j * w05 B.n + (t - h)))
          (B.top j ∩ Ioc (j * w05 B.n + (t - h)) (j * w05 B.n + t)) := by
        rw [disjoint_left]; intro x h1 h2; simp only [mem_inter, mem_Ioc] at h1 h2; omega
      have hc := card_union_of_disjoint hd
      rw [← hu] at hc
      have hcast : ((B.top j ∩ Ioc (j * w05 B.n) (j * w05 B.n + t)).card : ℝ) =
          ((B.top j ∩ Ioc (j * w05 B.n) (j * w05 B.n + (t - h))).card : ℝ) +
          ((B.top j ∩ Ioc (j * w05 B.n + (t - h)) (j * w05 B.n + t)).card : ℝ) := by exact_mod_cast hc
      linarith
    have hdr_diff : |((h : ℝ) * (dBlk B.n j - (m05 B.n : ℝ) / (N05 B.n : ℝ)))| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg h)]
      have hwpos : (0 : ℝ) < (w05 B.n : ℝ) := by exact_mod_cast w05_pos B.n
      calc
        (h : ℝ) * |dBlk B.n j - (m05 B.n : ℝ) / (N05 B.n : ℝ)|
          ≤ (h : ℝ) * (1 / (w05 B.n : ℝ)) := mul_le_mul_of_nonneg_left (dBlk_sub_density B.n j) (Nat.cast_nonneg h)
        _ ≤ (w05 B.n : ℝ) * (1 / (w05 B.n : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hhw) (by positivity)
        _ = 1 := mul_one_div_cancel hwpos.ne'
    have hPdiff : B.P (j * w05 B.n + t) - B.P (j * w05 B.n + (t - h)) =
        (h : ℝ) * (dBlk B.n j - (m05 B.n : ℝ) / (N05 B.n : ℝ)) -
        (qFwd B.U B.n j t - qFwd B.U B.n j (t - h)) +
        ((B.top j ∩ Ioc (j * w05 B.n + (t - h)) (j * w05 B.n + t)).card : ℝ) := by
      rw [hP1, hP2]
      have ht_cast : ((t : ℝ) - ((t - h : ℕ) : ℝ)) = (h : ℝ) := by rw [Nat.cast_sub hth]; ring
      have hx_cast : ((j * w05 B.n + t : ℕ) : ℝ) - ((j * w05 B.n + (t - h) : ℕ) : ℝ) = (h : ℝ) := by
        push_cast; rw [Nat.cast_sub hth]; ring
      have hdt : (t : ℝ) * dBlk B.n j - ((t - h : ℕ) : ℝ) * dBlk B.n j = (h : ℝ) * dBlk B.n j := by
        rw [← sub_mul, ht_cast]
      have hdx : ((j * w05 B.n + t : ℕ) : ℝ) * ((m05 B.n : ℝ) / (N05 B.n : ℝ)) -
          ((j * w05 B.n + (t - h) : ℕ) : ℝ) * ((m05 B.n : ℝ) / (N05 B.n : ℝ)) =
          (h : ℝ) * ((m05 B.n : ℝ) / (N05 B.n : ℝ)) := by
        rw [← sub_mul, hx_cast]
      linarith
    rw [hPdiff]
    have hdr2 : ((h : ℝ) * (dBlk B.n j - (m05 B.n : ℝ) / (N05 B.n : ℝ))) ^ 2 ≤ 1 := by
      have := abs_le.mp hdr_diff; nlinarith
    have h3sq : ∀ a b c : ℝ, (a - b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
      intro a b c; nlinarith [sq_nonneg (a + b), sq_nonneg (a - c), sq_nonneg (b + c)]
    linarith [h3sq ((h : ℝ) * (dBlk B.n j - (m05 B.n : ℝ) / (N05 B.n : ℝ)))
      (qFwd B.U B.n j t - qFwd B.U B.n j (t - h))
      ((B.top j ∩ Ioc (j * w05 B.n + (t - h)) (j * w05 B.n + t)).card : ℝ)]
  have hsum_B := sum_le_sum fun j hj => sum_le_sum (hpt j hj)
  have hwin := blocks_window_l2 (h := h) B.hn10 (by linarith [B.hCU]) B.hr16 hh1 hhw B.hμ B.hgap B.hl2
  have htop := B.topup_win_l2 hh1 hh15
  have h1 : (∑ j ∈ range (2 ^ B.n), ∑ _t ∈ Icc h (w05 B.n - B.s), (3 : ℝ)) ≤ 3 * (h : ℝ) * (N05 B.n : ℝ) := by
    simp_rw [sum_const, card_range, nsmul_eq_mul]
    have hc : ((Icc h (w05 B.n - B.s)).card : ℝ) ≤ (w05 B.n : ℝ) := by
      exact_mod_cast (by rw [Nat.card_Icc]; omega : (Icc h (w05 B.n - B.s)).card ≤ w05 B.n)
    have hN : (2 : ℝ) ^ B.n * (w05 B.n : ℝ) = (N05 B.n : ℝ) := by exact_mod_cast N05_eq_mul_w05 B.n
    have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
    push_cast
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) B.n, Nat.cast_nonneg (α := ℝ) (N05 B.n)]
  have h2 : (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc h (w05 B.n - B.s), (qFwd B.U B.n j t - qFwd B.U B.n j (t - h)) ^ 2) ≤
      (32 + 13060 * B.C_U) * (h : ℝ) * (N05 B.n : ℝ) := by
    refine (sum_le_sum fun j _ =>
      (sum_le_sum fun t _ => le_add_of_nonneg_right (sq_nonneg _)).trans
        (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.sub_le _ _))
          fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))).trans hwin
  have h3 : (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc h (w05 B.n - B.s),
      ((B.top j ∩ Ioc (j * w05 B.n + t - h) (j * w05 B.n + t)).card : ℝ) ^ 2) ≤
      2 * B.C_U * (h : ℝ) * (N05 B.n : ℝ) := by
    refine (sum_le_sum fun j _ => ?_).trans htop
    have himg : (Icc h (w05 B.n - B.s)).image (fun t => j * w05 B.n + t) ⊆ Ioc (j * w05 B.n) ((j + 1) * w05 B.n) := by
      intro x hx; rcases mem_image.mp hx with ⟨t, ht, rfl⟩
      simp only [mem_Icc, mem_Ioc] at ht ⊢
      have : (j + 1) * w05 B.n = j * w05 B.n + w05 B.n := by ring
      omega
    have hinj : Set.InjOn (fun t => j * w05 B.n + t) (Icc h (w05 B.n - B.s) : Set ℕ) := by
      intro _ _ _ _ heq; dsimp only at heq; omega
    calc
      _ = ∑ x ∈ (Icc h (w05 B.n - B.s)).image (fun t => j * w05 B.n + t), ((B.top j ∩ Ioc (x - h) x).card : ℝ) ^ 2 :=
          (sum_image (f := fun x => ((B.top j ∩ Ioc (x - h) x).card : ℝ) ^ 2) hinj).symm
      _ ≤ ∑ x ∈ Ioc (j * w05 B.n) ((j + 1) * w05 B.n), ((B.top j ∩ Ioc (x - h) x).card : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => sq_nonneg _
  have hrew_B : (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc h (w05 B.n - B.s),
      (3 + 3 * (qFwd B.U B.n j t - qFwd B.U B.n j (t - h)) ^ 2 +
       3 * ((B.top j ∩ Ioc (j * w05 B.n + t - h) (j * w05 B.n + t)).card : ℝ) ^ 2)) =
      (∑ j ∈ range (2 ^ B.n), ∑ _t ∈ Icc h (w05 B.n - B.s), (3 : ℝ)) +
      3 * (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc h (w05 B.n - B.s), (qFwd B.U B.n j t - qFwd B.U B.n j (t - h)) ^ 2) +
      3 * (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc h (w05 B.n - B.s),
        ((B.top j ∩ Ioc (j * w05 B.n + t - h) (j * w05 B.n + t)).card : ℝ) ^ 2) := by
    simp_rw [sum_add_distrib, ← mul_sum]
  rw [hrew_B] at hsum_B
  linarith

private lemma pieceC (B : MacroBuild) {h : ℕ} (hh1 : 1 ≤ h) (hh15 : h ≤ 2 ^ (15 * B.n)) :
    (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc (w05 B.n - B.s + 1) (w05 B.n - B.s + h - 1),
      (B.P (j * w05 B.n + t) - B.P (j * w05 B.n + t - h)) ^ 2) ≤
      (4 + 9 * B.C_U) * (h : ℝ) * (N05 B.n : ℝ) := by
  have hh_lt_s : h ≤ B.s := le_trans hh15 (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) B.hs_lo)
  have hhw : h ≤ w05 B.n := le_trans hh_lt_s B.hs_le_w
  have hw := B.hw_big
  have hpt : ∀ j ∈ range (2 ^ B.n), ∀ t ∈ Icc (w05 B.n - B.s + 1) (w05 B.n - B.s + h - 1),
      (B.P (j * w05 B.n + t) - B.P (j * w05 B.n + t - h)) ^ 2 ≤
      4 + 4 * (qBwd B.U B.n j B.s - qBwd B.U B.n j (w05 B.n - t)) ^ 2 +
      4 * (qFwd B.U B.n j (w05 B.n - B.s) - qFwd B.U B.n j (t - h)) ^ 2 +
      4 * ((B.top j ∩ Ioc (j * w05 B.n + t - h) (j * w05 B.n + t)).card : ℝ) ^ 2 := by
    intro j hj t ht
    have hjlt : j < 2 ^ B.n := mem_range.mp hj
    have hsp := B.htop_spec j hjlt
    have hjb : (j + 1) * w05 B.n = j * w05 B.n + w05 B.n := by ring
    have ht1 : w05 B.n - B.s + 1 ≤ t := (mem_Icc.mp ht).1
    have ht2 : t ≤ w05 B.n - B.s + h - 1 := (mem_Icc.mp ht).2
    have hsw := B.hs_le_w
    have h15_lt : 2 ^ (15 * B.n) < w05 B.n - B.s := by omega
    have hth : h ≤ t := by omega
    have hsub : j * w05 B.n + t - h = j * w05 B.n + (t - h) := by omega
    rw [hsub]
    have hP1 := (B.P_formula hjlt (t := t) (by omega)).2 (by omega)
    have hP2 := (B.P_formula hjlt (t := t - h) (by omega)).1 (by omega)
    have hdef := (blk_deficit_eq B.U B.n B.s j B.hs_le_w).2
    have htop_comp : ((B.Q j : ℝ)) - ((B.top j ∩ Ioc (j * w05 B.n) (j * w05 B.n + (t - h))).card : ℝ) =
        ((B.top j ∩ Ioc (j * w05 B.n + (t - h)) (j * w05 B.n + t)).card : ℝ) := by
      have htop_in : B.top j ⊆ Ioc (j * w05 B.n) (j * w05 B.n + t) := by
        intro x hx
        have h1 := mem_Ioc.mp (mem_inter.mp (mem_sdiff.mp (hsp.1 hx)).1).2
        have hmid_eq : (j + 1) * w05 B.n - B.s = j * w05 B.n + (w05 B.n - B.s) := by
          rw [hjb]; exact Nat.add_sub_assoc hsw _
        rw [hmid_eq] at h1
        dsimp only [M] at hw
        exact mem_Ioc.mpr ⟨by omega, by omega⟩
      have hu : B.top j = (B.top j ∩ Ioc (j * w05 B.n) (j * w05 B.n + (t - h))) ∪
          (B.top j ∩ Ioc (j * w05 B.n + (t - h)) (j * w05 B.n + t)) := by
        ext x; simp only [mem_union, mem_inter, mem_Ioc]
        constructor
        · intro hx; have hI := mem_Ioc.mp (htop_in hx)
          by_cases hle : x ≤ j * w05 B.n + (t - h)
          · exact Or.inl ⟨hx, hI.1, hle⟩
          · exact Or.inr ⟨hx, by omega, hI.2⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hd : Disjoint (B.top j ∩ Ioc (j * w05 B.n) (j * w05 B.n + (t - h)))
          (B.top j ∩ Ioc (j * w05 B.n + (t - h)) (j * w05 B.n + t)) := by
        rw [disjoint_left]; intro x h1 h2; simp only [mem_inter, mem_Ioc] at h1 h2; omega
      have hc := card_union_of_disjoint hd
      rw [← hu, hsp.2.1] at hc
      have hcast : (B.Q j : ℝ) =
          ((B.top j ∩ Ioc (j * w05 B.n) (j * w05 B.n + (t - h))).card : ℝ) +
          ((B.top j ∩ Ioc (j * w05 B.n + (t - h)) (j * w05 B.n + t)).card : ℝ) := by exact_mod_cast hc
      linarith
    have hPdiff : B.P (j * w05 B.n + t) - B.P (j * w05 B.n + (t - h)) =
        (h : ℝ) * (dBlk B.n j - (m05 B.n : ℝ) / (N05 B.n : ℝ)) -
        (qBwd B.U B.n j B.s - qBwd B.U B.n j (w05 B.n - t)) -
        (qFwd B.U B.n j (w05 B.n - B.s) - qFwd B.U B.n j (t - h)) +
        ((B.top j ∩ Ioc (j * w05 B.n + (t - h)) (j * w05 B.n + t)).card : ℝ) := by
      rw [hP1, hP2]
      have ht_cast : ((t : ℝ) - ((t - h : ℕ) : ℝ)) = (h : ℝ) := by rw [Nat.cast_sub hth]; ring
      have hx_cast : ((j * w05 B.n + t : ℕ) : ℝ) - ((j * w05 B.n + (t - h) : ℕ) : ℝ) = (h : ℝ) := by
        push_cast; rw [Nat.cast_sub hth]; ring
      have hdt : (t : ℝ) * dBlk B.n j - ((t - h : ℕ) : ℝ) * dBlk B.n j = (h : ℝ) * dBlk B.n j := by
        rw [← sub_mul, ht_cast]
      have hdx : ((j * w05 B.n + t : ℕ) : ℝ) * ((m05 B.n : ℝ) / (N05 B.n : ℝ)) -
          ((j * w05 B.n + (t - h) : ℕ) : ℝ) * ((m05 B.n : ℝ) / (N05 B.n : ℝ)) =
          (h : ℝ) * ((m05 B.n : ℝ) / (N05 B.n : ℝ)) := by
        rw [← sub_mul, hx_cast]
      unfold Q at htop_comp
      linarith
    rw [hPdiff]
    have hdr_diff : |((h : ℝ) * (dBlk B.n j - (m05 B.n : ℝ) / (N05 B.n : ℝ)))| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg h)]
      have hwpos : (0 : ℝ) < (w05 B.n : ℝ) := by exact_mod_cast w05_pos B.n
      calc
        (h : ℝ) * |dBlk B.n j - (m05 B.n : ℝ) / (N05 B.n : ℝ)|
          ≤ (h : ℝ) * (1 / (w05 B.n : ℝ)) := mul_le_mul_of_nonneg_left (dBlk_sub_density B.n j) (Nat.cast_nonneg h)
        _ ≤ (w05 B.n : ℝ) * (1 / (w05 B.n : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hhw) (by positivity)
        _ = 1 := mul_one_div_cancel hwpos.ne'
    have hdr2 : ((h : ℝ) * (dBlk B.n j - (m05 B.n : ℝ) / (N05 B.n : ℝ))) ^ 2 ≤ 1 := by
      have := abs_le.mp hdr_diff; nlinarith
    have h4sq : ∀ a b c d : ℝ, (a - b - c + d) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 + 4 * c ^ 2 + 4 * d ^ 2 := by
      intro a b c d
      nlinarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (a - d),
        sq_nonneg (b - c), sq_nonneg (b + d), sq_nonneg (c + d)]
    linarith [h4sq ((h : ℝ) * (dBlk B.n j - (m05 B.n : ℝ) / (N05 B.n : ℝ)))
      (qBwd B.U B.n j B.s - qBwd B.U B.n j (w05 B.n - t))
      (qFwd B.U B.n j (w05 B.n - B.s) - qFwd B.U B.n j (t - h))
      ((B.top j ∩ Ioc (j * w05 B.n + (t - h)) (j * w05 B.n + t)).card : ℝ)]
  have hsum_C := sum_le_sum fun j hj => sum_le_sum (hpt j hj)
  obtain ⟨r, hr_le, h2r_ge, h2r_le⟩ := exists_dyadic_cover hh1 hh15
  have hOsc_r := B.hOsc r hr_le
  have hosc_bound :
      (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc (w05 B.n - B.s + 1) (w05 B.n - B.s + h - 1),
        (qBwd B.U B.n j B.s - qBwd B.U B.n j (w05 B.n - t)) ^ 2) +
      (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc (w05 B.n - B.s + 1) (w05 B.n - B.s + h - 1),
        (qFwd B.U B.n j (w05 B.n - B.s) - qFwd B.U B.n j (t - h)) ^ 2) ≤
      104736 * B.C_U * (2 : ℝ) ^ r * (N05 B.n : ℝ) / (2 : ℝ) ^ B.n := by
    have hb_rew : (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc (w05 B.n - B.s + 1) (w05 B.n - B.s + h - 1),
        (qBwd B.U B.n j B.s - qBwd B.U B.n j (w05 B.n - t)) ^ 2) =
        ∑ u ∈ Icc 1 (h - 1), ∑ j ∈ range (2 ^ B.n), (qBwd B.U B.n j B.s - qBwd B.U B.n j (B.s - u)) ^ 2 := by
      rw [sum_comm]; refine sum_bij (fun t _ => t - (w05 B.n - B.s)) ?_ ?_ ?_ ?_
      · intro t ht; simp only [mem_Icc] at ht ⊢; omega
      · intro t₁ ht₁ t₂ ht₂ heq; simp only [mem_Icc] at ht₁ ht₂; omega
      · intro u hu; simp only [mem_Icc] at hu
        exact ⟨w05 B.n - B.s + u, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht; simp only [mem_Icc] at ht
        refine sum_congr rfl fun j _ => ?_; congr 3; omega
    have hf_rew : (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc (w05 B.n - B.s + 1) (w05 B.n - B.s + h - 1),
        (qFwd B.U B.n j (w05 B.n - B.s) - qFwd B.U B.n j (t - h)) ^ 2) =
        ∑ u ∈ Icc 1 (h - 1), ∑ j ∈ range (2 ^ B.n), (qFwd B.U B.n j (w05 B.n - B.s) - qFwd B.U B.n j (w05 B.n - B.s - u)) ^ 2 := by
      rw [sum_comm]; refine sum_bij (fun t _ => w05 B.n - B.s + h - t) ?_ ?_ ?_ ?_
      · intro t ht; simp only [mem_Icc] at ht ⊢; omega
      · intro t₁ ht₁ t₂ ht₂ heq; simp only [mem_Icc] at ht₁ ht₂; omega
      · intro u hu; simp only [mem_Icc] at hu
        exact ⟨w05 B.n - B.s + h - u, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht; simp only [mem_Icc] at ht
        refine sum_congr rfl fun j _ => ?_; congr 3; omega
    rw [hb_rew, hf_rew, ← sum_add_distrib]
    calc
      (∑ u ∈ Icc 1 (h - 1), ((∑ j ∈ range (2 ^ B.n), (qBwd B.U B.n j B.s - qBwd B.U B.n j (B.s - u)) ^ 2) +
          (∑ j ∈ range (2 ^ B.n), (qFwd B.U B.n j (w05 B.n - B.s) - qFwd B.U B.n j (w05 B.n - B.s - u)) ^ 2)))
        = ∑ u ∈ Icc 1 (h - 1), ∑ j ∈ range (2 ^ B.n),
            ((qFwd B.U B.n j (w05 B.n - B.s) - qFwd B.U B.n j (w05 B.n - B.s - u)) ^ 2 +
             (qBwd B.U B.n j B.s - qBwd B.U B.n j (B.s - u)) ^ 2) := by
              refine sum_congr rfl fun u _ => by rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => by ring
      _ ≤ ∑ u ∈ Icc 1 (2 ^ r), ∑ j ∈ range (2 ^ B.n),
            ((qFwd B.U B.n j (w05 B.n - B.s) - qFwd B.U B.n j (w05 B.n - B.s - u)) ^ 2 +
             (qBwd B.U B.n j B.s - qBwd B.U B.n j (B.s - u)) ^ 2) :=
              sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (by omega))
                fun _ _ _ => sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
      _ ≤ 104736 * B.C_U * (2 : ℝ) ^ r * (N05 B.n : ℝ) / (2 : ℝ) ^ B.n := hOsc_r
  have hosc_small : 4 * (104736 * B.C_U * (2 : ℝ) ^ r * (N05 B.n : ℝ) / (2 : ℝ) ^ B.n) ≤
      B.C_U * (h : ℝ) * (N05 B.n : ℝ) := by
    have h2n_big : (2 ^ 20 : ℝ) ≤ (2 : ℝ) ^ B.n := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) B.hn
    have h2rR : (2 : ℝ) ^ r ≤ 2 * (h : ℝ) := by exact_mod_cast h2r_le
    have h2npos : (0 : ℝ) < (2 : ℝ) ^ B.n := by positivity
    rw [mul_div_assoc', div_le_iff₀ h2npos]
    have hCU0 : 0 ≤ B.C_U := by linarith [B.hCU]
    have hCN : 0 ≤ B.C_U * (N05 B.n : ℝ) := mul_nonneg hCU0 (Nat.cast_nonneg _)
    have h1 : 4 * (104736 * B.C_U * (2 : ℝ) ^ r * (N05 B.n : ℝ)) ≤
        (4 * 104736 * 2 : ℝ) * (B.C_U * (N05 B.n : ℝ) * (h : ℝ)) := by nlinarith
    have h2 : (4 * 104736 * 2 : ℝ) ≤ (2 : ℝ) ^ B.n := by linarith [show (4 * 104736 * 2 : ℝ) ≤ (2 ^ 20 : ℝ) by norm_num]
    nlinarith [mul_nonneg hCN (Nat.cast_nonneg (α := ℝ) h)]
  have htop_C : (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc (w05 B.n - B.s + 1) (w05 B.n - B.s + h - 1),
      ((B.top j ∩ Ioc (j * w05 B.n + t - h) (j * w05 B.n + t)).card : ℝ) ^ 2) ≤
      2 * B.C_U * (h : ℝ) * (N05 B.n : ℝ) := by
    refine (sum_le_sum fun j _ => ?_).trans (B.topup_win_l2 hh1 hh15)
    have himg : (Icc (w05 B.n - B.s + 1) (w05 B.n - B.s + h - 1)).image (fun t => j * w05 B.n + t) ⊆
        Ioc (j * w05 B.n) ((j + 1) * w05 B.n) := by
      intro x hx; rcases mem_image.mp hx with ⟨t, ht, rfl⟩
      simp only [mem_Icc, mem_Ioc] at ht ⊢
      have : (j + 1) * w05 B.n = j * w05 B.n + w05 B.n := by ring
      have hsw := B.hs_le_w
      omega
    have hinj : Set.InjOn (fun t => j * w05 B.n + t) (Icc (w05 B.n - B.s + 1) (w05 B.n - B.s + h - 1) : Set ℕ) := by
      intro _ _ _ _ heq; dsimp only at heq; omega
    calc
      _ = ∑ x ∈ (Icc (w05 B.n - B.s + 1) (w05 B.n - B.s + h - 1)).image (fun t => j * w05 B.n + t),
            ((B.top j ∩ Ioc (x - h) x).card : ℝ) ^ 2 :=
              (sum_image (f := fun x => ((B.top j ∩ Ioc (x - h) x).card : ℝ) ^ 2) hinj).symm
      _ ≤ ∑ x ∈ Ioc (j * w05 B.n) ((j + 1) * w05 B.n), ((B.top j ∩ Ioc (x - h) x).card : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => sq_nonneg _
  have h1_C : (∑ j ∈ range (2 ^ B.n), ∑ _t ∈ Icc (w05 B.n - B.s + 1) (w05 B.n - B.s + h - 1), (4 : ℝ)) ≤
      4 * (h : ℝ) * (N05 B.n : ℝ) := by
    simp_rw [sum_const, card_range, nsmul_eq_mul]
    have hc : ((Icc (w05 B.n - B.s + 1) (w05 B.n - B.s + h - 1)).card : ℝ) ≤ (h : ℝ) := by
      exact_mod_cast (by rw [Nat.card_Icc]; omega : (Icc (w05 B.n - B.s + 1) (w05 B.n - B.s + h - 1)).card ≤ h)
    have h2n_le_N : (2 : ℝ) ^ B.n ≤ (N05 B.n : ℝ) := by
      unfold N05; exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : B.n ≤ 20 * B.n)
    push_cast
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) B.n, Nat.cast_nonneg (α := ℝ) h]
  have hrew_C : (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc (w05 B.n - B.s + 1) (w05 B.n - B.s + h - 1),
      (4 + 4 * (qBwd B.U B.n j B.s - qBwd B.U B.n j (w05 B.n - t)) ^ 2 +
       4 * (qFwd B.U B.n j (w05 B.n - B.s) - qFwd B.U B.n j (t - h)) ^ 2 +
       4 * ((B.top j ∩ Ioc (j * w05 B.n + t - h) (j * w05 B.n + t)).card : ℝ) ^ 2)) =
      (∑ j ∈ range (2 ^ B.n), ∑ _t ∈ Icc (w05 B.n - B.s + 1) (w05 B.n - B.s + h - 1), (4 : ℝ)) +
      4 * ((∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc (w05 B.n - B.s + 1) (w05 B.n - B.s + h - 1),
        (qBwd B.U B.n j B.s - qBwd B.U B.n j (w05 B.n - t)) ^ 2) +
        (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc (w05 B.n - B.s + 1) (w05 B.n - B.s + h - 1),
          (qFwd B.U B.n j (w05 B.n - B.s) - qFwd B.U B.n j (t - h)) ^ 2)) +
      4 * (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc (w05 B.n - B.s + 1) (w05 B.n - B.s + h - 1),
        ((B.top j ∩ Ioc (j * w05 B.n + t - h) (j * w05 B.n + t)).card : ℝ) ^ 2) := by
    simp_rw [sum_add_distrib, ← mul_sum]; ring
  rw [hrew_C] at hsum_C
  linarith

private lemma pieceD (B : MacroBuild) {h : ℕ} (hh1 : 1 ≤ h) (hh15 : h ≤ 2 ^ (15 * B.n)) :
    (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc (w05 B.n - B.s + h) (w05 B.n),
      (B.P (j * w05 B.n + t) - B.P (j * w05 B.n + t - h)) ^ 2) ≤
      (66 + 26120 * B.C_U) * (h : ℝ) * (N05 B.n : ℝ) := by
  have hh_lt_s : h ≤ B.s := le_trans hh15 (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) B.hs_lo)
  have hhw : h ≤ w05 B.n := le_trans hh_lt_s B.hs_le_w
  have hpt : ∀ j ∈ range (2 ^ B.n), ∀ t ∈ Icc (w05 B.n - B.s + h) (w05 B.n),
      (B.P (j * w05 B.n + t) - B.P (j * w05 B.n + t - h)) ^ 2 ≤
      2 + 2 * (qBwd B.U B.n j (w05 B.n - t + h) - qBwd B.U B.n j (w05 B.n - t)) ^ 2 := by
    intro j hj t ht
    have hjlt : j < 2 ^ B.n := mem_range.mp hj
    have ht1 : w05 B.n - B.s + h ≤ t := (mem_Icc.mp ht).1
    have ht2 : t ≤ w05 B.n := (mem_Icc.mp ht).2
    have hsub : j * w05 B.n + t - h = j * w05 B.n + (t - h) := by omega
    rw [hsub]
    have hP1 := (B.P_formula hjlt (t := t) ht2).2 (by omega)
    have hP2 := (B.P_formula hjlt (t := t - h) (by omega)).2 (by omega)
    have hwt : w05 B.n - (t - h) = w05 B.n - t + h := by omega
    rw [hwt] at hP2
    have hPdiff : B.P (j * w05 B.n + t) - B.P (j * w05 B.n + (t - h)) =
        (h : ℝ) * (dBlk B.n j - (m05 B.n : ℝ) / (N05 B.n : ℝ)) -
        (qBwd B.U B.n j (w05 B.n - t + h) - qBwd B.U B.n j (w05 B.n - t)) := by
      rw [hP1, hP2]
      have hth : h ≤ t := by omega
      have ht_cast : ((t : ℝ) - ((t - h : ℕ) : ℝ)) = (h : ℝ) := by rw [Nat.cast_sub hth]; ring
      have hx_cast : ((j * w05 B.n + t : ℕ) : ℝ) - ((j * w05 B.n + (t - h) : ℕ) : ℝ) = (h : ℝ) := by
        push_cast; rw [Nat.cast_sub hth]; ring
      have hdt : (t : ℝ) * dBlk B.n j - ((t - h : ℕ) : ℝ) * dBlk B.n j = (h : ℝ) * dBlk B.n j := by
        rw [← sub_mul, ht_cast]
      have hdx : ((j * w05 B.n + t : ℕ) : ℝ) * ((m05 B.n : ℝ) / (N05 B.n : ℝ)) -
          ((j * w05 B.n + (t - h) : ℕ) : ℝ) * ((m05 B.n : ℝ) / (N05 B.n : ℝ)) =
          (h : ℝ) * ((m05 B.n : ℝ) / (N05 B.n : ℝ)) := by
        rw [← sub_mul, hx_cast]
      linarith
    rw [hPdiff]
    have hdr_diff : |((h : ℝ) * (dBlk B.n j - (m05 B.n : ℝ) / (N05 B.n : ℝ)))| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg h)]
      have hwpos : (0 : ℝ) < (w05 B.n : ℝ) := by exact_mod_cast w05_pos B.n
      calc
        (h : ℝ) * |dBlk B.n j - (m05 B.n : ℝ) / (N05 B.n : ℝ)|
          ≤ (h : ℝ) * (1 / (w05 B.n : ℝ)) := mul_le_mul_of_nonneg_left (dBlk_sub_density B.n j) (Nat.cast_nonneg h)
        _ ≤ (w05 B.n : ℝ) * (1 / (w05 B.n : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hhw) (by positivity)
        _ = 1 := mul_one_div_cancel hwpos.ne'
    have hdr2 : ((h : ℝ) * (dBlk B.n j - (m05 B.n : ℝ) / (N05 B.n : ℝ))) ^ 2 ≤ 1 := by
      have := abs_le.mp hdr_diff; nlinarith
    nlinarith [sq_nonneg ((h : ℝ) * (dBlk B.n j - (m05 B.n : ℝ) / (N05 B.n : ℝ)) +
      (qBwd B.U B.n j (w05 B.n - t + h) - qBwd B.U B.n j (w05 B.n - t)))]
  have hsum_D := sum_le_sum fun j hj => sum_le_sum (hpt j hj)
  have hwin := blocks_window_l2 (h := h) B.hn10 (by linarith [B.hCU]) B.hr16 hh1 hhw B.hμ B.hgap B.hl2
  have h1_D : (∑ j ∈ range (2 ^ B.n), ∑ _t ∈ Icc (w05 B.n - B.s + h) (w05 B.n), (2 : ℝ)) ≤
      2 * (h : ℝ) * (N05 B.n : ℝ) := by
    simp_rw [sum_const, card_range, nsmul_eq_mul]
    have hc : ((Icc (w05 B.n - B.s + h) (w05 B.n)).card : ℝ) ≤ (w05 B.n : ℝ) := by
      exact_mod_cast (by rw [Nat.card_Icc]; omega : (Icc (w05 B.n - B.s + h) (w05 B.n)).card ≤ w05 B.n)
    have hN : (2 : ℝ) ^ B.n * (w05 B.n : ℝ) = (N05 B.n : ℝ) := by exact_mod_cast N05_eq_mul_w05 B.n
    have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
    push_cast
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) B.n, Nat.cast_nonneg (α := ℝ) (N05 B.n)]
  have h2_D : (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc (w05 B.n - B.s + h) (w05 B.n),
      (qBwd B.U B.n j (w05 B.n - t + h) - qBwd B.U B.n j (w05 B.n - t)) ^ 2) ≤
      (32 + 13060 * B.C_U) * (h : ℝ) * (N05 B.n : ℝ) := by
    refine (sum_le_sum fun j _ => ?_).trans hwin
    have hsw := B.hs_le_w
    have hrew : (∑ t ∈ Icc (w05 B.n - B.s + h) (w05 B.n),
        (qBwd B.U B.n j (w05 B.n - t + h) - qBwd B.U B.n j (w05 B.n - t)) ^ 2) =
        ∑ x ∈ Icc h B.s, (qBwd B.U B.n j x - qBwd B.U B.n j (x - h)) ^ 2 := by
      refine sum_bij (fun t _ => w05 B.n - t + h) ?_ ?_ ?_ ?_
      · intro t ht; simp only [mem_Icc] at ht ⊢; omega
      · intro t₁ ht₁ t₂ ht₂ heq; simp only [mem_Icc] at ht₁ ht₂; omega
      · intro x hx; simp only [mem_Icc] at hx
        exact ⟨w05 B.n + h - x, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht; simp only [mem_Icc] at ht; congr 3; omega
    rw [hrew]
    exact (sum_le_sum fun x _ => le_add_of_nonneg_left (sq_nonneg _)).trans
      (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl B.hs_le_w)
        fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hrew_D : (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc (w05 B.n - B.s + h) (w05 B.n),
      (2 + 2 * (qBwd B.U B.n j (w05 B.n - t + h) - qBwd B.U B.n j (w05 B.n - t)) ^ 2)) =
      (∑ j ∈ range (2 ^ B.n), ∑ _t ∈ Icc (w05 B.n - B.s + h) (w05 B.n), (2 : ℝ)) +
      2 * (∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc (w05 B.n - B.s + h) (w05 B.n),
        (qBwd B.U B.n j (w05 B.n - t + h) - qBwd B.U B.n j (w05 B.n - t)) ^ 2) := by
    simp_rw [sum_add_distrib, ← mul_sum]
  rw [hrew_D] at hsum_D
  linarith

private lemma energy_small_h (B : MacroBuild) {h : ℕ} (hh1 : 1 ≤ h) (hh15 : h ≤ 2 ^ (15 * B.n)) :
    ((N05 B.n : ℝ) / (m05 B.n : ℝ)) ^ 2 *
      ∑ x ∈ Icc 1 (N05 B.n + h), (B.P (min x (N05 B.n)) - B.P (min (x - h) (N05 B.n))) ^ 2 ≤
    (10 ^ 8 * B.C_U) * (h : ℝ) * (N05 B.n : ℝ) * (Real.log (2 * (N05 B.n : ℝ) / (h : ℝ))) ^ 2 := by
  have hNm_le : ((N05 B.n : ℝ) / (m05 B.n : ℝ)) ^ 2 ≤ 16 * (L05 B.n) ^ 2 := by
    have h1 := (N_div_m05_bounds B.hn10).2
    have h2 := pow_le_pow_left₀ (by positivity) h1 2; linarith
  have hlog : (1 / 16 : ℝ) * (L05 B.n) ^ 2 ≤ (Real.log (2 * (N05 B.n : ℝ) / (h : ℝ))) ^ 2 := by
    have := log_ratio_small_h B.hn10 hh1 hh15
    have hL0 := L05_pos B.hn10
    have hsq := pow_le_pow_left₀ (by positivity) this 2; linarith
  have hNm_log : ((N05 B.n : ℝ) / (m05 B.n : ℝ)) ^ 2 ≤ 256 * (Real.log (2 * (N05 B.n : ℝ) / (h : ℝ))) ^ 2 := by
    linarith
  have hh_lt_s : h ≤ B.s := le_trans hh15 (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) B.hs_lo)
  have hw := B.hw_big
  have hsp_Nh : Icc 1 (N05 B.n + h) = Icc 1 (N05 B.n) ∪ Icc (N05 B.n + 1) (N05 B.n + h) := by
    ext x; simp only [mem_Icc, mem_union]; omega
  have hdj_Nh : Disjoint (Icc 1 (N05 B.n)) (Icc (N05 B.n + 1) (N05 B.n + h)) := by
    rw [disjoint_left]; intro x h1 h2; simp only [mem_Icc] at h1 h2; omega
  rw [hsp_Nh, sum_union hdj_Nh]
  have hInt_eq : (∑ x ∈ Icc 1 (N05 B.n), (B.P (min x (N05 B.n)) - B.P (min (x - h) (N05 B.n))) ^ 2) =
      ∑ j ∈ range (2 ^ B.n), ∑ t ∈ Icc 1 (w05 B.n), (B.P (j * w05 B.n + t) - B.P (j * w05 B.n + t - h)) ^ 2 := by
    rw [sum_Icc_N05_eq_blocks]
    refine sum_congr rfl fun j hj => sum_congr rfl fun t ht => ?_
    have hjlt : j < 2 ^ B.n := mem_range.mp hj
    have hmul : (j + 1) * w05 B.n ≤ N05 B.n := by rw [← N05_eq_mul_w05]; exact Nat.mul_le_mul_right _ hjlt
    have hjb : (j + 1) * w05 B.n = j * w05 B.n + w05 B.n := by ring
    have htw : t ≤ w05 B.n := (mem_Icc.mp ht).2
    rw [min_eq_left (by omega), min_eq_left (by omega)]
  have hsplit4 : ∀ f : ℕ → ℝ,
      (∑ t ∈ Icc 1 (w05 B.n), f t) =
      (∑ t ∈ Icc 1 (h - 1), f t) + (∑ t ∈ Icc h (w05 B.n - B.s), f t) +
      (∑ t ∈ Icc (w05 B.n - B.s + 1) (w05 B.n - B.s + h - 1), f t) +
      (∑ t ∈ Icc (w05 B.n - B.s + h) (w05 B.n), f t) := by
    intro f
    have hu1 : Icc 1 (w05 B.n) = Icc 1 (h - 1) ∪ Icc h (w05 B.n) := by
      ext t; simp only [mem_Icc, mem_union]; omega
    have hd1 : Disjoint (Icc 1 (h - 1)) (Icc h (w05 B.n)) := by
      rw [disjoint_left]; intro t h1 h2; simp only [mem_Icc] at h1 h2; omega
    have hu2 : Icc h (w05 B.n) = Icc h (w05 B.n - B.s) ∪ Icc (w05 B.n - B.s + 1) (w05 B.n) := by
      ext t; simp only [mem_Icc, mem_union]; omega
    have hd2 : Disjoint (Icc h (w05 B.n - B.s)) (Icc (w05 B.n - B.s + 1) (w05 B.n)) := by
      rw [disjoint_left]; intro t h1 h2; simp only [mem_Icc] at h1 h2; omega
    have hu3 : Icc (w05 B.n - B.s + 1) (w05 B.n) =
        Icc (w05 B.n - B.s + 1) (w05 B.n - B.s + h - 1) ∪ Icc (w05 B.n - B.s + h) (w05 B.n) := by
      ext t; simp only [mem_Icc, mem_union]; omega
    have hd3 : Disjoint (Icc (w05 B.n - B.s + 1) (w05 B.n - B.s + h - 1)) (Icc (w05 B.n - B.s + h) (w05 B.n)) := by
      rw [disjoint_left]; intro t h1 h2; simp only [mem_Icc] at h1 h2; omega
    rw [hu1, sum_union hd1, hu2, sum_union hd2, hu3, sum_union hd3]; ring
  have hInt_total : (∑ x ∈ Icc 1 (N05 B.n), (B.P (min x (N05 B.n)) - B.P (min (x - h) (N05 B.n))) ^ 2) ≤
      (313 + 78371 * B.C_U) * (h : ℝ) * (N05 B.n : ℝ) := by
    rw [hInt_eq]
    simp_rw [hsplit4]
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
    linarith [B.pieceA hh1 hh15, B.pieceB hh1 hh15, B.pieceC hh1 hh15, B.pieceD hh1 hh15]
  have hAll : (∑ x ∈ Icc 1 (N05 B.n), (B.P (min x (N05 B.n)) - B.P (min (x - h) (N05 B.n))) ^ 2) +
      (∑ x ∈ Icc (N05 B.n + 1) (N05 B.n + h), (B.P (min x (N05 B.n)) - B.P (min (x - h) (N05 B.n))) ^ 2) ≤
      90000 * B.C_U * (h : ℝ) * (N05 B.n : ℝ) := by
    have hR := B.pieceRight hh1 hh15
    have hnn : 0 ≤ (h : ℝ) * (N05 B.n : ℝ) := by positivity
    nlinarith [B.hCU]
  calc
    ((N05 B.n : ℝ) / (m05 B.n : ℝ)) ^ 2 *
        ((∑ x ∈ Icc 1 (N05 B.n), (B.P (min x (N05 B.n)) - B.P (min (x - h) (N05 B.n))) ^ 2) +
         (∑ x ∈ Icc (N05 B.n + 1) (N05 B.n + h), (B.P (min x (N05 B.n)) - B.P (min (x - h) (N05 B.n))) ^ 2))
      ≤ (256 * (Real.log (2 * (N05 B.n : ℝ) / (h : ℝ))) ^ 2) * (90000 * B.C_U * (h : ℝ) * (N05 B.n : ℝ)) :=
          mul_le_mul hNm_log hAll (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
            (by positivity)
    _ = 23040000 * B.C_U * (h : ℝ) * (N05 B.n : ℝ) * (Real.log (2 * (N05 B.n : ℝ) / (h : ℝ))) ^ 2 := by ring
    _ ≤ (10 ^ 8 * B.C_U) * (h : ℝ) * (N05 B.n : ℝ) * (Real.log (2 * (N05 B.n : ℝ) / (h : ℝ))) ^ 2 := by
        have hCU0 : 0 ≤ B.C_U := by linarith [B.hCU]
        have hnn : 0 ≤ B.C_U * (h : ℝ) * (N05 B.n : ℝ) * (Real.log (2 * (N05 B.n : ℝ) / (h : ℝ))) ^ 2 := by positivity
        nlinarith

private lemma energy_E05 (B : MacroBuild) :
    E05 (10 ^ 8 * B.C_U) (N05 B.n) (a05 (N05 B.n) (m05 B.n) B.S) := by
  intro h hh
  obtain ⟨hh1, hhN⟩ := mem_Icc.mp hh
  obtain ⟨_, _, hmpos⟩ := m05_bounds B.hn10
  have hSsubN : B.S ⊆ Icc 1 (N05 B.n) := B.S_sub_U.trans B.hUsub
  have hrew_D : (∑ x ∈ Icc 1 (N05 B.n + h),
      (∑ j ∈ range h, if x - j ∈ Icc 1 (N05 B.n) then a05 (N05 B.n) (m05 B.n) B.S (x - j) else 0) ^ 2) =
      ((N05 B.n : ℝ) / (m05 B.n : ℝ)) ^ 2 *
      ∑ x ∈ Icc 1 (N05 B.n + h), (B.P (min x (N05 B.n)) - B.P (min (x - h) (N05 B.n))) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    dsimp only [P]
    rw [window_eq_D, D_a05_eq_prefix_diff hmpos hSsubN B.S_card, mul_pow]
  rw [hrew_D]
  by_cases hbig : 2 ^ (15 * B.n) < h
  · exact B.energy_large_h hh1 hhN hbig
  · push Not at hbig
    exact B.energy_small_h hh1 hbig

end MacroBuild

/-! ### 6. Main Theorem: `blk_realize` -/

/-- Main large-block realization theorem: given any sufficiently regular set `U ⊆ Icc 1 (N05 n)`
with density `≥ (9/20)/L`, gap bound at `r_max`, and short-interval `L²` energy `C_U * m * N`,
builds `S ⊆ U` with EXACT Beatty large-block counts `mBlk n j`, `E05 (10^8 * C_U)`, AND
forward-half gap bound at `4 * r_max`. -/
theorem blk_realize {n r_max : ℕ} {μ C_U C_r : ℝ} {U : Finset ℕ}
    (hn : 20 ≤ n) (hCU : 1 ≤ C_U) (hCr : 1 ≤ C_r)
    (hr_lo : (40 : ℝ) * L05 n ≤ (r_max : ℝ))
    (hr_hi : (r_max : ℝ) ≤ C_r * (2 : ℝ) ^ (10 * n) * L05 n)
    (hn_large : 10 ^ 12 * C_U * C_r ^ 3 * (n : ℝ) ^ 4 ≤ (2 : ℝ) ^ n)
    (hUsub : U ⊆ Icc 1 (N05 n))
    (hμ : (9 / 20 : ℝ) / L05 n ≤ μ)
    (hgap : ∀ u r : ℕ, r_max ≤ r → r ≤ u → u ≤ N05 n →
      (2 / 5 : ℝ) / L05 n * (r : ℝ) ≤ ((U ∩ Ioc (u - r) u).card : ℝ))
    (hl2 : ∀ m : ℕ, 1 ≤ m → m ≤ r_max →
      errSq (uBool U) μ (N05 n) m ≤ C_U * (m : ℝ) * (N05 n : ℝ)) :
    ∃ S : Finset ℕ, S ⊆ U ∧
      (∀ j < 2 ^ n, (S ∩ Ioc (j * w05 n) ((j + 1) * w05 n)).card = mBlk n j) ∧
      S.card = m05 n ∧
      E05 (10 ^ 8 * C_U) (N05 n) (a05 (N05 n) (m05 n) S) ∧
      (∀ j < 2 ^ n, ∀ u r : ℕ,
        4 * r_max ≤ r → r ≤ u - j * w05 n → u ≤ (j + 1) * w05 n - 2 ^ (16 * n + 1) →
        (1 / 10 : ℝ) / L05 n * (r : ℝ) ≤ ((S ∩ Ioc (u - r) u).card : ℝ)) := by
  have hn10 : 10 ≤ n := by omega
  have hLhi := (L05_bounds hn10).2
  have hr16 : 16 ≤ r_max := by
    have h1 := (L05_bounds hn10).1
    have h2 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : (16 : ℝ) ≤ (r_max : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨s, hs_mem, hPhi0, hOsc⟩ := pick_meeting_point hn10 hCU hr16 hμ hgap hl2
  obtain ⟨hs_lo, hs_hi⟩ := mem_Icc.mp hs_mem
  have hs_le_w : s ≤ w05 n := by
    unfold w05; exact le_trans hs_hi (Nat.pow_le_pow_right (by decide) (by omega))
  let Q : ℕ → ℕ := fun j => mBlk n j - ((blkFwd U n s j).card + (blkBwd U n s j).card)
  have hQ_sq_sum : (∑ j ∈ range (2 ^ n), (Q j : ℝ) ^ 2) ≤
      349440 * C_U * C_r * (n : ℝ) * (2 : ℝ) ^ (14 * n) := by
    have h1 : (∑ j ∈ range (2 ^ n), (Q j : ℝ) ^ 2) ≤
        17472 * C_U * (r_max : ℝ) * (N05 n : ℝ) / (2 : ℝ) ^ (16 * n) := by
      have hpt : ∀ j ∈ range (2 ^ n), (Q j : ℝ) ^ 2 ≤
          2 * ((qFwd U n j (w05 n - s)) ^ 2 + (qBwd U n j s) ^ 2) := by
        intro j _
        have hdef := (blk_deficit_eq U n s j hs_le_w).2
        dsimp only [Q]; rw [hdef]
        nlinarith [sq_nonneg (qFwd U n j (w05 n - s) - qBwd U n j s)]
      calc
        (∑ j ∈ range (2 ^ n), (Q j : ℝ) ^ 2)
          ≤ 2 * ∑ j ∈ range (2 ^ n), ((qFwd U n j (w05 n - s)) ^ 2 + (qBwd U n j s) ^ 2) := by
              rw [mul_sum]; exact sum_le_sum hpt
        _ ≤ 2 * (8736 * C_U * (r_max : ℝ) * (N05 n : ℝ) / (2 : ℝ) ^ (16 * n)) :=
              mul_le_mul_of_nonneg_left hPhi0 (by norm_num)
        _ = 17472 * C_U * (r_max : ℝ) * (N05 n : ℝ) / (2 : ℝ) ^ (16 * n) := by ring
    refine h1.trans ?_
    have hNdiv : (N05 n : ℝ) / (2 : ℝ) ^ (16 * n) = (2 : ℝ) ^ (4 * n) := by
      unfold N05; push_cast
      have : (2 : ℝ) ^ (20 * n) = (2 : ℝ) ^ (4 * n) * (2 : ℝ) ^ (16 * n) := by
        rw [← pow_add]; congr 1; omega
      rw [this]; field_simp
    have hrm_le : (r_max : ℝ) ≤ 20 * C_r * (n : ℝ) * (2 : ℝ) ^ (10 * n) := by
      calc
        (r_max : ℝ) ≤ C_r * (2 : ℝ) ^ (10 * n) * L05 n := hr_hi
        _ ≤ C_r * (2 : ℝ) ^ (10 * n) * (20 * (n : ℝ)) := by gcongr
        _ = 20 * C_r * (n : ℝ) * (2 : ℝ) ^ (10 * n) := by ring
    have hpow14 : (2 : ℝ) ^ (10 * n) * (2 : ℝ) ^ (4 * n) = (2 : ℝ) ^ (14 * n) := by
      rw [← pow_add]; congr 1; omega
    calc
      17472 * C_U * (r_max : ℝ) * (N05 n : ℝ) / (2 : ℝ) ^ (16 * n)
        = 17472 * C_U * (r_max : ℝ) * ((N05 n : ℝ) / (2 : ℝ) ^ (16 * n)) := by ring
      _ = 17472 * C_U * (r_max : ℝ) * (2 : ℝ) ^ (4 * n) := by rw [hNdiv]
      _ ≤ 17472 * C_U * (20 * C_r * (n : ℝ) * (2 : ℝ) ^ (10 * n)) * (2 : ℝ) ^ (4 * n) := by gcongr
      _ = 349440 * C_U * C_r * (n : ℝ) * ((2 : ℝ) ^ (10 * n) * (2 : ℝ) ^ (4 * n)) := by ring
      _ = 349440 * C_U * C_r * (n : ℝ) * (2 : ℝ) ^ (14 * n) := by rw [hpow14]
  have hQfit : ∀ j < 2 ^ n, Q j * (20 * r_max) ≤ 2 ^ (18 * n) := by
    intro j hj
    have hQj_sq : (Q j : ℝ) ^ 2 ≤ 349440 * C_U * C_r * (n : ℝ) * (2 : ℝ) ^ (14 * n) :=
      (single_le_sum (f := fun k => (Q k : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_range.mpr hj)).trans hQ_sq_sum
    have hrm_le : (r_max : ℝ) ≤ 20 * C_r * (n : ℝ) * (2 : ℝ) ^ (10 * n) := by
      have := mul_le_mul_of_nonneg_left hLhi (by positivity : 0 ≤ C_r * (2 : ℝ) ^ (10 * n))
      linarith
    have hsq : ((Q j * (20 * r_max) : ℕ) : ℝ) ^ 2 ≤ ((2 ^ (18 * n) : ℕ) : ℝ) ^ 2 := by
      push_cast
      have h1 : (20 * (r_max : ℝ)) ^ 2 ≤ 160000 * C_r ^ 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (20 * n) := by
        have h2 : 20 * (r_max : ℝ) ≤ 400 * C_r * (n : ℝ) * (2 : ℝ) ^ (10 * n) := by linarith
        have h3 := pow_le_pow_left₀ (by positivity) h2 2
        have h4 : (400 * C_r * (n : ℝ) * (2 : ℝ) ^ (10 * n)) ^ 2 =
            160000 * C_r ^ 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (20 * n) := by
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul]; ring_nf
        linarith
      have hprod : (Q j : ℝ) ^ 2 * (20 * (r_max : ℝ)) ^ 2 ≤
          (349440 * 160000 : ℝ) * C_U * C_r ^ 3 * (n : ℝ) ^ 3 * (2 : ℝ) ^ (34 * n) := by
        have hpow : (2 : ℝ) ^ (14 * n) * (2 : ℝ) ^ (20 * n) = (2 : ℝ) ^ (34 * n) := by
          rw [← pow_add]; congr 1; omega
        calc
          (Q j : ℝ) ^ 2 * (20 * (r_max : ℝ)) ^ 2
            ≤ (349440 * C_U * C_r * (n : ℝ) * (2 : ℝ) ^ (14 * n)) *
              (160000 * C_r ^ 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (20 * n)) :=
                mul_le_mul hQj_sq h1 (sq_nonneg _) (by positivity)
          _ = (349440 * 160000 : ℝ) * C_U * C_r ^ 3 * (n : ℝ) ^ 3 * ((2 : ℝ) ^ (14 * n) * (2 : ℝ) ^ (20 * n)) := by ring
          _ = _ := by rw [hpow]
      have h2n_ge : (349440 * 160000 : ℝ) * C_U * C_r ^ 3 * (n : ℝ) ^ 3 ≤ (2 : ℝ) ^ (2 * n) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have h2le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 * n) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n ≤ 2 * n)
        have hn34 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
          have : (n : ℝ) ^ 3 * 1 ≤ (n : ℝ) ^ 3 * (n : ℝ) := mul_le_mul_of_nonneg_left hn1 (by positivity)
          linarith
        have hstep : (349440 * 160000 : ℝ) * (C_U * C_r ^ 3 * (n : ℝ) ^ 3) ≤
            10 ^ 12 * (C_U * C_r ^ 3 * (n : ℝ) ^ 4) := by
          have hCUr : 0 ≤ C_U * C_r ^ 3 := by positivity
          have h1' : C_U * C_r ^ 3 * (n : ℝ) ^ 3 ≤ C_U * C_r ^ 3 * (n : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_left hn34 hCUr
          have h2' : (349440 * 160000 : ℝ) ≤ 10 ^ 12 := by norm_num
          nlinarith [mul_nonneg hCUr (by positivity : 0 ≤ (n : ℝ) ^ 4)]
        linarith
      have hMsq : ((2 : ℝ) ^ (18 * n)) ^ 2 = (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (34 * n) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [mul_pow, hMsq]
      exact hprod.trans (mul_le_mul_of_nonneg_right h2n_ge (by positivity))
    have hR : ((Q j * (20 * r_max) : ℕ) : ℝ) ≤ ((2 ^ (18 * n) : ℕ) : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Q j * (20 * r_max)), Nat.cast_nonneg (α := ℝ) (2 ^ (18 * n))]
    exact_mod_cast hR
  have htop_ex : ∀ j, ∃ top : Finset ℕ, j < 2 ^ n →
      let mid := (j + 1) * w05 n - s
      let M := 2 ^ (18 * n)
      let step := if Q j = 0 then M else M / Q j
      top ⊆ (U ∩ Ioc (mid - M) mid) \ blkFwd U n s j ∧
      top.card = Q j ∧
      (∀ r < Q j, (top ∩ Ioc ((mid - M) + r * step) ((mid - M) + (r + 1) * step)).card ≤ 1) ∧
      top ⊆ Ioc (mid - M) ((mid - M) + Q j * step) := by
    intro j
    by_cases hj : j < 2 ^ n
    · obtain ⟨top, h1, h2, h3, h4⟩ := exists_blk_topup hn hr_lo hj hs_hi hgap (hQfit j hj)
      exact ⟨top, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨∅, fun h => (hj h).elim⟩
  choose top htop_spec using htop_ex
  let B : MacroBuild :=
    { n := n, r_max := r_max, μ := μ, C_U := C_U, C_r := C_r, U := U, s := s, top := top,
      hn := hn, hCU := hCU, hCr := hCr, hr_lo := hr_lo, hr_hi := hr_hi, hn_large := hn_large,
      hUsub := hUsub, hμ := hμ, hgap := hgap, hl2 := hl2, hs_lo := hs_lo, hs_hi := hs_hi,
      hPhi0 := hPhi0, hOsc := hOsc, hQfit := hQfit, htop_spec := htop_spec }
  exact ⟨B.S, B.S_sub_U, fun j hj => B.S_blk_card hj, B.S_card, B.energy_E05,
    fun j hj u r hr hru hu => B.S_gap hj hr hru hu⟩

end X05Macro
