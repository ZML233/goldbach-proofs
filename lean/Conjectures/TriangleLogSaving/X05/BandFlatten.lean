import Mathlib
import Conjectures.TriangleLogSaving.X05.Queue
import Conjectures.TriangleLogSaving.X05.MacroBase


-- SPDX-License-Identifier: Apache-2.0

noncomputable section

namespace X05Band

open Finset X05Queue X05Macro
open scoped Classical

/-! ### 1. Interval Covering for Gap Propagation -/

/-- If every interval of base length `r₀` inside `Icc 1 N` has at least `c * r₀` elements of `U`,
then every interval of length `r ≥ k₀ * r₀` has at least `(k₀ / (k₀ + 1)) * c * r` elements of `U`. -/
lemma gap_from_base_scale {N r₀ k₀ : ℕ} {c : ℝ} {U : Finset ℕ}
    (hr0 : 1 ≤ r₀) (hk0 : 1 ≤ k₀) (hc : 0 ≤ c)
    (hbase : ∀ u : ℕ, r₀ ≤ u → u ≤ N → c * (r₀ : ℝ) ≤ ((U ∩ Ioc (u - r₀) u).card : ℝ)) :
    ∀ u r : ℕ, k₀ * r₀ ≤ r → r ≤ u → u ≤ N →
      ((k₀ : ℝ) / ((k₀ : ℝ) + 1)) * c * (r : ℝ) ≤ ((U ∩ Ioc (u - r) u).card : ℝ) := by
  intro u r hr hru huN
  set q := r / r₀
  have hq_ge : k₀ ≤ q := (Nat.le_div_iff_mul_le hr0).mpr hr
  have hqr_le : q * r₀ ≤ r := Nat.div_mul_le_self r r₀
  have hsub_u : (range q).biUnion (fun j => U ∩ Ioc (u - (j + 1) * r₀) (u - j * r₀)) ⊆ U ∩ Ioc (u - r) u := by
    intro x hx; rcases mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    have hjlt : j < q := mem_range.mp hj
    have h1 : (j + 1) * r₀ ≤ r := le_trans (Nat.mul_le_mul_right r₀ hjlt) hqr_le
    simp only [mem_inter, mem_Ioc] at hxj ⊢
    exact ⟨hxj.1, by omega, by omega⟩
  have hpw : Set.PairwiseDisjoint (range q : Set ℕ) (fun j => U ∩ Ioc (u - (j + 1) * r₀) (u - j * r₀)) := by
    intro j₁ hj₁ j₂ hj₂ hne
    have hlt1 : j₁ < q := mem_range.mp hj₁
    have hlt2 : j₂ < q := mem_range.mp hj₂
    rw [Function.onFun, disjoint_left]; intro x h1 h2
    simp only [mem_inter, mem_Ioc] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (j₁ + 1) * r₀ ≤ j₂ * r₀ := Nat.mul_le_mul_right r₀ hlt
      have : (j₂ + 1) * r₀ ≤ r := le_trans (Nat.mul_le_mul_right r₀ hlt2) hqr_le
      omega
    · have : (j₂ + 1) * r₀ ≤ j₁ * r₀ := Nat.mul_le_mul_right r₀ hgt
      have : (j₁ + 1) * r₀ ≤ r := le_trans (Nat.mul_le_mul_right r₀ hlt1) hqr_le
      omega
  have hcard_ge : (∑ j ∈ range q, ((U ∩ Ioc (u - (j + 1) * r₀) (u - j * r₀)).card : ℝ)) ≤
      ((U ∩ Ioc (u - r) u).card : ℝ) := by
    have hnat : (∑ j ∈ range q, (U ∩ Ioc (u - (j + 1) * r₀) (u - j * r₀)).card) ≤ (U ∩ Ioc (u - r) u).card := by
      rw [← card_biUnion hpw]; exact card_le_card hsub_u
    exact_mod_cast hnat
  have hper_j : ∀ j ∈ range q, c * (r₀ : ℝ) ≤ ((U ∩ Ioc (u - (j + 1) * r₀) (u - j * r₀)).card : ℝ) := by
    intro j hj
    have hjlt : j < q := mem_range.mp hj
    have h1 : (j + 1) * r₀ ≤ r := le_trans (Nat.mul_le_mul_right r₀ hjlt) hqr_le
    have hsub : u - j * r₀ - r₀ = u - (j + 1) * r₀ := by
      rw [Nat.sub_sub, Nat.add_mul, one_mul]
    have h2 := hbase (u - j * r₀) (by rw [Nat.add_mul, one_mul] at h1; omega) (by omega)
    rwa [hsub] at h2
  have hsum_ge : (q : ℝ) * (c * (r₀ : ℝ)) ≤ ((U ∩ Ioc (u - r) u).card : ℝ) := by
    calc
      (q : ℝ) * (c * (r₀ : ℝ)) = ∑ _j ∈ range q, c * (r₀ : ℝ) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ range q, ((U ∩ Ioc (u - (j + 1) * r₀) (u - j * r₀)).card : ℝ) := sum_le_sum hper_j
      _ ≤ ((U ∩ Ioc (u - r) u).card : ℝ) := hcard_ge
  have hr_lt : (r : ℝ) ≤ ((q : ℝ) + 1) * (r₀ : ℝ) := by
    have hlt : r < (q + 1) * r₀ := by
      have := Nat.lt_mul_div_succ r hr0
      rw [mul_comm] at this; exact this
    exact_mod_cast hlt.le
  have hratio : (k₀ : ℝ) / ((k₀ : ℝ) + 1) ≤ (q : ℝ) / ((q : ℝ) + 1) := by
    have hk0R : (k₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  calc
    ((k₀ : ℝ) / ((k₀ : ℝ) + 1)) * c * (r : ℝ)
      ≤ ((q : ℝ) / ((q : ℝ) + 1)) * c * (((q : ℝ) + 1) * (r₀ : ℝ)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hratio hc) hr_lt (Nat.cast_nonneg _)
        exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hq1_pos.le) hc
    _ = (q : ℝ) * (c * (r₀ : ℝ)) := by field_simp [hq1_pos.ne']
    _ ≤ ((U ∩ Ioc (u - r) u).card : ℝ) := hsum_ge

/-! ### 2. Fine Dyadic Ladder (`33/32`) and One-Sided Band `L²` Errors -/

def gSeq33 (r₀ : ℕ) : ℕ → ℕ
  | 0 => r₀
  | k + 1 => (33 * gSeq33 r₀ k) / 32

lemma gSeq33_succ (r₀ k : ℕ) : gSeq33 r₀ (k + 1) = (33 * gSeq33 r₀ k) / 32 := rfl

lemma gSeq33_strict_mono {r₀ : ℕ} (hr0 : 32 ≤ r₀) : ∀ k, gSeq33 r₀ k < gSeq33 r₀ (k + 1) := by
  intro k
  have hge : 32 ≤ gSeq33 r₀ k := by
    induction k with
    | zero => exact hr0
    | succ k ih => rw [gSeq33_succ]; omega
  rw [gSeq33_succ]; omega

lemma gSeq33_mono {r₀ : ℕ} (hr0 : 32 ≤ r₀) : Monotone (gSeq33 r₀) :=
  monotone_nat_of_le_succ fun k => (gSeq33_strict_mono hr0 k).le

lemma gSeq33_ge_r0 {r₀ : ℕ} (hr0 : 32 ≤ r₀) (k : ℕ) : r₀ ≤ gSeq33 r₀ k :=
  gSeq33_mono hr0 (Nat.zero_le k)

lemma gSeq33_ratio (r₀ k : ℕ) : (gSeq33 r₀ (k + 1) : ℝ) ≤ (33 / 32 : ℝ) * (gSeq33 r₀ k : ℝ) := by
  rw [gSeq33_succ]
  have h1 : ((33 * gSeq33 r₀ k / 32 : ℕ) : ℝ) * 32 ≤ (33 * gSeq33 r₀ k : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (33 * gSeq33 r₀ k) 32
  linarith

lemma gSeq33_step_lower {r₀ : ℕ} (hr0 : 64 ≤ r₀) (k : ℕ) :
    (65 / 64 : ℝ) * (gSeq33 r₀ k : ℝ) ≤ (gSeq33 r₀ (k + 1) : ℝ) := by
  have hge : 64 ≤ gSeq33 r₀ k := le_trans hr0 (gSeq33_ge_r0 (by omega) k)
  have hnat : 65 * gSeq33 r₀ k ≤ 64 * gSeq33 r₀ (k + 1) := by rw [gSeq33_succ]; omega
  have hR : (65 : ℝ) * (gSeq33 r₀ k : ℝ) ≤ 64 * (gSeq33 r₀ (k + 1) : ℝ) := by exact_mod_cast hnat
  linarith

lemma gSeq33_sum_le {r₀ : ℕ} (hr0 : 64 ≤ r₀) (k : ℕ) :
    (∑ j ∈ range (k + 1), (gSeq33 r₀ j : ℝ)) ≤ 65 * (gSeq33 r₀ k : ℝ) := by
  induction k with
  | zero => simp [gSeq33]; linarith
  | succ k ih =>
    rw [sum_range_succ]
    have hstep := gSeq33_step_lower hr0 k
    linarith

lemma gSeq33_inv_sum_le {r₀ : ℕ} (hr0 : 64 ≤ r₀) {k K : ℕ} (hk : k ≤ K + 1) :
    (∑ j ∈ Ico k (K + 1), (1 : ℝ) / (gSeq33 r₀ j : ℝ)) ≤ 65 / (gSeq33 r₀ k : ℝ) := by
  have hgen : ∀ d k : ℕ, (∑ j ∈ Ico k (k + d), (1 : ℝ) / (gSeq33 r₀ j : ℝ)) ≤ 65 / (gSeq33 r₀ k : ℝ) := by
    intro d; induction d with
    | zero => intro k; simp; positivity
    | succ d ih =>
      intro k
      have hsplit : Ico k (k + (d + 1)) = insert k (Ico (k + 1) (k + 1 + d)) := by
        ext j; simp only [mem_Ico, mem_insert]; omega
      rw [hsplit, sum_insert (by simp)]
      have h1 := ih (k + 1)
      have hpos_k : (0 : ℝ) < (gSeq33 r₀ k : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by decide : 0 < 64) (le_trans hr0 (gSeq33_ge_r0 (by omega) k))
      have hpos_k1 : (0 : ℝ) < (gSeq33 r₀ (k + 1) : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by decide : 0 < 64) (le_trans hr0 (gSeq33_ge_r0 (by omega) (k + 1)))
      have hstep := gSeq33_step_lower hr0 k
      have hinv : 65 / (gSeq33 r₀ (k + 1) : ℝ) ≤ 64 / (gSeq33 r₀ k : ℝ) := by
        rw [div_le_div_iff₀ hpos_k1 hpos_k]; linarith
      have hadd : (1 : ℝ) / (gSeq33 r₀ k : ℝ) + 64 / (gSeq33 r₀ k : ℝ) = 65 / (gSeq33 r₀ k : ℝ) := by ring
      linarith
  have hsub : k + (K + 1 - k) = K + 1 := Nat.add_sub_cancel' hk
  simpa [hsub] using hgen (K + 1 - k) k

lemma gSeq33_find_bracket {r₀ r r_max K : ℕ}
    (hrlo : r₀ ≤ r) (hrhi : r ≤ r_max) (hK : r_max < gSeq33 r₀ (K + 1)) :
    ∃ k ∈ range (K + 1), gSeq33 r₀ k ≤ r ∧ r < gSeq33 r₀ (k + 1) := by
  let S := (range (K + 1)).filter (fun k => gSeq33 r₀ k ≤ r)
  have h0 : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos K), hrlo⟩
  let k := S.max' ⟨0, h0⟩
  have hk_mem : k ∈ S := max'_mem S ⟨0, h0⟩
  have hk_range : k ∈ range (K + 1) := (mem_filter.mp hk_mem).1
  have hk_le : gSeq33 r₀ k ≤ r := (mem_filter.mp hk_mem).2
  refine ⟨k, hk_range, hk_le, ?_⟩
  by_contra hnot; push Not at hnot
  by_cases hlt : k + 1 < K + 1
  · have hmem' : k + 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr hlt, hnot⟩
    have := le_max' S (k + 1) hmem'; omega
  · have heq : k + 1 = K + 1 := by have := mem_range.mp hk_range; omega
    rw [heq] at hnot; omega

def exc33 (sup : ℕ → Bool) (d : ℝ) (r₀ k x : ℕ) : ℝ :=
  max 0 ((gSeq33 r₀ (k + 1) : ℝ) * d - (((Ioc (x - gSeq33 r₀ k) x).filter (fun i => sup i = true)).card : ℝ))

def errDef (sup : ℕ → Bool) (μ_lo : ℝ) (W m : ℕ) : ℝ :=
  ∑ x ∈ Icc m W, (max 0 (μ_lo * (m : ℝ) - (((Ioc (x - m) x).filter (fun i => sup i = true)).card : ℝ))) ^ 2

def errSur (sup : ℕ → Bool) (μ_hi : ℝ) (W m : ℕ) : ℝ :=
  ∑ x ∈ Icc m W, (max 0 ((((Ioc (x - m) x).filter (fun i => sup i = true)).card : ℝ) - μ_hi * (m : ℝ))) ^ 2

lemma errDef_nonneg (sup : ℕ → Bool) (μ_lo : ℝ) (W m : ℕ) : 0 ≤ errDef sup μ_lo W m :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma errSur_nonneg (sup : ℕ → Bool) (μ_hi : ℝ) (W m : ℕ) : 0 ≤ errSur sup μ_hi W m :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma exc33_nonneg (sup : ℕ → Bool) (d : ℝ) (r₀ k x : ℕ) : 0 ≤ exc33 sup d r₀ k x := le_max_left _ _

lemma exc33_le_def {sup : ℕ → Bool} {d μ_lo : ℝ} {r₀ k x : ℕ}
    (hd : 0 < d) (hgap : (33 / 32 : ℝ) * d < μ_lo) :
    exc33 sup d r₀ k x ≤
      max 0 (μ_lo * (gSeq33 r₀ k : ℝ) - (((Ioc (x - gSeq33 r₀ k) x).filter (fun i => sup i = true)).card : ℝ)) := by
  unfold exc33
  apply max_le (le_max_left _ _)
  apply le_max_of_le_right
  have hrat := gSeq33_ratio r₀ k
  have h1 : (gSeq33 r₀ (k + 1) : ℝ) * d ≤ (33 / 32 : ℝ) * d * (gSeq33 r₀ k : ℝ) := by nlinarith
  have h2 : (33 / 32 : ℝ) * d * (gSeq33 r₀ k : ℝ) ≤ μ_lo * (gSeq33 r₀ k : ℝ) :=
    mul_le_mul_of_nonneg_right hgap.le (Nat.cast_nonneg _)
  linarith

lemma exc33_pos_le_def {sup : ℕ → Bool} {d μ_lo : ℝ} {r₀ k x : ℕ}
    (hr0 : 32 ≤ r₀) (hd : 0 < d) (hgap : (33 / 32 : ℝ) * d < μ_lo) :
    (if 0 < exc33 sup d r₀ k x then (1 : ℝ) else 0) ≤
      (max 0 (μ_lo * (gSeq33 r₀ k : ℝ) - (((Ioc (x - gSeq33 r₀ k) x).filter (fun i => sup i = true)).card : ℝ))) ^ 2 /
      ((μ_lo - (33 / 32 : ℝ) * d) ^ 2 * (gSeq33 r₀ k : ℝ) ^ 2) := by
  split_ifs with hpos
  · have hrk_pos : (0 : ℝ) < (gSeq33 r₀ k : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by decide : 0 < 32) (le_trans hr0 (gSeq33_ge_r0 hr0 k))
    have hdiff_pos : 0 < μ_lo - (33 / 32 : ℝ) * d := sub_pos.mpr hgap
    have h1 : 0 < (gSeq33 r₀ (k + 1) : ℝ) * d - (((Ioc (x - gSeq33 r₀ k) x).filter (fun i => sup i = true)).card : ℝ) := by
      unfold exc33 at hpos; exact (lt_max_iff.mp hpos).resolve_left (lt_irrefl 0)
    have hrat := gSeq33_ratio r₀ k
    have h2 : (μ_lo - (33 / 32 : ℝ) * d) * (gSeq33 r₀ k : ℝ) ≤
        max 0 (μ_lo * (gSeq33 r₀ k : ℝ) - (((Ioc (x - gSeq33 r₀ k) x).filter (fun i => sup i = true)).card : ℝ)) := by
      apply le_max_of_le_right; nlinarith
    have hsq := pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow] at hsq
    rw [le_div_iff₀ (by positivity)]; linarith
  · positivity

private lemma sum_exc33_sq_le_def {sup : ℕ → Bool} {d μ_lo : ℝ} {T W r₀ K B : ℕ}
    (hd : 0 < d) (hgap : (33 / 32 : ℝ) * d < μ_lo) (hTW : T ≤ W) :
    (∑ x ∈ Icc 1 T, ∑ k ∈ range (K + 1), if gSeq33 r₀ k ≤ min x B then (exc33 sup d r₀ k x) ^ 2 else 0) ≤
      ∑ k ∈ range (K + 1), if gSeq33 r₀ k ≤ B then errDef sup μ_lo W (gSeq33 r₀ k) else 0 := by
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  split_ifs with hk
  · have hsub : (Icc 1 T).filter (fun x => gSeq33 r₀ k ≤ x) ⊆ Icc (gSeq33 r₀ k) W := by
      intro x hx; simp only [mem_filter, mem_Icc] at hx ⊢; omega
    calc
      (∑ x ∈ Icc 1 T, if gSeq33 r₀ k ≤ min x B then (exc33 sup d r₀ k x) ^ 2 else 0)
        = ∑ x ∈ (Icc 1 T).filter (fun x => gSeq33 r₀ k ≤ x), (exc33 sup d r₀ k x) ^ 2 := by
            rw [sum_filter]; refine sum_congr rfl fun x _ => ?_
            have hiff : gSeq33 r₀ k ≤ min x B ↔ gSeq33 r₀ k ≤ x :=
              ⟨fun h => le_trans h (min_le_left _ _), fun h => le_min h hk⟩
            simp only [hiff]
      _ ≤ ∑ x ∈ (Icc 1 T).filter (fun x => gSeq33 r₀ k ≤ x),
            (max 0 (μ_lo * (gSeq33 r₀ k : ℝ) - (((Ioc (x - gSeq33 r₀ k) x).filter (fun i => sup i = true)).card : ℝ))) ^ 2 :=
            sum_le_sum fun x _ => pow_le_pow_left₀ (exc33_nonneg ..) (exc33_le_def hd hgap) 2
      _ ≤ errDef sup μ_lo W (gSeq33 r₀ k) :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  · refine (sum_eq_zero fun x _ => ?_).le
    split_ifs with hc
    · exact False.elim (hk (le_trans hc (min_le_right _ _)))
    · rfl

private lemma qState_sub_sq_le_33 {sup : ℕ → Bool} {d : ℝ} {r₀ r_max K a b : ℕ}
    (hd : 0 ≤ d) (hK : r_max < gSeq33 r₀ (K + 1)) (hab : a ≤ b)
    (hgap : ∀ r : ℕ, r_max ≤ r → r ≤ b →
      d * (r : ℝ) ≤ (((Ioc (b - r) b).filter (fun i => sup i = true)).card : ℝ)) :
    (max 0 (qState sup d b - qState sup d a)) ^ 2 ≤
      2 * (1 + (r₀ : ℝ) * d) ^ 2 +
      2 * ∑ k ∈ range (K + 1), if gSeq33 r₀ k ≤ min b (min (b - a) r_max) then (exc33 sup d r₀ k b) ^ 2 else 0 := by
  obtain ⟨t, ht_mem, hq_le⟩ := qState_sub_le_exists sup hd hab
  have hta : a ≤ t := (mem_Icc.mp ht_mem).1
  have htb : t ≤ b := (mem_Icc.mp ht_mem).2
  set r := b - t
  have hr_le : r ≤ b - a := Nat.sub_le_sub_left hta b
  have hbr : b - r = t := Nat.sub_sub_self htb
  rw [← hbr] at hq_le
  by_cases hr_small : r < r₀
  · have h1 : qState sup d b - qState sup d a ≤ 1 + (r₀ : ℝ) * d := by
      have hrR : (r : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr_small.le
      have hcnt : (0 : ℝ) ≤ (((Ioc (b - r) b).filter (fun i => sup i = true)).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h2 : max 0 (qState sup d b - qState sup d a) ≤ 1 + (r₀ : ℝ) * d := max_le (by positivity) h1
    have hsq := pow_le_pow_left₀ (le_max_left _ _) h2 2
    have hnn : 0 ≤ ∑ k ∈ range (K + 1), if gSeq33 r₀ k ≤ min b (min (b - a) r_max) then (exc33 sup d r₀ k b) ^ 2 else 0 :=
      sum_nonneg fun _ _ => by split_ifs; exact sq_nonneg _; exact le_rfl
    nlinarith [sq_nonneg (1 + (r₀ : ℝ) * d)]
  · push Not at hr_small
    by_cases hr_big : r_max ≤ r
    · have h1 : qState sup d b - qState sup d a ≤ 1 := by
        have := hgap r hr_big (le_trans hr_le (Nat.sub_le b a)); linarith
      have h2 : max 0 (qState sup d b - qState sup d a) ≤ 1 + (r₀ : ℝ) * d :=
        max_le (by positivity) (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r₀) hd])
      have hsq := pow_le_pow_left₀ (le_max_left _ _) h2 2
      have hnn : 0 ≤ ∑ k ∈ range (K + 1), if gSeq33 r₀ k ≤ min b (min (b - a) r_max) then (exc33 sup d r₀ k b) ^ 2 else 0 :=
        sum_nonneg fun _ _ => by split_ifs; exact sq_nonneg _; exact le_rfl
      nlinarith [sq_nonneg (1 + (r₀ : ℝ) * d)]
    · push Not at hr_big
      obtain ⟨k, hk_mem, hkle, hklt⟩ := gSeq33_find_bracket hr_small hr_big.le hK
      have hmono : (((Ioc (b - gSeq33 r₀ k) b).filter (fun i => sup i = true)).card : ℝ) ≤
          (((Ioc (b - r) b).filter (fun i => sup i = true)).card : ℝ) := by
        exact_mod_cast card_le_card (filter_subset_filter _ (Ioc_subset_Ioc (Nat.sub_le_sub_left hkle b) le_rfl))
      have h1 : max 0 (qState sup d b - qState sup d a) ≤ (1 + (r₀ : ℝ) * d) + exc33 sup d r₀ k b := by
        apply max_le (by linarith [exc33_nonneg sup d r₀ k b, mul_nonneg (Nat.cast_nonneg (α := ℝ) r₀) hd])
        have hr_lt : (r : ℝ) * d ≤ (gSeq33 r₀ (k + 1) : ℝ) * d :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hklt.le) hd
        have he : (gSeq33 r₀ (k + 1) : ℝ) * d - (((Ioc (b - gSeq33 r₀ k) b).filter (fun i => sup i = true)).card : ℝ) ≤
            exc33 sup d r₀ k b := le_max_right _ _
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r₀) hd]
      have hsq := pow_le_pow_left₀ (le_max_left _ _) h1 2
      have hle_min : gSeq33 r₀ k ≤ min b (min (b - a) r_max) :=
        le_min (le_trans hkle (le_trans hr_le (Nat.sub_le b a))) (le_min (le_trans hkle hr_le) (le_trans hkle hr_big.le))
      have hsingle : (exc33 sup d r₀ k b) ^ 2 ≤
          ∑ j ∈ range (K + 1), if gSeq33 r₀ j ≤ min b (min (b - a) r_max) then (exc33 sup d r₀ j b) ^ 2 else 0 := by
        have := single_le_sum (f := fun j => if gSeq33 r₀ j ≤ min b (min (b - a) r_max) then (exc33 sup d r₀ j b) ^ 2 else 0)
          (fun _ _ => by split_ifs; exact sq_nonneg _; exact le_rfl) hk_mem
        rw [ite_eq_left hle_min] at this; exact this
      nlinarith [sq_nonneg ((1 + (r₀ : ℝ) * d) - exc33 sup d r₀ k b)]

private lemma qState_drop_sq_le_33 {sup : ℕ → Bool} {d : ℝ} {r₀ r_max K a b : ℕ}
    (hd : 0 ≤ d) (hK : r_max < gSeq33 r₀ (K + 1)) (hab : a ≤ b)
    (hgap : ∀ r : ℕ, r_max ≤ r → r ≤ a →
      d * (r : ℝ) ≤ (((Ioc (a - r) a).filter (fun i => sup i = true)).card : ℝ)) :
    (max 0 (qState sup d a - qState sup d b)) ^ 2 ≤
      2 * (1 + (r₀ : ℝ) * d) ^ 2 +
      2 * (∑ k ∈ range (K + 1), if gSeq33 r₀ k ≤ min a (min (b - a) r_max) then (exc33 sup d r₀ k a) ^ 2 else 0) +
      ((((Ioc a b).filter (fun i => sup i = true)).card : ℝ)) ^ 2 *
        (∑ k ∈ range (K + 1), if min (b - a) r_max < gSeq33 r₀ k ∧ gSeq33 r₀ k ≤ min a r_max ∧ 0 < exc33 sup d r₀ k a
          then (1 : ℝ) else 0) := by
  have hqa := qState_sub_sq_le_33 (sup := sup) (a := 0) (b := a) hd hK (Nat.zero_le a) hgap
  simp only [qState, sub_zero, Nat.sub_zero, max_eq_right (qState_nonneg sup hd a)] at hqa
  have hdrop := qState_drop_le sup hd hab
  by_cases hbig : ∃ k ∈ range (K + 1), min (b - a) r_max < gSeq33 r₀ k ∧ gSeq33 r₀ k ≤ min a r_max ∧ 0 < exc33 sup d r₀ k a
  · obtain ⟨k, hk_mem, hk_gt, hk_le, hk_pos⟩ := hbig
    have hone : (1 : ℝ) ≤ ∑ j ∈ range (K + 1),
        if min (b - a) r_max < gSeq33 r₀ j ∧ gSeq33 r₀ j ≤ min a r_max ∧ 0 < exc33 sup d r₀ j a then (1 : ℝ) else 0 := by
      have := single_le_sum
        (f := fun j => if min (b - a) r_max < gSeq33 r₀ j ∧ gSeq33 r₀ j ≤ min a r_max ∧ 0 < exc33 sup d r₀ j a then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hk_mem
      simpa [hk_gt, hk_le, hk_pos] using this
    have hsq : (max 0 (qState sup d a - qState sup d b)) ^ 2 ≤
        ((((Ioc a b).filter (fun i => sup i = true)).card : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (le_max_left _ _) (max_le (Nat.cast_nonneg _) (hdrop.trans (min_le_right _ _))) 2
    have hnn : 0 ≤ ∑ j ∈ range (K + 1), if gSeq33 r₀ j ≤ min a (min (b - a) r_max) then (exc33 sup d r₀ j a) ^ 2 else 0 :=
      sum_nonneg fun _ _ => by split_ifs; exact sq_nonneg _; exact le_rfl
    nlinarith [sq_nonneg (1 + (r₀ : ℝ) * d), sq_nonneg ((((Ioc a b).filter (fun i => sup i = true)).card : ℝ))]
  · push Not at hbig
    have hsq1 : (max 0 (qState sup d a - qState sup d b)) ^ 2 ≤ (qState sup d a) ^ 2 :=
      pow_le_pow_left₀ (le_max_left _ _) (max_le (qState_nonneg sup hd a) (hdrop.trans (min_le_left _ _))) 2
    have hsum_le : (∑ k ∈ range (K + 1), if gSeq33 r₀ k ≤ min a (min a r_max) then (exc33 sup d r₀ k a) ^ 2 else 0) ≤
        ∑ k ∈ range (K + 1), if gSeq33 r₀ k ≤ min a (min (b - a) r_max) then (exc33 sup d r₀ k a) ^ 2 else 0 := by
      refine sum_le_sum fun k hk => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · have hle_ar : gSeq33 r₀ k ≤ min a r_max := le_trans h1 (min_le_right _ _)
        have hgt : min (b - a) r_max < gSeq33 r₀ k := by omega
        have he0 : exc33 sup d r₀ k a = 0 := le_antisymm (hbig k hk hgt hle_ar) (exc33_nonneg ..)
        rw [he0]; norm_num
      · exact sq_nonneg _
      · exact le_rfl
    have hnn2 : 0 ≤ ((((Ioc a b).filter (fun i => sup i = true)).card : ℝ)) ^ 2 *
        ∑ k ∈ range (K + 1), if min (b - a) r_max < gSeq33 r₀ k ∧ gSeq33 r₀ k ≤ min a r_max ∧ 0 < exc33 sup d r₀ k a
          then (1 : ℝ) else 0 :=
      mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    linarith

private lemma sum_gSeq33_le_of_linear {f : ℕ → ℝ} {A : ℝ} {r₀ r_max K B : ℕ}
    (hr0 : 64 ≤ r₀) (hA : 0 ≤ A) (hB : B ≤ r_max)
    (hf : ∀ m : ℕ, 1 ≤ m → m ≤ r_max → f m ≤ A * (m : ℝ)) :
    (∑ k ∈ range (K + 1), if gSeq33 r₀ k ≤ B then f (gSeq33 r₀ k) else 0) ≤ 65 * A * (B : ℝ) := by
  rw [← sum_filter]
  set S := (range (K + 1)).filter (fun k => gSeq33 r₀ k ≤ B)
  by_cases hSne : S.Nonempty
  · let kmax := S.max' hSne
    have hkmax_le : gSeq33 r₀ kmax ≤ B := (mem_filter.mp (max'_mem S hSne)).2
    have hSsub : S ⊆ range (kmax + 1) := fun k hk => mem_range.mpr (Nat.lt_succ_of_le (le_max' S k hk))
    calc
      (∑ k ∈ S, f (gSeq33 r₀ k))
        ≤ ∑ k ∈ S, A * (gSeq33 r₀ k : ℝ) := sum_le_sum fun k hk =>
            hf _ (le_trans (by decide : 1 ≤ 64) (le_trans hr0 (gSeq33_ge_r0 (by omega) k))) (le_trans (mem_filter.mp hk).2 hB)
      _ = A * ∑ k ∈ S, (gSeq33 r₀ k : ℝ) := (mul_sum _ _ _).symm
      _ ≤ A * ∑ k ∈ range (kmax + 1), (gSeq33 r₀ k : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ => Nat.cast_nonneg _) hA
      _ ≤ A * (65 * (gSeq33 r₀ kmax : ℝ)) := mul_le_mul_of_nonneg_left (gSeq33_sum_le hr0 kmax) hA
      _ ≤ A * (65 * (B : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hkmax_le) (by norm_num)) hA
      _ = 65 * A * (B : ℝ) := by ring
  · rw [not_nonempty_iff_eq_empty.mp hSne, sum_empty]; positivity

private lemma sum_gSeq33_inv_sq_le_of_linear {f : ℕ → ℝ} {A : ℝ} {r₀ r_max K h : ℕ}
    (hr0 : 64 ≤ r₀) (hA : 0 ≤ A) (hh1 : 1 ≤ h)
    (hf : ∀ m : ℕ, 1 ≤ m → m ≤ r_max → f m ≤ A * (m : ℝ)) :
    (∑ k ∈ range (K + 1), if h < gSeq33 r₀ k ∧ gSeq33 r₀ k ≤ r_max then
      f (gSeq33 r₀ k) / (gSeq33 r₀ k : ℝ) ^ 2 else 0) ≤ 65 * A / (h : ℝ) := by
  rw [← sum_filter]
  set Tset := (range (K + 1)).filter (fun k => h < gSeq33 r₀ k ∧ gSeq33 r₀ k ≤ r_max)
  by_cases hTne : Tset.Nonempty
  · let kmin := Tset.min' hTne
    have hkmin_mem : kmin ∈ Tset := min'_mem Tset hTne
    have hkmin_gt : h < gSeq33 r₀ kmin := (mem_filter.mp hkmin_mem).2.1
    have hTsub : Tset ⊆ Ico kmin (K + 1) := fun k hk =>
      mem_Ico.mpr ⟨min'_le Tset k hk, mem_range.mp (mem_filter.mp hk).1⟩
    have hkmin_leK : kmin ≤ K + 1 := Nat.le_of_lt (mem_range.mp (mem_filter.mp hkmin_mem).1)
    have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
    have hkmin_pos : (0 : ℝ) < (gSeq33 r₀ kmin : ℝ) := by exact_mod_cast lt_trans hh1 hkmin_gt
    calc
      (∑ k ∈ Tset, f (gSeq33 r₀ k) / (gSeq33 r₀ k : ℝ) ^ 2)
        ≤ ∑ k ∈ Tset, A * (1 / (gSeq33 r₀ k : ℝ)) := by
          refine sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ gSeq33 r₀ k := le_trans (by decide : 1 ≤ 64) (le_trans hr0 (gSeq33_ge_r0 (by omega) k))
          have hrk_pos : (0 : ℝ) < (gSeq33 r₀ k : ℝ) := by exact_mod_cast hk1
          have hfm := hf _ hk1 (mem_filter.mp hk).2.2
          calc
            f (gSeq33 r₀ k) / (gSeq33 r₀ k : ℝ) ^ 2
              ≤ (A * (gSeq33 r₀ k : ℝ)) / (gSeq33 r₀ k : ℝ) ^ 2 := div_le_div_of_nonneg_right hfm (sq_nonneg _)
            _ = A * (1 / (gSeq33 r₀ k : ℝ)) := by field_simp [hrk_pos.ne']
      _ = A * ∑ k ∈ Tset, (1 : ℝ) / (gSeq33 r₀ k : ℝ) := (mul_sum _ _ _).symm
      _ ≤ A * ∑ k ∈ Ico kmin (K + 1), (1 : ℝ) / (gSeq33 r₀ k : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hTsub fun _ _ _ => by positivity) hA
      _ ≤ A * (65 / (gSeq33 r₀ kmin : ℝ)) := mul_le_mul_of_nonneg_left (gSeq33_inv_sum_le hr0 hkmin_leK) hA
      _ ≤ A * (65 / (h : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hhpos (by exact_mod_cast hkmin_gt.le)) hA
      _ = 65 * A / (h : ℝ) := by ring
  · rw [not_nonempty_iff_eq_empty.mp hTne, sum_empty]; positivity

/-! ### 3. Zero-Drift Band Flattening Theorem (`flatten_band_l2`) -/

/-- Given a supply `U ⊆ Icc 1 N` with smoothly varying density in `[μ_lo, μ_hi]` (controlled by
one-sided deficit below `μ_lo` and one-sided surplus above `μ_hi` up to `r_max`), deterministic
queue thinning at constant rate `d < (32/33) * μ_lo` produces `U_flat ⊆ U` with CONSTANT density `d`
and linear-in-`m` short-interval `L²` bound `errSq (uBool U_flat) d N m ≤ C * m * N` for ALL `1 ≤ m ≤ N`! -/
theorem flatten_band_l2 {N r_max : ℕ} {d μ_lo μ_hi C_def C_sur : ℝ} {U : Finset ℕ}
    (hd : 0 < d) (hμ_lo : (33 / 32 : ℝ) * d < μ_lo)
    (hCdef : 0 ≤ C_def) (hCsur : 0 ≤ C_sur)
    (hgap : ∀ u r : ℕ, r_max ≤ r → r ≤ u → u ≤ N → d * (r : ℝ) ≤ ((U ∩ Ioc (u - r) u).card : ℝ))
    (hdef : ∀ m : ℕ, 1 ≤ m → m ≤ r_max → errDef (uBool U) μ_lo N m ≤ C_def * (m : ℝ) * (N : ℝ))
    (hsur : ∀ m : ℕ, 1 ≤ m → m ≤ r_max → errSur (uBool U) μ_hi N m ≤ C_sur * (m : ℝ) * (N : ℝ)) :
    let U_flat := (Icc 1 N).filter (fun i => qPick (uBool U) d i = true)
    let γ_hi := μ_hi / (μ_lo - (33 / 32 : ℝ) * d)
    U_flat ⊆ U ∧
    (∀ u r : ℕ, r ≤ u → u ≤ N → d * (r : ℝ) - (1 + (r_max : ℝ) * d) ≤ ((U_flat ∩ Ioc (u - r) u).card : ℝ)) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ N →
      errSq (uBool U_flat) d N m ≤
        (4 * (1 + 64 * d) ^ 2 + 260 * C_def + 2 * C_sur + 130 * γ_hi ^ 2 * C_def) * (m : ℝ) * (N : ℝ)) := by
  intro U_flat γ_hi
  have hsub : U_flat ⊆ U := by
    intro i hi; have h1 := qPick_subset (uBool U) d (mem_filter.mp hi).2
    simpa [uBool] using h1
  have hcard_eq : ∀ u r : ℕ, r ≤ u → u ≤ N →
      ((U_flat ∩ Ioc (u - r) u).card : ℝ) =
      (r : ℝ) * d + qState (uBool U) d (u - r) - qState (uBool U) d u := by
    intro u r hru huN
    have heq : U_flat ∩ Ioc (u - r) u = (Ioc (u - r) u).filter (fun i => qPick (uBool U) d i = true) := by
      ext i; simp only [U_flat, mem_inter, mem_filter, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨⟨_, hq⟩, hlo, hhi⟩; exact ⟨⟨hlo, hhi⟩, hq⟩
      · rintro ⟨⟨hlo, hhi⟩, hq⟩; exact ⟨⟨⟨by omega, by omega⟩, hq⟩, hlo, hhi⟩
    rw [heq]
    have h1 := qState_sub_eq (uBool U) d (a := u - r) (b := u) (Nat.sub_le u r)
    rw [Nat.sub_sub_self hru] at h1; linarith
  have hflat_gap : ∀ u r : ℕ, r ≤ u → u ≤ N →
      d * (r : ℝ) - (1 + (r_max : ℝ) * d) ≤ ((U_flat ∩ Ioc (u - r) u).card : ℝ) := by
    intro u r hru huN
    rw [hcard_eq u r hru huN]
    have hnn : 0 ≤ qState (uBool U) d (u - r) := qState_nonneg _ hd.le _
    have hq_le : qState (uBool U) d u ≤ 1 + (r_max : ℝ) * d :=
      qState_le_one_add hd.le fun r' hr' hr'u => by
        rw [card_filter_uBool]; exact hgap u r' hr' hr'u huN
    linarith
  refine ⟨hsub, hflat_gap, fun m hm1 hmN => ?_⟩
  have hrew_err : errSq (uBool U_flat) d N m =
      ∑ x ∈ Icc m N, (qState (uBool U) d (x - m) - qState (uBool U) d x) ^ 2 := by
    unfold errSq; refine sum_congr rfl fun x hx => ?_
    rw [card_filter_uBool, hcard_eq x m (mem_Icc.mp hx).1 (mem_Icc.mp hx).2]
    congr 1; ring
  rw [hrew_err]
  obtain ⟨K, hK⟩ : ∃ K : ℕ, r_max < gSeq33 64 (K + 1) := by
    refine ⟨r_max, ?_⟩
    have hmono := gSeq33_strict_mono (r₀ := 64) (by decide)
    have hge : ∀ k, 64 + k ≤ gSeq33 64 k := by
      intro k; induction k with
      | zero => simp [gSeq33]
      | succ k ih => have := hmono k; omega
    have := hge (r_max + 1); omega
  have hsplit : ∀ x ∈ Icc m N,
      (qState (uBool U) d (x - m) - qState (uBool U) d x) ^ 2 =
      (max 0 (qState (uBool U) d x - qState (uBool U) d (x - m))) ^ 2 +
      (max 0 (qState (uBool U) d (x - m) - qState (uBool U) d x)) ^ 2 := by
    intro x _
    by_cases hle : qState (uBool U) d (x - m) ≤ qState (uBool U) d x
    · rw [max_eq_right (sub_nonneg.mpr hle), max_eq_left (sub_nonpos.mpr hle)]; ring
    · push Not at hle; rw [max_eq_left (sub_nonpos.mpr hle.le), max_eq_right (sub_nonneg.mpr hle.le)]; ring
  rw [sum_congr rfl hsplit, sum_add_distrib]
  have hgap_b : ∀ u r : ℕ, r_max ≤ r → r ≤ u → u ≤ N →
      d * (r : ℝ) ≤ (((Ioc (u - r) u).filter (fun i => uBool U i = true)).card : ℝ) := fun u r hr hru hu => by
    rw [card_filter_uBool]; exact hgap u r hr hru hu
  have hcol_min : (∑ k ∈ range (K + 1), if gSeq33 64 k ≤ min m r_max then errDef (uBool U) μ_lo N (gSeq33 64 k) else 0) ≤
      65 * C_def * (m : ℝ) * (N : ℝ) := by
    have h1 := sum_gSeq33_le_of_linear (f := fun r => errDef (uBool U) μ_lo N r) (A := C_def * (N : ℝ))
      (r₀ := 64) (r_max := r_max) (K := K) (B := min m r_max) le_rfl (by positivity) (min_le_right _ _)
      (fun r hr1 hr2 => (hdef r hr1 hr2).trans_eq (by ring))
    have h2 : (((min m r_max : ℕ) : ℝ)) ≤ (m : ℝ) := by exact_mod_cast min_le_left m r_max
    have h3 : 65 * (C_def * (N : ℝ)) * ((min m r_max : ℕ) : ℝ) ≤ 65 * C_def * (m : ℝ) * (N : ℝ) := by
      have : 65 * (C_def * (N : ℝ)) * ((min m r_max : ℕ) : ℝ) ≤ 65 * (C_def * (N : ℝ)) * (m : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    exact h1.trans h3
  -- Part 1: upward increments
  have hpart1 : (∑ x ∈ Icc m N, (max 0 (qState (uBool U) d x - qState (uBool U) d (x - m))) ^ 2) ≤
      2 * (N : ℝ) * (1 + 64 * d) ^ 2 + 130 * C_def * (m : ℝ) * (N : ℝ) := by
    have hpt : ∀ x ∈ Icc m N, (max 0 (qState (uBool U) d x - qState (uBool U) d (x - m))) ^ 2 ≤
        2 * (1 + 64 * d) ^ 2 +
        2 * ∑ k ∈ range (K + 1), if gSeq33 64 k ≤ min x (min m r_max) then (exc33 (uBool U) d 64 k x) ^ 2 else 0 := by
      intro x hx
      have h1 := qState_sub_sq_le_33 (sup := uBool U) (r₀ := 64) hd.le hK (Nat.sub_le x m)
        (fun r hr hrx => hgap_b x r hr hrx (mem_Icc.mp hx).2)
      rw [Nat.sub_sub_self (mem_Icc.mp hx).1] at h1
      simpa [Nat.cast_ofNat] using h1
    have hsubN : Icc m N ⊆ Icc 1 N := Icc_subset_Icc hm1 le_rfl
    have hcardN : (Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
    calc
      _ ≤ ∑ x ∈ Icc 1 N, (2 * (1 + 64 * d) ^ 2 +
            2 * ∑ k ∈ range (K + 1), if gSeq33 64 k ≤ min x (min m r_max) then (exc33 (uBool U) d 64 k x) ^ 2 else 0) :=
          (sum_le_sum hpt).trans (sum_le_sum_of_subset_of_nonneg hsubN fun _ _ _ => add_nonneg (by positivity) (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => by split_ifs; exact sq_nonneg _; exact le_rfl)))
      _ = 2 * (N : ℝ) * (1 + 64 * d) ^ 2 +
          2 * ∑ x ∈ Icc 1 N, ∑ k ∈ range (K + 1), if gSeq33 64 k ≤ min x (min m r_max) then (exc33 (uBool U) d 64 k x) ^ 2 else 0 := by
            rw [sum_add_distrib, sum_const, hcardN, nsmul_eq_mul, ← mul_sum]; ring
      _ ≤ 2 * (N : ℝ) * (1 + 64 * d) ^ 2 +
          2 * ∑ k ∈ range (K + 1), if gSeq33 64 k ≤ min m r_max then errDef (uBool U) μ_lo N (gSeq33 64 k) else 0 := by
            linarith [sum_exc33_sq_le_def (sup := uBool U) (r₀ := 64) (T := N) (W := N) (K := K) (B := min m r_max) hd hμ_lo le_rfl]
      _ ≤ 2 * (N : ℝ) * (1 + 64 * d) ^ 2 + 130 * C_def * (m : ℝ) * (N : ℝ) := by linarith
  -- Part 2: downward drops
  have hpart2 : (∑ x ∈ Icc m N, (max 0 (qState (uBool U) d (x - m) - qState (uBool U) d x)) ^ 2) ≤
      2 * (N : ℝ) * (1 + 64 * d) ^ 2 + 130 * C_def * (m : ℝ) * (N : ℝ) +
      (2 * C_sur + 130 * γ_hi ^ 2 * C_def) * (m : ℝ) * (N : ℝ) := by
    have hsplit_m : (∑ x ∈ Icc m N, (max 0 (qState (uBool U) d (x - m) - qState (uBool U) d x)) ^ 2) =
        ∑ x ∈ Icc (m + 1) N, (max 0 (qState (uBool U) d (x - m) - qState (uBool U) d x)) ^ 2 := by
      have hI : Icc m N = insert m (Icc (m + 1) N) := by ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hI, sum_insert (by simp)]
      have h0 : max 0 (qState (uBool U) d (m - m) - qState (uBool U) d m) = 0 := by
        rw [Nat.sub_self, qState, zero_sub]; exact max_eq_left (neg_nonpos.mpr (qState_nonneg _ hd.le _))
      rw [h0]; ring
    rw [hsplit_m]
    have hpt2 : ∀ x ∈ Icc (m + 1) N,
        (max 0 (qState (uBool U) d (x - m) - qState (uBool U) d x)) ^ 2 ≤
        2 * (1 + 64 * d) ^ 2 +
        2 * (∑ k ∈ range (K + 1), if gSeq33 64 k ≤ min (x - m) (min m r_max) then (exc33 (uBool U) d 64 k (x - m)) ^ 2 else 0) +
        (if m ≤ r_max then
          2 * (max 0 ((((Ioc (x - m) x).filter (fun i => uBool U i = true)).card : ℝ) - μ_hi * (m : ℝ))) ^ 2 +
          2 * (μ_hi * (m : ℝ)) ^ 2 * ∑ k ∈ range (K + 1),
            if m < gSeq33 64 k ∧ gSeq33 64 k ≤ min (x - m) r_max ∧ 0 < exc33 (uBool U) d 64 k (x - m) then (1 : ℝ) else 0
        else 0) := by
      intro x hx
      have hx1 : m + 1 ≤ x := (mem_Icc.mp hx).1
      have hx2 : x ≤ N := (mem_Icc.mp hx).2
      have hdrop := qState_drop_sq_le_33 (sup := uBool U) (r₀ := 64) hd.le hK (Nat.sub_le x m)
        (fun r hr hra => hgap_b (x - m) r hr hra (by omega))
      rw [Nat.sub_sub_self (by omega)] at hdrop
      simp only [Nat.cast_ofNat] at hdrop
      by_cases hrm : m ≤ r_max
      · simp only [hrm, ↓reduceIte]; rw [min_eq_left hrm] at hdrop
        set cnt : ℝ := (((Ioc (x - m) x).filter (fun i => uBool U i = true)).card : ℝ)
        have hcnt_le : cnt ≤ max 0 (cnt - μ_hi * (m : ℝ)) + μ_hi * (m : ℝ) := by
          have : cnt - μ_hi * (m : ℝ) ≤ max 0 (cnt - μ_hi * (m : ℝ)) := le_max_right _ _; linarith
        have hcnt_sq : cnt ^ 2 ≤ 2 * (max 0 (cnt - μ_hi * (m : ℝ))) ^ 2 + 2 * (μ_hi * (m : ℝ)) ^ 2 := by
          have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcnt_le 2
          nlinarith [sq_nonneg (max 0 (cnt - μ_hi * (m : ℝ)) - μ_hi * (m : ℝ))]
        by_cases hbig : ∃ k ∈ range (K + 1), m < gSeq33 64 k ∧ gSeq33 64 k ≤ min (x - m) r_max ∧ 0 < exc33 (uBool U) d 64 k (x - m)
        · obtain ⟨k, hk_mem, hk_gt, hk_le, hk_pos⟩ := hbig
          have hone : (1 : ℝ) ≤ ∑ j ∈ range (K + 1),
              if m < gSeq33 64 j ∧ gSeq33 64 j ≤ min (x - m) r_max ∧ 0 < exc33 (uBool U) d 64 j (x - m) then (1 : ℝ) else 0 := by
            have := single_le_sum
              (f := fun j => if m < gSeq33 64 j ∧ gSeq33 64 j ≤ min (x - m) r_max ∧ 0 < exc33 (uBool U) d 64 j (x - m) then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hk_mem
            simpa [hk_gt, hk_le, hk_pos] using this
          have hsq : (max 0 (qState (uBool U) d (x - m) - qState (uBool U) d x)) ^ 2 ≤ cnt ^ 2 :=
            pow_le_pow_left₀ (le_max_left _ _) (max_le (Nat.cast_nonneg _) ((qState_drop_le _ hd.le (Nat.sub_le x m)).trans (min_le_right _ _))) 2
          have hnn : 0 ≤ ∑ k ∈ range (K + 1), if gSeq33 64 k ≤ min (x - m) (min m r_max) then (exc33 (uBool U) d 64 k (x - m)) ^ 2 else 0 :=
            sum_nonneg fun _ _ => by split_ifs; exact sq_nonneg _; exact le_rfl
          nlinarith [sq_nonneg (1 + 64 * d), sq_nonneg (μ_hi * (m : ℝ))]
        · push Not at hbig
          have hz : (∑ j ∈ range (K + 1),
              if m < gSeq33 64 j ∧ gSeq33 64 j ≤ min (x - m) r_max ∧ 0 < exc33 (uBool U) d 64 j (x - m) then (1 : ℝ) else 0) = 0 := by
            refine sum_eq_zero fun j hj => ?_
            split_ifs with hc
            · exfalso; linarith [hbig j hj hc.1 hc.2.1]
            · rfl
          rw [hz, mul_zero, add_zero] at hdrop
          rw [min_eq_left hrm]; nlinarith [sq_nonneg (max 0 (cnt - μ_hi * (m : ℝ))), sq_nonneg (μ_hi * (m : ℝ)), hz]
      · simp only [hrm, ↓reduceIte, add_zero]
        have hmin : min m r_max = r_max := min_eq_right (Nat.le_of_not_le hrm)
        rw [hmin] at hdrop ⊢
        have hz : (∑ j ∈ range (K + 1),
            if r_max < gSeq33 64 j ∧ gSeq33 64 j ≤ min (x - m) r_max ∧ 0 < exc33 (uBool U) d 64 j (x - m) then (1 : ℝ) else 0) = 0 := by
          refine sum_eq_zero fun j _ => ?_
          split_ifs with hc
          · omega
          · rfl
        rwa [hz, mul_zero, add_zero] at hdrop
    have hA : (∑ _x ∈ Icc (m + 1) N, 2 * (1 + 64 * d) ^ 2) ≤ 2 * (N : ℝ) * (1 + 64 * d) ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
      have hc : ((Icc (m + 1) N).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by rw [Nat.card_Icc]; omega : (Icc (m + 1) N).card ≤ N)
      nlinarith [sq_nonneg (1 + 64 * d)]
    have hB : (∑ x ∈ Icc (m + 1) N, ∑ k ∈ range (K + 1), if gSeq33 64 k ≤ min (x - m) (min m r_max) then (exc33 (uBool U) d 64 k (x - m)) ^ 2 else 0) ≤
        65 * C_def * (m : ℝ) * (N : ℝ) := by
      have hsh : (∑ x ∈ Icc (m + 1) N, ∑ k ∈ range (K + 1), if gSeq33 64 k ≤ min (x - m) (min m r_max) then (exc33 (uBool U) d 64 k (x - m)) ^ 2 else 0) =
          ∑ t ∈ Icc 1 (N - m), ∑ k ∈ range (K + 1), if gSeq33 64 k ≤ min t (min m r_max) then (exc33 (uBool U) d 64 k t) ^ 2 else 0 := by
        refine sum_bij (fun x _ => x - m) ?_ ?_ ?_ ?_
        · intro x hx; simp only [mem_Icc] at hx ⊢; omega
        · intro x₁ hx₁ x₂ hx₂ heq; simp only [mem_Icc] at hx₁ hx₂; omega
        · intro t ht; simp only [mem_Icc] at ht; exact ⟨t + m, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hsh]
      exact (sum_exc33_sq_le_def (sup := uBool U) (r₀ := 64) (K := K) (B := min m r_max) hd hμ_lo (Nat.sub_le N m)).trans hcol_min
    have hC : (if m ≤ r_max then
          2 * (∑ x ∈ Icc (m + 1) N, (max 0 ((((Ioc (x - m) x).filter (fun i => uBool U i = true)).card : ℝ) - μ_hi * (m : ℝ))) ^ 2) +
          2 * (μ_hi * (m : ℝ)) ^ 2 * (∑ x ∈ Icc (m + 1) N, ∑ k ∈ range (K + 1),
            if m < gSeq33 64 k ∧ gSeq33 64 k ≤ min (x - m) r_max ∧ 0 < exc33 (uBool U) d 64 k (x - m) then (1 : ℝ) else 0)
        else 0) ≤ (2 * C_sur + 130 * γ_hi ^ 2 * C_def) * (m : ℝ) * (N : ℝ) := by
      split_ifs with hrm
      · have hC1 : (∑ x ∈ Icc (m + 1) N, (max 0 ((((Ioc (x - m) x).filter (fun i => uBool U i = true)).card : ℝ) - μ_hi * (m : ℝ))) ^ 2) ≤
            C_sur * (m : ℝ) * (N : ℝ) :=
          (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by omega) le_rfl) fun _ _ _ => sq_nonneg _).trans (hsur m hm1 hrm)
        have hC2 : 2 * (μ_hi * (m : ℝ)) ^ 2 * (∑ x ∈ Icc (m + 1) N, ∑ k ∈ range (K + 1),
            if m < gSeq33 64 k ∧ gSeq33 64 k ≤ min (x - m) r_max ∧ 0 < exc33 (uBool U) d 64 k (x - m) then (1 : ℝ) else 0) ≤
            130 * γ_hi ^ 2 * C_def * (m : ℝ) * (N : ℝ) := by
          rw [sum_comm]
          have hper_k : ∀ k ∈ range (K + 1),
              2 * (μ_hi * (m : ℝ)) ^ 2 * (∑ x ∈ Icc (m + 1) N,
                if m < gSeq33 64 k ∧ gSeq33 64 k ≤ min (x - m) r_max ∧ 0 < exc33 (uBool U) d 64 k (x - m) then (1 : ℝ) else 0) ≤
              2 * γ_hi ^ 2 * (m : ℝ) ^ 2 * (if m < gSeq33 64 k ∧ gSeq33 64 k ≤ r_max then
                errDef (uBool U) μ_lo N (gSeq33 64 k) / (gSeq33 64 k : ℝ) ^ 2 else 0) := by
            intro k _
            split_ifs with hk
            · have hsh : (∑ x ∈ Icc (m + 1) N,
                  if m < gSeq33 64 k ∧ gSeq33 64 k ≤ min (x - m) r_max ∧ 0 < exc33 (uBool U) d 64 k (x - m) then (1 : ℝ) else 0) ≤
                  errDef (uBool U) μ_lo N (gSeq33 64 k) / ((μ_lo - (33 / 32 : ℝ) * d) ^ 2 * (gSeq33 64 k : ℝ) ^ 2) := by
                have h1 : (∑ x ∈ Icc (m + 1) N,
                    if m < gSeq33 64 k ∧ gSeq33 64 k ≤ min (x - m) r_max ∧ 0 < exc33 (uBool U) d 64 k (x - m) then (1 : ℝ) else 0) =
                    ∑ t ∈ Icc 1 (N - m), if gSeq33 64 k ≤ t ∧ 0 < exc33 (uBool U) d 64 k t then (1 : ℝ) else 0 := by
                  refine sum_bij (fun x _ => x - m) ?_ ?_ ?_ ?_
                  · intro x hx; simp only [mem_Icc] at hx ⊢; omega
                  · intro x₁ hx₁ x₂ hx₂ heq; simp only [mem_Icc] at hx₁ hx₂; omega
                  · intro t ht; simp only [mem_Icc] at ht; exact ⟨t + m, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                  · intro x _; simp only [hk.1, true_and]
                    have hiff : (gSeq33 64 k ≤ min (x - m) r_max ∧ 0 < exc33 (uBool U) d 64 k (x - m)) ↔
                        (gSeq33 64 k ≤ x - m ∧ 0 < exc33 (uBool U) d 64 k (x - m)) :=
                      ⟨fun h => ⟨le_trans h.1 (min_le_left _ _), h.2⟩, fun h => ⟨le_min h.1 hk.2, h.2⟩⟩
                    simp only [hiff]
                have h1' : (∑ t ∈ Icc 1 (N - m), if gSeq33 64 k ≤ t ∧ 0 < exc33 (uBool U) d 64 k t then (1 : ℝ) else 0) =
                    ∑ t ∈ (Icc 1 (N - m)).filter (fun t => gSeq33 64 k ≤ t), if 0 < exc33 (uBool U) d 64 k t then (1 : ℝ) else 0 := by
                  rw [sum_filter]
                  refine sum_congr rfl fun t _ => ?_
                  by_cases ht : gSeq33 64 k ≤ t <;> simp [ht]
                rw [h1, h1']
                have hsub : (Icc 1 (N - m)).filter (fun t => gSeq33 64 k ≤ t) ⊆ Icc (gSeq33 64 k) N := by
                  intro t ht; simp only [mem_filter, mem_Icc] at ht ⊢; omega
                calc
                  (∑ t ∈ (Icc 1 (N - m)).filter (fun t => gSeq33 64 k ≤ t), if 0 < exc33 (uBool U) d 64 k t then (1 : ℝ) else 0)
                    ≤ ∑ t ∈ Icc (gSeq33 64 k) N, if 0 < exc33 (uBool U) d 64 k t then (1 : ℝ) else 0 :=
                        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> norm_num
                  _ ≤ ∑ t ∈ Icc (gSeq33 64 k) N,
                        (max 0 (μ_lo * (gSeq33 64 k : ℝ) - (((Ioc (t - gSeq33 64 k) t).filter (fun i => uBool U i = true)).card : ℝ))) ^ 2 /
                        ((μ_lo - (33 / 32 : ℝ) * d) ^ 2 * (gSeq33 64 k : ℝ) ^ 2) :=
                        sum_le_sum fun t _ => exc33_pos_le_def (by decide) hd hμ_lo
                  _ = errDef (uBool U) μ_lo N (gSeq33 64 k) / ((μ_lo - (33 / 32 : ℝ) * d) ^ 2 * (gSeq33 64 k : ℝ) ^ 2) := by
                        rw [← sum_div]; rfl
              have hstep := mul_le_mul_of_nonneg_left hsh (by positivity : 0 ≤ 2 * (μ_hi * (m : ℝ)) ^ 2)
              refine hstep.trans_eq ?_
              dsimp only [γ_hi]; rw [div_pow, ← div_div]; ring
            · rw [mul_zero]
              refine (mul_le_mul_of_nonneg_left (sum_eq_zero fun x _ => ?_).le (by positivity)).trans (by simp)
              split_ifs with hc
              · exact False.elim (hk ⟨hc.1, le_trans hc.2.1 (min_le_right _ _)⟩)
              · rfl
          have hcol := sum_gSeq33_inv_sq_le_of_linear (f := fun r => errDef (uBool U) μ_lo N r)
            (A := C_def * (N : ℝ)) (r₀ := 64) (r_max := r_max) (K := K) (h := m) le_rfl (by positivity) hm1
            (fun r hr1 hr2 => (hdef r hr1 hr2).trans_eq (by ring))
          have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
          calc
            2 * (μ_hi * (m : ℝ)) ^ 2 * (∑ k ∈ range (K + 1), ∑ x ∈ Icc (m + 1) N,
                if m < gSeq33 64 k ∧ gSeq33 64 k ≤ min (x - m) r_max ∧ 0 < exc33 (uBool U) d 64 k (x - m) then (1 : ℝ) else 0)
              = ∑ k ∈ range (K + 1), 2 * (μ_hi * (m : ℝ)) ^ 2 * (∑ x ∈ Icc (m + 1) N,
                  if m < gSeq33 64 k ∧ gSeq33 64 k ≤ min (x - m) r_max ∧ 0 < exc33 (uBool U) d 64 k (x - m) then (1 : ℝ) else 0) := by
                    rw [mul_sum]
            _ ≤ ∑ k ∈ range (K + 1), 2 * γ_hi ^ 2 * (m : ℝ) ^ 2 *
                  (if m < gSeq33 64 k ∧ gSeq33 64 k ≤ r_max then errDef (uBool U) μ_lo N (gSeq33 64 k) / (gSeq33 64 k : ℝ) ^ 2 else 0) :=
                    sum_le_sum hper_k
            _ = 2 * γ_hi ^ 2 * (m : ℝ) ^ 2 * (∑ k ∈ range (K + 1),
                  if m < gSeq33 64 k ∧ gSeq33 64 k ≤ r_max then errDef (uBool U) μ_lo N (gSeq33 64 k) / (gSeq33 64 k : ℝ) ^ 2 else 0) :=
                    (mul_sum _ _ _).symm
            _ ≤ 2 * γ_hi ^ 2 * (m : ℝ) ^ 2 * (65 * (C_def * (N : ℝ)) / (m : ℝ)) :=
                    mul_le_mul_of_nonneg_left hcol (by positivity)
            _ = 130 * γ_hi ^ 2 * C_def * (m : ℝ) * (N : ℝ) := by field_simp [hmpos.ne']; ring
        linarith
      · positivity
    calc
      (∑ x ∈ Icc (m + 1) N, (max 0 (qState (uBool U) d (x - m) - qState (uBool U) d x)) ^ 2)
        ≤ ∑ x ∈ Icc (m + 1) N, (2 * (1 + 64 * d) ^ 2 +
            2 * (∑ k ∈ range (K + 1), if gSeq33 64 k ≤ min (x - m) (min m r_max) then (exc33 (uBool U) d 64 k (x - m)) ^ 2 else 0) +
            (if m ≤ r_max then
              2 * (max 0 ((((Ioc (x - m) x).filter (fun i => uBool U i = true)).card : ℝ) - μ_hi * (m : ℝ))) ^ 2 +
              2 * (μ_hi * (m : ℝ)) ^ 2 * ∑ k ∈ range (K + 1),
                if m < gSeq33 64 k ∧ gSeq33 64 k ≤ min (x - m) r_max ∧ 0 < exc33 (uBool U) d 64 k (x - m) then (1 : ℝ) else 0
            else 0)) := sum_le_sum hpt2
      _ = (∑ _x ∈ Icc (m + 1) N, 2 * (1 + 64 * d) ^ 2) +
          2 * (∑ x ∈ Icc (m + 1) N, ∑ k ∈ range (K + 1), if gSeq33 64 k ≤ min (x - m) (min m r_max) then (exc33 (uBool U) d 64 k (x - m)) ^ 2 else 0) +
          (if m ≤ r_max then
            2 * (∑ x ∈ Icc (m + 1) N, (max 0 ((((Ioc (x - m) x).filter (fun i => uBool U i = true)).card : ℝ) - μ_hi * (m : ℝ))) ^ 2) +
            2 * (μ_hi * (m : ℝ)) ^ 2 * (∑ x ∈ Icc (m + 1) N, ∑ k ∈ range (K + 1),
              if m < gSeq33 64 k ∧ gSeq33 64 k ≤ min (x - m) r_max ∧ 0 < exc33 (uBool U) d 64 k (x - m) then (1 : ℝ) else 0)
          else 0) := by
            rw [sum_add_distrib, sum_add_distrib]
            congr 1
            · congr 1; rw [← mul_sum]
            · split_ifs
              · rw [sum_add_distrib, ← mul_sum, ← mul_sum]
              · simp
      _ ≤ 2 * (N : ℝ) * (1 + 64 * d) ^ 2 + 130 * C_def * (m : ℝ) * (N : ℝ) +
          (2 * C_sur + 130 * γ_hi ^ 2 * C_def) * (m : ℝ) * (N : ℝ) := by linarith
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have h1 : 4 * (N : ℝ) * (1 + 64 * d) ^ 2 ≤ 4 * (1 + 64 * d) ^ 2 * (m : ℝ) * (N : ℝ) := by
    have hnn : 0 ≤ 4 * (N : ℝ) * (1 + 64 * d) ^ 2 := by positivity
    nlinarith
  linarith

/-- Splitting any flattened set `U` into `evenSub U` and `oddSub U` halves the density and
preserves linear short-interval `L²` energy up to `+ 1`. -/
lemma evenOdd_errSq {N m : ℕ} {d C : ℝ} {U : Finset ℕ}
    (hm1 : 1 ≤ m)
    (hl2 : errSq (uBool U) d N m ≤ C * (m : ℝ) * (N : ℝ)) :
    errSq (uBool (evenSub U)) (d / 2) N m ≤ (C + 1) * (m : ℝ) * (N : ℝ) ∧
    errSq (uBool (oddSub U)) (d / 2) N m ≤ (C + 1) * (m : ℝ) * (N : ℝ) := by
  have hcardN : ((Icc m N).card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (by rw [Nat.card_Icc]; omega : (Icc m N).card ≤ N)
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hbound : ∀ (V : Finset ℕ),
      (∀ x ∈ Icc m N,
        2 * ((V ∩ Ioc (x - m) x).card : ℝ) ≤ ((U ∩ Ioc (x - m) x).card : ℝ) + 1 ∧
        ((U ∩ Ioc (x - m) x).card : ℝ) ≤ 2 * ((V ∩ Ioc (x - m) x).card : ℝ) + 1) →
      errSq (uBool V) (d / 2) N m ≤ (C + 1) * (m : ℝ) * (N : ℝ) := by
    intro V hV
    unfold errSq
    have hpt : ∀ x ∈ Icc m N,
        ((((Ioc (x - m) x).filter (fun i => uBool V i = true)).card : ℝ) - d / 2 * (m : ℝ)) ^ 2 ≤
        ((((Ioc (x - m) x).filter (fun i => uBool U i = true)).card : ℝ) - d * (m : ℝ)) ^ 2 + 1 := by
      intro x hx
      rw [card_filter_uBool, card_filter_uBool]
      obtain ⟨h1, h2⟩ := hV x hx
      set v := ((V ∩ Ioc (x - m) x).card : ℝ)
      set u := ((U ∩ Ioc (x - m) x).card : ℝ)
      have habs : |2 * (v - d / 2 * (m : ℝ)) - (u - d * (m : ℝ))| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have hsq1 : (2 * (v - d / 2 * (m : ℝ)) - (u - d * (m : ℝ))) ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by norm_num)
      have hsq2 : (2 * (v - d / 2 * (m : ℝ))) ^ 2 ≤ 2 * (u - d * (m : ℝ)) ^ 2 + 2 := by
        nlinarith [sq_nonneg (2 * (v - d / 2 * (m : ℝ)) - 2 * (u - d * (m : ℝ)))]
      nlinarith
    calc
      _ ≤ ∑ x ∈ Icc m N, (((((Ioc (x - m) x).filter (fun i => uBool U i = true)).card : ℝ) - d * (m : ℝ)) ^ 2 + 1) :=
          sum_le_sum hpt
      _ = errSq (uBool U) d N m + ((Icc m N).card : ℝ) := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]; rfl
      _ ≤ C * (m : ℝ) * (N : ℝ) + (N : ℝ) := by linarith
      _ ≤ (C + 1) * (m : ℝ) * (N : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  constructor
  · refine hbound (evenSub U) fun x _ => ?_
    have h := evenOdd_interval_card U (x - m) x
    exact ⟨by exact_mod_cast h.1.1, by exact_mod_cast h.1.2⟩
  · refine hbound (oddSub U) fun x _ => ?_
    have h := evenOdd_interval_card U (x - m) x
    exact ⟨by exact_mod_cast h.2.1, by exact_mod_cast h.2.2⟩

end X05Band
