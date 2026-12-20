import Mathlib


-- SPDX-License-Identifier: Apache-2.0

noncomputable section

namespace X05Queue

open Finset
open scoped Classical

/-! ### 1. Generic Finset Pigeonhole -/

lemma exists_mul_card_le_sum {α : Type*} {S : Finset α} (hS : S.Nonempty) (f : α → ℝ) :
    ∃ s ∈ S, f s * (S.card : ℝ) ≤ ∑ x ∈ S, f x := by
  obtain ⟨s, hs, hmin⟩ := S.exists_min_image f hS
  refine ⟨s, hs, ?_⟩
  calc
    f s * (S.card : ℝ) = ∑ _x ∈ S, f s := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ S, f x := sum_le_sum fun x hx => hmin x hx

/-! ### 2. 1D Discrete Lindley Queue -/

/-- Debt state after `k` steps of the greedy Lindley queue with supply `sup` and demand `d`. -/
def qState (sup : ℕ → Bool) (d : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    let q := qState sup d k + d
    if sup (k + 1) = true ∧ 1 ≤ q then q - 1 else q

/-- Indicator of whether step `k ≥ 1` is selected by the Lindley queue. -/
def qPick (sup : ℕ → Bool) (d : ℝ) (k : ℕ) : Bool :=
  if k = 0 then false
  else decide (sup k = true ∧ 1 ≤ qState sup d (k - 1) + d)

lemma qState_nonneg (sup : ℕ → Bool) {d : ℝ} (hd : 0 ≤ d) (k : ℕ) :
    0 ≤ qState sup d k := by
  induction k with
  | zero => simp [qState]
  | succ k ih =>
    simp only [qState]
    split_ifs with h
    · linarith [h.2]
    · linarith

lemma qPick_subset (sup : ℕ → Bool) (d : ℝ) {k : ℕ} (hk : qPick sup d k = true) :
    sup k = true := by
  unfold qPick at hk
  split_ifs at hk
  exact (of_decide_eq_true hk).1

lemma qPick_pos (sup : ℕ → Bool) (d : ℝ) {k : ℕ} (hk : qPick sup d k = true) : 1 ≤ k := by
  unfold qPick at hk
  split_ifs at hk
  omega

lemma qState_step (sup : ℕ → Bool) (d : ℝ) (k : ℕ) :
    qState sup d (k + 1) =
      qState sup d k + d - (if qPick sup d (k + 1) = true then 1 else 0) := by
  simp only [qState, qPick, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
    decide_eq_true_eq]
  split_ifs <;> ring

lemma qState_conservation (sup : ℕ → Bool) (d : ℝ) (k : ℕ) :
    qState sup d k = (k : ℝ) * d - (((Icc 1 k).filter (fun i => qPick sup d i = true)).card : ℝ) := by
  induction k with
  | zero => simp [qState]
  | succ k ih =>
    rw [qState_step, ih]
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    have hnot : k + 1 ∉ Icc 1 k := by simp
    rw [hIcc, filter_insert]
    split_ifs with hp
    · rw [card_insert_of_notMem (fun h => hnot (mem_filter.mp h).1)]
      push_cast; ring
    · push_cast; ring

lemma qState_sub_eq (sup : ℕ → Bool) (d : ℝ) {a b : ℕ} (hab : a ≤ b) :
    qState sup d b - qState sup d a =
      ((b - a : ℕ) : ℝ) * d - (((Ioc a b).filter (fun i => qPick sup d i = true)).card : ℝ) := by
  rw [qState_conservation, qState_conservation]
  have hdisj : Disjoint (Icc 1 a) (Ioc a b) := by
    rw [disjoint_left]; intro i hi1 hi2; simp only [mem_Icc, mem_Ioc] at hi1 hi2; omega
  have hunion : Icc 1 b = Icc 1 a ∪ Ioc a b := by
    ext i; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  rw [hunion, filter_union, card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _))]
  have hcast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab
  push_cast
  rw [hcast]
  ring

lemma qState_all_picked {sup : ℕ → Bool} {d : ℝ} (_hd : 0 ≤ d) {a b : ℕ} (hab : a ≤ b)
    (hge : ∀ u ∈ Ico a b, 1 ≤ qState sup d u + d) :
    qState sup d b - qState sup d a =
      ((b - a : ℕ) : ℝ) * d - (((Ioc a b).filter (fun i => sup i = true)).card : ℝ) := by
  rw [qState_sub_eq sup d hab]
  congr 2
  refine congrArg Finset.card ?_
  ext i
  simp only [mem_filter, mem_Ioc]
  constructor
  · intro ⟨hi, hp⟩; exact ⟨hi, qPick_subset sup d hp⟩
  · intro ⟨hi, hs⟩
    refine ⟨hi, ?_⟩
    unfold qPick
    have hi0 : i ≠ 0 := by omega
    simp only [hi0, ↓reduceIte, decide_eq_true_eq]
    exact ⟨hs, hge (i - 1) (mem_Ico.mpr ⟨by omega, by omega⟩)⟩

/-- Exact Lindley upper bound on increments `qState b - qState a`. -/
lemma qState_sub_le_exists (sup : ℕ → Bool) {d : ℝ} (hd : 0 ≤ d) {a b : ℕ} (hab : a ≤ b) :
    ∃ u ∈ Icc a b,
      qState sup d b - qState sup d a ≤
        1 + ((b - u : ℕ) : ℝ) * d - (((Ioc u b).filter (fun i => sup i = true)).card : ℝ) := by
  by_cases hall : ∀ u ∈ Ico a b, 1 ≤ qState sup d u + d
  · refine ⟨a, mem_Icc.mpr ⟨le_rfl, hab⟩, ?_⟩
    rw [qState_all_picked hd hab hall]
    linarith
  · push Not at hall
    let S := (Ico a b).filter (fun u => qState sup d u + d < 1)
    have hS : S.Nonempty := by
      obtain ⟨u, hu, hlt⟩ := hall
      exact ⟨u, mem_filter.mpr ⟨hu, hlt⟩⟩
    let u := S.max' hS
    have hu_mem : u ∈ S := max'_mem S hS
    have hu_Ico : u ∈ Ico a b := (mem_filter.mp hu_mem).1
    have hu_lt : qState sup d u + d < 1 := (mem_filter.mp hu_mem).2
    have hu1_le : u + 1 ≤ b := (mem_Ico.mp hu_Ico).2
    have hq_u1 : qState sup d (u + 1) < 1 := by
      rw [qState_step]
      split_ifs <;> linarith
    have hall' : ∀ v ∈ Ico (u + 1) b, 1 ≤ qState sup d v + d := by
      intro v hv
      by_contra hlt
      push Not at hlt
      have hvS : v ∈ S := mem_filter.mpr ⟨mem_Ico.mpr ⟨by have := (mem_Ico.mp hu_Ico).1; have := (mem_Ico.mp hv).1; omega,
        (mem_Ico.mp hv).2⟩, hlt⟩
      have hv_le : v ≤ u := le_max' S v hvS
      have := (mem_Ico.mp hv).1
      omega
    have hdiff := qState_all_picked hd hu1_le hall'
    have hqa : 0 ≤ qState sup d a := qState_nonneg sup hd a
    refine ⟨u + 1, mem_Icc.mpr ⟨by have := (mem_Ico.mp hu_Ico).1; omega, hu1_le⟩, ?_⟩
    linarith

lemma qState_le_exists (sup : ℕ → Bool) {d : ℝ} (hd : 0 ≤ d) (b : ℕ) :
    ∃ r ≤ b,
      qState sup d b ≤
        1 + (r : ℝ) * d - (((Ioc (b - r) b).filter (fun i => sup i = true)).card : ℝ) := by
  obtain ⟨u, hu, hle⟩ := qState_sub_le_exists sup hd (Nat.zero_le b)
  simp only [qState, sub_zero] at hle
  obtain ⟨_, hub⟩ := mem_Icc.mp hu
  refine ⟨b - u, Nat.sub_le b u, ?_⟩
  rwa [Nat.sub_sub_self hub]

lemma qState_le_one_add {sup : ℕ → Bool} {d : ℝ} (hd : 0 ≤ d) {r_max b : ℕ}
    (hgap : ∀ r : ℕ, r_max ≤ r → r ≤ b →
      d * (r : ℝ) ≤ (((Ioc (b - r) b).filter (fun i => sup i = true)).card : ℝ)) :
    qState sup d b ≤ 1 + (r_max : ℝ) * d := by
  obtain ⟨r, hrb, hle⟩ := qState_le_exists sup hd b
  by_cases hr : r_max ≤ r
  · have hg := hgap r hr hrb
    have hnn : 0 ≤ (r_max : ℝ) * d := mul_nonneg (Nat.cast_nonneg _) hd
    linarith
  · push Not at hr
    have hcnt : 0 ≤ (((Ioc (b - r) b).filter (fun i => sup i = true)).card : ℝ) := Nat.cast_nonneg _
    have hmul : (r : ℝ) * d ≤ (r_max : ℝ) * d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) hd
    linarith

lemma qState_drop_le (sup : ℕ → Bool) {d : ℝ} (hd : 0 ≤ d) {a b : ℕ} (hab : a ≤ b) :
    qState sup d a - qState sup d b ≤
      min (qState sup d a) ((((Ioc a b).filter (fun i => sup i = true)).card : ℝ)) := by
  apply le_min
  · linarith [qState_nonneg sup hd b]
  · have hsub := qState_sub_eq sup d hab
    have hcard : ((Ioc a b).filter (fun i => qPick sup d i = true)).card ≤
        ((Ioc a b).filter (fun i => sup i = true)).card := by
      refine card_le_card fun i hi => ?_
      simp only [mem_filter] at hi ⊢
      exact ⟨hi.1, qPick_subset sup d hi.2⟩
    have hcardR : (((Ioc a b).filter (fun i => qPick sup d i = true)).card : ℝ) ≤
        (((Ioc a b).filter (fun i => sup i = true)).card : ℝ) := by exact_mod_cast hcard
    have hnn : 0 ≤ ((b - a : ℕ) : ℝ) * d := mul_nonneg (Nat.cast_nonneg _) hd
    linarith

/-! ### 3. Geometric Dyadic Scale Sequence (`9/8` step ratio) -/

/-- Geometric sequence starting at `r₀ ≥ 8` with ratio `∈ [9/8, 5/4]`. -/
def gSeq (r₀ : ℕ) : ℕ → ℕ
  | 0 => r₀
  | k + 1 => gSeq r₀ k + gSeq r₀ k / 8

lemma gSeq_succ (r₀ k : ℕ) : gSeq r₀ (k + 1) = gSeq r₀ k + gSeq r₀ k / 8 := rfl

lemma gSeq_ge_r0 {r₀ : ℕ} (k : ℕ) : r₀ ≤ gSeq r₀ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [gSeq_succ]; omega

lemma gSeq_strict_mono {r₀ : ℕ} (hr : 8 ≤ r₀) (k : ℕ) : gSeq r₀ k < gSeq r₀ (k + 1) := by
  have hk : 8 ≤ gSeq r₀ k := le_trans hr (gSeq_ge_r0 k)
  rw [gSeq_succ]; omega

lemma gSeq_mono {r₀ : ℕ} (k₁ k₂ : ℕ) (h : k₁ ≤ k₂) : gSeq r₀ k₁ ≤ gSeq r₀ k₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [gSeq_succ]; omega

lemma gSeq_ratio {r₀ : ℕ} (_hr : 8 ≤ r₀) (k : ℕ) :
    (9 / 8 : ℝ) * (gSeq r₀ k : ℝ) - 1 ≤ (gSeq r₀ (k + 1) : ℝ) ∧
    (gSeq r₀ (k + 1) : ℝ) ≤ (9 / 8 : ℝ) * (gSeq r₀ k : ℝ) := by
  have h1 : 8 * (gSeq r₀ k / 8) ≤ gSeq r₀ k := Nat.mul_div_le _ 8
  have h2 : gSeq r₀ k < 8 * (gSeq r₀ k / 8 + 1) := by
    have := Nat.div_add_mod (gSeq r₀ k) 8
    have := Nat.mod_lt (gSeq r₀ k) (by decide : 0 < 8)
    omega
  have h1R : (8 : ℝ) * ((gSeq r₀ k / 8 : ℕ) : ℝ) ≤ (gSeq r₀ k : ℝ) := by exact_mod_cast h1
  have h2R : (gSeq r₀ k : ℝ) ≤ (8 : ℝ) * (((gSeq r₀ k / 8 : ℕ) : ℝ) + 1) := by
    exact_mod_cast h2.le
  rw [gSeq_succ]
  push_cast
  constructor <;> linarith

lemma gSeq_ge_pow {r₀ : ℕ} (hr : 16 ≤ r₀) (k : ℕ) :
    (r₀ : ℝ) * (17 / 16 : ℝ) ^ k ≤ (gSeq r₀ k : ℝ) := by
  induction k with
  | zero => simp [gSeq]
  | succ k ih =>
    have hk : 16 ≤ gSeq r₀ k := le_trans hr (gSeq_ge_r0 k)
    have hkR : (16 : ℝ) ≤ (gSeq r₀ k : ℝ) := by exact_mod_cast hk
    have hrat := (gSeq_ratio (by omega : 8 ≤ r₀) k).1
    have hstep : (17 / 16 : ℝ) * (gSeq r₀ k : ℝ) ≤ (gSeq r₀ (k + 1) : ℝ) := by linarith
    rw [pow_succ]
    calc
      (r₀ : ℝ) * ((17 / 16 : ℝ) ^ k * (17 / 16 : ℝ))
        = (17 / 16 : ℝ) * ((r₀ : ℝ) * (17 / 16 : ℝ) ^ k) := by ring
      _ ≤ (17 / 16 : ℝ) * (gSeq r₀ k : ℝ) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ (gSeq r₀ (k + 1) : ℝ) := hstep

lemma gSeq_sum_le {r₀ : ℕ} (hr : 16 ≤ r₀) {K : ℕ} :
    (∑ k ∈ range (K + 1), (gSeq r₀ k : ℝ)) ≤ 17 * (gSeq r₀ K : ℝ) := by
  induction K with
  | zero => simp [gSeq]; linarith [Nat.cast_nonneg (α := ℝ) r₀]
  | succ K ih =>
    rw [sum_range_succ]
    have hk : 16 ≤ gSeq r₀ K := le_trans hr (gSeq_ge_r0 K)
    have hkR : (16 : ℝ) ≤ (gSeq r₀ K : ℝ) := by exact_mod_cast hk
    have hrat := (gSeq_ratio (by omega : 8 ≤ r₀) K).1
    have hstep : (17 / 16 : ℝ) * (gSeq r₀ K : ℝ) ≤ (gSeq r₀ (K + 1) : ℝ) := by linarith
    linarith

lemma gSeq_inv_sum_le {r₀ : ℕ} (hr : 16 ≤ r₀) {K₁ K₂ : ℕ} (h12 : K₁ ≤ K₂) :
    (∑ k ∈ Ico K₁ K₂, (1 : ℝ) / (gSeq r₀ k : ℝ)) ≤ 17 / (gSeq r₀ K₁ : ℝ) := by
  have hstep : ∀ k : ℕ, (17 / 16 : ℝ) * (gSeq r₀ k : ℝ) ≤ (gSeq r₀ (k + 1) : ℝ) := by
    intro k
    have hkR : (16 : ℝ) ≤ (gSeq r₀ k : ℝ) := by exact_mod_cast le_trans hr (gSeq_ge_r0 k)
    linarith [(gSeq_ratio (by omega : 8 ≤ r₀) k).1]
  have hgeom : ∀ j : ℕ, (gSeq r₀ K₁ : ℝ) * (17 / 16 : ℝ) ^ j ≤ (gSeq r₀ (K₁ + j) : ℝ) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← Nat.add_assoc]
      calc
        (gSeq r₀ K₁ : ℝ) * ((17 / 16 : ℝ) ^ j * (17 / 16 : ℝ))
          = (17 / 16 : ℝ) * ((gSeq r₀ K₁ : ℝ) * (17 / 16 : ℝ) ^ j) := by ring
        _ ≤ (17 / 16 : ℝ) * (gSeq r₀ (K₁ + j) : ℝ) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ (gSeq r₀ (K₁ + j + 1) : ℝ) := hstep (K₁ + j)
  have hbij : (∑ k ∈ Ico K₁ K₂, (1 : ℝ) / (gSeq r₀ k : ℝ)) =
      ∑ j ∈ range (K₂ - K₁), (1 : ℝ) / (gSeq r₀ (K₁ + j) : ℝ) := by
    refine sum_bij (fun k _ => k - K₁) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Ico, mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; simp only [mem_Ico] at hk₁ hk₂; omega
    · intro j hj; simp only [mem_range] at hj
      exact ⟨K₁ + j, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; simp only [mem_Ico] at hk; rw [Nat.add_sub_cancel' hk.1]
  rw [hbij]
  have hpos0 : (0 : ℝ) < (gSeq r₀ K₁ : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 16) (le_trans hr (gSeq_ge_r0 K₁))
  calc
    (∑ j ∈ range (K₂ - K₁), (1 : ℝ) / (gSeq r₀ (K₁ + j) : ℝ))
      ≤ ∑ j ∈ range (K₂ - K₁), (1 / (gSeq r₀ K₁ : ℝ)) * (16 / 17 : ℝ) ^ j := by
        refine sum_le_sum fun j _ => ?_
        have hj := hgeom j
        have hposj : (0 : ℝ) < (gSeq r₀ K₁ : ℝ) * (17 / 16 : ℝ) ^ j := by positivity
        have hinv : (1 : ℝ) / (gSeq r₀ (K₁ + j) : ℝ) ≤ 1 / ((gSeq r₀ K₁ : ℝ) * (17 / 16 : ℝ) ^ j) :=
          one_div_le_one_div_of_le hposj hj
        refine hinv.trans_eq ?_
        rw [div_pow, div_pow]
        field_simp
    _ = (1 / (gSeq r₀ K₁ : ℝ)) * ∑ j ∈ range (K₂ - K₁), (16 / 17 : ℝ) ^ j := (mul_sum _ _ _).symm
    _ ≤ (1 / (gSeq r₀ K₁ : ℝ)) * 17 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [geom_sum_eq (by norm_num : (16 / 17 : ℝ) ≠ 1)]
        have hnn : (0 : ℝ) ≤ (16 / 17 : ℝ) ^ (K₂ - K₁) := by positivity
        have heq : ((16 / 17 : ℝ) ^ (K₂ - K₁) - 1) / (16 / 17 - 1) = 17 * (1 - (16 / 17 : ℝ) ^ (K₂ - K₁)) := by ring
        linarith
    _ = 17 / (gSeq r₀ K₁ : ℝ) := by ring

lemma gSeq_find_bracket {r₀ : ℕ} (hr : 16 ≤ r₀) {r : ℕ} (hr0 : r₀ ≤ r) :
    ∃ k : ℕ, gSeq r₀ k ≤ r ∧ r < gSeq r₀ (k + 1) := by
  have hgt : ∃ m : ℕ, r < gSeq r₀ m := by
    refine ⟨r + 1, ?_⟩
    have hlin : ∀ m, r₀ + m ≤ gSeq r₀ m := by
      intro m
      induction m with
      | zero => simp [gSeq]
      | succ m ih =>
        have := gSeq_strict_mono (by omega : 8 ≤ r₀) m
        omega
    have := hlin (r + 1)
    omega
  let m := Nat.find hgt
  have hm : r < gSeq r₀ m := Nat.find_spec hgt
  have hm0 : m ≠ 0 := by
    intro h0; rw [h0, gSeq] at hm; omega
  refine ⟨m - 1, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    exact Nat.find_min hgt (by omega : m - 1 < m) hlt
  · rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]

/-! ### 4. Generic Dyadic `L²` Queue Energy Bounds -/

/-- Excess deficit at scale `k` at position `x`. -/
def exc (sup : ℕ → Bool) (d : ℝ) (r₀ k x : ℕ) : ℝ :=
  max 0 ((gSeq r₀ (k + 1) : ℝ) * d - (((Ioc (x - gSeq r₀ k) x).filter (fun i => sup i = true)).card : ℝ))

lemma exc_nonneg (sup : ℕ → Bool) (d : ℝ) (r₀ k x : ℕ) : 0 ≤ exc sup d r₀ k x := le_max_left _ _

/-- Pointwise comparison: if `exc > 0` and `(9/8)*d < μ`, then `exc` is bounded by `|count - μ*r_k|`
and forces `|count - μ*r_k| ≥ (μ - (9/8)*d) * r_k`. -/
lemma exc_le_err {sup : ℕ → Bool} {d μ : ℝ} {r₀ k x : ℕ}
    (hr : 16 ≤ r₀) (hd : 0 < d) (hgap : (9 / 8 : ℝ) * d < μ) :
    exc sup d r₀ k x ≤ (μ / (μ - (9 / 8 : ℝ) * d)) *
      |(((Ioc (x - gSeq r₀ k) x).filter (fun i => sup i = true)).card : ℝ) - μ * (gSeq r₀ k : ℝ)| ∧
    (0 < exc sup d r₀ k x →
      (μ - (9 / 8 : ℝ) * d) * (gSeq r₀ k : ℝ) ≤
      |(((Ioc (x - gSeq r₀ k) x).filter (fun i => sup i = true)).card : ℝ) - μ * (gSeq r₀ k : ℝ)|) := by
  set rk := gSeq r₀ k
  set cnt : ℝ := (((Ioc (x - rk) x).filter (fun i => sup i = true)).card : ℝ)
  have hrat : (gSeq r₀ (k + 1) : ℝ) ≤ (9 / 8 : ℝ) * (rk : ℝ) := (gSeq_ratio (by omega) k).2
  have hdiff_pos : 0 < μ - (9 / 8 : ℝ) * d := sub_pos.mpr hgap
  have hμ_pos : 0 < μ := by linarith
  have hcnt_nn : 0 ≤ cnt := Nat.cast_nonneg _
  have hrk_nn : 0 ≤ (rk : ℝ) := Nat.cast_nonneg _
  constructor
  · unfold exc
    apply max_le
    · positivity
    · by_cases hpos : 0 < (gSeq r₀ (k + 1) : ℝ) * d - cnt
      · have h1 : cnt < (9 / 8 : ℝ) * d * (rk : ℝ) := by
          have : (gSeq r₀ (k + 1) : ℝ) * d ≤ (9 / 8 : ℝ) * (rk : ℝ) * d :=
            mul_le_mul_of_nonneg_right hrat hd.le
          linarith
        have herr : (μ - (9 / 8 : ℝ) * d) * (rk : ℝ) ≤ |cnt - μ * (rk : ℝ)| := by
          have hsub : (μ - (9 / 8 : ℝ) * d) * (rk : ℝ) ≤ μ * (rk : ℝ) - cnt := by linarith
          exact hsub.trans (by rw [abs_sub_comm]; exact le_abs_self _)
        have htop : (gSeq r₀ (k + 1) : ℝ) * d - cnt ≤ μ * (rk : ℝ) := by
          have : (gSeq r₀ (k + 1) : ℝ) * d ≤ (9 / 8 : ℝ) * (rk : ℝ) * d :=
            mul_le_mul_of_nonneg_right hrat hd.le
          nlinarith
        calc
          (gSeq r₀ (k + 1) : ℝ) * d - cnt ≤ μ * (rk : ℝ) := htop
          _ = (μ / (μ - (9 / 8 : ℝ) * d)) * ((μ - (9 / 8 : ℝ) * d) * (rk : ℝ)) := by
              have hne : μ - (9 / 8 : ℝ) * d ≠ 0 := hdiff_pos.ne'
              calc
                μ * (rk : ℝ) = (μ / (μ - (9 / 8 : ℝ) * d) * (μ - (9 / 8 : ℝ) * d)) * (rk : ℝ) := by
                  rw [div_mul_cancel₀ _ hne]
                _ = (μ / (μ - (9 / 8 : ℝ) * d)) * ((μ - (9 / 8 : ℝ) * d) * (rk : ℝ)) := by ring
          _ ≤ (μ / (μ - (9 / 8 : ℝ) * d)) * |cnt - μ * (rk : ℝ)| :=
              mul_le_mul_of_nonneg_left herr (by positivity)
      · push Not at hpos
        exact hpos.trans (by positivity)
  · intro hpos
    unfold exc at hpos
    have hgt : 0 < (gSeq r₀ (k + 1) : ℝ) * d - cnt := by
      rcases lt_max_iff.mp hpos with h | h
      · linarith
      · exact h
    have h1 : cnt < (9 / 8 : ℝ) * d * (rk : ℝ) := by
      have : (gSeq r₀ (k + 1) : ℝ) * d ≤ (9 / 8 : ℝ) * (rk : ℝ) * d :=
        mul_le_mul_of_nonneg_right hrat hd.le
      linarith
    have hsub : (μ - (9 / 8 : ℝ) * d) * (rk : ℝ) ≤ μ * (rk : ℝ) - cnt := by linarith
    exact hsub.trans (by rw [abs_sub_comm]; exact le_abs_self _)

/-- Tighter excess comparison retaining the `(9/8)*d / (μ - (9/8)*d)` factor when `d ≪ μ`. -/
lemma exc_le_err_tight {sup : ℕ → Bool} {d μ : ℝ} {r₀ k x : ℕ}
    (hr : 16 ≤ r₀) (hd : 0 < d) (hgap : (9 / 8 : ℝ) * d < μ) :
    exc sup d r₀ k x ≤ ((9 / 8 : ℝ) * d / (μ - (9 / 8 : ℝ) * d)) *
      |(((Ioc (x - gSeq r₀ k) x).filter (fun i => sup i = true)).card : ℝ) - μ * (gSeq r₀ k : ℝ)| := by
  set rk := gSeq r₀ k
  set cnt : ℝ := (((Ioc (x - rk) x).filter (fun i => sup i = true)).card : ℝ)
  have hrat : (gSeq r₀ (k + 1) : ℝ) ≤ (9 / 8 : ℝ) * (rk : ℝ) := (gSeq_ratio (by omega) k).2
  have hdiff_pos : 0 < μ - (9 / 8 : ℝ) * d := sub_pos.mpr hgap
  have hcnt_nn : 0 ≤ cnt := Nat.cast_nonneg _
  unfold exc
  apply max_le
  · positivity
  · by_cases hpos : 0 < (gSeq r₀ (k + 1) : ℝ) * d - cnt
    · have herr : (μ - (9 / 8 : ℝ) * d) * (rk : ℝ) ≤ |cnt - μ * (rk : ℝ)| :=
        (exc_le_err hr hd hgap).2 (lt_max_of_lt_right hpos)
      have htop : (gSeq r₀ (k + 1) : ℝ) * d - cnt ≤ (9 / 8 : ℝ) * d * (rk : ℝ) := by
        have : (gSeq r₀ (k + 1) : ℝ) * d ≤ (9 / 8 : ℝ) * (rk : ℝ) * d :=
          mul_le_mul_of_nonneg_right hrat hd.le
        linarith
      have hne : μ - (9 / 8 : ℝ) * d ≠ 0 := hdiff_pos.ne'
      calc
        (gSeq r₀ (k + 1) : ℝ) * d - cnt ≤ (9 / 8 : ℝ) * d * (rk : ℝ) := htop
        _ = ((9 / 8 : ℝ) * d / (μ - (9 / 8 : ℝ) * d)) * ((μ - (9 / 8 : ℝ) * d) * (rk : ℝ)) := by
            calc
              (9 / 8 : ℝ) * d * (rk : ℝ)
                = (((9 / 8 : ℝ) * d / (μ - (9 / 8 : ℝ) * d)) * (μ - (9 / 8 : ℝ) * d)) * (rk : ℝ) := by
                  rw [div_mul_cancel₀ _ hne]
              _ = _ := by ring
        _ ≤ ((9 / 8 : ℝ) * d / (μ - (9 / 8 : ℝ) * d)) * |cnt - μ * (rk : ℝ)| :=
            mul_le_mul_of_nonneg_left herr (by positivity)
    · push Not at hpos
      exact hpos.trans (by positivity)

/-- If all dyadic excesses at `b` vanish, `qState sup d b ≤ 1 + r₀ * d`. -/
lemma qState_le_of_exc_zero {sup : ℕ → Bool} {d : ℝ} (hd : 0 ≤ d)
    {r₀ r_max K b : ℕ} (hr0 : 16 ≤ r₀) (hK : r_max < gSeq r₀ (K + 1))
    (hgap : ∀ r : ℕ, r_max ≤ r → r ≤ b →
      d * (r : ℝ) ≤ (((Ioc (b - r) b).filter (fun i => sup i = true)).card : ℝ))
    (hzero : ∀ k ∈ range (K + 1), gSeq r₀ k ≤ min b r_max → exc sup d r₀ k b = 0) :
    qState sup d b ≤ 1 + (r₀ : ℝ) * d := by
  obtain ⟨r, hrb, hle⟩ := qState_le_exists sup hd b
  by_cases hr_small : r < r₀
  · have hcnt : 0 ≤ (((Ioc (b - r) b).filter (fun i => sup i = true)).card : ℝ) := Nat.cast_nonneg _
    have hmul : (r : ℝ) * d ≤ (r₀ : ℝ) * d := mul_le_mul_of_nonneg_right (by exact_mod_cast hr_small.le) hd
    linarith
  · by_cases hr_big : r_max ≤ r
    · have hg := hgap r hr_big hrb
      have hnn : 0 ≤ (r₀ : ℝ) * d := mul_nonneg (Nat.cast_nonneg _) hd
      linarith
    · push Not at hr_small hr_big
      obtain ⟨k, hk1, hk2⟩ := gSeq_find_bracket hr0 hr_small
      have hk_le : gSeq r₀ k ≤ min b r_max := le_min (le_trans hk1 hrb) (le_trans hk1 hr_big.le)
      have hk_mem : k ∈ range (K + 1) := by
        rw [mem_range]; by_contra hgt; push Not at hgt
        have := gSeq_mono (r₀ := r₀) (K + 1) k hgt; omega
      have hsub : Ioc (b - gSeq r₀ k) b ⊆ Ioc (b - r) b := by
        intro i hi; simp only [mem_Ioc] at hi ⊢; omega
      have hcard : (((Ioc (b - gSeq r₀ k) b).filter (fun i => sup i = true)).card : ℝ) ≤
          (((Ioc (b - r) b).filter (fun i => sup i = true)).card : ℝ) := by
        exact_mod_cast card_le_card (filter_subset_filter _ hsub)
      have hmul : (r : ℝ) * d ≤ (gSeq r₀ (k + 1) : ℝ) * d :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk2.le) hd
      have hex0 := hzero k hk_mem hk_le
      have hex_le : (gSeq r₀ (k + 1) : ℝ) * d -
          (((Ioc (b - gSeq r₀ k) b).filter (fun i => sup i = true)).card : ℝ) ≤ 0 := by
        rw [← hex0]; exact le_max_right _ _
      have hnn : 0 ≤ (r₀ : ℝ) * d := mul_nonneg (Nat.cast_nonneg _) hd
      linarith

/-- Pointwise squared bound on `max 0 (qState b - qState a)` using `exc` at scales `gSeq r₀ k ≤ min (b - a) r_max`. -/
lemma qState_sub_sq_le {sup : ℕ → Bool} {d : ℝ} (hd : 0 ≤ d)
    {r₀ r_max K a b : ℕ} (hr0 : 16 ≤ r₀) (hK : r_max < gSeq r₀ (K + 1)) (hab : a ≤ b)
    (hgap : ∀ r : ℕ, r_max ≤ r → r ≤ b →
      d * (r : ℝ) ≤ (((Ioc (b - r) b).filter (fun i => sup i = true)).card : ℝ)) :
    (max 0 (qState sup d b - qState sup d a)) ^ 2 ≤
      2 * (1 + (r₀ : ℝ) * d) ^ 2 +
      2 * ∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min (b - a) r_max then (exc sup d r₀ k b) ^ 2 else 0 := by
  obtain ⟨u, hu, hle⟩ := qState_sub_le_exists sup hd hab
  obtain ⟨hau, hub⟩ := mem_Icc.mp hu
  set r := b - u
  have hrb : r ≤ b - a := by omega
  have hr_le_b : r ≤ b := Nat.sub_le b u
  have hIoc : Ioc u b = Ioc (b - r) b := by rw [Nat.sub_sub_self hub]
  rw [hIoc] at hle
  have hsum_nn : 0 ≤ ∑ k ∈ range (K + 1),
      if gSeq r₀ k ≤ min (b - a) r_max then (exc sup d r₀ k b) ^ 2 else 0 :=
    sum_nonneg fun k _ => by split_ifs; exact sq_nonneg _; exact le_rfl
  by_cases hr_small : r < r₀
  · have hcnt : 0 ≤ (((Ioc (b - r) b).filter (fun i => sup i = true)).card : ℝ) := Nat.cast_nonneg _
    have hmul : (r : ℝ) * d ≤ (r₀ : ℝ) * d := mul_le_mul_of_nonneg_right (by exact_mod_cast hr_small.le) hd
    have hbd : max 0 (qState sup d b - qState sup d a) ≤ 1 + (r₀ : ℝ) * d :=
      max_le (by positivity) (by linarith)
    have hsq := pow_le_pow_left₀ (le_max_left _ _) hbd 2
    nlinarith [sq_nonneg (1 + (r₀ : ℝ) * d)]
  · by_cases hr_big : r_max ≤ r
    · have hg := hgap r hr_big hr_le_b
      have hbd : max 0 (qState sup d b - qState sup d a) ≤ 1 + (r₀ : ℝ) * d :=
        max_le (by positivity) (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r₀) hd])
      have hsq := pow_le_pow_left₀ (le_max_left _ _) hbd 2
      nlinarith [sq_nonneg (1 + (r₀ : ℝ) * d)]
    · push Not at hr_small hr_big
      obtain ⟨k, hk1, hk2⟩ := gSeq_find_bracket hr0 hr_small
      have hk_le_min : gSeq r₀ k ≤ min (b - a) r_max :=
        le_min (le_trans hk1 hrb) (le_trans hk1 hr_big.le)
      have hk_mem : k ∈ range (K + 1) := by
        rw [mem_range]
        by_contra hgt; push Not at hgt
        have := gSeq_mono (r₀ := r₀) (K + 1) k hgt
        omega
      have hex_le : ((r : ℝ) * d - (((Ioc (b - r) b).filter (fun i => sup i = true)).card : ℝ)) ≤
          exc sup d r₀ k b := by
        unfold exc
        apply le_max_of_le_right
        have hsub : Ioc (b - gSeq r₀ k) b ⊆ Ioc (b - r) b := by
          intro i hi; simp only [mem_Ioc] at hi ⊢; omega
        have hcard : (((Ioc (b - gSeq r₀ k) b).filter (fun i => sup i = true)).card : ℝ) ≤
            (((Ioc (b - r) b).filter (fun i => sup i = true)).card : ℝ) := by
          exact_mod_cast card_le_card (filter_subset_filter _ hsub)
        have hmul : (r : ℝ) * d ≤ (gSeq r₀ (k + 1) : ℝ) * d :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk2.le) hd
        linarith
      have hbd : max 0 (qState sup d b - qState sup d a) ≤ (1 + (r₀ : ℝ) * d) + exc sup d r₀ k b :=
        max_le (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r₀) hd, exc_nonneg sup d r₀ k b])
          (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r₀) hd])
      have hsq := pow_le_pow_left₀ (le_max_left _ _) hbd 2
      have hsingle : (exc sup d r₀ k b) ^ 2 ≤
          ∑ j ∈ range (K + 1), if gSeq r₀ j ≤ min (b - a) r_max then (exc sup d r₀ j b) ^ 2 else 0 := by
        have := single_le_sum (f := fun j => if gSeq r₀ j ≤ min (b - a) r_max then (exc sup d r₀ j b) ^ 2 else 0)
          (fun j _ => by split_ifs; exact sq_nonneg _; exact le_rfl) hk_mem
        simpa [hk_le_min] using this
      nlinarith [sq_nonneg ((1 + (r₀ : ℝ) * d) - exc sup d r₀ k b)]

/-- Pointwise bound on `(qState a - qState b)_+^2` via `min (qState a) |sup ∩ (a, b]|`,
enforcing `gSeq r₀ k ≤ a` in all excess terms (zero boundary clipping). -/
lemma qState_drop_sq_le {sup : ℕ → Bool} {d : ℝ} (hd : 0 ≤ d)
    {r₀ r_max K a b : ℕ} (hr0 : 16 ≤ r₀) (hK : r_max < gSeq r₀ (K + 1)) (hab : a ≤ b)
    (hgap : ∀ r : ℕ, r_max ≤ r → r ≤ a →
      d * (r : ℝ) ≤ (((Ioc (a - r) a).filter (fun i => sup i = true)).card : ℝ)) :
    let cnt : ℝ := (((Ioc a b).filter (fun i => sup i = true)).card : ℝ)
    (max 0 (qState sup d a - qState sup d b)) ^ 2 ≤
      2 * (1 + (r₀ : ℝ) * d) ^ 2 +
      2 * (∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min a (min (b - a) r_max) then (exc sup d r₀ k a) ^ 2 else 0) +
      cnt ^ 2 * ∑ k ∈ range (K + 1),
        if min (b - a) r_max < gSeq r₀ k ∧ gSeq r₀ k ≤ min a r_max ∧ 0 < exc sup d r₀ k a then (1 : ℝ) else 0 := by
  intro cnt
  have hdrop : max 0 (qState sup d a - qState sup d b) ≤ min (qState sup d a) cnt := by
    apply max_le
    · exact le_min (qState_nonneg sup hd a) (Nat.cast_nonneg _)
    · exact qState_drop_le sup hd hab
  have hsum1_nn : 0 ≤ ∑ k ∈ range (K + 1),
      if gSeq r₀ k ≤ min a (min (b - a) r_max) then (exc sup d r₀ k a) ^ 2 else 0 :=
    sum_nonneg fun k _ => by split_ifs; exact sq_nonneg _; exact le_rfl
  have hsum2_nn : 0 ≤ ∑ k ∈ range (K + 1),
      if min (b - a) r_max < gSeq r₀ k ∧ gSeq r₀ k ≤ min a r_max ∧ 0 < exc sup d r₀ k a then (1 : ℝ) else 0 :=
    sum_nonneg fun k _ => by split_ifs <;> norm_num
  by_cases hbig : ∃ k ∈ range (K + 1), min (b - a) r_max < gSeq r₀ k ∧ gSeq r₀ k ≤ min a r_max ∧ 0 < exc sup d r₀ k a
  · obtain ⟨k, hk_mem, hk_gt, hk_le_rm, hk_pos⟩ := hbig
    have hone : (1 : ℝ) ≤ ∑ j ∈ range (K + 1),
        if min (b - a) r_max < gSeq r₀ j ∧ gSeq r₀ j ≤ min a r_max ∧ 0 < exc sup d r₀ j a then (1 : ℝ) else 0 := by
      have := single_le_sum (f := fun j => if min (b - a) r_max < gSeq r₀ j ∧ gSeq r₀ j ≤ min a r_max ∧ 0 < exc sup d r₀ j a then (1 : ℝ) else 0)
        (fun j _ => by split_ifs <;> norm_num) hk_mem
      simpa [hk_gt, hk_le_rm, hk_pos] using this
    have hsq : (max 0 (qState sup d a - qState sup d b)) ^ 2 ≤ cnt ^ 2 :=
      pow_le_pow_left₀ (le_max_left _ _) (hdrop.trans (min_le_right _ _)) 2
    nlinarith [sq_nonneg (1 + (r₀ : ℝ) * d), sq_nonneg cnt]
  · push Not at hbig
    have hqa := qState_sub_sq_le hd hr0 hK (Nat.zero_le a) hgap
    simp only [qState, sub_zero, Nat.sub_zero, max_eq_right (qState_nonneg sup hd a)] at hqa
    have hsum_le :
        (∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min a r_max then (exc sup d r₀ k a) ^ 2 else 0) ≤
        (∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min a (min (b - a) r_max) then (exc sup d r₀ k a) ^ 2 else 0) := by
      refine sum_le_sum fun k hk => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · have hgt : min (b - a) r_max < gSeq r₀ k := by omega
        have hle0 := hbig k hk hgt h1
        have h0 : exc sup d r₀ k a = 0 := le_antisymm hle0 (exc_nonneg ..)
        rw [h0]; norm_num
      · exact sq_nonneg _
      · exact le_rfl
    have hsq : (max 0 (qState sup d a - qState sup d b)) ^ 2 ≤ (qState sup d a) ^ 2 :=
      pow_le_pow_left₀ (le_max_left _ _) (hdrop.trans (min_le_left _ _)) 2
    nlinarith [sq_nonneg cnt]

/-- Full-window `L²` discrepancy of `sup` at scale `m` on `Icc m N` (zero boundary clipping). -/
def errSq (sup : ℕ → Bool) (μ : ℝ) (N m : ℕ) : ℝ :=
  ∑ x ∈ Icc m N, ((((Ioc (x - m) x).filter (fun i => sup i = true)).card : ℝ) - μ * (m : ℝ)) ^ 2

lemma errSq_nonneg (sup : ℕ → Bool) (μ : ℝ) (N m : ℕ) : 0 ≤ errSq sup μ N m :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma errSq_mono_N {sup : ℕ → Bool} {μ : ℝ} {N₁ N₂ m : ℕ} (h : N₁ ≤ N₂) :
    errSq sup μ N₁ m ≤ errSq sup μ N₂ m :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h) fun _ _ _ => sq_nonneg _

/-- Linear-in-`errSq` bound on `∑ t ∈ Icc 1 T, ∑ k, (exc k t)^2` (with `gSeq r₀ k ≤ min t B`). -/
lemma sum_exc_sq_le_err {sup : ℕ → Bool} {d μ : ℝ} {T W r₀ K B : ℕ}
    (hr0 : 16 ≤ r₀) (hd : 0 < d) (hgap_rate : (9 / 8 : ℝ) * d < μ) (hTW : T ≤ W) :
    let γ := μ / (μ - (9 / 8 : ℝ) * d)
    (∑ t ∈ Icc 1 T, ∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min t B then (exc sup d r₀ k t) ^ 2 else 0) ≤
      γ ^ 2 * ∑ k ∈ range (K + 1), if gSeq r₀ k ≤ B then errSq sup μ W (gSeq r₀ k) else 0 := by
  intro γ
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun k _ => ?_
  split_ifs with hkB
  · have hsub : (Icc 1 T).filter (fun t => gSeq r₀ k ≤ min t B) ⊆ Icc (gSeq r₀ k) W := by
      intro t ht; simp only [mem_filter, mem_Icc] at ht ⊢; omega
    calc
      (∑ t ∈ Icc 1 T, if gSeq r₀ k ≤ min t B then (exc sup d r₀ k t) ^ 2 else 0)
        = ∑ t ∈ (Icc 1 T).filter (fun t => gSeq r₀ k ≤ min t B), (exc sup d r₀ k t) ^ 2 := by
            rw [sum_filter]
      _ ≤ ∑ t ∈ (Icc 1 T).filter (fun t => gSeq r₀ k ≤ min t B),
          γ ^ 2 * ((((Ioc (t - gSeq r₀ k) t).filter (fun i => sup i = true)).card : ℝ) - μ * (gSeq r₀ k : ℝ)) ^ 2 := by
            refine sum_le_sum fun t _ => ?_
            have h1 := (exc_le_err (sup := sup) (k := k) (x := t) hr0 hd hgap_rate).1
            have hsq := pow_le_pow_left₀ (exc_nonneg ..) h1 2
            rwa [mul_pow, sq_abs] at hsq
      _ = γ ^ 2 * ∑ t ∈ (Icc 1 T).filter (fun t => gSeq r₀ k ≤ min t B),
          ((((Ioc (t - gSeq r₀ k) t).filter (fun i => sup i = true)).card : ℝ) - μ * (gSeq r₀ k : ℝ)) ^ 2 :=
            (mul_sum _ _ _).symm
      _ ≤ γ ^ 2 * errSq sup μ W (gSeq r₀ k) :=
            mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _) (sq_nonneg _)
  · rw [mul_zero]
    refine le_of_eq (sum_eq_zero fun t _ => ?_)
    split_ifs with h1
    · exact False.elim (hkB (le_trans h1 (min_le_right t B)))
    · rfl

/-- Tight linear-in-`errSq` bound retaining `(9/8)*d / (μ - (9/8)*d)`. -/
lemma sum_exc_sq_le_err_tight {sup : ℕ → Bool} {d μ : ℝ} {T W r₀ K B : ℕ}
    (hr0 : 16 ≤ r₀) (hd : 0 < d) (hgap_rate : (9 / 8 : ℝ) * d < μ) (hTW : T ≤ W) :
    let γt := (9 / 8 : ℝ) * d / (μ - (9 / 8 : ℝ) * d)
    (∑ t ∈ Icc 1 T, ∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min t B then (exc sup d r₀ k t) ^ 2 else 0) ≤
      γt ^ 2 * ∑ k ∈ range (K + 1), if gSeq r₀ k ≤ B then errSq sup μ W (gSeq r₀ k) else 0 := by
  intro γt
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun k _ => ?_
  split_ifs with hkB
  · have hsub : (Icc 1 T).filter (fun t => gSeq r₀ k ≤ min t B) ⊆ Icc (gSeq r₀ k) W := by
      intro t ht; simp only [mem_filter, mem_Icc] at ht ⊢; omega
    calc
      (∑ t ∈ Icc 1 T, if gSeq r₀ k ≤ min t B then (exc sup d r₀ k t) ^ 2 else 0)
        = ∑ t ∈ (Icc 1 T).filter (fun t => gSeq r₀ k ≤ min t B), (exc sup d r₀ k t) ^ 2 := by
            rw [sum_filter]
      _ ≤ ∑ t ∈ (Icc 1 T).filter (fun t => gSeq r₀ k ≤ min t B),
          γt ^ 2 * ((((Ioc (t - gSeq r₀ k) t).filter (fun i => sup i = true)).card : ℝ) - μ * (gSeq r₀ k : ℝ)) ^ 2 := by
            refine sum_le_sum fun t _ => ?_
            have h1 := exc_le_err_tight (sup := sup) (k := k) (x := t) hr0 hd hgap_rate
            have hsq := pow_le_pow_left₀ (exc_nonneg ..) h1 2
            rwa [mul_pow, sq_abs] at hsq
      _ = γt ^ 2 * ∑ t ∈ (Icc 1 T).filter (fun t => gSeq r₀ k ≤ min t B),
          ((((Ioc (t - gSeq r₀ k) t).filter (fun i => sup i = true)).card : ℝ) - μ * (gSeq r₀ k : ℝ)) ^ 2 :=
            (mul_sum _ _ _).symm
      _ ≤ γt ^ 2 * errSq sup μ W (gSeq r₀ k) :=
            mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _) (sq_nonneg _)
  · rw [mul_zero]
    refine le_of_eq (sum_eq_zero fun t _ => ?_)
    split_ifs with h1
    · exact False.elim (hkB (le_trans h1 (min_le_right t B)))
    · rfl

/-- Markov indicator bound linear in `errSq`. -/
lemma sum_exc_pos_le_err {sup : ℕ → Bool} {d μ : ℝ} {W r₀ k : ℕ}
    (hr0 : 16 ≤ r₀) (hd : 0 < d) (hgap_rate : (9 / 8 : ℝ) * d < μ) :
    (∑ t ∈ Icc (gSeq r₀ k) W, if 0 < exc sup d r₀ k t then (1 : ℝ) else 0) ≤
      errSq sup μ W (gSeq r₀ k) / ((μ - (9 / 8 : ℝ) * d) ^ 2 * (gSeq r₀ k : ℝ) ^ 2) := by
  have hdiff_pos : 0 < μ - (9 / 8 : ℝ) * d := sub_pos.mpr hgap_rate
  have hrk_pos : (0 : ℝ) < (gSeq r₀ k : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 16) (le_trans hr0 (gSeq_ge_r0 k))
  have hden_pos : 0 < (μ - (9 / 8 : ℝ) * d) ^ 2 * (gSeq r₀ k : ℝ) ^ 2 := by positivity
  rw [le_div_iff₀ hden_pos]
  calc
    (∑ t ∈ Icc (gSeq r₀ k) W, if 0 < exc sup d r₀ k t then (1 : ℝ) else 0) *
        ((μ - (9 / 8 : ℝ) * d) ^ 2 * (gSeq r₀ k : ℝ) ^ 2)
      = ∑ t ∈ Icc (gSeq r₀ k) W,
        (if 0 < exc sup d r₀ k t then (1 : ℝ) else 0) * ((μ - (9 / 8 : ℝ) * d) * (gSeq r₀ k : ℝ)) ^ 2 := by
          rw [sum_mul]; refine sum_congr rfl fun t _ => by ring
    _ ≤ errSq sup μ W (gSeq r₀ k) := by
        unfold errSq
        refine sum_le_sum fun t _ => ?_
        split_ifs with hpos
        · rw [one_mul]
          have hle := (exc_le_err (sup := sup) (k := k) (x := t) hr0 hd hgap_rate).2 hpos
          have hsq := pow_le_pow_left₀ (by positivity) hle 2
          rwa [sq_abs] at hsq
        · rw [zero_mul]; exact sq_nonneg _

/-- Linear-in-`errSq` initial-sum `L²` bound on `∑_{t ∈ Icc 1 T} (qState sup d t)^2` (for any `T ≤ W`). -/
theorem qState_prefix_l2_le_err {sup : ℕ → Bool} {d μ : ℝ} {T W r₀ r_max K : ℕ}
    (hd : 0 < d) (hgap_rate : (9 / 8 : ℝ) * d < μ)
    (hr0 : 16 ≤ r₀) (hTW : T ≤ W) (hK : r_max < gSeq r₀ (K + 1))
    (hgap : ∀ u r : ℕ, r_max ≤ r → r ≤ u → u ≤ T →
      d * (r : ℝ) ≤ (((Ioc (u - r) u).filter (fun i => sup i = true)).card : ℝ)) :
    let γ := μ / (μ - (9 / 8 : ℝ) * d)
    (∑ t ∈ Icc 1 T, (qState sup d t) ^ 2) ≤
      2 * (T : ℝ) * (1 + (r₀ : ℝ) * d) ^ 2 +
      2 * γ ^ 2 * ∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min T r_max then errSq sup μ W (gSeq r₀ k) else 0 := by
  intro γ
  have hpt : ∀ t ∈ Icc 1 T, (qState sup d t) ^ 2 ≤
      2 * (1 + (r₀ : ℝ) * d) ^ 2 +
      2 * ∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min t (min T r_max) then (exc sup d r₀ k t) ^ 2 else 0 := by
    intro t ht
    have htT : t ≤ T := (mem_Icc.mp ht).2
    have h1 := qState_sub_sq_le (sup := sup) hd.le hr0 hK (Nat.zero_le t)
      (fun r hr hrt => hgap t r hr hrt htT)
    simp only [qState, sub_zero, Nat.sub_zero, max_eq_right (qState_nonneg sup hd.le t)] at h1
    have hmin : min t (min T r_max) = min t r_max := by omega
    rwa [hmin]
  calc
    (∑ t ∈ Icc 1 T, (qState sup d t) ^ 2)
      ≤ ∑ t ∈ Icc 1 T, (2 * (1 + (r₀ : ℝ) * d) ^ 2 +
          2 * ∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min t (min T r_max) then (exc sup d r₀ k t) ^ 2 else 0) :=
            sum_le_sum hpt
    _ = (∑ _t ∈ Icc 1 T, 2 * (1 + (r₀ : ℝ) * d) ^ 2) +
        2 * ∑ t ∈ Icc 1 T, ∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min t (min T r_max) then (exc sup d r₀ k t) ^ 2 else 0 := by
          rw [sum_add_distrib]; congr 1; rw [← mul_sum]
    _ ≤ 2 * (T : ℝ) * (1 + (r₀ : ℝ) * d) ^ 2 +
        2 * (γ ^ 2 * ∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min T r_max then errSq sup μ W (gSeq r₀ k) else 0) := by
          have hcard : (Icc 1 T).card = T := by rw [Nat.card_Icc]; omega
          rw [sum_const, hcard, nsmul_eq_mul]
          have hsum := sum_exc_sq_le_err (sup := sup) (K := K) (B := min T r_max) hr0 hd hgap_rate hTW
          dsimp only at hsum
          linarith
    _ = _ := by ring

/-- Tight linear-in-`errSq` initial-sum `L²` bound retaining `((9/8)*d / (μ - (9/8)*d))^2`. -/
theorem qState_prefix_l2_le_err_tight {sup : ℕ → Bool} {d μ : ℝ} {T W r₀ r_max K : ℕ}
    (hd : 0 < d) (hgap_rate : (9 / 8 : ℝ) * d < μ)
    (hr0 : 16 ≤ r₀) (hTW : T ≤ W) (hK : r_max < gSeq r₀ (K + 1))
    (hgap : ∀ u r : ℕ, r_max ≤ r → r ≤ u → u ≤ T →
      d * (r : ℝ) ≤ (((Ioc (u - r) u).filter (fun i => sup i = true)).card : ℝ)) :
    let γt := (9 / 8 : ℝ) * d / (μ - (9 / 8 : ℝ) * d)
    (∑ t ∈ Icc 1 T, (qState sup d t) ^ 2) ≤
      2 * (T : ℝ) * (1 + (r₀ : ℝ) * d) ^ 2 +
      2 * γt ^ 2 * ∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min T r_max then errSq sup μ W (gSeq r₀ k) else 0 := by
  intro γt
  have hpt : ∀ t ∈ Icc 1 T, (qState sup d t) ^ 2 ≤
      2 * (1 + (r₀ : ℝ) * d) ^ 2 +
      2 * ∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min t (min T r_max) then (exc sup d r₀ k t) ^ 2 else 0 := by
    intro t ht
    have htT : t ≤ T := (mem_Icc.mp ht).2
    have h1 := qState_sub_sq_le (sup := sup) hd.le hr0 hK (Nat.zero_le t)
      (fun r hr hrt => hgap t r hr hrt htT)
    simp only [qState, sub_zero, Nat.sub_zero, max_eq_right (qState_nonneg sup hd.le t)] at h1
    have hmin : min t (min T r_max) = min t r_max := by omega
    rwa [hmin]
  calc
    (∑ t ∈ Icc 1 T, (qState sup d t) ^ 2)
      ≤ ∑ t ∈ Icc 1 T, (2 * (1 + (r₀ : ℝ) * d) ^ 2 +
          2 * ∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min t (min T r_max) then (exc sup d r₀ k t) ^ 2 else 0) :=
            sum_le_sum hpt
    _ = (∑ _t ∈ Icc 1 T, 2 * (1 + (r₀ : ℝ) * d) ^ 2) +
        2 * ∑ t ∈ Icc 1 T, ∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min t (min T r_max) then (exc sup d r₀ k t) ^ 2 else 0 := by
          rw [sum_add_distrib]; congr 1; rw [← mul_sum]
    _ ≤ 2 * (T : ℝ) * (1 + (r₀ : ℝ) * d) ^ 2 +
        2 * (γt ^ 2 * ∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min T r_max then errSq sup μ W (gSeq r₀ k) else 0) := by
          have hcard : (Icc 1 T).card = T := by rw [Nat.card_Icc]; omega
          rw [sum_const, hcard, nsmul_eq_mul]
          have hsum := sum_exc_sq_le_err_tight (sup := sup) (K := K) (B := min T r_max) hr0 hd hgap_rate hTW
          dsimp only at hsum
          linarith
    _ = _ := by ring

/-- Linear-in-`errSq` interior window `L²` bound on `∑_{x ∈ Icc h W} (qState x - qState (x - h))^2`. -/
theorem qState_window_l2_le_err {sup : ℕ → Bool} {d μ : ℝ} {W r₀ r_max K h : ℕ}
    (hd : 0 < d) (hgap_rate : (9 / 8 : ℝ) * d < μ)
    (hr0 : 16 ≤ r₀) (hh1 : 1 ≤ h) (hhW : h ≤ W) (hK : r_max < gSeq r₀ (K + 1))
    (hgap : ∀ u r : ℕ, r_max ≤ r → r ≤ u → u ≤ W →
      d * (r : ℝ) ≤ (((Ioc (u - r) u).filter (fun i => sup i = true)).card : ℝ)) :
    let γ := μ / (μ - (9 / 8 : ℝ) * d)
    (∑ x ∈ Icc h W, (qState sup d x - qState sup d (x - h)) ^ 2) ≤
      4 * (W : ℝ) * (1 + (r₀ : ℝ) * d) ^ 2 +
      4 * γ ^ 2 * (∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min h r_max then errSq sup μ W (gSeq r₀ k) else 0) +
      (if h ≤ r_max then
        2 * errSq sup μ W h +
        2 * γ ^ 2 * (h : ℝ) ^ 2 * ∑ k ∈ range (K + 1),
          if h < gSeq r₀ k ∧ gSeq r₀ k ≤ r_max then
            errSq sup μ W (gSeq r₀ k) / (gSeq r₀ k : ℝ) ^ 2
          else 0
      else 0) := by
  intro γ
  have hdiff_pos : 0 < μ - (9 / 8 : ℝ) * d := sub_pos.mpr hgap_rate
  have hμ_pos : 0 < μ := by linarith
  have hsplit : ∀ x ∈ Icc h W,
      (qState sup d x - qState sup d (x - h)) ^ 2 =
      (max 0 (qState sup d x - qState sup d (x - h))) ^ 2 +
      (max 0 (qState sup d (x - h) - qState sup d x)) ^ 2 := by
    intro x _
    by_cases hle : qState sup d (x - h) ≤ qState sup d x
    · rw [max_eq_right (sub_nonneg.mpr hle), max_eq_left (sub_nonpos.mpr hle)]; ring
    · push Not at hle
      rw [max_eq_left (sub_nonpos.mpr hle.le), max_eq_right (sub_nonneg.mpr hle.le)]; ring
  rw [sum_congr rfl hsplit, sum_add_distrib]
  -- Part 1: upward increments
  have hpart1 :
      (∑ x ∈ Icc h W, (max 0 (qState sup d x - qState sup d (x - h))) ^ 2) ≤
      2 * (W : ℝ) * (1 + (r₀ : ℝ) * d) ^ 2 +
      2 * γ ^ 2 * (∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min h r_max then errSq sup μ W (gSeq r₀ k) else 0) := by
    have hpt1 : ∀ x ∈ Icc h W,
        (max 0 (qState sup d x - qState sup d (x - h))) ^ 2 ≤
        2 * (1 + (r₀ : ℝ) * d) ^ 2 +
        2 * ∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min x (min h r_max) then (exc sup d r₀ k x) ^ 2 else 0 := by
      intro x hx
      have hx1 : h ≤ x := (mem_Icc.mp hx).1
      have hx2 : x ≤ W := (mem_Icc.mp hx).2
      have h1 := qState_sub_sq_le (sup := sup) hd.le hr0 hK (Nat.sub_le x h)
        (fun r hr hrx => hgap x r hr hrx hx2)
      rw [Nat.sub_sub_self hx1] at h1
      have hmin : min x (min h r_max) = min h r_max := by omega
      rwa [hmin]
    have hsubW : Icc h W ⊆ Icc 1 W := Icc_subset_Icc hh1 le_rfl
    calc
      (∑ x ∈ Icc h W, (max 0 (qState sup d x - qState sup d (x - h))) ^ 2)
        ≤ ∑ x ∈ Icc 1 W, (2 * (1 + (r₀ : ℝ) * d) ^ 2 +
            2 * ∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min x (min h r_max) then (exc sup d r₀ k x) ^ 2 else 0) :=
              (sum_le_sum hpt1).trans (sum_le_sum_of_subset_of_nonneg hsubW fun _ _ _ => add_nonneg (by positivity)
                  (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => by split_ifs; exact sq_nonneg _; exact le_rfl)))
      _ = (∑ _x ∈ Icc 1 W, 2 * (1 + (r₀ : ℝ) * d) ^ 2) +
          2 * ∑ x ∈ Icc 1 W, ∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min x (min h r_max) then (exc sup d r₀ k x) ^ 2 else 0 := by
            rw [sum_add_distrib]; congr 1; rw [← mul_sum]
      _ ≤ 2 * (W : ℝ) * (1 + (r₀ : ℝ) * d) ^ 2 +
          2 * (γ ^ 2 * ∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min h r_max then errSq sup μ W (gSeq r₀ k) else 0) := by
            have hcard : (Icc 1 W).card = W := by rw [Nat.card_Icc]; omega
            rw [sum_const, hcard, nsmul_eq_mul]
            have hsum := sum_exc_sq_le_err (sup := sup) (T := W) (W := W) (K := K) (B := min h r_max) hr0 hd hgap_rate le_rfl
            dsimp only at hsum
            linarith
      _ = _ := by ring
  -- Part 2: downward drops
  have hpart2 :
      (∑ x ∈ Icc h W, (max 0 (qState sup d (x - h) - qState sup d x)) ^ 2) ≤
      2 * (W : ℝ) * (1 + (r₀ : ℝ) * d) ^ 2 +
      2 * γ ^ 2 * (∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min h r_max then errSq sup μ W (gSeq r₀ k) else 0) +
      (if h ≤ r_max then
        2 * errSq sup μ W h +
        2 * γ ^ 2 * (h : ℝ) ^ 2 * ∑ k ∈ range (K + 1),
          if h < gSeq r₀ k ∧ gSeq r₀ k ≤ r_max then
            errSq sup μ W (gSeq r₀ k) / (gSeq r₀ k : ℝ) ^ 2
          else 0
      else 0) := by
    have hpt2 : ∀ x ∈ Icc h W,
        (max 0 (qState sup d (x - h) - qState sup d x)) ^ 2 ≤
        2 * (1 + (r₀ : ℝ) * d) ^ 2 +
        2 * (∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min (x - h) (min h r_max) then (exc sup d r₀ k (x - h)) ^ 2 else 0) +
        (if h ≤ r_max then
          2 * ((((Ioc (x - h) x).filter (fun i => sup i = true)).card : ℝ) - μ * (h : ℝ)) ^ 2 +
          2 * (μ * (h : ℝ)) ^ 2 * ∑ k ∈ range (K + 1),
            if h < gSeq r₀ k ∧ gSeq r₀ k ≤ min (x - h) r_max ∧ 0 < exc sup d r₀ k (x - h) then (1 : ℝ) else 0
        else 0) := by
      intro x hx
      have hx1 : h ≤ x := (mem_Icc.mp hx).1
      have hx2 : x ≤ W := (mem_Icc.mp hx).2
      have hdrop := qState_drop_sq_le (sup := sup) hd.le hr0 hK (Nat.sub_le x h)
        (fun r hr hra => hgap (x - h) r hr hra (by omega))
      rw [Nat.sub_sub_self hx1] at hdrop
      dsimp only at hdrop
      by_cases hrm : h ≤ r_max
      · simp only [hrm, ↓reduceIte]
        rw [min_eq_left hrm] at hdrop
        set cnt : ℝ := (((Ioc (x - h) x).filter (fun i => sup i = true)).card : ℝ)
        have hcnt_sq : cnt ^ 2 ≤ 2 * (cnt - μ * (h : ℝ)) ^ 2 + 2 * (μ * (h : ℝ)) ^ 2 := by
          nlinarith [sq_nonneg (cnt - 2 * μ * (h : ℝ))]
        by_cases hbig : ∃ k ∈ range (K + 1), h < gSeq r₀ k ∧ gSeq r₀ k ≤ min (x - h) r_max ∧ 0 < exc sup d r₀ k (x - h)
        · obtain ⟨k, hk_mem, hk_gt, hk_le, hk_pos⟩ := hbig
          have hone : (1 : ℝ) ≤ ∑ j ∈ range (K + 1),
              if h < gSeq r₀ j ∧ gSeq r₀ j ≤ min (x - h) r_max ∧ 0 < exc sup d r₀ j (x - h) then (1 : ℝ) else 0 := by
            have := single_le_sum (f := fun j => if h < gSeq r₀ j ∧ gSeq r₀ j ≤ min (x - h) r_max ∧ 0 < exc sup d r₀ j (x - h) then (1 : ℝ) else 0)
              (fun j _ => by split_ifs <;> norm_num) hk_mem
            simpa [hk_gt, hk_le, hk_pos] using this
          have hsq : (max 0 (qState sup d (x - h) - qState sup d x)) ^ 2 ≤ cnt ^ 2 := by
            have hd' : max 0 (qState sup d (x - h) - qState sup d x) ≤ cnt :=
              max_le (Nat.cast_nonneg _) ((qState_drop_le sup hd.le (Nat.sub_le x h)).trans (min_le_right _ _))
            exact pow_le_pow_left₀ (le_max_left _ _) hd' 2
          have hsum_nn : 0 ≤ ∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min (x - h) (min h r_max) then (exc sup d r₀ k (x - h)) ^ 2 else 0 :=
            sum_nonneg fun _ _ => by split_ifs; exact sq_nonneg _; exact le_rfl
          nlinarith [sq_nonneg (1 + (r₀ : ℝ) * d), sq_nonneg (μ * (h : ℝ))]
        · push Not at hbig
          have hzero : (∑ j ∈ range (K + 1),
              if h < gSeq r₀ j ∧ gSeq r₀ j ≤ min (x - h) r_max ∧ 0 < exc sup d r₀ j (x - h) then (1 : ℝ) else 0) = 0 := by
            refine sum_eq_zero fun j hj => ?_
            split_ifs with hc
            · exfalso; linarith [hbig j hj hc.1 hc.2.1]
            · rfl
          rw [hzero, mul_zero, add_zero] at hdrop
          rw [min_eq_left hrm]
          nlinarith [sq_nonneg (cnt - μ * (h : ℝ)), sq_nonneg (μ * (h : ℝ)), hzero]
      · simp only [hrm, ↓reduceIte, add_zero]
        have hmin : min h r_max = r_max := min_eq_right (Nat.le_of_not_le hrm)
        rw [hmin] at hdrop ⊢
        have hzero : (∑ j ∈ range (K + 1),
            if r_max < gSeq r₀ j ∧ gSeq r₀ j ≤ min (x - h) r_max ∧ 0 < exc sup d r₀ j (x - h) then (1 : ℝ) else 0) = 0 := by
          refine sum_eq_zero fun j _ => ?_
          split_ifs with hc
          · omega
          · rfl
        rwa [hzero, mul_zero, add_zero] at hdrop
    have hsplit_h :
        (∑ x ∈ Icc h W, (max 0 (qState sup d (x - h) - qState sup d x)) ^ 2) =
        ∑ x ∈ Icc (h + 1) W, (max 0 (qState sup d (x - h) - qState sup d x)) ^ 2 := by
      have hIcc : Icc h W = insert h (Icc (h + 1) W) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp)]
      have h0 : max 0 (qState sup d (h - h) - qState sup d h) = 0 := by
        rw [Nat.sub_self, qState, zero_sub]
        exact max_eq_left (neg_nonpos.mpr (qState_nonneg sup hd.le h))
      rw [h0]; ring
    rw [hsplit_h]
    have hsum_step :
        (∑ x ∈ Icc (h + 1) W, (max 0 (qState sup d (x - h) - qState sup d x)) ^ 2) ≤
        (∑ _x ∈ Icc (h + 1) W, 2 * (1 + (r₀ : ℝ) * d) ^ 2) +
        2 * (∑ x ∈ Icc (h + 1) W, ∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min (x - h) (min h r_max) then (exc sup d r₀ k (x - h)) ^ 2 else 0) +
        (if h ≤ r_max then
          2 * (∑ x ∈ Icc (h + 1) W, ((((Ioc (x - h) x).filter (fun i => sup i = true)).card : ℝ) - μ * (h : ℝ)) ^ 2) +
          2 * (μ * (h : ℝ)) ^ 2 * (∑ x ∈ Icc (h + 1) W, ∑ k ∈ range (K + 1),
            if h < gSeq r₀ k ∧ gSeq r₀ k ≤ min (x - h) r_max ∧ 0 < exc sup d r₀ k (x - h) then (1 : ℝ) else 0)
        else 0) := by
      calc
        _ ≤ ∑ x ∈ Icc (h + 1) W, (2 * (1 + (r₀ : ℝ) * d) ^ 2 +
            2 * (∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min (x - h) (min h r_max) then (exc sup d r₀ k (x - h)) ^ 2 else 0) +
            (if h ≤ r_max then
              2 * ((((Ioc (x - h) x).filter (fun i => sup i = true)).card : ℝ) - μ * (h : ℝ)) ^ 2 +
              2 * (μ * (h : ℝ)) ^ 2 * ∑ k ∈ range (K + 1),
                if h < gSeq r₀ k ∧ gSeq r₀ k ≤ min (x - h) r_max ∧ 0 < exc sup d r₀ k (x - h) then (1 : ℝ) else 0
            else 0)) := sum_le_sum fun x hx => hpt2 x (mem_Icc.mpr ⟨by have := (mem_Icc.mp hx).1; omega, (mem_Icc.mp hx).2⟩)
        _ = _ := by
            rw [sum_add_distrib, sum_add_distrib]
            congr 1
            · congr 1; rw [← mul_sum]
            · split_ifs
              · rw [sum_add_distrib, ← mul_sum, ← mul_sum]
              · simp
    have hA : (∑ _x ∈ Icc (h + 1) W, 2 * (1 + (r₀ : ℝ) * d) ^ 2) ≤ 2 * (W : ℝ) * (1 + (r₀ : ℝ) * d) ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
      have hc : ((Icc (h + 1) W).card : ℝ) ≤ (W : ℝ) := by
        exact_mod_cast (by rw [Nat.card_Icc]; omega : (Icc (h + 1) W).card ≤ W)
      nlinarith [sq_nonneg (1 + (r₀ : ℝ) * d)]
    have hB :
        (∑ x ∈ Icc (h + 1) W, ∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min (x - h) (min h r_max) then (exc sup d r₀ k (x - h)) ^ 2 else 0) ≤
        γ ^ 2 * (∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min h r_max then errSq sup μ W (gSeq r₀ k) else 0) := by
      have hshift :
          (∑ x ∈ Icc (h + 1) W, ∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min (x - h) (min h r_max) then (exc sup d r₀ k (x - h)) ^ 2 else 0) =
          ∑ t ∈ Icc 1 (W - h), ∑ k ∈ range (K + 1), if gSeq r₀ k ≤ min t (min h r_max) then (exc sup d r₀ k t) ^ 2 else 0 := by
        refine sum_bij (fun x _ => x - h) ?_ ?_ ?_ ?_
        · intro x hx; simp only [mem_Icc] at hx ⊢; omega
        · intro x₁ hx₁ x₂ hx₂ heq; simp only [mem_Icc] at hx₁ hx₂; omega
        · intro t ht; simp only [mem_Icc] at ht
          exact ⟨t + h, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro x _; rfl
      rw [hshift]
      exact sum_exc_sq_le_err (sup := sup) (K := K) (B := min h r_max) hr0 hd hgap_rate (Nat.sub_le W h)
    have hC :
        (if h ≤ r_max then
          2 * (∑ x ∈ Icc (h + 1) W, ((((Ioc (x - h) x).filter (fun i => sup i = true)).card : ℝ) - μ * (h : ℝ)) ^ 2) +
          2 * (μ * (h : ℝ)) ^ 2 * (∑ x ∈ Icc (h + 1) W, ∑ k ∈ range (K + 1),
            if h < gSeq r₀ k ∧ gSeq r₀ k ≤ min (x - h) r_max ∧ 0 < exc sup d r₀ k (x - h) then (1 : ℝ) else 0)
        else 0) ≤
        (if h ≤ r_max then
          2 * errSq sup μ W h +
          2 * γ ^ 2 * (h : ℝ) ^ 2 * ∑ k ∈ range (K + 1),
            if h < gSeq r₀ k ∧ gSeq r₀ k ≤ r_max then
              errSq sup μ W (gSeq r₀ k) / (gSeq r₀ k : ℝ) ^ 2
            else 0
        else 0) := by
      split_ifs with hrm
      · have hC1 :
            (∑ x ∈ Icc (h + 1) W, ((((Ioc (x - h) x).filter (fun i => sup i = true)).card : ℝ) - μ * (h : ℝ)) ^ 2) ≤
            errSq sup μ W h :=
          sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by omega) le_rfl) fun _ _ _ => sq_nonneg _
        have hC2 :
            2 * (μ * (h : ℝ)) ^ 2 * (∑ x ∈ Icc (h + 1) W, ∑ k ∈ range (K + 1),
              if h < gSeq r₀ k ∧ gSeq r₀ k ≤ min (x - h) r_max ∧ 0 < exc sup d r₀ k (x - h) then (1 : ℝ) else 0) ≤
            2 * γ ^ 2 * (h : ℝ) ^ 2 * ∑ k ∈ range (K + 1),
              if h < gSeq r₀ k ∧ gSeq r₀ k ≤ r_max then
                errSq sup μ W (gSeq r₀ k) / (gSeq r₀ k : ℝ) ^ 2
              else 0 := by
          rw [sum_comm, mul_sum, mul_sum]
          refine sum_le_sum fun k _ => ?_
          split_ifs with hk
          · have hsh :
                (∑ x ∈ Icc (h + 1) W,
                  if h < gSeq r₀ k ∧ gSeq r₀ k ≤ min (x - h) r_max ∧ 0 < exc sup d r₀ k (x - h) then (1 : ℝ) else 0) ≤
                ∑ t ∈ Icc (gSeq r₀ k) W, if 0 < exc sup d r₀ k t then (1 : ℝ) else 0 := by
              have h1 :
                  (∑ x ∈ Icc (h + 1) W,
                    if h < gSeq r₀ k ∧ gSeq r₀ k ≤ min (x - h) r_max ∧ 0 < exc sup d r₀ k (x - h) then (1 : ℝ) else 0) =
                  ∑ t ∈ Icc 1 (W - h), if gSeq r₀ k ≤ t ∧ 0 < exc sup d r₀ k t then (1 : ℝ) else 0 := by
                refine sum_bij (fun x _ => x - h) ?_ ?_ ?_ ?_
                · intro x hx; simp only [mem_Icc] at hx ⊢; omega
                · intro x₁ hx₁ x₂ hx₂ heq; simp only [mem_Icc] at hx₁ hx₂; omega
                · intro t ht; simp only [mem_Icc] at ht
                  exact ⟨t + h, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro x _
                  have hiff : (h < gSeq r₀ k ∧ gSeq r₀ k ≤ min (x - h) r_max ∧ 0 < exc sup d r₀ k (x - h)) ↔
                      (gSeq r₀ k ≤ x - h ∧ 0 < exc sup d r₀ k (x - h)) := by
                    constructor
                    · intro h'; exact ⟨le_trans h'.2.1 (min_le_left _ _), h'.2.2⟩
                    · intro h'; exact ⟨hk.1, le_min h'.1 hk.2, h'.2⟩
                  simp only [hiff]
              rw [h1]
              have hsub : (Icc 1 (W - h)).filter (fun t => gSeq r₀ k ≤ t) ⊆ Icc (gSeq r₀ k) W := by
                intro t ht; simp only [mem_filter, mem_Icc] at ht ⊢; omega
              calc
                (∑ t ∈ Icc 1 (W - h), if gSeq r₀ k ≤ t ∧ 0 < exc sup d r₀ k t then (1 : ℝ) else 0)
                  = ∑ t ∈ (Icc 1 (W - h)).filter (fun t => gSeq r₀ k ≤ t),
                      if 0 < exc sup d r₀ k t then (1 : ℝ) else 0 := by
                        rw [sum_filter]; refine sum_congr rfl fun t _ => by split_ifs <;> tauto
                _ ≤ ∑ t ∈ Icc (gSeq r₀ k) W, if 0 < exc sup d r₀ k t then (1 : ℝ) else 0 :=
                    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> norm_num
            have hm := hsh.trans (sum_exc_pos_le_err (sup := sup) (W := W) hr0 hd hgap_rate)
            have hstep := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * (μ * (h : ℝ)) ^ 2)
            refine hstep.trans_eq ?_
            dsimp only [γ]
            rw [div_pow, ← div_div]
            ring
          · rw [mul_zero]
            refine (mul_le_mul_of_nonneg_left (sum_eq_zero fun x _ => ?_).le
              (by positivity : 0 ≤ 2 * (μ * (h : ℝ)) ^ 2)).trans (by simp)
            split_ifs with hc
            · exact False.elim (hk ⟨hc.1, le_trans hc.2.1 (min_le_right _ _)⟩)
            · rfl
        linarith
      · exact le_rfl
    linarith
  linarith

/-- Collapse geometric sum of linearly bounded scale errors `f m ≤ A * m`. -/
lemma sum_gSeq_le_of_linear {f : ℕ → ℝ} {A : ℝ} {r₀ r_max K B : ℕ}
    (hr0 : 16 ≤ r₀) (hA : 0 ≤ A) (hB : B ≤ r_max)
    (hf : ∀ m : ℕ, 1 ≤ m → m ≤ r_max → f m ≤ A * (m : ℝ)) :
    (∑ k ∈ range (K + 1), if gSeq r₀ k ≤ B then f (gSeq r₀ k) else 0) ≤ 17 * A * (B : ℝ) := by
  rw [← sum_filter]
  set S := (range (K + 1)).filter (fun k => gSeq r₀ k ≤ B)
  by_cases hSne : S.Nonempty
  · let kmax := S.max' hSne
    have hkmax_le : gSeq r₀ kmax ≤ B := (mem_filter.mp (max'_mem S hSne)).2
    have hSsub : S ⊆ range (kmax + 1) := fun k hk => mem_range.mpr (Nat.lt_succ_of_le (le_max' S k hk))
    calc
      (∑ k ∈ S, f (gSeq r₀ k))
        ≤ ∑ k ∈ S, A * (gSeq r₀ k : ℝ) := by
          refine sum_le_sum fun k hk => hf _ (le_trans (by decide : 1 ≤ 16) (le_trans hr0 (gSeq_ge_r0 k)))
            (le_trans (mem_filter.mp hk).2 hB)
      _ = A * ∑ k ∈ S, (gSeq r₀ k : ℝ) := (mul_sum _ _ _).symm
      _ ≤ A * ∑ k ∈ range (kmax + 1), (gSeq r₀ k : ℝ) :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ => Nat.cast_nonneg _) hA
      _ ≤ A * (17 * (gSeq r₀ kmax : ℝ)) := mul_le_mul_of_nonneg_left (gSeq_sum_le hr0) hA
      _ ≤ A * (17 * (B : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hkmax_le) (by norm_num)) hA
      _ = 17 * A * (B : ℝ) := by ring
  · rw [not_nonempty_iff_eq_empty.mp hSne, sum_empty]; positivity

/-- Collapse inverse-square geometric sum of linearly bounded errors `f m ≤ A * m` for `gSeq r₀ k > h`. -/
lemma sum_gSeq_inv_sq_le_of_linear {f : ℕ → ℝ} {A : ℝ} {r₀ r_max K h : ℕ}
    (hr0 : 16 ≤ r₀) (hA : 0 ≤ A) (hh1 : 1 ≤ h)
    (hf : ∀ m : ℕ, 1 ≤ m → m ≤ r_max → f m ≤ A * (m : ℝ)) :
    (∑ k ∈ range (K + 1), if h < gSeq r₀ k ∧ gSeq r₀ k ≤ r_max then
      f (gSeq r₀ k) / (gSeq r₀ k : ℝ) ^ 2 else 0) ≤ 17 * A / (h : ℝ) := by
  rw [← sum_filter]
  set Tset := (range (K + 1)).filter (fun k => h < gSeq r₀ k ∧ gSeq r₀ k ≤ r_max)
  by_cases hTne : Tset.Nonempty
  · let kmin := Tset.min' hTne
    have hkmin_mem : kmin ∈ Tset := min'_mem Tset hTne
    have hkmin_gt : h < gSeq r₀ kmin := (mem_filter.mp hkmin_mem).2.1
    have hTsub : Tset ⊆ Ico kmin (K + 1) := fun k hk =>
      mem_Ico.mpr ⟨min'_le Tset k hk, mem_range.mp (mem_filter.mp hk).1⟩
    have hkmin_leK : kmin ≤ K + 1 := Nat.le_of_lt (mem_range.mp (mem_filter.mp hkmin_mem).1)
    calc
      (∑ k ∈ Tset, f (gSeq r₀ k) / (gSeq r₀ k : ℝ) ^ 2)
        ≤ ∑ k ∈ Tset, A * (1 / (gSeq r₀ k : ℝ)) := by
          refine sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ gSeq r₀ k := le_trans (by decide : 1 ≤ 16) (le_trans hr0 (gSeq_ge_r0 k))
          have hrk_pos : (0 : ℝ) < (gSeq r₀ k : ℝ) := by exact_mod_cast hk1
          have hfm := hf _ hk1 (mem_filter.mp hk).2.2
          calc
            f (gSeq r₀ k) / (gSeq r₀ k : ℝ) ^ 2
              ≤ (A * (gSeq r₀ k : ℝ)) / (gSeq r₀ k : ℝ) ^ 2 := div_le_div_of_nonneg_right hfm (sq_nonneg _)
            _ = A * (1 / (gSeq r₀ k : ℝ)) := by field_simp [hrk_pos.ne']
      _ = A * ∑ k ∈ Tset, (1 : ℝ) / (gSeq r₀ k : ℝ) := (mul_sum _ _ _).symm
      _ ≤ A * ∑ k ∈ Ico kmin (K + 1), (1 : ℝ) / (gSeq r₀ k : ℝ) :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg hTsub fun _ _ _ => by positivity) hA
      _ ≤ A * (17 / (gSeq r₀ kmin : ℝ)) := mul_le_mul_of_nonneg_left (gSeq_inv_sum_le hr0 hkmin_leK) hA
      _ ≤ A * (17 / (h : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hh1) (by exact_mod_cast hkmin_gt.le)) hA
      _ = 17 * A / (h : ℝ) := by ring
  · rw [not_nonempty_iff_eq_empty.mp hTne, sum_empty]; positivity

/-- Collapse inverse-square geometric sum over all `gSeq r₀ k ≤ r_max`. -/
lemma sum_gSeq_inv_sq_all_le_of_linear {f : ℕ → ℝ} {A : ℝ} {r₀ r_max K : ℕ}
    (hr0 : 16 ≤ r₀) (hA : 0 ≤ A)
    (hf : ∀ m : ℕ, 1 ≤ m → m ≤ r_max → f m ≤ A * (m : ℝ)) :
    (∑ k ∈ range (K + 1), if gSeq r₀ k ≤ r_max then
      f (gSeq r₀ k) / (gSeq r₀ k : ℝ) ^ 2 else 0) ≤ 17 * A / (r₀ : ℝ) := by
  let Tset := (range (K + 1)).filter (fun k => gSeq r₀ k ≤ r_max)
  rw [← sum_filter]
  have hTsub : Tset ⊆ Ico 0 (K + 1) := fun k hk => mem_Ico.mpr ⟨Nat.zero_le _, mem_range.mp (mem_filter.mp hk).1⟩
  calc
    (∑ k ∈ Tset, f (gSeq r₀ k) / (gSeq r₀ k : ℝ) ^ 2)
      ≤ ∑ k ∈ Tset, A * (1 / (gSeq r₀ k : ℝ)) := by
        refine sum_le_sum fun k hk => ?_
        have hk1 : 1 ≤ gSeq r₀ k := le_trans (by decide : 1 ≤ 16) (le_trans hr0 (gSeq_ge_r0 k))
        have hrk_pos : (0 : ℝ) < (gSeq r₀ k : ℝ) := by exact_mod_cast hk1
        have hfm := hf _ hk1 (mem_filter.mp hk).2
        calc
          f (gSeq r₀ k) / (gSeq r₀ k : ℝ) ^ 2
            ≤ (A * (gSeq r₀ k : ℝ)) / (gSeq r₀ k : ℝ) ^ 2 := div_le_div_of_nonneg_right hfm (sq_nonneg _)
          _ = A * (1 / (gSeq r₀ k : ℝ)) := by field_simp [hrk_pos.ne']
    _ = A * ∑ k ∈ Tset, (1 : ℝ) / (gSeq r₀ k : ℝ) := (mul_sum _ _ _).symm
    _ ≤ A * ∑ k ∈ Ico 0 (K + 1), (1 : ℝ) / (gSeq r₀ k : ℝ) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg hTsub fun _ _ _ => by positivity) hA
    _ ≤ A * (17 / (gSeq r₀ 0 : ℝ)) := mul_le_mul_of_nonneg_left (gSeq_inv_sum_le hr0 (Nat.zero_le _)) hA
    _ = 17 * A / (r₀ : ℝ) := by simp [gSeq]; ring

/-! ### 5. Alternating Even/Odd Split of a Finite Set -/

/-- Alternating even-indexed subset of a finite set `P`. -/
def evenSub (P : Finset ℕ) : Finset ℕ :=
  P.filter (fun i => (P.filter (· < i)).card % 2 = 0)

/-- Alternating odd-indexed subset of a finite set `P`. -/
def oddSub (P : Finset ℕ) : Finset ℕ :=
  P.filter (fun i => (P.filter (· < i)).card % 2 = 1)

lemma evenSub_subset (P : Finset ℕ) : evenSub P ⊆ P := filter_subset _ _
lemma oddSub_subset (P : Finset ℕ) : oddSub P ⊆ P := filter_subset _ _

lemma evenSub_disjoint_oddSub (P : Finset ℕ) : Disjoint (evenSub P) (oddSub P) := by
  rw [disjoint_left]
  intro i hi1 hi2
  have h1 := (mem_filter.mp hi1).2
  have h2 := (mem_filter.mp hi2).2
  omega

/-- On any interval `Ioc a b`, both `evenSub P` and `oddSub P` have cardinality within `1` of half of `P ∩ Ioc a b`. -/
lemma evenOdd_interval_card (P : Finset ℕ) (a b : ℕ) :
    (2 * (evenSub P ∩ Ioc a b).card ≤ (P ∩ Ioc a b).card + 1 ∧
     (P ∩ Ioc a b).card ≤ 2 * (evenSub P ∩ Ioc a b).card + 1) ∧
    (2 * (oddSub P ∩ Ioc a b).card ≤ (P ∩ Ioc a b).card + 1 ∧
     (P ∩ Ioc a b).card ≤ 2 * (oddSub P ∩ Ioc a b).card + 1) := by
  -- Prove by induction on `(P ∩ Ioc a b).card` by peeling off the maximum element!
  have hsum : (evenSub P ∩ Ioc a b).card + (oddSub P ∩ Ioc a b).card = (P ∩ Ioc a b).card := by
    rw [← card_union_of_disjoint ((evenSub_disjoint_oddSub P).mono inter_subset_left inter_subset_left)]
    congr 1
    ext i
    simp only [mem_union, mem_inter, evenSub, oddSub, mem_filter]
    constructor
    · rintro (⟨⟨hi, _⟩, hI⟩ | ⟨⟨hi, _⟩, hI⟩) <;> exact ⟨hi, hI⟩
    · rintro ⟨hi, hI⟩
      rcases Nat.mod_two_eq_zero_or_one (P.filter (· < i)).card with h0 | h1
      · exact Or.inl ⟨⟨hi, h0⟩, hI⟩
      · exact Or.inr ⟨⟨hi, h1⟩, hI⟩
  -- It suffices to show `|#(even ∩ I) - #(odd ∩ I)| ≤ 1`!
  have hbal :
      ∀ (S : Finset ℕ), S ⊆ P →
        (∀ x ∈ S, ∀ y ∈ P, ∀ z ∈ S, x < y → y < z → y ∈ S) →
        (S.filter (fun i => (P.filter (· < i)).card % 2 = 0)).card ≤
          (S.filter (fun i => (P.filter (· < i)).card % 2 = 1)).card + 1 ∧
        (S.filter (fun i => (P.filter (· < i)).card % 2 = 1)).card ≤
          (S.filter (fun i => (P.filter (· < i)).card % 2 = 0)).card + 1 := by
    intro S
    induction hn : S.card using Nat.strong_induction_on generalizing S with
    | ind m ih =>
      intro hSP hconv
      by_cases hm : m ≤ 1
      · have h0 : (S.filter (fun i => (P.filter (· < i)).card % 2 = 0)).card ≤ m :=
          hn ▸ card_le_card (filter_subset _ _)
        have h1 : (S.filter (fun i => (P.filter (· < i)).card % 2 = 1)).card ≤ m :=
          hn ▸ card_le_card (filter_subset _ _)
        omega
      · -- Peel off the two largest elements `z₁ < z₂` of `S`! They have consecutive ranks in `P`!
        have hSne : S.Nonempty := card_pos.mp (by omega)
        let z₂ := S.max' hSne
        have hz₂ : z₂ ∈ S := max'_mem S hSne
        let S₁ := S.erase z₂
        have hS₁card : S₁.card = m - 1 := by rw [card_erase_of_mem hz₂, hn]
        have hS₁ne : S₁.Nonempty := card_pos.mp (by omega)
        let z₁ := S₁.max' hS₁ne
        have hz₁ : z₁ ∈ S₁ := max'_mem S₁ hS₁ne
        have hz₁S : z₁ ∈ S := (mem_erase.mp hz₁).2
        have hz12 : z₁ < z₂ := lt_of_le_of_ne (le_max' S z₁ hz₁S) (mem_erase.mp hz₁).1
        -- Key: `(P.filter (· < z₂)) = insert z₁ (P.filter (· < z₁))`, so their cards differ by 1!
        have hrank : P.filter (· < z₂) = insert z₁ (P.filter (· < z₁)) := by
          ext y
          simp only [mem_filter, mem_insert]
          constructor
          · rintro ⟨hyP, hy2⟩
            by_cases hy1 : y = z₁
            · exact Or.inl hy1
            · right
              refine ⟨hyP, ?_⟩
              by_contra hge
              push Not at hge
              have hlt1 : z₁ < y := lt_of_le_of_ne hge (Ne.symm hy1)
              have hyS : y ∈ S := hconv z₁ hz₁S y hyP z₂ hz₂ hlt1 hy2
              have hyS₁ : y ∈ S₁ := mem_erase.mpr ⟨ne_of_lt hy2, hyS⟩
              have hyle : y ≤ z₁ := le_max' S₁ y hyS₁
              omega
          · rintro (rfl | ⟨hyP, hy1⟩)
            · exact ⟨hSP hz₁S, hz12⟩
            · exact ⟨hyP, lt_trans hy1 hz12⟩
        have hrank_card : (P.filter (· < z₂)).card = (P.filter (· < z₁)).card + 1 := by
          rw [hrank, card_insert_of_notMem (by simp)]
        let S₂ := S₁.erase z₁
        have hS₂card : S₂.card = m - 2 := by rw [card_erase_of_mem hz₁, hS₁card]; omega
        have hS₂P : S₂ ⊆ P := fun x hx => hSP (mem_erase.mp (mem_erase.mp hx).2).2
        have hS₂conv : ∀ x ∈ S₂, ∀ y ∈ P, ∀ z ∈ S₂, x < y → y < z → y ∈ S₂ := by
          intro x hx y hyP z hz hxy hyz
          have hxS : x ∈ S := (mem_erase.mp (mem_erase.mp hx).2).2
          have hzS : z ∈ S := (mem_erase.mp (mem_erase.mp hz).2).2
          have hyS : y ∈ S := hconv x hxS y hyP z hzS hxy hyz
          have hzle : z ≤ z₁ := le_max' S₁ z (mem_erase.mp hz).2
          have hy1 : y < z₁ := lt_of_lt_of_le hyz hzle
          exact mem_erase.mpr ⟨ne_of_lt hy1, mem_erase.mpr ⟨ne_of_lt (lt_trans hy1 hz12), hyS⟩⟩
        obtain ⟨ih0, ih1⟩ := ih (m - 2) (by omega) S₂ hS₂card hS₂P hS₂conv
        have hS_eq : S = insert z₂ (insert z₁ S₂) := by
          rw [insert_erase hz₁, insert_erase hz₂]
        have hz₂_not : z₂ ∉ insert z₁ S₂ := by
          simp only [mem_insert, S₂, S₁, mem_erase]; omega
        have hz₁_not : z₁ ∉ S₂ := by simp [S₂]
        -- Removing {z₁, z₂} removes EXACTLY one even-rank and one odd-rank element!
        have hev : (S.filter (fun i => (P.filter (· < i)).card % 2 = 0)).card =
            (S₂.filter (fun i => (P.filter (· < i)).card % 2 = 0)).card + 1 := by
          rw [hS_eq, filter_insert, filter_insert]
          rcases Nat.mod_two_eq_zero_or_one (P.filter (· < z₁)).card with h0 | h1
          · have h2 : (P.filter (· < z₂)).card % 2 = 1 := by omega
            have h2n : (P.filter (· < z₂)).card % 2 ≠ 0 := by omega
            simp only [h2n, h0, ↓reduceIte]
            rw [card_insert_of_notMem (fun h => hz₁_not (mem_filter.mp h).1)]
          · have h2 : (P.filter (· < z₂)).card % 2 = 0 := by omega
            have h1n : (P.filter (· < z₁)).card % 2 ≠ 0 := by omega
            simp only [h2, h1n, ↓reduceIte]
            rw [card_insert_of_notMem (fun h => hz₂_not (mem_insert.mpr (Or.inr (mem_filter.mp h).1)))]
        have hodd : (S.filter (fun i => (P.filter (· < i)).card % 2 = 1)).card =
            (S₂.filter (fun i => (P.filter (· < i)).card % 2 = 1)).card + 1 := by
          rw [hS_eq, filter_insert, filter_insert]
          rcases Nat.mod_two_eq_zero_or_one (P.filter (· < z₁)).card with h0 | h1
          · have h2 : (P.filter (· < z₂)).card % 2 = 1 := by omega
            have h0n : (P.filter (· < z₁)).card % 2 ≠ 1 := by omega
            simp only [h2, h0n, ↓reduceIte]
            rw [card_insert_of_notMem (fun h => hz₂_not (mem_insert.mpr (Or.inr (mem_filter.mp h).1)))]
          · have h2 : (P.filter (· < z₂)).card % 2 = 0 := by omega
            have h2n : (P.filter (· < z₂)).card % 2 ≠ 1 := by omega
            simp only [h2n, h1, ↓reduceIte]
            rw [card_insert_of_notMem (fun h => hz₁_not (mem_filter.mp h).1)]
        omega
  have hconv : ∀ x ∈ P ∩ Ioc a b, ∀ y ∈ P, ∀ z ∈ P ∩ Ioc a b, x < y → y < z → y ∈ P ∩ Ioc a b := by
    intro x hx y hyP z hz hxy hyz
    have hxI := mem_Ioc.mp (mem_inter.mp hx).2
    have hzI := mem_Ioc.mp (mem_inter.mp hz).2
    exact mem_inter.mpr ⟨hyP, mem_Ioc.mpr ⟨lt_trans hxI.1 hxy, le_trans hyz.le hzI.2⟩⟩
  obtain ⟨hb0, hb1⟩ := hbal (P ∩ Ioc a b) inter_subset_left hconv
  have heq0 : (P ∩ Ioc a b).filter (fun i => (P.filter (· < i)).card % 2 = 0) = evenSub P ∩ Ioc a b := by
    ext i; simp only [evenSub, mem_filter, mem_inter]; tauto
  have heq1 : (P ∩ Ioc a b).filter (fun i => (P.filter (· < i)).card % 2 = 1) = oddSub P ∩ Ioc a b := by
    ext i; simp only [oddSub, mem_filter, mem_inter]; tauto
  rw [heq0, heq1] at hb0 hb1
  omega

/-! ### 6. Deterministic Evenly-Spaced Top-Up -/

/-- Given `q` disjoint non-empty subintervals of width `step` inside `Ioc a b` (with `q * step ≤ b - a`),
pick one element from `avail` in each subinterval. -/
lemma exists_spaced_topup {a b q step : ℕ} {avail : Finset ℕ}
    (_hstep : 1 ≤ step) (_hfit : q * step ≤ b - a)
    (_hsub : avail ⊆ Ioc a b)
    (hhas : ∀ r < q, (avail ∩ Ioc (a + r * step) (a + (r + 1) * step)).Nonempty) :
    ∃ top : Finset ℕ, top ⊆ avail ∧ top.card = q ∧
      ∀ r < q, (top ∩ Ioc (a + r * step) (a + (r + 1) * step)).card = 1 := by
  let pick : ℕ → ℕ := fun r =>
    if hr : r < q then (avail ∩ Ioc (a + r * step) (a + (r + 1) * step)).min' (hhas r hr) else 0
  have hpick_mem : ∀ r (hr : r < q),
      pick r ∈ avail ∧ pick r ∈ Ioc (a + r * step) (a + (r + 1) * step) := by
    intro r hr
    have hm := min'_mem (avail ∩ Ioc (a + r * step) (a + (r + 1) * step)) (hhas r hr)
    simpa [pick, hr] using mem_inter.mp hm
  have hpick_inj : Set.InjOn pick (range q : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [mem_coe, mem_range] at hr₁ hr₂
    have h1 := (hpick_mem r₁ hr₁).2
    have h2 := (hpick_mem r₂ hr₂).2
    rw [heq] at h1
    simp only [mem_Ioc] at h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (r₁ + 1) * step ≤ r₂ * step := Nat.mul_le_mul_right step hlt
      omega
    · have : (r₂ + 1) * step ≤ r₁ * step := Nat.mul_le_mul_right step hgt
      omega
  refine ⟨(range q).image pick, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_image.mp hx with ⟨r, hr, rfl⟩
    exact (hpick_mem r (mem_range.mp hr)).1
  · rw [card_image_of_injOn hpick_inj, card_range]
  · intro r hr
    have heq : ((range q).image pick ∩ Ioc (a + r * step) (a + (r + 1) * step)) = {pick r} := by
      ext x
      simp only [mem_inter, mem_image, mem_range, mem_singleton]
      constructor
      · rintro ⟨⟨r', hr', rfl⟩, hx⟩
        have h' := (hpick_mem r' hr').2
        simp only [mem_Ioc] at hx h'
        have hrr : r' = r := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (r' + 1) * step ≤ r * step := Nat.mul_le_mul_right step hlt
            omega
          · have : (r + 1) * step ≤ r' * step := Nat.mul_le_mul_right step hgt
            omega
        subst hrr; rfl
      · rintro rfl
        exact ⟨⟨r, hr, rfl⟩, (hpick_mem r hr).2⟩
    rw [heq, card_singleton]

/-- Counting elements of a spaced `top` set in any sliding window `Ioc (x - h) x`. -/
lemma spaced_topup_window_le {a b q step h x : ℕ} {top : Finset ℕ}
    (hstep : 1 ≤ step) (_hfit : q * step ≤ b - a)
    (hsub : top ⊆ Ioc a (a + q * step))
    (hcard1 : ∀ r < q, (top ∩ Ioc (a + r * step) (a + (r + 1) * step)).card ≤ 1) :
    (top ∩ Ioc (x - h) x).card ≤ h / step + 2 := by
  -- Map each element `y ∈ top ∩ Ioc (x - h) x` to its bucket `r = (y - a - 1) / step`
  let buck : ℕ → ℕ := fun y => (y - a - 1) / step
  let S := top ∩ Ioc (x - h) x
  have hmem_buck : ∀ y ∈ S,
      buck y < q ∧ y ∈ Ioc (a + buck y * step) (a + (buck y + 1) * step) := by
    intro y hy
    have hya := mem_Ioc.mp (hsub (mem_inter.mp hy).1)
    have hd := Nat.div_add_mod (y - a - 1) step
    have hm := Nat.mod_lt (y - a - 1) hstep
    have hmul : buck y * step ≤ y - a - 1 := by
      dsimp [buck]; rw [mul_comm]; exact Nat.mul_div_le _ _
    have hlt_q : buck y < q := by
      by_contra hge; push Not at hge
      have : q * step ≤ buck y * step := Nat.mul_le_mul_right step hge
      omega
    refine ⟨hlt_q, mem_Ioc.mpr ⟨by omega, ?_⟩⟩
    have hd' : step * buck y + (y - a - 1) % step = y - a - 1 := hd
    have hnext : (buck y + 1) * step = step * buck y + step := by ring
    omega
  have hbuck_inj : Set.InjOn buck (S : Set ℕ) := by
    intro y₁ hy₁ y₂ hy₂ heq
    have h1 := hmem_buck y₁ hy₁
    have h2 := hmem_buck y₂ hy₂
    rw [heq] at h1
    have hc := hcard1 (buck y₂) h2.1
    have hm1 : y₁ ∈ top ∩ Ioc (a + buck y₂ * step) (a + (buck y₂ + 1) * step) :=
      mem_inter.mpr ⟨(mem_inter.mp hy₁).1, h1.2⟩
    have hm2 : y₂ ∈ top ∩ Ioc (a + buck y₂ * step) (a + (buck y₂ + 1) * step) :=
      mem_inter.mpr ⟨(mem_inter.mp hy₂).1, h2.2⟩
    by_contra hne
    have h2c : 2 ≤ (top ∩ Ioc (a + buck y₂ * step) (a + (buck y₂ + 1) * step)).card := by
      have hpair : ({y₁, y₂} : Finset ℕ) ⊆ top ∩ Ioc (a + buck y₂ * step) (a + (buck y₂ + 1) * step) := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
      simpa [card_pair hne] using card_le_card hpair
    omega
  by_cases hSne : S.Nonempty
  · obtain ⟨ymin, hymin, hmin_le⟩ := S.exists_min_image id hSne
    obtain ⟨ymax, hymax, hmax_le⟩ := S.exists_max_image id hSne
    have hdiff : ymax - ymin ≤ h := by
      have h1 := mem_Ioc.mp (mem_inter.mp hymin).2
      have h2 := mem_Ioc.mp (mem_inter.mp hymax).2
      omega
    have himg : S.image buck ⊆ Icc (buck ymin) (buck ymin + h / step + 1) := by
      intro r hr
      rcases mem_image.mp hr with ⟨y, hy, rfl⟩
      have hlo : ymin ≤ y := hmin_le y hy
      have hhi : y ≤ ymax := hmax_le y hy
      have hya : a < ymin := (mem_Ioc.mp (hsub (mem_inter.mp hymin).1)).1
      refine mem_Icc.mpr ⟨Nat.div_le_div_right (by omega), ?_⟩
      have h1 : y - a - 1 ≤ (ymin - a - 1) + h := by omega
      have h2 := Nat.div_add_mod (ymin - a - 1) step
      have h3 := Nat.mod_lt (ymin - a - 1) hstep
      have h4 := Nat.div_add_mod h step
      have h5 := Nat.mod_lt h hstep
      have h6 : y - a - 1 < step * (buck ymin + h / step + 2) := by
        dsimp [buck]; nlinarith
      have h7 : buck y < buck ymin + h / step + 2 := (Nat.div_lt_iff_lt_mul hstep).mpr (by linarith)
      omega
    calc
      S.card = (S.image buck).card := (card_image_of_injOn hbuck_inj).symm
      _ ≤ (Icc (buck ymin) (buck ymin + h / step + 1)).card := card_le_card himg
      _ = h / step + 2 := by
        rw [Nat.card_Icc, show buck ymin + h / step + 1 + 1 = buck ymin + (h / step + 2) by ring,
          Nat.add_sub_cancel_left]
  · show S.card ≤ h / step + 2
    rw [not_nonempty_iff_eq_empty.mp hSne, card_empty]
    exact Nat.zero_le _

end X05Queue
