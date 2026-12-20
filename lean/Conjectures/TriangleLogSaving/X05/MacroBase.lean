import Mathlib
import Conjectures.TriangleLogSaving.X05.Tents
import Conjectures.TriangleLogSaving.X05.Queue


-- SPDX-License-Identifier: Apache-2.0

noncomputable section

namespace X05Macro

open Finset X05Tents X05Queue
open scoped Classical

/-! ### 1. Parameters and Beatty Macro-Block Targets -/

/-- Logarithmic scale `L = log(2^(20*n))`. -/
def L05 (n : ℕ) : ℝ := Real.log (N05 n : ℝ)

/-- Target cardinality `m = ⌊N / (3 * log N)⌋₊`. -/
def m05 (n : ℕ) : ℕ := ⌊(N05 n : ℝ) / (3 * L05 n)⌋₊

/-- Beatty deterministic target count in large-block `j < 2^n`. -/
def mBlk (n j : ℕ) : ℕ := ((j + 1) * m05 n) / 2 ^ n - (j * m05 n) / 2 ^ n

/-- Per-block demand rate `mBlk n j / w05 n`. -/
def dBlk (n j : ℕ) : ℝ := (mBlk n j : ℝ) / (w05 n : ℝ)

/-- Normalized indicator function `a S i = (if i ∈ S then N/m else 0) - 1`. -/
def a05 (N m : ℕ) (S : Finset ℕ) (i : ℕ) : ℝ :=
  (if i ∈ S then (N : ℝ) / (m : ℝ) else 0) - 1

lemma N05_eq_mul_w05 (n : ℕ) : 2 ^ n * w05 n = N05 n := by
  unfold w05 N05; rw [← pow_add]; congr 1; omega

lemma w05_pos (n : ℕ) : 0 < w05 n := by unfold w05; positivity
lemma N05_pos (n : ℕ) : 0 < N05 n := by unfold N05; positivity

lemma L05_eq (n : ℕ) : L05 n = 20 * (n : ℝ) * Real.log 2 := by
  unfold L05 N05
  push_cast
  rw [Real.log_pow]
  push_cast
  ring

lemma L05_bounds {n : ℕ} (_hn : 10 ≤ n) :
    10 * (n : ℝ) ≤ L05 n ∧ L05 n ≤ 20 * (n : ℝ) := by
  rw [L05_eq]
  have hlo : (1 / 2 : ℝ) ≤ Real.log 2 := TH.lo_log2
  have hhi : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  constructor <;> nlinarith

lemma L05_pos {n : ℕ} (hn : 10 ≤ n) : 0 < L05 n := by
  have h := (L05_bounds hn).1
  have hn' : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

lemma m05_bounds {n : ℕ} (hn : 10 ≤ n) :
    (N05 n : ℝ) / (4 * L05 n) ≤ (m05 n : ℝ) ∧
    (m05 n : ℝ) ≤ (N05 n : ℝ) / (3 * L05 n) ∧
    0 < m05 n := by
  have hLpos := L05_pos hn
  have hLhi := (L05_bounds hn).2
  have hNpos : (0 : ℝ) < (N05 n : ℝ) := by exact_mod_cast N05_pos n
  have hN_ge : 12 * L05 n ≤ (N05 n : ℝ) := by
    have hn_le : 240 * n ≤ N05 n := by
      unfold N05
      have h1 : 8 * n ≤ 2 ^ n := eight_mul_le_pow hn
      have h2 : 30 ≤ 2 ^ (19 * n) :=
        Nat.le_trans (by decide : 30 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
      calc
        240 * n = 30 * (8 * n) := by ring
        _ ≤ 2 ^ (19 * n) * 2 ^ n := Nat.mul_le_mul h2 h1
        _ = 2 ^ (20 * n) := by rw [← pow_add]; congr 1; omega
    have hcast : (240 : ℝ) * (n : ℝ) ≤ (N05 n : ℝ) := by exact_mod_cast hn_le
    linarith
  have h1 : (1 : ℝ) ≤ (N05 n : ℝ) / (12 * L05 n) := by
    rw [one_le_div (by positivity)]; exact hN_ge
  have hle : (m05 n : ℝ) ≤ (N05 n : ℝ) / (3 * L05 n) := Nat.floor_le (by positivity)
  have hlt : (N05 n : ℝ) / (3 * L05 n) - 1 < (m05 n : ℝ) := by
    have := Nat.lt_floor_add_one ((N05 n : ℝ) / (3 * L05 n))
    unfold m05; linarith
  have hdiff : (N05 n : ℝ) / (3 * L05 n) - (N05 n : ℝ) / (4 * L05 n) =
      (N05 n : ℝ) / (12 * L05 n) := by field_simp [hLpos.ne']; ring
  have hlo : (N05 n : ℝ) / (4 * L05 n) ≤ (m05 n : ℝ) := by linarith
  have hmpos : 0 < m05 n := by
    have hposR : (0 : ℝ) < (m05 n : ℝ) := lt_of_lt_of_le (by positivity) hlo
    exact_mod_cast hposR
  exact ⟨hlo, hle, hmpos⟩

lemma N_div_m05_bounds {n : ℕ} (hn : 10 ≤ n) :
    3 * L05 n ≤ (N05 n : ℝ) / (m05 n : ℝ) ∧
    (N05 n : ℝ) / (m05 n : ℝ) ≤ 4 * L05 n := by
  obtain ⟨hlo, hhi, hmpos⟩ := m05_bounds hn
  have hLpos := L05_pos hn
  have hmR : (0 : ℝ) < (m05 n : ℝ) := by exact_mod_cast hmpos
  constructor
  · rw [le_div_iff₀ hmR]
    have := (le_div_iff₀ (by positivity : 0 < 3 * L05 n)).mp hhi
    linarith
  · rw [div_le_iff₀ hmR]
    have := (div_le_iff₀ (by positivity : 0 < 4 * L05 n)).mp hlo
    linarith

lemma mBlk_sum (n k : ℕ) : (∑ j ∈ range k, mBlk n j) = (k * m05 n) / 2 ^ n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, mBlk]
    have hle : (k * m05 n) / 2 ^ n ≤ ((k + 1) * m05 n) / 2 ^ n :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ k))
    omega

lemma mBlk_sum_all (n : ℕ) : (∑ j ∈ range (2 ^ n), mBlk n j) = m05 n := by
  rw [mBlk_sum, Nat.mul_div_cancel_left _ (by positivity)]

lemma mBlk_bounds (n j : ℕ) :
    m05 n / 2 ^ n ≤ mBlk n j ∧ mBlk n j ≤ m05 n / 2 ^ n + 1 := by
  unfold mBlk
  have h2 : 0 < 2 ^ n := by positivity
  set q := m05 n / 2 ^ n
  set r := m05 n % 2 ^ n
  have hdiv : 2 ^ n * q + r = m05 n := Nat.div_add_mod (m05 n) (2 ^ n)
  have hmod : r < 2 ^ n := Nat.mod_lt (m05 n) h2
  have h1 : (j * m05 n) / 2 ^ n = j * q + (j * r) / 2 ^ n := by
    have : j * m05 n = 2 ^ n * (j * q) + j * r := by nlinarith
    rw [this, Nat.mul_add_div h2]
  have h2' : ((j + 1) * m05 n) / 2 ^ n = (j + 1) * q + ((j + 1) * r) / 2 ^ n := by
    have : (j + 1) * m05 n = 2 ^ n * ((j + 1) * q) + (j + 1) * r := by nlinarith
    rw [this, Nat.mul_add_div h2]
  have hstep1 : (j * r) / 2 ^ n ≤ ((j + 1) * r) / 2 ^ n :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ j))
  have hstep2 : ((j + 1) * r) / 2 ^ n ≤ (j * r) / 2 ^ n + 1 := by
    have : (j + 1) * r < j * r + 2 ^ n := by nlinarith
    have hle : ((j + 1) * r) / 2 ^ n ≤ (j * r + 2 ^ n) / 2 ^ n := Nat.div_le_div_right this.le
    rw [Nat.add_div_right _ h2] at hle
    exact hle
  rw [h1, h2', show (j + 1) * q = j * q + q by ring]
  have hsub : j * q + q + ((j + 1) * r) / 2 ^ n - (j * q + (j * r) / 2 ^ n) =
      q + (((j + 1) * r) / 2 ^ n - (j * r) / 2 ^ n) := by
    rw [add_assoc, Nat.add_sub_add_left]
    exact Nat.add_sub_assoc hstep1 q
  rw [hsub]
  exact ⟨Nat.le_add_right _ _, by omega⟩

lemma dBlk_sub_density (n j : ℕ) :
    |dBlk n j - (m05 n : ℝ) / (N05 n : ℝ)| ≤ 1 / (w05 n : ℝ) := by
  have hw_pos : (0 : ℝ) < (w05 n : ℝ) := by exact_mod_cast w05_pos n
  have hN : (N05 n : ℝ) = (2 : ℝ) ^ n * (w05 n : ℝ) := by
    exact_mod_cast (N05_eq_mul_w05 n).symm
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h1 : ((j * m05 n) / 2 ^ n : ℕ) * 2 ^ n ≤ j * m05 n := Nat.div_mul_le_self _ _
  have h2 : j * m05 n < (((j * m05 n) / 2 ^ n) + 1) * 2 ^ n := by
    have := Nat.div_add_mod (j * m05 n) (2 ^ n)
    have := Nat.mod_lt (j * m05 n) (by positivity : 0 < 2 ^ n)
    nlinarith
  have h3 : (((j + 1) * m05 n) / 2 ^ n : ℕ) * 2 ^ n ≤ (j + 1) * m05 n := Nat.div_mul_le_self _ _
  have h4 : (j + 1) * m05 n < ((((j + 1) * m05 n) / 2 ^ n) + 1) * 2 ^ n := by
    have := Nat.div_add_mod ((j + 1) * m05 n) (2 ^ n)
    have := Nat.mod_lt ((j + 1) * m05 n) (by positivity : 0 < 2 ^ n)
    nlinarith
  have hle : (j * m05 n) / 2 ^ n ≤ ((j + 1) * m05 n) / 2 ^ n :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ j))
  have hsubR : (mBlk n j : ℝ) =
      ((((j + 1) * m05 n) / 2 ^ n : ℕ) : ℝ) - (((j * m05 n) / 2 ^ n : ℕ) : ℝ) := by
    unfold mBlk; exact Nat.cast_sub hle
  have h1R : (((j * m05 n) / 2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ n ≤ (j : ℝ) * (m05 n : ℝ) := by
    exact_mod_cast h1
  have h2R : (j : ℝ) * (m05 n : ℝ) ≤ ((((j * m05 n) / 2 ^ n : ℕ) : ℝ) + 1) * (2 : ℝ) ^ n := by
    exact_mod_cast h2.le
  have h3R : ((((j + 1) * m05 n) / 2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ n ≤ ((j : ℝ) + 1) * (m05 n : ℝ) := by
    have : (((j + 1) * m05 n : ℕ) : ℝ) = ((j : ℝ) + 1) * (m05 n : ℝ) := by push_cast; ring
    rw [← this]; exact_mod_cast h3
  have h4R : ((j : ℝ) + 1) * (m05 n : ℝ) ≤ (((((j + 1) * m05 n) / 2 ^ n : ℕ) : ℝ) + 1) * (2 : ℝ) ^ n := by
    have : (((j + 1) * m05 n : ℕ) : ℝ) = ((j : ℝ) + 1) * (m05 n : ℝ) := by push_cast; ring
    rw [← this]; exact_mod_cast h4.le
  have hdiff : |(mBlk n j : ℝ) - (m05 n : ℝ) / (2 : ℝ) ^ n| ≤ 1 := by
    rw [abs_le, hsubR]
    constructor
    · rw [le_sub_iff_add_le, ← mul_le_mul_iff_left₀ h2_pos]
      have : (m05 n : ℝ) / (2 : ℝ) ^ n * (2 : ℝ) ^ n = (m05 n : ℝ) := div_mul_cancel₀ _ h2_pos.ne'
      nlinarith
    · rw [sub_le_iff_le_add, ← mul_le_mul_iff_left₀ h2_pos]
      have : (m05 n : ℝ) / (2 : ℝ) ^ n * (2 : ℝ) ^ n = (m05 n : ℝ) := div_mul_cancel₀ _ h2_pos.ne'
      nlinarith
  have heq : dBlk n j - (m05 n : ℝ) / (N05 n : ℝ) =
      ((mBlk n j : ℝ) - (m05 n : ℝ) / (2 : ℝ) ^ n) / (w05 n : ℝ) := by
    unfold dBlk; rw [hN, ← div_div, sub_div]
  rw [heq, abs_div, abs_of_pos hw_pos]
  exact div_le_div_of_nonneg_right hdiff hw_pos.le

lemma dBlk_bounds {n : ℕ} (hn : 10 ≤ n) (j : ℕ) :
    (1 : ℝ) / (5 * L05 n) ≤ dBlk n j ∧ dBlk n j ≤ (7 : ℝ) / (20 * L05 n) := by
  have hLpos := L05_pos hn
  have hLhi := (L05_bounds hn).2
  obtain ⟨hlo, hhi, _⟩ := m05_bounds hn
  have hNpos : (0 : ℝ) < (N05 n : ℝ) := by exact_mod_cast N05_pos n
  have hw_pos : (0 : ℝ) < (w05 n : ℝ) := by exact_mod_cast w05_pos n
  have hdens_lo : (1 : ℝ) / (4 * L05 n) ≤ (m05 n : ℝ) / (N05 n : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hNpos]
    have := (div_le_iff₀ (by positivity : 0 < 4 * L05 n)).mp hlo
    linarith
  have hdens_hi : (m05 n : ℝ) / (N05 n : ℝ) ≤ (1 : ℝ) / (3 * L05 n) := by
    rw [div_le_div_iff₀ hNpos (by positivity)]
    have := (le_div_iff₀ (by positivity : 0 < 3 * L05 n)).mp hhi
    linarith
  have hsub := abs_le.mp (dBlk_sub_density n j)
  have hw_big : 60 * L05 n ≤ (w05 n : ℝ) := by
    have hnat : 1200 * n ≤ w05 n := by
      unfold w05
      have h1 : 8 * n ≤ 2 ^ n := eight_mul_le_pow hn
      have h2 : 150 ≤ 2 ^ (18 * n) :=
        Nat.le_trans (by decide : 150 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
      calc
        1200 * n = 150 * (8 * n) := by ring
        _ ≤ 2 ^ (18 * n) * 2 ^ n := Nat.mul_le_mul h2 h1
        _ = 2 ^ (19 * n) := by rw [← pow_add]; congr 1; omega
    have hcast : (1200 : ℝ) * (n : ℝ) ≤ (w05 n : ℝ) := by exact_mod_cast hnat
    linarith
  have hinv : (1 : ℝ) / (w05 n : ℝ) ≤ 1 / (60 * L05 n) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hw_big
  have hgap1 : (1 : ℝ) / (4 * L05 n) - 1 / (60 * L05 n) = 7 / (30 * L05 n) := by
    field_simp [hLpos.ne']; ring
  have hgap2 : (1 : ℝ) / (3 * L05 n) + 1 / (60 * L05 n) = 7 / (20 * L05 n) := by
    field_simp [hLpos.ne']; ring
  have hgap3 : (1 : ℝ) / (5 * L05 n) ≤ 7 / (30 * L05 n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  constructor <;> linarith

lemma prefix_drift_le (n j t : ℕ) (ht : t ≤ w05 n) :
    |(((j * m05 n) / 2 ^ n : ℕ) : ℝ) + (t : ℝ) * dBlk n j -
      ((j * w05 n + t : ℕ) : ℝ) * ((m05 n : ℝ) / (N05 n : ℝ))| ≤ 2 := by
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hw_pos : (0 : ℝ) < (w05 n : ℝ) := by exact_mod_cast w05_pos n
  have hN : (N05 n : ℝ) = (2 : ℝ) ^ n * (w05 n : ℝ) := by
    exact_mod_cast (N05_eq_mul_w05 n).symm
  have h1 : (((j * m05 n) / 2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ n ≤ (j : ℝ) * (m05 n : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (j * m05 n) (2 ^ n)
  have h2 : (j : ℝ) * (m05 n : ℝ) ≤ ((((j * m05 n) / 2 ^ n : ℕ) : ℝ) + 1) * (2 : ℝ) ^ n := by
    have := Nat.div_add_mod (j * m05 n) (2 ^ n)
    have := Nat.mod_lt (j * m05 n) (by positivity : 0 < 2 ^ n)
    have : j * m05 n ≤ ((j * m05 n) / 2 ^ n + 1) * 2 ^ n := by nlinarith
    exact_mod_cast this
  have hblk_drift : |(((j * m05 n) / 2 ^ n : ℕ) : ℝ) - (j : ℝ) * (m05 n : ℝ) / (2 : ℝ) ^ n| ≤ 1 := by
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, ← mul_le_mul_iff_left₀ h2_pos]
      have : (j : ℝ) * (m05 n : ℝ) / (2 : ℝ) ^ n * (2 : ℝ) ^ n = (j : ℝ) * (m05 n : ℝ) :=
        div_mul_cancel₀ _ h2_pos.ne'
      nlinarith
    · rw [sub_le_iff_le_add, ← mul_le_mul_iff_left₀ h2_pos]
      have : (j : ℝ) * (m05 n : ℝ) / (2 : ℝ) ^ n * (2 : ℝ) ^ n = (j : ℝ) * (m05 n : ℝ) :=
        div_mul_cancel₀ _ h2_pos.ne'
      nlinarith
  have hsplit :
      (((j * m05 n) / 2 ^ n : ℕ) : ℝ) + (t : ℝ) * dBlk n j -
        ((j * w05 n + t : ℕ) : ℝ) * ((m05 n : ℝ) / (N05 n : ℝ)) =
      ((((j * m05 n) / 2 ^ n : ℕ) : ℝ) - (j : ℝ) * (m05 n : ℝ) / (2 : ℝ) ^ n) +
      (t : ℝ) * (dBlk n j - (m05 n : ℝ) / (N05 n : ℝ)) := by
    push_cast
    rw [hN]
    field_simp [h2_pos.ne', hw_pos.ne']
    ring
  rw [hsplit]
  have hrem : |(t : ℝ) * (dBlk n j - (m05 n : ℝ) / (N05 n : ℝ))| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg t)]
    calc
      (t : ℝ) * |dBlk n j - (m05 n : ℝ) / (N05 n : ℝ)|
        ≤ (t : ℝ) * (1 / (w05 n : ℝ)) := mul_le_mul_of_nonneg_left (dBlk_sub_density n j) (Nat.cast_nonneg t)
      _ ≤ (w05 n : ℝ) * (1 / (w05 n : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)
      _ = 1 := mul_one_div_cancel hw_pos.ne'
  exact (abs_add_le _ _).trans (by linarith)

/-! ### 2. Shifted Forward & Reversed Macro-Block Supplies -/

def uBool (U : Finset ℕ) (k : ℕ) : Bool := decide (k ∈ U)

def fwdSup (U : Finset ℕ) (n j : ℕ) (k : ℕ) : Bool := decide (j * w05 n + k ∈ U)

def bwdSup (U : Finset ℕ) (n j : ℕ) (k : ℕ) : Bool :=
  decide (k ≤ w05 n ∧ (j + 1) * w05 n + 1 - k ∈ U)

lemma card_filter_uBool (U : Finset ℕ) (a b : ℕ) :
    ((Ioc a b).filter (fun i => uBool U i = true)).card = (U ∩ Ioc a b).card := by
  congr 1; ext i; simp [uBool, mem_filter, mem_inter, and_comm]

lemma card_filter_fwdSup (U : Finset ℕ) (n j a b : ℕ) :
    ((Ioc a b).filter (fun i => fwdSup U n j i = true)).card =
      (U ∩ Ioc (j * w05 n + a) (j * w05 n + b)).card := by
  refine card_bij (fun i _ => j * w05 n + i) ?_ ?_ ?_
  · intro i hi; simp only [mem_filter, mem_Ioc, fwdSup, decide_eq_true_eq] at hi
    exact mem_inter.mpr ⟨hi.2, mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  · intro i₁ _ i₂ _ h; omega
  · intro x hx; simp only [mem_inter, mem_Ioc] at hx
    refine ⟨x - j * w05 n, ?_, by omega⟩
    simp only [mem_filter, mem_Ioc, fwdSup, decide_eq_true_eq]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Nat.add_sub_cancel' (by omega)]
    exact hx.1

lemma card_filter_bwdSup (U : Finset ℕ) (n j a b : ℕ) (hb : b ≤ w05 n) :
    ((Ioc a b).filter (fun i => bwdSup U n j i = true)).card =
      (U ∩ Ioc ((j + 1) * w05 n - b) ((j + 1) * w05 n - a)).card := by
  have hjb : b ≤ (j + 1) * w05 n := le_trans hb (Nat.le_mul_of_pos_left _ (Nat.succ_pos j))
  refine card_bij (fun i _ => (j + 1) * w05 n + 1 - i) ?_ ?_ ?_
  · intro i hi; simp only [mem_filter, mem_Ioc, bwdSup, decide_eq_true_eq] at hi
    exact mem_inter.mpr ⟨hi.2.2, mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [mem_filter, mem_Ioc, bwdSup, decide_eq_true_eq] at hi₁ hi₂
    omega
  · intro x hx; simp only [mem_inter, mem_Ioc] at hx
    refine ⟨(j + 1) * w05 n + 1 - x, ?_, by omega⟩
    simp only [mem_filter, mem_Ioc, bwdSup, decide_eq_true_eq]
    refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
    have heq : (j + 1) * w05 n + 1 - ((j + 1) * w05 n + 1 - x) = x := by omega
    rw [heq]
    exact hx.1

lemma sum_fwd_errSq_le (U : Finset ℕ) (μ : ℝ) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (∑ j ∈ range (2 ^ n), errSq (fwdSup U n j) μ (w05 n) m) ≤
      errSq (uBool U) μ (N05 n) m := by
  unfold errSq
  have hrew : ∀ j ∈ range (2 ^ n),
      (∑ t ∈ Icc m (w05 n),
        ((((Ioc (t - m) t).filter (fun i => fwdSup U n j i = true)).card : ℝ) - μ * (m : ℝ)) ^ 2) =
      ∑ x ∈ Icc (j * w05 n + m) ((j + 1) * w05 n),
        ((((Ioc (x - m) x).filter (fun i => uBool U i = true)).card : ℝ) - μ * (m : ℝ)) ^ 2 := by
    intro j _
    refine sum_bij (fun t _ => j * w05 n + t) ?_ ?_ ?_ ?_
    · intro t ht; simp only [mem_Icc] at ht ⊢
      have : (j + 1) * w05 n = j * w05 n + w05 n := by ring
      omega
    · intro t₁ _ t₂ _ h; omega
    · intro x hx; simp only [mem_Icc] at hx
      have : (j + 1) * w05 n = j * w05 n + w05 n := by ring
      exact ⟨x - j * w05 n, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht
      have htm : m ≤ t := (mem_Icc.mp ht).1
      rw [card_filter_fwdSup, card_filter_uBool]
      have hsub : j * w05 n + (t - m) = j * w05 n + t - m := by omega
      rw [hsub]
  rw [sum_congr rfl hrew, ← sum_biUnion]
  · refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
    intro x hx
    rcases mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    simp only [mem_range] at hj
    simp only [mem_Icc] at hxj ⊢
    have hmul : (j + 1) * w05 n ≤ N05 n := by
      rw [← N05_eq_mul_w05]; exact Nat.mul_le_mul_right _ hj
    omega
  · intro j₁ _ j₂ _ hne
    rw [Function.onFun, disjoint_left]
    intro x hx₁ hx₂
    simp only [mem_Icc] at hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (j₁ + 1) * w05 n ≤ j₂ * w05 n := Nat.mul_le_mul_right _ hlt
      omega
    · have : (j₂ + 1) * w05 n ≤ j₁ * w05 n := Nat.mul_le_mul_right _ hgt
      omega

lemma sum_bwd_errSq_le (U : Finset ℕ) (μ : ℝ) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (∑ j ∈ range (2 ^ n), errSq (bwdSup U n j) μ (w05 n) m) ≤
      errSq (uBool U) μ (N05 n) m := by
  unfold errSq
  have hrew : ∀ j ∈ range (2 ^ n),
      (∑ t ∈ Icc m (w05 n),
        ((((Ioc (t - m) t).filter (fun i => bwdSup U n j i = true)).card : ℝ) - μ * (m : ℝ)) ^ 2) =
      ∑ x ∈ Icc (j * w05 n + m) ((j + 1) * w05 n),
        ((((Ioc (x - m) x).filter (fun i => uBool U i = true)).card : ℝ) - μ * (m : ℝ)) ^ 2 := by
    intro j _
    refine sum_bij (fun t _ => (j + 1) * w05 n - t + m) ?_ ?_ ?_ ?_
    · intro t ht; simp only [mem_Icc] at ht ⊢
      have : (j + 1) * w05 n = j * w05 n + w05 n := by ring
      omega
    · intro t₁ ht₁ t₂ ht₂ h
      simp only [mem_Icc] at ht₁ ht₂
      have : (j + 1) * w05 n = j * w05 n + w05 n := by ring
      omega
    · intro x hx; simp only [mem_Icc] at hx
      have : (j + 1) * w05 n = j * w05 n + w05 n := by ring
      refine ⟨(j + 1) * w05 n + m - x, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht
      simp only [mem_Icc] at ht
      have hjb : (j + 1) * w05 n = j * w05 n + w05 n := by ring
      rw [card_filter_bwdSup U n j (t - m) t ht.2, card_filter_uBool]
      have h1 : (j + 1) * w05 n - t + m - m = (j + 1) * w05 n - t := by omega
      have h2 : (j + 1) * w05 n - (t - m) = (j + 1) * w05 n - t + m := by omega
      rw [h1, h2]
  rw [sum_congr rfl hrew, ← sum_biUnion]
  · refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
    intro x hx
    rcases mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    simp only [mem_range] at hj
    simp only [mem_Icc] at hxj ⊢
    have hmul : (j + 1) * w05 n ≤ N05 n := by
      rw [← N05_eq_mul_w05]; exact Nat.mul_le_mul_right _ hj
    omega
  · intro j₁ _ j₂ _ hne
    rw [Function.onFun, disjoint_left]
    intro x hx₁ hx₂
    simp only [mem_Icc] at hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (j₁ + 1) * w05 n ≤ j₂ * w05 n := Nat.mul_le_mul_right _ hlt
      omega
    · have : (j₂ + 1) * w05 n ≤ j₁ * w05 n := Nat.mul_le_mul_right _ hgt
      omega

lemma fwdSup_gap {U : Finset ℕ} {n r_max : ℕ} {d_lo : ℝ}
    (hgap : ∀ u r : ℕ, r_max ≤ r → r ≤ u → u ≤ N05 n →
      d_lo * (r : ℝ) ≤ ((U ∩ Ioc (u - r) u).card : ℝ))
    {j : ℕ} (hj : j < 2 ^ n) {u r : ℕ} (hr : r_max ≤ r) (hru : r ≤ u) (hu : u ≤ w05 n) :
    d_lo * (r : ℝ) ≤ (((Ioc (u - r) u).filter (fun i => fwdSup U n j i = true)).card : ℝ) := by
  rw [card_filter_fwdSup]
  have h1 : j * w05 n + (u - r) = j * w05 n + u - r := by omega
  have h2 : j * w05 n + u ≤ N05 n := by
    have : (j + 1) * w05 n ≤ N05 n := by rw [← N05_eq_mul_w05]; exact Nat.mul_le_mul_right _ hj
    have : (j + 1) * w05 n = j * w05 n + w05 n := by ring
    omega
  rw [h1]
  exact hgap (j * w05 n + u) r hr (by omega) h2

lemma bwdSup_gap {U : Finset ℕ} {n r_max : ℕ} {d_lo : ℝ}
    (hgap : ∀ u r : ℕ, r_max ≤ r → r ≤ u → u ≤ N05 n →
      d_lo * (r : ℝ) ≤ ((U ∩ Ioc (u - r) u).card : ℝ))
    {j : ℕ} (hj : j < 2 ^ n) {u r : ℕ} (hr : r_max ≤ r) (hru : r ≤ u) (hu : u ≤ w05 n) :
    d_lo * (r : ℝ) ≤ (((Ioc (u - r) u).filter (fun i => bwdSup U n j i = true)).card : ℝ) := by
  rw [card_filter_bwdSup U n j (u - r) u hu]
  have hjb : (j + 1) * w05 n = j * w05 n + w05 n := by ring
  have h1 : (j + 1) * w05 n - u = (j + 1) * w05 n - (u - r) - r := by omega
  have h2 : (j + 1) * w05 n - (u - r) ≤ N05 n := by
    have : (j + 1) * w05 n ≤ N05 n := by rw [← N05_eq_mul_w05]; exact Nat.mul_le_mul_right _ hj
    omega
  rw [h1]
  exact hgap ((j + 1) * w05 n - (u - r)) r hr (by omega) h2

/-! ### 3. Multi-Block Lindley Queue `L²` Bounds and Meeting Point Selection -/

def qFwd (U : Finset ℕ) (n j : ℕ) (t : ℕ) : ℝ := qState (fwdSup U n j) (dBlk n j) t
def qBwd (U : Finset ℕ) (n j : ℕ) (t : ℕ) : ℝ := qState (bwdSup U n j) (dBlk n j) t

lemma gamma_le_eight {n j : ℕ} {μ : ℝ} (hn : 10 ≤ n) (hμ : (9 / 20 : ℝ) / L05 n ≤ μ) :
    (9 / 8 : ℝ) * dBlk n j < μ ∧
    μ / (μ - (9 / 8 : ℝ) * dBlk n j) ≤ 8 := by
  have hLpos := L05_pos hn
  have hd_hi := (dBlk_bounds hn j).2
  have h98 : (9 / 8 : ℝ) * dBlk n j ≤ (7 / 8 : ℝ) * μ := by
    have h1 : (9 / 8 : ℝ) * dBlk n j ≤ (9 / 8 : ℝ) * ((7 : ℝ) / (20 * L05 n)) := by gcongr
    have h2 : (9 / 8 : ℝ) * ((7 : ℝ) / (20 * L05 n)) = (7 / 8 : ℝ) * ((9 / 20 : ℝ) / L05 n) := by
      field_simp [hLpos.ne']
    have h3 : (7 / 8 : ℝ) * ((9 / 20 : ℝ) / L05 n) ≤ (7 / 8 : ℝ) * μ := by gcongr
    linarith
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  have hdiff : (1 / 8 : ℝ) * μ ≤ μ - (9 / 8 : ℝ) * dBlk n j := by linarith
  have hdiff_pos : 0 < μ - (9 / 8 : ℝ) * dBlk n j := by linarith
  refine ⟨by linarith, ?_⟩
  rw [div_le_iff₀ hdiff_pos]
  linarith

lemma one_add_16_dBlk_le_two {n j : ℕ} (hn : 10 ≤ n) :
    1 + (16 : ℝ) * dBlk n j ≤ 2 := by
  have hLlo := (L05_bounds hn).1
  have hn' : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL100 : (100 : ℝ) ≤ L05 n := by linarith
  have hd_hi := (dBlk_bounds hn j).2
  have : (7 : ℝ) / (20 * L05 n) ≤ 7 / 2000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  linarith

lemma blocks_prefix_l2 {n r_max T : ℕ} {μ C_U : ℝ} {U : Finset ℕ}
    (hn : 10 ≤ n) (hCU : 0 ≤ C_U) (hr_lo : 16 ≤ r_max) (hTw : T ≤ w05 n)
    (hμ : (9 / 20 : ℝ) / L05 n ≤ μ)
    (hgap : ∀ u r : ℕ, r_max ≤ r → r ≤ u → u ≤ N05 n →
      (2 / 5 : ℝ) / L05 n * (r : ℝ) ≤ ((U ∩ Ioc (u - r) u).card : ℝ))
    (hl2 : ∀ m : ℕ, 1 ≤ m → m ≤ r_max →
      errSq (uBool U) μ (N05 n) m ≤ C_U * (m : ℝ) * (N05 n : ℝ)) :
    (∑ j ∈ range (2 ^ n), ∑ t ∈ Icc 1 T, ((qFwd U n j t) ^ 2 + (qBwd U n j t) ^ 2)) ≤
      16 * (2 ^ n : ℝ) * (T : ℝ) + 4352 * C_U * (min T r_max : ℝ) * (N05 n : ℝ) := by
  obtain ⟨K, _, hK⟩ := gSeq_find_bracket (r₀ := 16) le_rfl hr_lo
  have hLpos := L05_pos hn
  have hper : ∀ j ∈ range (2 ^ n),
      (∑ t ∈ Icc 1 T, ((qFwd U n j t) ^ 2 + (qBwd U n j t) ^ 2)) ≤
      16 * (T : ℝ) +
      128 * ∑ k ∈ range (K + 1), if gSeq 16 k ≤ min T r_max then
        errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k) + errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k)
      else 0 := by
    intro j hj
    have hjlt : j < 2 ^ n := mem_range.mp hj
    have hd_lo := (dBlk_bounds hn j).1
    have hd_hi := (dBlk_bounds hn j).2
    have hd_pos : 0 < dBlk n j := lt_of_lt_of_le (by positivity) hd_lo
    obtain ⟨hgap_rate, hgam⟩ := gamma_le_eight hn hμ
    have h16 : (1 + (16 : ℝ) * dBlk n j) ^ 2 ≤ 4 := by
      have := one_add_16_dBlk_le_two (j := j) hn
      nlinarith
    have hgam_sq : (μ / (μ - (9 / 8 : ℝ) * dBlk n j)) ^ 2 ≤ 64 := by
      have hnn : 0 ≤ μ / (μ - (9 / 8 : ℝ) * dBlk n j) :=
        div_nonneg (by linarith) (sub_pos.mpr hgap_rate).le
      nlinarith
    have hd_le_25 : dBlk n j ≤ (2 / 5 : ℝ) / L05 n := by
      refine hd_hi.trans ?_
      rw [div_le_div_iff₀ (by positivity) hLpos]; linarith
    have hfwd := qState_prefix_l2_le_err (sup := fwdSup U n j) (d := dBlk n j) (μ := μ)
      (T := T) (W := w05 n) (r₀ := 16) (r_max := r_max) (K := K)
      hd_pos hgap_rate le_rfl hTw hK
      (fun u r hr hru hu => (mul_le_mul_of_nonneg_right hd_le_25 (Nat.cast_nonneg r)).trans
        (fwdSup_gap hgap hjlt hr hru (le_trans hu hTw)))
    have hbwd := qState_prefix_l2_le_err (sup := bwdSup U n j) (d := dBlk n j) (μ := μ)
      (T := T) (W := w05 n) (r₀ := 16) (r_max := r_max) (K := K)
      hd_pos hgap_rate le_rfl hTw hK
      (fun u r hr hru hu => (mul_le_mul_of_nonneg_right hd_le_25 (Nat.cast_nonneg r)).trans
        (bwdSup_gap hgap hjlt hr hru (le_trans hu hTw)))
    dsimp only at hfwd hbwd
    rw [sum_add_distrib]
    have hsf_nn : 0 ≤ ∑ k ∈ range (K + 1), if gSeq 16 k ≤ min T r_max then errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k) else 0 :=
      sum_nonneg fun _ _ => by split_ifs; exact errSq_nonneg ..; exact le_rfl
    have hsb_nn : 0 ≤ ∑ k ∈ range (K + 1), if gSeq 16 k ≤ min T r_max then errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k) else 0 :=
      sum_nonneg fun _ _ => by split_ifs; exact errSq_nonneg ..; exact le_rfl
    have hsum_comb :
        (∑ k ∈ range (K + 1), if gSeq 16 k ≤ min T r_max then errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k) else 0) +
        (∑ k ∈ range (K + 1), if gSeq 16 k ≤ min T r_max then errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k) else 0) =
        ∑ k ∈ range (K + 1), if gSeq 16 k ≤ min T r_max then
          errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k) + errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k)
        else 0 := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun k _ => by split_ifs <;> ring
    have h1 : 2 * (T : ℝ) * (1 + (16 : ℝ) * dBlk n j) ^ 2 ≤ 8 * (T : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) T]
    have h2 : 2 * (μ / (μ - (9 / 8 : ℝ) * dBlk n j)) ^ 2 *
        (∑ k ∈ range (K + 1), if gSeq 16 k ≤ min T r_max then errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k) else 0) ≤
        128 * (∑ k ∈ range (K + 1), if gSeq 16 k ≤ min T r_max then errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k) else 0) := by
      nlinarith
    have h3 : 2 * (μ / (μ - (9 / 8 : ℝ) * dBlk n j)) ^ 2 *
        (∑ k ∈ range (K + 1), if gSeq 16 k ≤ min T r_max then errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k) else 0) ≤
        128 * (∑ k ∈ range (K + 1), if gSeq 16 k ≤ min T r_max then errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k) else 0) := by
      nlinarith
    unfold qFwd qBwd
    linarith
  calc
    (∑ j ∈ range (2 ^ n), ∑ t ∈ Icc 1 T, ((qFwd U n j t) ^ 2 + (qBwd U n j t) ^ 2))
      ≤ ∑ j ∈ range (2 ^ n), (16 * (T : ℝ) +
          128 * ∑ k ∈ range (K + 1), if gSeq 16 k ≤ min T r_max then
            errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k) + errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k)
          else 0) := sum_le_sum hper
    _ = 16 * (2 ^ n : ℝ) * (T : ℝ) +
        128 * ∑ k ∈ range (K + 1), if gSeq 16 k ≤ min T r_max then
          (∑ j ∈ range (2 ^ n), errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k)) +
          (∑ j ∈ range (2 ^ n), errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k))
        else 0 := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_comm]
          congr 1
          · push_cast; ring
          · congr 1; refine sum_congr rfl fun k _ => ?_
            split_ifs
            · rw [sum_add_distrib]
            · simp
    _ ≤ 16 * (2 ^ n : ℝ) * (T : ℝ) +
        128 * ∑ k ∈ range (K + 1), if gSeq 16 k ≤ min T r_max then
          2 * errSq (uBool U) μ (N05 n) (gSeq 16 k)
        else 0 := by
          gcongr with k _
          split_ifs
          · have hk1 : 1 ≤ gSeq 16 k := le_trans (by decide : 1 ≤ 16) (gSeq_ge_r0 k)
            linarith [sum_fwd_errSq_le U μ n hk1, sum_bwd_errSq_le U μ n hk1]
          · exact le_rfl
    _ ≤ 16 * (2 ^ n : ℝ) * (T : ℝ) +
        128 * (17 * (2 * C_U * (N05 n : ℝ)) * (min T r_max : ℝ)) := by
          have hlin := sum_gSeq_le_of_linear (f := fun m => 2 * errSq (uBool U) μ (N05 n) m)
            (A := 2 * C_U * (N05 n : ℝ)) (r₀ := 16) (r_max := r_max) (K := K) (B := min T r_max)
            le_rfl (by positivity) (min_le_right T r_max)
            (fun m hm1 hm2 => by linarith [hl2 m hm1 hm2])
          rw [Nat.cast_min] at hlin
          gcongr
    _ = 16 * (2 ^ n : ℝ) * (T : ℝ) + 4352 * C_U * (min T r_max : ℝ) * (N05 n : ℝ) := by ring

lemma blocks_window_l2 {n r_max h : ℕ} {μ C_U : ℝ} {U : Finset ℕ}
    (hn : 10 ≤ n) (hCU : 0 ≤ C_U) (hr_lo : 16 ≤ r_max) (hh1 : 1 ≤ h) (hhw : h ≤ w05 n)
    (hμ : (9 / 20 : ℝ) / L05 n ≤ μ)
    (hgap : ∀ u r : ℕ, r_max ≤ r → r ≤ u → u ≤ N05 n →
      (2 / 5 : ℝ) / L05 n * (r : ℝ) ≤ ((U ∩ Ioc (u - r) u).card : ℝ))
    (hl2 : ∀ m : ℕ, 1 ≤ m → m ≤ r_max →
      errSq (uBool U) μ (N05 n) m ≤ C_U * (m : ℝ) * (N05 n : ℝ)) :
    (∑ j ∈ range (2 ^ n), ∑ x ∈ Icc h (w05 n),
        ((qFwd U n j x - qFwd U n j (x - h)) ^ 2 + (qBwd U n j x - qBwd U n j (x - h)) ^ 2)) ≤
      (32 + 13060 * C_U) * (h : ℝ) * (N05 n : ℝ) := by
  obtain ⟨K, _, hK⟩ := gSeq_find_bracket (r₀ := 16) le_rfl hr_lo
  have hLpos := L05_pos hn
  have hper : ∀ j ∈ range (2 ^ n),
      (∑ x ∈ Icc h (w05 n),
        ((qFwd U n j x - qFwd U n j (x - h)) ^ 2 + (qBwd U n j x - qBwd U n j (x - h)) ^ 2)) ≤
      32 * (w05 n : ℝ) +
      256 * (∑ k ∈ range (K + 1), if gSeq 16 k ≤ min h r_max then
        errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k) + errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k) else 0) +
      (if h ≤ r_max then
        2 * (errSq (fwdSup U n j) μ (w05 n) h + errSq (bwdSup U n j) μ (w05 n) h) +
        128 * (h : ℝ) ^ 2 * ∑ k ∈ range (K + 1), if h < gSeq 16 k ∧ gSeq 16 k ≤ r_max then
          (errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k) + errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k)) /
            (gSeq 16 k : ℝ) ^ 2
        else 0
      else 0) := by
    intro j hj
    have hjlt : j < 2 ^ n := mem_range.mp hj
    have hd_lo := (dBlk_bounds hn j).1
    have hd_hi := (dBlk_bounds hn j).2
    have hd_pos : 0 < dBlk n j := lt_of_lt_of_le (by positivity) hd_lo
    obtain ⟨hgap_rate, hgam⟩ := gamma_le_eight hn hμ
    have h16 : (1 + (16 : ℝ) * dBlk n j) ^ 2 ≤ 4 := by
      have := one_add_16_dBlk_le_two (j := j) hn; nlinarith
    have hgam_sq : (μ / (μ - (9 / 8 : ℝ) * dBlk n j)) ^ 2 ≤ 64 := by
      have hnn : 0 ≤ μ / (μ - (9 / 8 : ℝ) * dBlk n j) :=
        div_nonneg (by linarith) (sub_pos.mpr hgap_rate).le
      nlinarith
    have hd_le_25 : dBlk n j ≤ (2 / 5 : ℝ) / L05 n := by
      refine hd_hi.trans ?_; rw [div_le_div_iff₀ (by positivity) hLpos]; linarith
    have hfwd := qState_window_l2_le_err (sup := fwdSup U n j) (d := dBlk n j) (μ := μ)
      (W := w05 n) (r₀ := 16) (r_max := r_max) (K := K) (h := h)
      hd_pos hgap_rate le_rfl hh1 hhw hK
      (fun u r hr hru hu => (mul_le_mul_of_nonneg_right hd_le_25 (Nat.cast_nonneg r)).trans
        (fwdSup_gap hgap hjlt hr hru hu))
    have hbwd := qState_window_l2_le_err (sup := bwdSup U n j) (d := dBlk n j) (μ := μ)
      (W := w05 n) (r₀ := 16) (r_max := r_max) (K := K) (h := h)
      hd_pos hgap_rate le_rfl hh1 hhw hK
      (fun u r hr hru hu => (mul_le_mul_of_nonneg_right hd_le_25 (Nat.cast_nonneg r)).trans
        (bwdSup_gap hgap hjlt hr hru hu))
    dsimp only at hfwd hbwd
    rw [sum_add_distrib]
    unfold qFwd qBwd
    have h1 : 4 * (w05 n : ℝ) * (1 + (16 : ℝ) * dBlk n j) ^ 2 ≤ 16 * (w05 n : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (w05 n)]
    have hsum1 :
        (∑ k ∈ range (K + 1), if gSeq 16 k ≤ min h r_max then errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k) else 0) +
        (∑ k ∈ range (K + 1), if gSeq 16 k ≤ min h r_max then errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k) else 0) =
        ∑ k ∈ range (K + 1), if gSeq 16 k ≤ min h r_max then
          errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k) + errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k) else 0 := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun k _ => by split_ifs <;> ring
    have hnn1f : 0 ≤ ∑ k ∈ range (K + 1), if gSeq 16 k ≤ min h r_max then errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k) else 0 :=
      sum_nonneg fun _ _ => by split_ifs; exact errSq_nonneg ..; exact le_rfl
    have hnn1b : 0 ≤ ∑ k ∈ range (K + 1), if gSeq 16 k ≤ min h r_max then errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k) else 0 :=
      sum_nonneg fun _ _ => by split_ifs; exact errSq_nonneg ..; exact le_rfl
    have htail :
        (if h ≤ r_max then
          2 * errSq (fwdSup U n j) μ (w05 n) h +
          2 * (μ / (μ - (9 / 8 : ℝ) * dBlk n j)) ^ 2 * (h : ℝ) ^ 2 * ∑ k ∈ range (K + 1),
            if h < gSeq 16 k ∧ gSeq 16 k ≤ r_max then errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k) / (gSeq 16 k : ℝ) ^ 2 else 0
        else 0) +
        (if h ≤ r_max then
          2 * errSq (bwdSup U n j) μ (w05 n) h +
          2 * (μ / (μ - (9 / 8 : ℝ) * dBlk n j)) ^ 2 * (h : ℝ) ^ 2 * ∑ k ∈ range (K + 1),
            if h < gSeq 16 k ∧ gSeq 16 k ≤ r_max then errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k) / (gSeq 16 k : ℝ) ^ 2 else 0
        else 0) ≤
        (if h ≤ r_max then
          2 * (errSq (fwdSup U n j) μ (w05 n) h + errSq (bwdSup U n j) μ (w05 n) h) +
          128 * (h : ℝ) ^ 2 * ∑ k ∈ range (K + 1), if h < gSeq 16 k ∧ gSeq 16 k ≤ r_max then
            (errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k) + errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k)) /
              (gSeq 16 k : ℝ) ^ 2
          else 0
        else 0) := by
      split_ifs
      · have hnn2f : 0 ≤ ∑ k ∈ range (K + 1), if h < gSeq 16 k ∧ gSeq 16 k ≤ r_max then
            errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k) / (gSeq 16 k : ℝ) ^ 2 else 0 :=
          sum_nonneg fun _ _ => by split_ifs; exact div_nonneg (errSq_nonneg ..) (sq_nonneg _); exact le_rfl
        have hnn2b : 0 ≤ ∑ k ∈ range (K + 1), if h < gSeq 16 k ∧ gSeq 16 k ≤ r_max then
            errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k) / (gSeq 16 k : ℝ) ^ 2 else 0 :=
          sum_nonneg fun _ _ => by split_ifs; exact div_nonneg (errSq_nonneg ..) (sq_nonneg _); exact le_rfl
        have hsum2 :
            (∑ k ∈ range (K + 1), if h < gSeq 16 k ∧ gSeq 16 k ≤ r_max then
              errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k) / (gSeq 16 k : ℝ) ^ 2 else 0) +
            (∑ k ∈ range (K + 1), if h < gSeq 16 k ∧ gSeq 16 k ≤ r_max then
              errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k) / (gSeq 16 k : ℝ) ^ 2 else 0) =
            ∑ k ∈ range (K + 1), if h < gSeq 16 k ∧ gSeq 16 k ≤ r_max then
              (errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k) + errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k)) /
                (gSeq 16 k : ℝ) ^ 2 else 0 := by
          rw [← sum_add_distrib]; refine sum_congr rfl fun k _ => by split_ifs <;> ring
        have hcoeff : 2 * (μ / (μ - (9 / 8 : ℝ) * dBlk n j)) ^ 2 * (h : ℝ) ^ 2 ≤ 128 * (h : ℝ) ^ 2 := by
          nlinarith [sq_nonneg (h : ℝ)]
        have hmul := mul_le_mul_of_nonneg_right hcoeff (add_nonneg hnn2f hnn2b)
        rw [hsum2] at hmul
        have hmul' : 2 * (μ / (μ - (9 / 8 : ℝ) * dBlk n j)) ^ 2 * (h : ℝ) ^ 2 *
            (∑ k ∈ range (K + 1), if h < gSeq 16 k ∧ gSeq 16 k ≤ r_max then
              errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k) / (gSeq 16 k : ℝ) ^ 2 else 0) +
            2 * (μ / (μ - (9 / 8 : ℝ) * dBlk n j)) ^ 2 * (h : ℝ) ^ 2 *
            (∑ k ∈ range (K + 1), if h < gSeq 16 k ∧ gSeq 16 k ≤ r_max then
              errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k) / (gSeq 16 k : ℝ) ^ 2 else 0) =
            2 * (μ / (μ - (9 / 8 : ℝ) * dBlk n j)) ^ 2 * (h : ℝ) ^ 2 *
            (∑ k ∈ range (K + 1), if h < gSeq 16 k ∧ gSeq 16 k ≤ r_max then
              (errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k) + errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k)) /
                (gSeq 16 k : ℝ) ^ 2 else 0) := by
          rw [← mul_add, hsum2]
        linarith
      · linarith
    have hmid : 4 * (μ / (μ - (9 / 8 : ℝ) * dBlk n j)) ^ 2 *
        ((∑ k ∈ range (K + 1), if gSeq 16 k ≤ min h r_max then errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k) else 0) +
         (∑ k ∈ range (K + 1), if gSeq 16 k ≤ min h r_max then errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k) else 0)) ≤
        256 * (∑ k ∈ range (K + 1), if gSeq 16 k ≤ min h r_max then
          errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k) + errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k) else 0) := by
      rw [← hsum1]
      exact mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hnn1f hnn1b)
    linarith
  have hsum_all := sum_le_sum hper
  rw [sum_add_distrib, sum_add_distrib] at hsum_all
  have hT1 : (∑ _j ∈ range (2 ^ n), 32 * (w05 n : ℝ)) ≤ 32 * (h : ℝ) * (N05 n : ℝ) := by
    rw [sum_const, card_range, nsmul_eq_mul]
    have hN : (2 : ℝ) ^ n * (w05 n : ℝ) = (N05 n : ℝ) := by exact_mod_cast N05_eq_mul_w05 n
    have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (N05 n)]
  have hT2 :
      (∑ j ∈ range (2 ^ n), 256 * ∑ k ∈ range (K + 1), if gSeq 16 k ≤ min h r_max then
        errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k) + errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k) else 0) ≤
      8704 * C_U * (h : ℝ) * (N05 n : ℝ) := by
    rw [← mul_sum, sum_comm]
    have hrew : (∑ k ∈ range (K + 1), ∑ j ∈ range (2 ^ n), if gSeq 16 k ≤ min h r_max then
        errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k) + errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k) else 0) ≤
        ∑ k ∈ range (K + 1), if gSeq 16 k ≤ min h r_max then 2 * errSq (uBool U) μ (N05 n) (gSeq 16 k) else 0 := by
      refine sum_le_sum fun k _ => ?_
      split_ifs
      · rw [sum_add_distrib]
        have hk1 : 1 ≤ gSeq 16 k := le_trans (by decide : 1 ≤ 16) (gSeq_ge_r0 k)
        linarith [sum_fwd_errSq_le U μ n hk1, sum_bwd_errSq_le U μ n hk1]
      · simp
    have hlin := sum_gSeq_le_of_linear (f := fun m => 2 * errSq (uBool U) μ (N05 n) m)
      (A := 2 * C_U * (N05 n : ℝ)) (r₀ := 16) (r_max := r_max) (K := K) (B := min h r_max)
      le_rfl (by positivity) (min_le_right h r_max)
      (fun m hm1 hm2 => by linarith [hl2 m hm1 hm2])
    have hmin_le : ((min h r_max : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast min_le_left h r_max
    have hstep := mul_le_mul_of_nonneg_left (hrew.trans hlin) (by norm_num : (0 : ℝ) ≤ 256)
    have hCN_nn : 0 ≤ C_U * (N05 n : ℝ) := mul_nonneg hCU (Nat.cast_nonneg _)
    nlinarith
  have hT3 :
      (∑ j ∈ range (2 ^ n), if h ≤ r_max then
        2 * (errSq (fwdSup U n j) μ (w05 n) h + errSq (bwdSup U n j) μ (w05 n) h) +
        128 * (h : ℝ) ^ 2 * ∑ k ∈ range (K + 1), if h < gSeq 16 k ∧ gSeq 16 k ≤ r_max then
          (errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k) + errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k)) /
            (gSeq 16 k : ℝ) ^ 2 else 0
      else 0) ≤ 4356 * C_U * (h : ℝ) * (N05 n : ℝ) := by
    by_cases hrm : h ≤ r_max
    · simp only [hrm, ↓reduceIte]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_comm]
      have hA : (∑ j ∈ range (2 ^ n), errSq (fwdSup U n j) μ (w05 n) h) +
          (∑ j ∈ range (2 ^ n), errSq (bwdSup U n j) μ (w05 n) h) ≤
          2 * C_U * (h : ℝ) * (N05 n : ℝ) := by
        linarith [sum_fwd_errSq_le U μ n hh1, sum_bwd_errSq_le U μ n hh1, hl2 h hh1 hrm]
      have hB : (∑ k ∈ range (K + 1), ∑ j ∈ range (2 ^ n), if h < gSeq 16 k ∧ gSeq 16 k ≤ r_max then
          (errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k) + errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k)) /
            (gSeq 16 k : ℝ) ^ 2 else 0) ≤
          17 * (2 * C_U * (N05 n : ℝ)) / (h : ℝ) := by
        have hrew : (∑ k ∈ range (K + 1), ∑ j ∈ range (2 ^ n), if h < gSeq 16 k ∧ gSeq 16 k ≤ r_max then
            (errSq (fwdSup U n j) μ (w05 n) (gSeq 16 k) + errSq (bwdSup U n j) μ (w05 n) (gSeq 16 k)) /
              (gSeq 16 k : ℝ) ^ 2 else 0) ≤
            ∑ k ∈ range (K + 1), if h < gSeq 16 k ∧ gSeq 16 k ≤ r_max then
              (2 * errSq (uBool U) μ (N05 n) (gSeq 16 k)) / (gSeq 16 k : ℝ) ^ 2 else 0 := by
          refine sum_le_sum fun k _ => ?_
          split_ifs
          · rw [← sum_div, sum_add_distrib]
            have hk1 : 1 ≤ gSeq 16 k := le_trans (by decide : 1 ≤ 16) (gSeq_ge_r0 k)
            exact div_le_div_of_nonneg_right
              (by linarith [sum_fwd_errSq_le U μ n hk1, sum_bwd_errSq_le U μ n hk1]) (sq_nonneg _)
          · simp
        exact hrew.trans (sum_gSeq_inv_sq_le_of_linear
          (f := fun m => 2 * errSq (uBool U) μ (N05 n) m)
          (A := 2 * C_U * (N05 n : ℝ)) (r₀ := 16) (r_max := r_max) (K := K) (h := h)
          le_rfl (by positivity) hh1 (fun m hm1 hm2 => by linarith [hl2 m hm1 hm2]))
      have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
      have hB' : 128 * (h : ℝ) ^ 2 * (17 * (2 * C_U * (N05 n : ℝ)) / (h : ℝ)) =
          4352 * C_U * (h : ℝ) * (N05 n : ℝ) := by field_simp [hhpos.ne']; ring
      have hB2 := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 128 * (h : ℝ) ^ 2)
      linarith
    · simp only [hrm, ↓reduceIte, sum_const_zero]
      positivity
  linarith

/-- Pigeonhole selection of meeting point `s_* ∈ Icc (2^(16*n)) (2^(16*n + 1))` simultaneously
controlling meeting-point debts `Φ₀(s_*)` AND dyadic local oscillation `A_r(s_*)` for all `r ≤ 15*n`. -/
lemma pick_meeting_point {n r_max : ℕ} {μ C_U : ℝ} {U : Finset ℕ}
    (hn : 10 ≤ n) (hCU : 1 ≤ C_U) (hr_lo : 16 ≤ r_max)
    (hμ : (9 / 20 : ℝ) / L05 n ≤ μ)
    (hgap : ∀ u r : ℕ, r_max ≤ r → r ≤ u → u ≤ N05 n →
      (2 / 5 : ℝ) / L05 n * (r : ℝ) ≤ ((U ∩ Ioc (u - r) u).card : ℝ))
    (hl2 : ∀ m : ℕ, 1 ≤ m → m ≤ r_max →
      errSq (uBool U) μ (N05 n) m ≤ C_U * (m : ℝ) * (N05 n : ℝ)) :
    ∃ s ∈ Icc (2 ^ (16 * n)) (2 ^ (16 * n + 1)),
      (∑ j ∈ range (2 ^ n), ((qFwd U n j (w05 n - s)) ^ 2 + (qBwd U n j s) ^ 2)) ≤
        8736 * C_U * (r_max : ℝ) * (N05 n : ℝ) / (2 : ℝ) ^ (16 * n) ∧
      ∀ r ≤ 15 * n,
        (∑ u ∈ Icc 1 (2 ^ r), ∑ j ∈ range (2 ^ n),
          ((qFwd U n j (w05 n - s) - qFwd U n j (w05 n - s - u)) ^ 2 +
           (qBwd U n j s - qBwd U n j (s - u)) ^ 2)) ≤
        104736 * C_U * (2 : ℝ) ^ r * (N05 n : ℝ) / (2 : ℝ) ^ n := by
  set Sstar := Icc (2 ^ (16 * n)) (2 ^ (16 * n + 1))
  have hp1 : 2 ^ (16 * n + 1) = 2 * 2 ^ (16 * n) := by rw [pow_succ']
  have hp2 : 2 ^ (16 * n + 2) = 4 * 2 ^ (16 * n) := by rw [pow_succ', pow_succ']; ring
  have h15_16 : 2 ^ (15 * n) ≤ 2 ^ (16 * n) := Nat.pow_le_pow_right (by decide) (by omega)
  have hS_card : 2 ^ (16 * n) ≤ Sstar.card := by
    rw [Nat.card_Icc, hp1]; omega
  have hS_ne : Sstar.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) hS_card)
  have hw_big : 2 ^ (16 * n + 1) + 2 ^ (15 * n) < w05 n := by
    unfold w05
    have h1 : 2 ^ (16 * n + 1) + 2 ^ (15 * n) < 2 ^ (16 * n + 2) := by
      have : 0 < 2 ^ (16 * n) := by positivity
      omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
  let B0 : ℝ := 4368 * C_U * (r_max : ℝ) * (N05 n : ℝ)
  let B1 : ℝ := 52368 * C_U * (N05 n : ℝ)
  have hB0_pos : 0 < B0 := by
    have hrpos : (0 : ℝ) < (r_max : ℝ) := by exact_mod_cast (by omega : 0 < r_max)
    have hNpos : (0 : ℝ) < (N05 n : ℝ) := by exact_mod_cast N05_pos n
    positivity
  have hB1_pos : 0 < B1 := by
    have hNpos : (0 : ℝ) < (N05 n : ℝ) := by exact_mod_cast N05_pos n
    positivity
  let phi0 : ℕ → ℝ := fun s =>
    ∑ j ∈ range (2 ^ n), ((qFwd U n j (w05 n - s)) ^ 2 + (qBwd U n j s) ^ 2)
  let Ar : ℕ → ℕ → ℝ := fun r s =>
    (1 / (2 : ℝ) ^ r) * ∑ u ∈ Icc 1 (2 ^ r), ∑ j ∈ range (2 ^ n),
      ((qFwd U n j (w05 n - s) - qFwd U n j (w05 n - s - u)) ^ 2 +
       (qBwd U n j s - qBwd U n j (s - u)) ^ 2)
  let Psi : ℕ → ℝ := fun s =>
    phi0 s * ((2 : ℝ) ^ (16 * n) / B0) + (∑ r ∈ range (15 * n + 1), Ar r s) * ((2 : ℝ) ^ n / B1)
  have hsum0 : (∑ s ∈ Sstar, phi0 s) ≤ B0 := by
    have h1 := blocks_prefix_l2 (T := w05 n) hn (by linarith) hr_lo le_rfl hμ hgap hl2
    have hrew : (∑ s ∈ Sstar, phi0 s) =
        (∑ j ∈ range (2 ^ n), ∑ s ∈ Sstar, (qFwd U n j (w05 n - s)) ^ 2) +
        (∑ j ∈ range (2 ^ n), ∑ s ∈ Sstar, (qBwd U n j s) ^ 2) := by
      dsimp only [phi0]; rw [sum_comm]; simp_rw [sum_add_distrib]
    rw [hrew]
    have hle_fwd : ∀ j ∈ range (2 ^ n),
        (∑ s ∈ Sstar, (qFwd U n j (w05 n - s)) ^ 2) ≤ ∑ t ∈ Icc 1 (w05 n), (qFwd U n j t) ^ 2 := by
      intro j _
      have hw_gt : 2 ^ (16 * n + 1) < w05 n := lt_of_le_of_lt (Nat.le_add_right _ _) hw_big
      have himg : Sstar.image (fun s => w05 n - s) ⊆ Icc 1 (w05 n) := by
        intro t ht; rcases mem_image.mp ht with ⟨s, hs, rfl⟩
        have hs2 : s ≤ 2 ^ (16 * n + 1) := (mem_Icc.mp hs).2
        exact mem_Icc.mpr ⟨by omega, Nat.sub_le _ _⟩
      have hinj : Set.InjOn (fun s => w05 n - s) (Sstar : Set ℕ) := by
        intro s₁ hs₁ s₂ hs₂ h
        have h1 : s₁ ≤ 2 ^ (16 * n + 1) := (mem_Icc.mp hs₁).2
        have h2 : s₂ ≤ 2 ^ (16 * n + 1) := (mem_Icc.mp hs₂).2
        dsimp only at h; omega
      calc
        (∑ s ∈ Sstar, (qFwd U n j (w05 n - s)) ^ 2)
          = ∑ t ∈ Sstar.image (fun s => w05 n - s), (qFwd U n j t) ^ 2 :=
              (sum_image (f := fun t => (qFwd U n j t) ^ 2) hinj).symm
        _ ≤ ∑ t ∈ Icc 1 (w05 n), (qFwd U n j t) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => sq_nonneg _
    have hle_bwd : ∀ j ∈ range (2 ^ n),
        (∑ s ∈ Sstar, (qBwd U n j s) ^ 2) ≤ ∑ t ∈ Icc 1 (w05 n), (qBwd U n j t) ^ 2 := by
      intro j _
      have hw_gt : 2 ^ (16 * n + 1) < w05 n := lt_of_le_of_lt (Nat.le_add_right _ _) hw_big
      have hsub : Sstar ⊆ Icc 1 (w05 n) := by
        intro s hs
        have hs1 : 2 ^ (16 * n) ≤ s := (mem_Icc.mp hs).1
        have hs2 : s ≤ 2 ^ (16 * n + 1) := (mem_Icc.mp hs).2
        have : 1 ≤ 2 ^ (16 * n) := Nat.one_le_pow _ _ (by decide)
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have hcomb :
        (∑ j ∈ range (2 ^ n), ∑ s ∈ Sstar, (qFwd U n j (w05 n - s)) ^ 2) +
        (∑ j ∈ range (2 ^ n), ∑ s ∈ Sstar, (qBwd U n j s) ^ 2) ≤
        ∑ j ∈ range (2 ^ n), ∑ t ∈ Icc 1 (w05 n), ((qFwd U n j t) ^ 2 + (qBwd U n j t) ^ 2) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun j hj => ?_
      rw [sum_add_distrib]; exact add_le_add (hle_fwd j hj) (hle_bwd j hj)
    have hN : (2 : ℝ) ^ n * (w05 n : ℝ) = (N05 n : ℝ) := by exact_mod_cast N05_eq_mul_w05 n
    have hmin : (min (w05 n) r_max : ℝ) ≤ (r_max : ℝ) := min_le_right _ _
    have hr1 : (1 : ℝ) ≤ (r_max : ℝ) := by exact_mod_cast (by omega : 1 ≤ r_max)
    have hstep := hcomb.trans h1
    dsimp only [B0]
    nlinarith [Nat.cast_nonneg (α := ℝ) (N05 n)]
  have hsum1 : (∑ s ∈ Sstar, ∑ r ∈ range (15 * n + 1), Ar r s) ≤ B1 * (2 : ℝ) ^ (15 * n) := by
    rw [sum_comm]
    have hper_r : ∀ r ∈ range (15 * n + 1),
        (∑ s ∈ Sstar, Ar r s) ≤ (32 + 13060 * C_U) * (2 : ℝ) ^ r * (N05 n : ℝ) := by
      intro r hr
      have hrle : r ≤ 15 * n := Nat.lt_succ_iff.mp (mem_range.mp hr)
      have h2r_le : 2 ^ r ≤ 2 ^ (15 * n) := Nat.pow_le_pow_right (by decide) hrle
      dsimp only [Ar]
      rw [← mul_sum, sum_comm]
      have hper_u : ∀ u ∈ Icc 1 (2 ^ r),
          (∑ s ∈ Sstar, ∑ j ∈ range (2 ^ n),
            ((qFwd U n j (w05 n - s) - qFwd U n j (w05 n - s - u)) ^ 2 +
             (qBwd U n j s - qBwd U n j (s - u)) ^ 2)) ≤
          (32 + 13060 * C_U) * (2 : ℝ) ^ r * (N05 n : ℝ) := by
        intro u hu
        have hu1 : 1 ≤ u := (mem_Icc.mp hu).1
        have hu2 : u ≤ 2 ^ r := (mem_Icc.mp hu).2
        have huw : u ≤ w05 n := by omega
        have hw1 := blocks_window_l2 (h := u) hn (by linarith) hr_lo hu1 huw hμ hgap hl2
        rw [sum_comm]
        have hle_j : ∀ j ∈ range (2 ^ n),
            (∑ s ∈ Sstar,
              ((qFwd U n j (w05 n - s) - qFwd U n j (w05 n - s - u)) ^ 2 +
               (qBwd U n j s - qBwd U n j (s - u)) ^ 2)) ≤
            ∑ x ∈ Icc u (w05 n),
              ((qFwd U n j x - qFwd U n j (x - u)) ^ 2 +
               (qBwd U n j x - qBwd U n j (x - u)) ^ 2) := by
          intro j _
          rw [sum_add_distrib, sum_add_distrib]
          refine add_le_add ?_ ?_
          · have himg : Sstar.image (fun s => w05 n - s) ⊆ Icc u (w05 n) := by
              intro x hx; rcases mem_image.mp hx with ⟨s, hs, rfl⟩
              simp only [Sstar, mem_Icc] at hs ⊢; omega
            have hinj : Set.InjOn (fun s => w05 n - s) (Sstar : Set ℕ) := by
              intro s₁ hs₁ s₂ hs₂ h; simp only [mem_coe, Sstar, mem_Icc] at hs₁ hs₂
              dsimp only at h; omega
            calc
              (∑ s ∈ Sstar, (qFwd U n j (w05 n - s) - qFwd U n j (w05 n - s - u)) ^ 2)
                = ∑ x ∈ Sstar.image (fun s => w05 n - s), (qFwd U n j x - qFwd U n j (x - u)) ^ 2 :=
                    (sum_image (f := fun x => (qFwd U n j x - qFwd U n j (x - u)) ^ 2) hinj).symm
              _ ≤ ∑ x ∈ Icc u (w05 n), (qFwd U n j x - qFwd U n j (x - u)) ^ 2 :=
                  sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => sq_nonneg _
          · have hsub : Sstar ⊆ Icc u (w05 n) := by
              intro s hs; simp only [Sstar, mem_Icc] at hs ⊢; omega
            exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
        have huR : (u : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast hu2
        exact (sum_le_sum hle_j).trans (hw1.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) (N05 n)]))
      calc
        (1 / (2 : ℝ) ^ r) * ∑ u ∈ Icc 1 (2 ^ r), ∑ s ∈ Sstar, ∑ j ∈ range (2 ^ n),
            ((qFwd U n j (w05 n - s) - qFwd U n j (w05 n - s - u)) ^ 2 +
             (qBwd U n j s - qBwd U n j (s - u)) ^ 2)
          ≤ (1 / (2 : ℝ) ^ r) * ∑ _u ∈ Icc 1 (2 ^ r), (32 + 13060 * C_U) * (2 : ℝ) ^ r * (N05 n : ℝ) :=
              mul_le_mul_of_nonneg_left (sum_le_sum hper_u) (by positivity)
        _ = (32 + 13060 * C_U) * (2 : ℝ) ^ r * (N05 n : ℝ) := by
              have h1r : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
              have hcard : (Icc 1 (2 ^ r)).card = 2 ^ r := by rw [Nat.card_Icc]; omega
              rw [sum_const, hcard, nsmul_eq_mul]
              push_cast
              have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
              field_simp [h2pos.ne']
    calc
      (∑ r ∈ range (15 * n + 1), ∑ s ∈ Sstar, Ar r s)
        ≤ ∑ r ∈ range (15 * n + 1), (32 + 13060 * C_U) * (2 : ℝ) ^ r * (N05 n : ℝ) := sum_le_sum hper_r
      _ = (32 + 13060 * C_U) * (N05 n : ℝ) * ∑ r ∈ range (15 * n + 1), (2 : ℝ) ^ r := by
            rw [mul_sum]; refine sum_congr rfl fun r _ => by ring
      _ ≤ (32 + 13060 * C_U) * (N05 n : ℝ) * (2 * (2 : ℝ) ^ (15 * n)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1), pow_succ]; linarith
      _ ≤ B1 * (2 : ℝ) ^ (15 * n) := by
            dsimp only [B1]
            have hcoeff : (32 + 13060 * C_U) * 2 ≤ 52368 * C_U := by linarith
            have hnn : 0 ≤ (N05 n : ℝ) * (2 : ℝ) ^ (15 * n) := by positivity
            nlinarith
  obtain ⟨s, hs, hmin⟩ := exists_mul_card_le_sum hS_ne Psi
  have hPsi_sum : (∑ x ∈ Sstar, Psi x) ≤ 2 * (Sstar.card : ℝ) := by
    dsimp only [Psi]
    rw [sum_add_distrib, ← sum_mul, ← sum_mul]
    have hS_R : (2 : ℝ) ^ (16 * n) ≤ (Sstar.card : ℝ) := by exact_mod_cast hS_card
    have h1 : (∑ x ∈ Sstar, phi0 x) * ((2 : ℝ) ^ (16 * n) / B0) ≤ (2 : ℝ) ^ (16 * n) := by
      calc
        _ ≤ B0 * ((2 : ℝ) ^ (16 * n) / B0) := mul_le_mul_of_nonneg_right hsum0 (by positivity)
        _ = (2 : ℝ) ^ (16 * n) := by field_simp [hB0_pos.ne']
    have h2 : (∑ x ∈ Sstar, ∑ r ∈ range (15 * n + 1), Ar r x) * ((2 : ℝ) ^ n / B1) ≤ (2 : ℝ) ^ (16 * n) := by
      calc
        _ ≤ (B1 * (2 : ℝ) ^ (15 * n)) * ((2 : ℝ) ^ n / B1) := mul_le_mul_of_nonneg_right hsum1 (by positivity)
        _ = (2 : ℝ) ^ (16 * n) := by
            have hpow : (2 : ℝ) ^ (15 * n) * (2 : ℝ) ^ n = (2 : ℝ) ^ (16 * n) := by
              rw [← pow_add]; congr 1; omega
            field_simp [hB1_pos.ne']; linarith
    linarith
  have hS_pos : (0 : ℝ) < (Sstar.card : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 2 ^ (16 * n)) hS_card)
  have hPsi_le : Psi s ≤ 2 := by nlinarith
  have hphi0_nn : 0 ≤ phi0 s := sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hAr_nn : ∀ r, 0 ≤ Ar r s := fun r =>
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  refine ⟨s, hs, ?_, ?_⟩
  · have hterm1 : phi0 s * ((2 : ℝ) ^ (16 * n) / B0) ≤ 2 := by
      have h2nn : 0 ≤ (∑ r ∈ range (15 * n + 1), Ar r s) * ((2 : ℝ) ^ n / B1) :=
        mul_nonneg (sum_nonneg fun r _ => hAr_nn r) (by positivity)
      dsimp only [Psi] at hPsi_le; linarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (16 * n) := by positivity
    rw [le_div_iff₀ h2pos]
    have := mul_div_assoc (phi0 s) ((2 : ℝ) ^ (16 * n)) B0
    rw [← this, div_le_iff₀ hB0_pos] at hterm1
    dsimp only [B0] at hterm1
    linarith
  · intro r hr
    have hterm2 : (∑ k ∈ range (15 * n + 1), Ar k s) * ((2 : ℝ) ^ n / B1) ≤ 2 := by
      have h1nn : 0 ≤ phi0 s * ((2 : ℝ) ^ (16 * n) / B0) := mul_nonneg hphi0_nn (by positivity)
      dsimp only [Psi] at hPsi_le; linarith
    have hsingle : Ar r s ≤ ∑ k ∈ range (15 * n + 1), Ar k s :=
      single_le_sum (fun k _ => hAr_nn k) (mem_range.mpr (Nat.lt_succ_of_le hr))
    have hAr_le : Ar r s * ((2 : ℝ) ^ n / B1) ≤ 2 :=
      (mul_le_mul_of_nonneg_right hsingle (by positivity)).trans hterm2
    have h2npos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h2rpos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hAr_le2 : Ar r s ≤ 2 * B1 / (2 : ℝ) ^ n := by
      rw [le_div_iff₀ h2npos]
      have := mul_div_assoc (Ar r s) ((2 : ℝ) ^ n) B1
      rw [← this, div_le_iff₀ hB1_pos] at hAr_le
      linarith
    dsimp only [Ar] at hAr_le2
    rw [one_div_mul_eq_div, div_le_iff₀ h2rpos] at hAr_le2
    calc
      _ ≤ (2 * B1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ r := hAr_le2
      _ = 104736 * C_U * (2 : ℝ) ^ r * (N05 n : ℝ) / (2 : ℝ) ^ n := by dsimp only [B1]; ring

/-! ### 4. Per-Block Forward/Backward Picks + Spaced Top-Up + Helper Identities -/

def blkFwd (U : Finset ℕ) (n s j : ℕ) : Finset ℕ :=
  ((Icc 1 (w05 n - s)).filter (fun k => qPick (fwdSup U n j) (dBlk n j) k = true)).image
    (fun k => j * w05 n + k)

def blkBwd (U : Finset ℕ) (n s j : ℕ) : Finset ℕ :=
  ((Icc 1 s).filter (fun k => qPick (bwdSup U n j) (dBlk n j) k = true)).image
    (fun k => (j + 1) * w05 n + 1 - k)

lemma blkFwd_subset (U : Finset ℕ) (n s j : ℕ) :
    blkFwd U n s j ⊆ U ∩ Ioc (j * w05 n) (j * w05 n + (w05 n - s)) := by
  intro x hx
  rcases mem_image.mp hx with ⟨k, hk, rfl⟩
  simp only [mem_filter, mem_Icc] at hk
  have hsup := qPick_subset _ _ hk.2
  simp only [fwdSup, decide_eq_true_eq] at hsup
  exact mem_inter.mpr ⟨hsup, mem_Ioc.mpr ⟨by omega, by omega⟩⟩

lemma blkBwd_subset (U : Finset ℕ) (n s j : ℕ) (hs : s ≤ w05 n) :
    blkBwd U n s j ⊆ U ∩ Ioc ((j + 1) * w05 n - s) ((j + 1) * w05 n) := by
  intro x hx
  rcases mem_image.mp hx with ⟨k, hk, rfl⟩
  simp only [mem_filter, mem_Icc] at hk
  have hsup := qPick_subset _ _ hk.2
  simp only [bwdSup, decide_eq_true_eq] at hsup
  have hjb : (j + 1) * w05 n = j * w05 n + w05 n := by ring
  exact mem_inter.mpr ⟨hsup.2, mem_Ioc.mpr ⟨by omega, by omega⟩⟩

lemma blkFwd_inter_Ioc_card (U : Finset ℕ) (n s j a b : ℕ) (hb : b ≤ w05 n - s) :
    (blkFwd U n s j ∩ Ioc (j * w05 n + a) (j * w05 n + b)).card =
      ((Ioc a b).filter (fun k => qPick (fwdSup U n j) (dBlk n j) k = true)).card := by
  refine (card_bij (fun k _ => j * w05 n + k) ?_ ?_ ?_).symm
  · intro k hk; simp only [mem_filter, mem_Ioc] at hk
    refine mem_inter.mpr ⟨mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hk.2⟩, rfl⟩,
      mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  · intro k₁ _ k₂ _ h; omega
  · intro x hx; simp only [mem_inter, blkFwd, mem_image, mem_filter, mem_Icc, mem_Ioc] at hx
    rcases hx.1 with ⟨k, ⟨⟨_, _⟩, hpk⟩, rfl⟩
    exact ⟨k, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hpk⟩, rfl⟩

lemma blkBwd_inter_Ioc_card (U : Finset ℕ) (n s j a b : ℕ) (hs : s ≤ w05 n) (hb : b ≤ s) :
    (blkBwd U n s j ∩ Ioc ((j + 1) * w05 n - b) ((j + 1) * w05 n - a)).card =
      ((Ioc a b).filter (fun k => qPick (bwdSup U n j) (dBlk n j) k = true)).card := by
  have hjb : (j + 1) * w05 n = j * w05 n + w05 n := by ring
  refine (card_bij (fun k _ => (j + 1) * w05 n + 1 - k) ?_ ?_ ?_).symm
  · intro k hk; simp only [mem_filter, mem_Ioc] at hk
    refine mem_inter.mpr ⟨mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hk.2⟩, rfl⟩,
      mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  · intro k₁ hk₁ k₂ hk₂ h; simp only [mem_filter, mem_Ioc] at hk₁ hk₂; omega
  · intro x hx; simp only [mem_inter, blkBwd, mem_image, mem_filter, mem_Icc, mem_Ioc] at hx
    rcases hx.1 with ⟨k, ⟨⟨hk1, hk2⟩, hpk⟩, rfl⟩
    exact ⟨k, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hpk⟩, rfl⟩

lemma blkFwd_card (U : Finset ℕ) (n s j : ℕ) :
    ((blkFwd U n s j).card : ℝ) = ((w05 n - s : ℕ) : ℝ) * dBlk n j - qFwd U n j (w05 n - s) := by
  have h1 : (blkFwd U n s j).card =
      ((Icc 1 (w05 n - s)).filter (fun k => qPick (fwdSup U n j) (dBlk n j) k = true)).card := by
    unfold blkFwd; exact card_image_of_injective _ (fun _ _ h => by omega)
  rw [h1]
  have hc := qState_conservation (fwdSup U n j) (dBlk n j) (w05 n - s)
  unfold qFwd; linarith

lemma blkBwd_card (U : Finset ℕ) (n s j : ℕ) (hs : s ≤ w05 n) :
    ((blkBwd U n s j).card : ℝ) = (s : ℝ) * dBlk n j - qBwd U n j s := by
  have hjb : (j + 1) * w05 n = j * w05 n + w05 n := by ring
  have h1 : (blkBwd U n s j).card =
      ((Icc 1 s).filter (fun k => qPick (bwdSup U n j) (dBlk n j) k = true)).card := by
    unfold blkBwd
    refine card_image_of_injOn fun k₁ hk₁ k₂ hk₂ h => ?_
    simp only [mem_coe, mem_filter, mem_Icc] at hk₁ hk₂; omega
  rw [h1]
  have hc := qState_conservation (bwdSup U n j) (dBlk n j) s
  unfold qBwd; linarith

lemma blk_deficit_eq (U : Finset ℕ) (n s j : ℕ) (hs : s ≤ w05 n) :
    (blkFwd U n s j).card + (blkBwd U n s j).card ≤ mBlk n j ∧
    ((mBlk n j - ((blkFwd U n s j).card + (blkBwd U n s j).card) : ℕ) : ℝ) =
      qFwd U n j (w05 n - s) + qBwd U n j s := by
  have hwpos : (0 : ℝ) < (w05 n : ℝ) := by exact_mod_cast w05_pos n
  have hfc := blkFwd_card U n s j
  have hbc := blkBwd_card U n s j hs
  have hq1 : 0 ≤ qFwd U n j (w05 n - s) := qState_nonneg _ (by unfold dBlk; positivity) _
  have hq2 : 0 ≤ qBwd U n j s := qState_nonneg _ (by unfold dBlk; positivity) _
  have hsumR : ((blkFwd U n s j).card : ℝ) + ((blkBwd U n s j).card : ℝ) +
      (qFwd U n j (w05 n - s) + qBwd U n j s) = (mBlk n j : ℝ) := by
    have hws : ((w05 n - s : ℕ) : ℝ) + (s : ℝ) = (w05 n : ℝ) := by
      rw [Nat.cast_sub hs]; ring
    have hmd : (w05 n : ℝ) * dBlk n j = (mBlk n j : ℝ) := by
      unfold dBlk; exact mul_div_cancel₀ _ hwpos.ne'
    nlinarith
  have hle : (blkFwd U n s j).card + (blkBwd U n s j).card ≤ mBlk n j := by
    have hleR : (((blkFwd U n s j).card + (blkBwd U n s j).card : ℕ) : ℝ) ≤ (mBlk n j : ℝ) := by
      push_cast; linarith
    exact_mod_cast hleR
  refine ⟨hle, ?_⟩
  rw [Nat.cast_sub hle]; push_cast; linarith

/-- Existence of spaced top-up `Top_j ⊆ (U ∩ Ioc (mid_j - 2^(18*n)) mid_j) \ blkFwd_j` of size `Q_j`. -/
lemma exists_blk_topup {n r_max s j : ℕ} {U : Finset ℕ}
    (hn : 20 ≤ n) (hr_lo : (40 : ℝ) * L05 n ≤ (r_max : ℝ))
    (hj : j < 2 ^ n) (hs : s ≤ 2 ^ (16 * n + 1))
    (hgap : ∀ u r : ℕ, r_max ≤ r → r ≤ u → u ≤ N05 n →
      (2 / 5 : ℝ) / L05 n * (r : ℝ) ≤ ((U ∩ Ioc (u - r) u).card : ℝ))
    (hQfit : (mBlk n j - ((blkFwd U n s j).card + (blkBwd U n s j).card)) * (20 * r_max) ≤ 2 ^ (18 * n)) :
    let Q := mBlk n j - ((blkFwd U n s j).card + (blkBwd U n s j).card)
    let mid := (j + 1) * w05 n - s
    let M := 2 ^ (18 * n)
    let step := if Q = 0 then M else M / Q
    ∃ top : Finset ℕ,
      top ⊆ (U ∩ Ioc (mid - M) mid) \ blkFwd U n s j ∧
      top.card = Q ∧
      (∀ r < Q, (top ∩ Ioc ((mid - M) + r * step) ((mid - M) + (r + 1) * step)).card ≤ 1) ∧
      top ⊆ Ioc (mid - M) ((mid - M) + Q * step) := by
  intro Q mid M step
  have hw_big : M + s ≤ w05 n := by
    dsimp only [M]; unfold w05
    have h1 : 2 ^ (18 * n) + 2 ^ (16 * n + 1) ≤ 2 ^ (18 * n + 1) := by
      have : 2 ^ (16 * n + 1) ≤ 2 ^ (18 * n) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ']; omega
    exact le_trans (Nat.add_le_add_left hs _) (le_trans h1 (Nat.pow_le_pow_right (by decide) (by omega)))
  have hmid_eq : mid = j * w05 n + (w05 n - s) := by
    dsimp only [mid]
    rw [show (j + 1) * w05 n = j * w05 n + w05 n by ring]
    exact Nat.add_sub_assoc (by omega) _
  have hmid_ge : j * w05 n + M ≤ mid := by omega
  by_cases hQ0 : Q = 0
  · refine ⟨∅, empty_subset _, by simp [hQ0], fun r hr => by omega, empty_subset _⟩
  · have hQpos : 1 ≤ Q := Nat.pos_of_ne_zero hQ0
    have hstep_eq : step = M / Q := by simp only [step, hQ0, ↓reduceIte]
    have hstep_ge : 20 * r_max ≤ step := by
      rw [hstep_eq]
      exact (Nat.le_div_iff_mul_le hQpos).mpr (by rw [mul_comm]; exact hQfit)
    have hrm_pos : 1 ≤ r_max := by
      have hL100 : (100 : ℝ) ≤ L05 n := by
        have h1 := (L05_bounds (by omega : 10 ≤ n)).1
        have h2 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have : (1 : ℝ) ≤ (r_max : ℝ) := by linarith
      exact_mod_cast this
    have hstep1 : 1 ≤ step := by omega
    have hfit : Q * step ≤ mid - (mid - M) := by
      rw [hstep_eq]
      have h1 : Q * (M / Q) ≤ M := Nat.mul_div_le M Q
      omega
    let avail := (U ∩ Ioc (mid - M) mid) \ blkFwd U n s j
    have hav_sub : avail ⊆ Ioc (mid - M) mid := fun x hx => (mem_inter.mp (mem_sdiff.mp hx).1).2
    have hhas : ∀ r < Q, (avail ∩ Ioc ((mid - M) + r * step) ((mid - M) + (r + 1) * step)).Nonempty := by
      intro r hr
      set a := (mid - M) + r * step
      set b := (mid - M) + (r + 1) * step
      have hab : b = a + step := by dsimp [a, b]; ring
      have hb_le_mid : b ≤ mid := by
        have : (r + 1) * step ≤ Q * step := Nat.mul_le_mul_right step hr
        omega
      have ha_ge_jw : j * w05 n ≤ a := by omega
      have hIoc_sub : Ioc a b ⊆ Ioc (mid - M) mid := Ioc_subset_Ioc (by omega) hb_le_mid
      have hLpos := L05_pos (by omega : 10 ≤ n)
      have hb_le_N : b ≤ N05 n := by
        have : (j + 1) * w05 n ≤ N05 n := by rw [← N05_eq_mul_w05]; exact Nat.mul_le_mul_right _ hj
        omega
      have hU_lo : (2 / 5 : ℝ) / L05 n * (step : ℝ) ≤ ((U ∩ Ioc a b).card : ℝ) := by
        have heq : b - step = a := by omega
        rw [← heq]
        exact hgap b step (by omega) (by omega) hb_le_N
      have hF_hi : ((blkFwd U n s j ∩ Ioc a b).card : ℝ) < (2 / 5 : ℝ) / L05 n * (step : ℝ) := by
        have ha' : a = j * w05 n + (a - j * w05 n) := by omega
        have hb' : b = j * w05 n + (b - j * w05 n) := by omega
        have hb_ws : b - j * w05 n ≤ w05 n - s := by omega
        rw [ha', hb', blkFwd_inter_Ioc_card U n s j (a - j * w05 n) (b - j * w05 n) hb_ws]
        have hsub := qState_sub_eq (fwdSup U n j) (dBlk n j) (a := a - j * w05 n) (b := b - j * w05 n) (by omega)
        have hlen : (b - j * w05 n) - (a - j * w05 n) = step := by omega
        rw [hlen] at hsub
        have hd_hi := (dBlk_bounds (by omega : 10 ≤ n) j).2
        have hd_le_25 : dBlk n j ≤ (2 / 5 : ℝ) / L05 n := by
          refine hd_hi.trans ?_; rw [div_le_div_iff₀ (by positivity) hLpos]; linarith
        have hq_nn : 0 ≤ qState (fwdSup U n j) (dBlk n j) (b - j * w05 n) :=
          qState_nonneg _ (by unfold dBlk; positivity) _
        have hq_a : qState (fwdSup U n j) (dBlk n j) (a - j * w05 n) ≤ 1 + (r_max : ℝ) * dBlk n j :=
          qState_le_one_add (by unfold dBlk; positivity)
            (fun r' hr' hra => (mul_le_mul_of_nonneg_right hd_le_25 (Nat.cast_nonneg r')).trans
              (fwdSup_gap hgap hj hr' hra (by omega)))
        have hstepR : 20 * (r_max : ℝ) ≤ (step : ℝ) := by exact_mod_cast hstep_ge
        have hstep_big : 800 * L05 n ≤ (step : ℝ) := by linarith
        have h1_le : (1 : ℝ) ≤ (1 / 800 : ℝ) / L05 n * (step : ℝ) := by
          have : (1 / 800 : ℝ) / L05 n * (800 * L05 n) = 1 := by field_simp [hLpos.ne']
          nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 800) hLpos.le]
        have hrm_d : (r_max : ℝ) * dBlk n j ≤ (7 / 400 : ℝ) / L05 n * (step : ℝ) := by
          calc
            (r_max : ℝ) * dBlk n j ≤ ((step : ℝ) / 20) * ((7 : ℝ) / (20 * L05 n)) :=
              mul_le_mul (by linarith) hd_hi (by unfold dBlk; positivity) (by positivity)
            _ = (7 / 400 : ℝ) / L05 n * (step : ℝ) := by ring
        have hst_d : (step : ℝ) * dBlk n j ≤ (7 / 20 : ℝ) / L05 n * (step : ℝ) := by
          calc
            (step : ℝ) * dBlk n j ≤ (step : ℝ) * ((7 : ℝ) / (20 * L05 n)) :=
              mul_le_mul_of_nonneg_left hd_hi (Nat.cast_nonneg step)
            _ = (7 / 20 : ℝ) / L05 n * (step : ℝ) := by ring
        have hcoeff : ((7 / 20 : ℝ) + 1 / 800 + 7 / 400) < 2 / 5 := by norm_num
        have hcoeff' : ((7 / 20 : ℝ) / L05 n + (1 / 800 : ℝ) / L05 n + (7 / 400 : ℝ) / L05 n) * (step : ℝ) <
            (2 / 5 : ℝ) / L05 n * (step : ℝ) := by
          have hst_pos : (0 : ℝ) < (step : ℝ) := by exact_mod_cast hstep1
          have : ((7 / 20 : ℝ) + 1 / 800 + 7 / 400) / L05 n < (2 / 5 : ℝ) / L05 n :=
            div_lt_div_of_pos_right hcoeff hLpos
          have heq' : (7 / 20 : ℝ) / L05 n + (1 / 800 : ℝ) / L05 n + (7 / 400 : ℝ) / L05 n =
              ((7 / 20 : ℝ) + 1 / 800 + 7 / 400) / L05 n := by ring
          rw [heq']; exact mul_lt_mul_of_pos_right this hst_pos
        linarith
      have hlt_card : (blkFwd U n s j ∩ Ioc a b).card < (U ∩ Ioc a b).card := by
        exact_mod_cast lt_of_lt_of_le hF_hi hU_lo
      have hne_sdiff : ((U ∩ Ioc a b) \ (blkFwd U n s j ∩ Ioc a b)).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
        have := card_le_card hemp; omega
      obtain ⟨x, hx⟩ := hne_sdiff
      simp only [mem_sdiff, mem_inter] at hx
      refine ⟨x, mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨hx.1.1, hIoc_sub hx.1.2⟩,
        fun hf => hx.2 ⟨hf, hx.1.2⟩⟩, hx.1.2⟩⟩
    obtain ⟨top, htop_sub, htop_card, htop_bkt⟩ := exists_spaced_topup hstep1 hfit hav_sub hhas
    refine ⟨top, htop_sub, htop_card, fun r hr => (htop_bkt r hr).le, ?_⟩
    intro x hx
    have hdisj_bkt : Set.PairwiseDisjoint (range Q : Set ℕ)
        (fun r => top ∩ Ioc ((mid - M) + r * step) ((mid - M) + (r + 1) * step)) := by
      intro r₁ _ r₂ _ hne
      rw [Function.onFun, disjoint_left]
      intro y hy₁ hy₂
      have h1 := mem_Ioc.mp (mem_inter.mp hy₁).2
      have h2 := mem_Ioc.mp (mem_inter.mp hy₂).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (r₁ + 1) * step ≤ r₂ * step := Nat.mul_le_mul_right step hlt; omega
      · have : (r₂ + 1) * step ≤ r₁ * step := Nat.mul_le_mul_right step hgt; omega
    have hbiU_card : ((range Q).biUnion (fun r => top ∩ Ioc ((mid - M) + r * step) ((mid - M) + (r + 1) * step))).card = Q := by
      rw [card_biUnion hdisj_bkt]
      calc
        _ = ∑ _r ∈ range Q, 1 := sum_congr rfl fun r hr => htop_bkt r (mem_range.mp hr)
        _ = Q := by simp
    have hbiU_sub : (range Q).biUnion (fun r => top ∩ Ioc ((mid - M) + r * step) ((mid - M) + (r + 1) * step)) ⊆ top := by
      intro y hy; rcases mem_biUnion.mp hy with ⟨_, _, hy'⟩; exact (mem_inter.mp hy').1
    have hbiU_eq : (range Q).biUnion (fun r => top ∩ Ioc ((mid - M) + r * step) ((mid - M) + (r + 1) * step)) = top :=
      eq_of_subset_of_card_le hbiU_sub (by omega)
    rw [← hbiU_eq] at hx
    rcases mem_biUnion.mp hx with ⟨r, hr, hxr⟩
    have hrQ : r < Q := mem_range.mp hr
    have hI := mem_Ioc.mp (mem_inter.mp hxr).2
    have : (r + 1) * step ≤ Q * step := Nat.mul_le_mul_right step hrQ
    exact mem_Ioc.mpr ⟨by omega, by omega⟩

/-- Exact window discrepancy identity for a set `S ⊆ Icc 1 N` with `S.card = m`. -/
lemma D_a05_eq_prefix_diff {N m h x : ℕ} {S : Finset ℕ} (hm : 0 < m)
    (hSsub : S ⊆ Icc 1 N) (_hScard : S.card = m) :
    let P : ℕ → ℝ := fun t => ((S ∩ Icc 1 t).card : ℝ) - (t : ℝ) * ((m : ℝ) / (N : ℝ))
    TH.D (a05 N m S) N h x = ((N : ℝ) / (m : ℝ)) * (P (min x N) - P (min (x - h) N)) := by
  intro P
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  by_cases hN0 : N = 0
  · subst hN0; simp [TH.D, P]
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN0
  unfold TH.D
  have hIoc_eq : Ioc (x - h) (min x N) = Ioc (min (x - h) N) (min x N) := by
    ext i; simp only [mem_Ioc]; omega
  rw [hIoc_eq]
  have hsum : (∑ i ∈ Ioc (min (x - h) N) (min x N), a05 N m S i) =
      ((N : ℝ) / (m : ℝ)) * ((S ∩ Ioc (min (x - h) N) (min x N)).card : ℝ) -
      (((min x N - min (x - h) N : ℕ) : ℝ)) := by
    unfold a05
    rw [sum_sub_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
    congr 1
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 1; congr 1
    exact congrArg Finset.card (by ext i; simp [mem_filter, mem_inter, and_comm])
  rw [hsum]
  have hle : min (x - h) N ≤ min x N := min_le_min_right N (Nat.sub_le x h)
  have hpart : S ∩ Icc 1 (min x N) = (S ∩ Icc 1 (min (x - h) N)) ∪ (S ∩ Ioc (min (x - h) N) (min x N)) := by
    ext i; simp only [mem_union, mem_inter, mem_Icc, mem_Ioc]
    constructor
    · intro ⟨hiS, hi1, hi2⟩
      by_cases hle' : i ≤ min (x - h) N
      · exact Or.inl ⟨hiS, hi1, hle'⟩
      · exact Or.inr ⟨hiS, by omega, hi2⟩
    · rintro (⟨hiS, hi1, hi2⟩ | ⟨hiS, hi1, hi2⟩)
      · exact ⟨hiS, hi1, le_trans hi2 hle⟩
      · exact ⟨hiS, (mem_Icc.mp (hSsub hiS)).1, hi2⟩
  have hdisj : Disjoint (S ∩ Icc 1 (min (x - h) N)) (S ∩ Ioc (min (x - h) N) (min x N)) := by
    rw [disjoint_left]; intro i h1 h2
    simp only [mem_inter, mem_Icc, mem_Ioc] at h1 h2; omega
  have hcard_eq : ((S ∩ Ioc (min (x - h) N) (min x N)).card : ℝ) =
      ((S ∩ Icc 1 (min x N)).card : ℝ) - ((S ∩ Icc 1 (min (x - h) N)).card : ℝ) := by
    have := card_union_of_disjoint hdisj
    rw [← hpart] at this
    have hcast : ((S ∩ Icc 1 (min x N)).card : ℝ) =
        ((S ∩ Icc 1 (min (x - h) N)).card : ℝ) + ((S ∩ Ioc (min (x - h) N) (min x N)).card : ℝ) := by
      exact_mod_cast this
    linarith
  rw [hcard_eq, Nat.cast_sub hle]
  dsimp only [P]
  field_simp [hmR, hNR]
  ring

lemma log_ratio_small_h {n h : ℕ} (_hn : 10 ≤ n) (hh1 : 1 ≤ h) (hh : h ≤ 2 ^ (15 * n)) :
    (1 / 4 : ℝ) * L05 n ≤ Real.log (2 * (N05 n : ℝ) / (h : ℝ)) := by
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
  have hmul : 2 ^ (5 * n) * h ≤ 2 * N05 n := by
    calc
      2 ^ (5 * n) * h ≤ 2 ^ (5 * n) * 2 ^ (15 * n) := Nat.mul_le_mul_left _ hh
      _ = N05 n := by unfold N05; rw [← pow_add]; congr 1; omega
      _ ≤ 2 * N05 n := Nat.le_mul_of_pos_left _ (by decide)
  have hdiv : (2 : ℝ) ^ (5 * n) ≤ 2 * (N05 n : ℝ) / (h : ℝ) := by
    rw [le_div_iff₀ hhpos]
    have hcast : ((2 ^ (5 * n) * h : ℕ) : ℝ) ≤ ((2 * N05 n : ℕ) : ℝ) := Nat.cast_le.mpr hmul
    push_cast at hcast; exact hcast
  have hlog := Real.log_le_log (by positivity) hdiv
  rw [Real.log_pow] at hlog
  rw [L05_eq]
  push_cast at hlog
  linarith

lemma log_ratio_large_h {n h : ℕ} (hh1 : 1 ≤ h) (hhN : h ≤ N05 n) :
    (1 / 2 : ℝ) ≤ Real.log (2 * (N05 n : ℝ) / (h : ℝ)) := by
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
  have h2le : (2 : ℝ) ≤ 2 * (N05 n : ℝ) / (h : ℝ) := by
    rw [le_div_iff₀ hhpos]
    have hcast : ((2 * h : ℕ) : ℝ) ≤ ((2 * N05 n : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.mul_le_mul_left 2 hhN)
    push_cast at hcast; linarith
  exact TH.lo_log2.trans (Real.log_le_log (by norm_num) h2le)

lemma exists_dyadic_cover {n h : ℕ} (hh1 : 1 ≤ h) (hh : h ≤ 2 ^ (15 * n)) :
    ∃ r ≤ 15 * n, h ≤ 2 ^ r ∧ 2 ^ r ≤ 2 * h := by
  have hex : ∃ r, h ≤ 2 ^ r := ⟨15 * n, hh⟩
  set r := Nat.find hex with hr_def
  have hr : h ≤ 2 ^ r := Nat.find_spec hex
  have hrle : r ≤ 15 * n := Nat.find_min' hex hh
  refine ⟨r, hrle, hr, ?_⟩
  cases hr_eq : r with
  | zero => rw [hr_eq] at hr; simp at hr ⊢; omega
  | succ k =>
    have hlt : 2 ^ k < h := Nat.lt_of_not_le (Nat.find_min hex (by omega : k < Nat.find hex))
    rw [pow_succ']; omega

end X05Macro
