import Mathlib
import Conjectures.Goldbach.FctCube9.QuadSplit

-- SPDX-License-Identifier: Apache-2.0
-- For OeisA232616.conjecture_3, The Formal Conjectures Authors.
-- The cubic order and lifting argument are adapted from zhilizeng6648,
-- LebesgueNagellOddPrime.Case3. The polynomial, unit and bounds are different.
-- The factorization in Z[sqrt(3)] uses the verified FctCube9 quadratic descent.
namespace PowerPlus.Mordell

/-- The order Z[t] / (t^3 - 3t - 4), represented as c0 + c1*t + c2*t^2. -/
structure ZCubic where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
deriving DecidableEq

namespace ZCubic

lemma ext {x y : ZCubic} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) : x = y := by
  cases x; cases y; simp only at h0 h1 h2; subst h0 h1 h2; rfl

def add (x y : ZCubic) : ZCubic := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩
def neg (x : ZCubic) : ZCubic := ⟨-x.c0, -x.c1, -x.c2⟩
def sub (x y : ZCubic) : ZCubic := ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩
def mul (x y : ZCubic) : ZCubic :=
  ⟨x.c0 * y.c0 + 4 * (x.c1 * y.c2 + x.c2 * y.c1),
   x.c0 * y.c1 + x.c1 * y.c0 + 3 * (x.c1 * y.c2 + x.c2 * y.c1) + 4 * x.c2 * y.c2,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 + 3 * x.c2 * y.c2⟩

instance : Zero ZCubic := ⟨⟨0, 0, 0⟩⟩
instance : One ZCubic := ⟨⟨1, 0, 0⟩⟩
instance : Add ZCubic := ⟨add⟩
instance : Neg ZCubic := ⟨neg⟩
instance : Sub ZCubic := ⟨sub⟩
instance : Mul ZCubic := ⟨mul⟩

@[simp] lemma zero_c0 : (0 : ZCubic).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : ZCubic).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : ZCubic).c2 = 0 := rfl
@[simp] lemma one_c0 : (1 : ZCubic).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : ZCubic).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : ZCubic).c2 = 0 := rfl
@[simp] lemma add_c0 (x y : ZCubic) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_c1 (x y : ZCubic) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma add_c2 (x y : ZCubic) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] lemma neg_c0 (x : ZCubic) : (-x).c0 = -x.c0 := rfl
@[simp] lemma neg_c1 (x : ZCubic) : (-x).c1 = -x.c1 := rfl
@[simp] lemma neg_c2 (x : ZCubic) : (-x).c2 = -x.c2 := rfl
@[simp] lemma sub_c0 (x y : ZCubic) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] lemma sub_c1 (x y : ZCubic) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] lemma sub_c2 (x y : ZCubic) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] lemma mul_c0 (x y : ZCubic) :
    (x * y).c0 = x.c0 * y.c0 + 4 * (x.c1 * y.c2 + x.c2 * y.c1) := rfl
@[simp] lemma mul_c1 (x y : ZCubic) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 + 3 * (x.c1 * y.c2 + x.c2 * y.c1) + 4 * x.c2 * y.c2 := rfl
@[simp] lemma mul_c2 (x y : ZCubic) :
    (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 + 3 * x.c2 * y.c2 := rfl

instance : CommRing ZCubic :=
  { add_assoc := fun a b c => by apply ext <;> simp <;> ring
    zero_add := fun a => by apply ext <;> simp, add_zero := fun a => by apply ext <;> simp
    nsmul := nsmulRec
    zsmul := zsmulRec, add_comm := fun a b => by apply ext <;> simp <;> ring
    neg_add_cancel := fun a => by apply ext <;> simp
    sub_eq_add_neg := fun a b => by apply ext <;> simp <;> ring
    mul_assoc := fun a b c => by apply ext <;> simp <;> ring
    one_mul := fun a => by apply ext <;> simp
    mul_one := fun a => by apply ext <;> simp
    left_distrib := fun a b c => by apply ext <;> simp <;> ring
    right_distrib := fun a b c => by apply ext <;> simp <;> ring
    zero_mul := fun a => by apply ext <;> simp
    mul_zero := fun a => by apply ext <;> simp
    mul_comm := fun a b => by apply ext <;> simp <;> ring }

@[simp] lemma natCast_c0 (n : ℕ) : (n : ZCubic).c0 = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [ih]

@[simp] lemma natCast_c1 (n : ℕ) : (n : ZCubic).c1 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [ih]

@[simp] lemma natCast_c2 (n : ℕ) : (n : ZCubic).c2 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [ih]

@[simp] lemma intCast_c0 (n : ℤ) : (n : ZCubic).c0 = n := by
  cases n with
  | ofNat k => simp
  | negSucc k => simp [Int.cast_negSucc]; omega

@[simp] lemma intCast_c1 (n : ℤ) : (n : ZCubic).c1 = 0 := by
  cases n with
  | ofNat k => simp
  | negSucc k => simp [Int.cast_negSucc]

@[simp] lemma intCast_c2 (n : ℤ) : (n : ZCubic).c2 = 0 := by
  cases n with
  | ofNat k => simp
  | negSucc k => simp [Int.cast_negSucc]

def norm (z : ZCubic) : ℤ :=
  z.c0 ^ 3 + 6 * z.c0 ^ 2 * z.c2 - 3 * z.c0 * z.c1 ^ 2 - 12 * z.c0 * z.c1 * z.c2
    + 9 * z.c0 * z.c2 ^ 2 + 4 * z.c1 ^ 3 - 12 * z.c1 * z.c2 ^ 2 + 16 * z.c2 ^ 3

lemma norm_mul (x y : ZCubic) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_c0, mul_c1, mul_c2]
  ring

lemma norm_one : norm 1 = 1 := by decide

lemma norm_linear (u v : ℤ) : norm ⟨u, v, 0⟩ = u ^ 3 - 3 * u * v ^ 2 + 4 * v ^ 3 := by
  simp only [norm]
  ring

def eps : ZCubic := ⟨-7, 1, 1⟩
def epsInv : ZCubic := ⟨9, 11, 5⟩

lemma eps_mul_epsInv : eps * epsInv = 1 := by decide
lemma epsInv_mul_eps : epsInv * eps = 1 := by decide
lemma norm_eps : norm eps = 1 := by decide
lemma norm_epsInv : norm epsInv = 1 := by decide

def epsUnit : ZCubicˣ := ⟨eps, epsInv, eps_mul_epsInv, epsInv_mul_eps⟩

noncomputable def val (t : ℝ) (z : ZCubic) : ℝ :=
  (z.c0 : ℝ) + (z.c1 : ℝ) * t + (z.c2 : ℝ) * t ^ 2

noncomputable def re2 (t : ℝ) (z : ZCubic) : ℝ :=
  (z.c0 : ℝ) - (t / 2) * (z.c1 : ℝ) + (-(t ^ 2) / 2 + 3) * (z.c2 : ℝ)

noncomputable def im2 (t : ℝ) (z : ZCubic) : ℝ :=
  (z.c1 : ℝ) - t * (z.c2 : ℝ)

lemma val_one (t : ℝ) : val t 1 = 1 := by simp [val]

lemma val_mul {t : ℝ} (ht : t ^ 3 - 3 * t - 4 = 0) (x y : ZCubic) :
    val t (x * y) = val t x * val t y := by
  simp only [val, mul_c0, mul_c1, mul_c2]
  push_cast
  linear_combination -(x.c1 * y.c2 + x.c2 * y.c1 + x.c2 * y.c2 * t) * ht

lemma val_norm_factor {t : ℝ} (ht : t ^ 3 - 3 * t - 4 = 0) (z : ZCubic) :
    val t z * (re2 t z ^ 2 + (3 * t ^ 2 / 4 - 3) * im2 t z ^ 2) = (norm z : ℝ) := by
  simp only [val, re2, im2, norm]
  push_cast
  linear_combination
    ((z.c2 : ℝ) ^ 3 * t ^ 3 - 3 * (z.c2 : ℝ) ^ 3 * t + 4 * (z.c2 : ℝ) ^ 3
      - 3 * (z.c1 : ℝ) * (z.c2 : ℝ) ^ 2 + (z.c1 : ℝ) ^ 3
      - 3 * (z.c0 : ℝ) * (z.c1 : ℝ) * (z.c2 : ℝ)) * ht

private lemma exists_cubic_root :
    ∃ t : ℝ, (2195 / 1000 : ℝ) ≤ t ∧ t ≤ 2196 / 1000 ∧ t ^ 3 - 3 * t - 4 = 0 := by
  let f : ℝ → ℝ := fun x => x ^ 3 - 3 * x - 4
  have hcont : ContinuousOn f (Set.Icc (2195 / 1000) (2196 / 1000)) := by
    unfold f; fun_prop
  have hlo : f (2195 / 1000) ≤ 0 := by unfold f; norm_num
  have hhi : 0 ≤ f (2196 / 1000) := by unfold f; norm_num
  have h0 : (0 : ℝ) ∈ Set.Icc (f (2195 / 1000)) (f (2196 / 1000)) := ⟨hlo, hhi⟩
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc (by norm_num) hcont h0
  exact ⟨t, ht_mem.1, ht_mem.2, ht_eq⟩


set_option maxHeartbeats 1000000 in
private lemma box_norm_one_check :
    ∀ (a : Fin 17) (b : Fin 15) (c : Fin 6),
      norm ⟨(a.val : ℤ) - 3, (b.val : ℤ) - 2, (c.val : ℤ)⟩ = 1 →
      (a.val = 4 ∧ b.val = 2 ∧ c.val = 0) ∨ (a.val = 12 ∧ b.val = 13 ∧ c.val = 5) := by
  decide +kernel

set_option maxHeartbeats 800000 in
private lemma unit_in_fundamental_interval {t : ℝ}
    (ht_lo : (2195 / 1000 : ℝ) ≤ t) (ht_hi : t ≤ 2196 / 1000) (ht : t ^ 3 - 3 * t - 4 = 0)
    {z : ZCubic} (hn : norm z = 1) (hv1 : 1 ≤ val t z) (hv2 : val t z < val t epsInv) :
    z = 1 := by
  have hv_hi : val t epsInv < 58 := by
    simp only [val, epsInv]
    push_cast
    nlinarith
  have hv_lt : val t z < 58 := lt_trans hv2 hv_hi
  have hfac := val_norm_factor ht z
  rw [hn, Int.cast_one] at hfac
  have hS : (61 / 100 : ℝ) ≤ 3 * t ^ 2 / 4 - 3 := by nlinarith
  have hquad_le : re2 t z ^ 2 + (3 * t ^ 2 / 4 - 3) * im2 t z ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (re2 t z), sq_nonneg (im2 t z)]
  have hre2_sq : re2 t z ^ 2 ≤ 1 := by nlinarith [sq_nonneg (im2 t z)]
  have hre2_lo : -1 ≤ re2 t z := by nlinarith
  have hre2_hi : re2 t z ≤ 1 := by nlinarith
  have him2_sq : im2 t z ^ 2 ≤ 1.65 := by nlinarith [sq_nonneg (re2 t z)]
  have him2_lo : -(1.3 : ℝ) ≤ im2 t z := by nlinarith
  have him2_hi : im2 t z ≤ 1.3 := by nlinarith
  have hdiff : val t z - re2 t z = (3 * t / 2) * im2 t z + (3 * t ^ 2 - 3) * (z.c2 : ℝ) := by
    simp only [val, re2, im2]; ring
  have hterm_lo : -(4.3 : ℝ) ≤ (3 * t / 2) * im2 t z := by nlinarith
  have hterm_hi : (3 * t / 2) * im2 t z ≤ 4.3 := by nlinarith
  have hc2_lo_r : -(1 : ℝ) < (z.c2 : ℝ) := by
    by_contra! h
    nlinarith only [hdiff, hv1, hre2_hi, hterm_hi,
      mul_le_mul_of_nonneg_left h (show 0 ≤ 3 * t ^ 2 - 3 by nlinarith),
      show 11 ≤ 3 * t ^ 2 - 3 by nlinarith]
  have hc2_hi_r : (z.c2 : ℝ) < 6 := by
    by_contra! h
    nlinarith only [hdiff, hv_lt, hre2_lo, hterm_lo,
      mul_le_mul_of_nonneg_left h (show 0 ≤ 3 * t ^ 2 - 3 by nlinarith),
      show 11 ≤ 3 * t ^ 2 - 3 by nlinarith]
  have hc2_lo : 0 ≤ z.c2 := by
    have : (-1 : ℤ) < z.c2 := by exact_mod_cast hc2_lo_r
    omega
  have hc2_hi : z.c2 ≤ 5 := by
    have : z.c2 < 6 := by exact_mod_cast hc2_hi_r
    omega
  have h0 : (0 : ℝ) ≤ z.c2 := by exact_mod_cast hc2_lo
  have h5 : (z.c2 : ℝ) ≤ 5 := by exact_mod_cast hc2_hi
  have hc1_lo : -2 ≤ z.c1 := by
    have hl : (-2 : ℝ) ≤ (z.c1 : ℝ) := by
      simp only [im2] at him2_lo
      nlinarith
    exact_mod_cast hl
  have hc1_hi : z.c1 ≤ 12 := by
    have hl : (z.c1 : ℝ) < 13 := by
      simp only [im2] at him2_hi
      nlinarith
    have : z.c1 < 13 := by exact_mod_cast hl
    omega
  have hid : (z.c0 : ℝ) = re2 t z + (t / 2) * im2 t z + (t^2 - 3) * z.c2 := by
    simp only [re2, im2]; ring
  have hl : 0 ≤ t^2 - 3 := by nlinarith
  have hu : t^2 - 3 ≤ 2 := by nlinarith
  have hc0_lo : -3 ≤ z.c0 := by
    have h : (-3 : ℝ) ≤ (z.c0 : ℝ) := by
      nlinarith [mul_nonneg hl h0]
    exact_mod_cast h
  have hc0_hi : z.c0 ≤ 13 := by
    have h : (z.c0 : ℝ) ≤ 13 := by
      nlinarith [mul_le_mul hu h5 h0 (by norm_num)]
    exact_mod_cast h
  let a : Fin 17 := ⟨(z.c0 + 3).toNat, by omega⟩
  let b : Fin 15 := ⟨(z.c1 + 2).toNat, by omega⟩
  let c : Fin 6 := ⟨z.c2.toNat, by omega⟩
  have hz_eq : z = ⟨(a.val : ℤ) - 3, (b.val : ℤ) - 2, (c.val : ℤ)⟩ := by
    apply ext <;> dsimp [a, b, c] <;> omega
  rw [hz_eq] at hn
  rcases box_norm_one_check a b c hn with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · rw [hz_eq, ha, hb, hc]; rfl
  · exfalso
    have hz_eps : z = epsInv := by rw [hz_eq, ha, hb, hc]; rfl
    rw [hz_eps] at hv2
    exact lt_irrefl _ hv2

private lemma norm_one_eq_zpow_eps {z : ZCubic} (hn : norm z = 1) :
    ∃ n : ℤ, z = ((epsUnit ^ n : ZCubicˣ) : ZCubic) := by
  obtain ⟨t, ht_lo, ht_hi, ht⟩ := exists_cubic_root
  have hv_pos : 0 < val t z := by
    have hfac := val_norm_factor ht z
    rw [hn, Int.cast_one] at hfac
    have hS : (0 : ℝ) < 3 * t ^ 2 / 4 - 3 := by nlinarith
    have hnn : 0 ≤ re2 t z ^ 2 + (3 * t ^ 2 / 4 - 3) * im2 t z ^ 2 := by positivity
    nlinarith
  have hE_gt : 1 < val t epsInv := by
    simp only [val, epsInv]; push_cast; nlinarith
  have hE_pos : 0 < val t epsInv := by linarith
  have hlogE : 0 < Real.log (val t epsInv) := Real.log_pos hE_gt
  have hval_zpow : ∀ m : ℤ, val t ((epsUnit ^ m : ZCubicˣ) : ZCubic) = (val t epsInv) ^ (-m) := by
    have hval_nat : ∀ k : ℕ, val t (epsInv ^ k) = (val t epsInv) ^ k := by
      intro k
      induction k with
      | zero => simp [val_one]
      | succ k ih => rw [pow_succ, pow_succ, val_mul ht, ih]
    have hval_eps : val t eps * val t epsInv = 1 := by
      rw [← val_mul ht, eps_mul_epsInv, val_one]
    have hval_eps_nat : ∀ k : ℕ, val t (eps ^ k) = (val t epsInv) ^ (-(k : ℤ)) := by
      intro k
      induction k with
      | zero => simp [val_one]
      | succ k ih =>
        rw [pow_succ, val_mul ht, ih, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, pow_succ]
        field_simp
        nlinarith
    intro m
    cases m with
    | ofNat k =>
      simpa [epsUnit] using hval_eps_nat k
    | negSucc k =>
      have h1 : ((epsUnit ^ Int.negSucc k : ZCubicˣ) : ZCubic) = epsInv ^ (k + 1) := by
        rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
        rfl
      rw [h1, hval_nat]
      have : -Int.negSucc k = ((k + 1 : ℕ) : ℤ) := by omega
      rw [this, zpow_natCast]
  let k : ℤ := ⌊Real.log (val t z) / Real.log (val t epsInv)⌋
  have hk_le : (k : ℝ) ≤ Real.log (val t z) / Real.log (val t epsInv) := Int.floor_le _
  have hk_lt : Real.log (val t z) / Real.log (val t epsInv) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  let w : ZCubic := z * ((epsUnit ^ k : ZCubicˣ) : ZCubic)
  have hw_norm : norm w = 1 := by
    have hnorm_zpow : ∀ m : ℤ, norm ((epsUnit ^ m : ZCubicˣ) : ZCubic) = 1 := by
      intro m
      have h1 : ((epsUnit ^ m : ZCubicˣ) : ZCubic) * ((epsUnit ^ (-m) : ZCubicˣ) : ZCubic) = 1 := by
        rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
      have h2 := congrArg norm h1
      rw [norm_mul, norm_one] at h2
      have h3 : norm ((epsUnit ^ m : ZCubicˣ) : ZCubic) = 1 ∨
                norm ((epsUnit ^ m : ZCubicˣ) : ZCubic) = -1 := Int.mul_eq_one_iff_eq_one_or_neg_one.mp h2 |>.imp And.left And.left
      -- Use val_norm_factor to see norm > 0
      have hv_m : 0 < val t ((epsUnit ^ m : ZCubicˣ) : ZCubic) := by
        rw [hval_zpow]; exact zpow_pos hE_pos (-m)
      have hfm := val_norm_factor ht ((epsUnit ^ m : ZCubicˣ) : ZCubic)
      have hS : (0 : ℝ) < 3 * t ^ 2 / 4 - 3 := by nlinarith
      have hnn : 0 ≤ re2 t ((epsUnit ^ m : ZCubicˣ) : ZCubic) ^ 2 +
          (3 * t ^ 2 / 4 - 3) * im2 t ((epsUnit ^ m : ZCubicˣ) : ZCubic) ^ 2 := by positivity
      rcases h3 with h3 | h3
      · exact h3
      · exfalso; rw [h3] at hfm; push_cast at hfm; nlinarith
    rw [norm_mul, hn, hnorm_zpow, mul_one]
  have hw_val : val t w = val t z * (val t epsInv) ^ (-k) := by
    rw [val_mul ht, hval_zpow]
  have hw_ge : 1 ≤ val t w := by
    rw [hw_val, zpow_neg, ← div_eq_mul_inv, one_le_div (zpow_pos hE_pos k)]
    rw [← Real.exp_log hv_pos, ← Real.rpow_intCast, Real.rpow_def_of_pos hE_pos]
    apply Real.exp_le_exp.mpr
    have := (le_div_iff₀ hlogE).mp hk_le
    linarith
  have hw_lt : val t w < val t epsInv := by
    rw [hw_val, zpow_neg, ← div_eq_mul_inv, div_lt_iff₀ (zpow_pos hE_pos k), mul_comm]
    rw [← Real.exp_log hv_pos, ← Real.rpow_intCast, ← Real.rpow_add_one hE_pos.ne',
        Real.rpow_def_of_pos hE_pos]
    apply Real.exp_lt_exp.mpr
    have := (div_lt_iff₀ hlogE).mp hk_lt
    linarith
  have hw_one : w = 1 := unit_in_fundamental_interval ht_lo ht_hi ht hw_norm hw_ge hw_lt
  refine ⟨-k, ?_⟩
  have hmul : w * ((epsUnit ^ (-k) : ZCubicˣ) : ZCubic) = z := by
    dsimp only [w]
    rw [mul_assoc]
    have : ((epsUnit ^ k : ZCubicˣ) : ZCubic) * ((epsUnit ^ (-k) : ZCubicˣ) : ZCubic) = 1 := by
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    rw [this, mul_one]
  rw [hw_one, one_mul] at hmul
  exact hmul.symm

/-! ### 3-adic Skolem lifting lemma on ZCubic -/

private lemma cube_lift {e : ℕ} (he : 1 ≤ e) (w : ZCubic) :
    ∃ w' : ZCubic,
      (1 + ((3 : ℤ) ^ e : ZCubic) * w) ^ 3 = 1 + ((3 : ℤ) ^ (e + 1) : ZCubic) * w' ∧
      w'.c2 % 3 = w.c2 % 3 := by
  let t : ZCubic := ((3 : ℤ) ^ e : ZCubic)
  have hpow : (1 + t * w) ^ 3 = 1 + (3 : ZCubic) * t * w + (3 : ZCubic) * t ^ 2 * w ^ 2 + t ^ 3 * w ^ 3 := by
    ring
  have h1 : (3 : ZCubic) * t = ((3 : ℤ) ^ (e + 1) : ZCubic) := by
    dsimp only [t]; push_cast; rw [pow_succ]; ring
  have h2 : (3 : ZCubic) * t ^ 2 = ((3 : ℤ) ^ (e + 1) : ZCubic) * ((3 : ℤ) ^ e : ZCubic) := by
    dsimp only [t]; push_cast; rw [pow_succ]; ring
  have h3 : t ^ 3 = ((3 : ℤ) ^ (e + 1) : ZCubic) * ((3 : ℤ) ^ (2 * e - 1) : ZCubic) := by
    dsimp only [t]
    rw [← Int.cast_pow, ← Int.cast_pow]
    have hnat' : ((3 : ℤ) ^ e) ^ 3 = (3 : ℤ) ^ (e + 1) * (3 : ℤ) ^ (2 * e - 1) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [hnat', Int.cast_mul, Int.cast_pow, Int.cast_pow]
  let w' : ZCubic := w + ((3 : ℤ) ^ e : ZCubic) * w ^ 2 + ((3 : ℤ) ^ (2 * e - 1) : ZCubic) * w ^ 3
  refine ⟨w', ?_, ?_⟩
  · rw [hpow, h1, h2, h3]
    dsimp only [w']
    ring
  · have hdvd1 : (3 : ℤ) ∣ (3 : ℤ) ^ e := dvd_pow_self 3 (by omega)
    have hdvd2 : (3 : ℤ) ∣ (3 : ℤ) ^ (2 * e - 1) := dvd_pow_self 3 (by omega)
    obtain ⟨k1, hk1⟩ := hdvd1
    obtain ⟨k2, hk2⟩ := hdvd2
    have hc2 : w'.c2 = w.c2 + (3 : ℤ) ^ e * (w ^ 2).c2 + (3 : ℤ) ^ (2 * e - 1) * (w ^ 3).c2 := by
      dsimp only [w']
      rw [← Int.cast_pow, ← Int.cast_pow]
      simp only [add_c2, mul_c2, intCast_c0, intCast_c1, intCast_c2]
      ring
    rw [hc2, hk1, hk2]
    have hrew : w.c2 + 3 * k1 * (w ^ 2).c2 + 3 * k2 * (w ^ 3).c2 =
        w.c2 + 3 * (k1 * (w ^ 2).c2 + k2 * (w ^ 3).c2) := by ring
    rw [hrew, Int.add_mul_emod_self_left]

private lemma pow_coprime_lift {e : ℕ} (_he : 1 ≤ e) (w : ZCubic) (q : ℕ) :
    ∃ r : ZCubic,
      (1 + ((3 : ℤ) ^ e : ZCubic) * w) ^ q =
        1 + ((3 : ℤ) ^ e : ZCubic) * ((q : ZCubic) * w + ((3 : ℤ) ^ e : ZCubic) * r) := by
  induction q with
  | zero => exact ⟨0, by simp⟩
  | succ q ih =>
    obtain ⟨r, hr⟩ := ih
    let t : ZCubic := ((3 : ℤ) ^ e : ZCubic)
    refine ⟨r + (q : ZCubic) * w ^ 2 + t * r * w, ?_⟩
    rw [pow_succ, hr]
    push_cast
    dsimp only [t]
    ring

private lemma pow_three_pow_lift (d : ZCubic) (k : ℕ) :
    ∃ w : ZCubic,
      (1 + (3 : ZCubic) * d) ^ (3 ^ k) = 1 + ((3 : ℤ) ^ (k + 1) : ZCubic) * w ∧
      w.c2 % 3 = d.c2 % 3 := by
  induction k with
  | zero =>
    exact ⟨d, by simp, rfl⟩
  | succ k ih =>
    obtain ⟨w, hw, hmod⟩ := ih
    rw [pow_succ, pow_mul, hw]
    obtain ⟨w', hw', hmod'⟩ := cube_lift (by omega : 1 ≤ k + 1) w
    exact ⟨w', hw', hmod'.trans hmod⟩

private lemma pow_pos_c2_ne_zero (d : ZCubic) (hd : d.c2 % 3 ≠ 0) {m : ℕ} (hm : 0 < m) :
    ((1 + (3 : ZCubic) * d) ^ m).c2 ≠ 0 := by
  have hfact : ∃ k q : ℕ, m = 3 ^ k * q ∧ q % 3 ≠ 0 := by
    induction m using Nat.strong_induction_on with
    | ind n ih =>
      by_cases h3 : n % 3 = 0
      · have hn3 : 0 < n / 3 := by omega
        have hlt : n / 3 < n := by omega
        obtain ⟨k, q, hq, hq3⟩ := ih (n / 3) hlt hn3
        refine ⟨k + 1, q, ?_, hq3⟩
        rw [pow_succ', mul_assoc, ← hq]
        omega
      · exact ⟨0, n, by simp, h3⟩
  obtain ⟨k, q, rfl, hq3⟩ := hfact
  rw [pow_mul]
  obtain ⟨w, hw, hmod⟩ := pow_three_pow_lift d k
  rw [hw]
  obtain ⟨r, hr⟩ := pow_coprime_lift (by omega : 1 ≤ k + 1) w q
  rw [hr]
  have hc2 : (1 + ((3 : ℤ) ^ (k + 1) : ZCubic) * ((q : ZCubic) * w + ((3 : ℤ) ^ (k + 1) : ZCubic) * r)).c2 =
      (3 : ℤ) ^ (k + 1) * ((q : ℤ) * w.c2 + (3 : ℤ) ^ (k + 1) * r.c2) := by
    have hqcast : (q : ZCubic) = ((q : ℤ) : ZCubic) := by simp
    rw [hqcast, ← Int.cast_pow]
    simp only [add_c2, one_c2, mul_c2, intCast_c0, intCast_c1, intCast_c2]
    ring
  rw [hc2]
  intro h0
  have h3pow_ne : (3 : ℤ) ^ (k + 1) ≠ 0 := by positivity
  have hinner : (q : ℤ) * w.c2 + (3 : ℤ) ^ (k + 1) * r.c2 = 0 :=
    (mul_eq_zero.mp h0).resolve_left h3pow_ne
  have hdvd3 : (3 : ℤ) ∣ (3 : ℤ) ^ (k + 1) := dvd_pow_self 3 (by omega)
  obtain ⟨t, ht⟩ := hdvd3
  have hmod0 : ((q : ℤ) * w.c2) % 3 = 0 := by
    rw [ht] at hinner
    have : (q : ℤ) * w.c2 = 3 * (-(t * r.c2)) := by linarith
    rw [this]
    omega
  have hq_mod : (q : ℤ) % 3 ≠ 0 := by omega
  have hw_mod : w.c2 % 3 ≠ 0 := by omega
  have hmul_mod : ((q : ℤ) * w.c2) % 3 = (((q : ℤ) % 3) * (w.c2 % 3)) % 3 := Int.mul_emod _ _ _
  rw [hmul_mod] at hmod0
  have h1 : (q : ℤ) % 3 = 1 ∨ (q : ℤ) % 3 = 2 := by omega
  have h2 : w.c2 % 3 = 1 ∨ w.c2 % 3 = 2 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at hmod0 <;> norm_num at hmod0


private lemma eps_pow {x d : ZCubic} (h : x ^ 3 = 1 + (3 : ZCubic) * d)
    (hd : d.c2 % 3 ≠ 0) (h1 : x.c2 % 3 ≠ 0) (h2 : (x ^ 2).c2 % 3 ≠ 0)
    {k : ℕ} (hk : (x ^ k).c2 = 0) : k = 0 := by
  let q := k / 3
  let r := k % 3
  have eq : k = 3 * q + r := by omega
  obtain ⟨v, hv⟩ := pow_coprime_lift (e := 1) (by decide) d q
  have hx : (x ^ 3) ^ q = 1 + (3 : ZCubic) * ((q : ZCubic) * d + (3 : ZCubic) * v) := by
    rw [h]
    simpa only [Int.cast_ofNat, pow_one] using hv
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with hr | hr | hr
  · rw [eq, hr, Nat.add_zero, pow_mul, h] at hk
    have : q = 0 := by
      by_contra he
      exact pow_pos_c2_ne_zero d hd (by omega : 0 < q) hk
    omega
  · rw [eq, hr, pow_add, pow_mul, hx, pow_one, add_mul, one_mul,
        mul_assoc, add_c2, show (3 : ZCubic) = ((3 : ℤ) : ZCubic) from rfl] at hk
    simp only [mul_c2, intCast_c0, intCast_c1, intCast_c2, zero_mul,
      mul_zero, add_zero] at hk
    omega
  · rw [eq, hr, pow_add, pow_mul, hx, add_mul, one_mul,
        mul_assoc, add_c2, show (3 : ZCubic) = ((3 : ℤ) : ZCubic) from rfl] at hk
    simp only [mul_c2, intCast_c0, intCast_c1, intCast_c2, zero_mul,
      mul_zero, add_zero] at hk
    omega

private lemma eps_zpow_c2_eq_zero {n : ℤ} (hc2 : ((epsUnit ^ n : ZCubicˣ) : ZCubic).c2 = 0) :
    n = 0 := by
  cases n with
  | ofNat k =>
    change (eps ^ k).c2 = 0 at hc2
    have := eps_pow (x := eps) (d := ⟨-152, 1, 31⟩) (by decide) (by decide)
      (by decide) (by decide) hc2
    subst k; rfl
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val] at hc2
    have := eps_pow (x := epsInv) (d := ⟨9944, 11987, 5459⟩) (k := k + 1)
      (by decide) (by decide) (by decide) (by decide) hc2
    omega

theorem thue (a b : ℤ) (h : a^3 + 9*a*b^2 + 6*a^2*b + 6*b^3 = 1) :
    a = 1 ∧ b = 0 := by
  have hn : norm ⟨a + 2*b, b, 0⟩ = 1 := by
    rw [norm_linear]
    linarith only [h]
  obtain ⟨n, he⟩ := norm_one_eq_zpow_eps hn
  have hz : n = 0 := eps_zpow_c2_eq_zero (by rw [← he])
  rw [hz, zpow_zero, Units.val_one] at he
  have ha : a + 2*b = 1 := congrArg c0 he
  have hb : b = 0 := congrArg c1 he
  omega

end ZCubic
end PowerPlus.Mordell

namespace PowerPlus

open FctCube9.Quad

/-- The integral point with positive abscissa on the curve has abscissa one. -/
theorem no_mordell_three {x y : ℕ} (hx : 1 < x) (he : x ^ 3 + 3 = y ^ 2) : False := by
  have hy2 : y % 2 = 0 := by
    have h4 : ∀ i j : ZMod 4, i ^ 3 + 3 = j ^ 2 → j.val % 2 = 0 := by decide
    have h := h4 x y (by simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using congrArg (fun z : ℕ => (z : ZMod 4)) he)
    rw [ZMod.val_natCast] at h
    omega
  have hy3 : y % 3 ≠ 0 := by
    have h9 : ∀ i j : ZMod 9, i ^ 3 + 3 = j ^ 2 → j.val % 3 ≠ 0 := by decide
    have h := h9 x y (by simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using congrArg (fun z : ℕ => (z : ZMod 9)) he)
    rw [ZMod.val_natCast] at h
    omega
  let z : R := ⟨y, 1⟩
  have ht : (x : ℤ) ^ 3 + 3 = (y : ℤ) ^ 2 := by exact_mod_cast he
  have hn : z.norm = (x : ℤ) ^ 3 := by
    simp only [Zsqrtd.norm_def, z]
    linarith only [ht]
  have hc : IsCoprime z (star z) :=
    coprime_conj (show IsCoprime (y : ℤ) 1 from isCoprime_one_right)
      (norm_cop z (by simp only [z]; omega) (by simp only [z]; omega))
  have hy : 2 < y := by
    by_contra! h
    have hu := Nat.pow_le_pow_left h 2
    have hl := Nat.pow_le_pow_left (by omega : 2 ≤ x) 3
    omega
  obtain ⟨w, hw | hw | hw⟩ := cube_split_of_norm hn hc
  · have h : (1 : ℤ) = 3 * w.im * (w.re ^ 2 + w.im ^ 2) :=
      (congrArg Zsqrtd.im hw).trans (coordinates_cube w).2
    rw [mul_assoc] at h
    omega
  · have h := (congrArg Zsqrtd.im hw).trans (coordinates_e w).2
    obtain ⟨ha, hb⟩ := Mordell.ZCubic.thue w.re w.im h.symm
    have hy' := (congrArg Zsqrtd.re hw).trans (coordinates_e w).1
    norm_num [z, ha, hb] at hy'
    omega
  · have h := congrArg Zsqrtd.im hw
    have h' := congrArg Zsqrtd.re hw
    simp only [z, f, Zsqrtd.im_mul, Zsqrtd.re_mul, (coordinates_cube w).1,
      (coordinates_cube w).2] at h h'
    obtain ⟨ha, hb⟩ := Mordell.ZCubic.thue (-w.re) w.im (by linarith only [h])
    rw [show w.re = -1 by omega, hb] at h'
    norm_num at h'

end PowerPlus
