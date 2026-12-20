import Mathlib
import Main
import Conjectures.Goldbach.GmDirichletZeroCount
import Conjectures.Goldbach.GmSmoothingKernelMellin
import Conjectures.Goldbach.GmSmoothedExplicitFormula

-- SPDX-License-Identifier: Apache-2.0

/-! Explicit inequalities for the smoothed prime sum. -/

noncomputable section
namespace Polygonal345.PrimeSum
open Real

def top (x : ℝ) : ℝ := exp (1 / 2) * x

theorem exp_half : exp (1 / 2) ≤ 5 / 3 := by
  have h : exp (1 / 2) ^ 2 = exp 1 := by
    rw [sq, ← exp_add]
    norm_num
  nlinarith [exp_one_lt_d9]

theorem exp_quarter : exp (1 / 4) ≤ 13 / 10 := by
  have h : exp (1 / 4) ^ 2 = exp (1 / 2) := by
    rw [sq, ← exp_add]
    norm_num
  nlinarith [exp_half]

lemma above {x : ℝ} (hx : 0 ≤ x) : x ≤ top x :=
  le_mul_of_one_le_left hx (one_le_exp_iff.mpr (by norm_num))

lemma below {x : ℝ} (hx : 0 ≤ x) : top x ≤ 5 / 3 * x :=
  mul_le_mul_of_nonneg_right exp_half hx

theorem top_log {x : ℝ} (hx : 0 < x) : log (top x) = 1 / 2 + log x := by
  rw [top, log_mul (exp_pos _).ne' hx.ne', log_exp]

theorem sqrt_lower {x : ℝ} (hx : 460000 ≤ x) : 670 ≤ √x := by
  rw [le_sqrt (by norm_num) (by linarith)]
  linarith

theorem log_upper {x : ℝ} (hx : 460000 ≤ x) : log x ≤ √x / 50 := by
  have hp : 0 < x := by linarith
  have hs := sqrt_pos.mpr hp
  have h := log_le_sub_one_of_pos (show 0 < √x / 2 ^ 9 by positivity)
  rw [log_div hs.ne' (by norm_num), log_pow, log_sqrt hp.le] at h
  norm_num at h
  linarith [sqrt_lower hx, log_two_lt_d9]

private lemma log_small {a : ℝ} (ha : 0 < a) {k : ℕ} (h : a ≤ (27 / 10 : ℝ) ^ k) :
    log a ≤ (k : ℝ) := by
  apply (log_le_iff_le_exp ha).mpr
  rw [← mul_one (k : ℝ), exp_nat_mul]
  exact h.trans (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)

theorem log_2q {x q : ℝ} (hx : 0 < x) (hq : 0 < q) (hu : q ≤ 23 * x ^ 2) :
    log (q * 2) ≤ 2 * log x + 4 := by
  have h : log 46 ≤ 4 := by exact_mod_cast log_small (a := 46) (by norm_num) (k := 4) (by norm_num)
  have he := log_le_log (show 0 < q * 2 by positivity) (show q * 2 ≤ 46 * x ^ 2 by linarith)
  rw [log_mul (by norm_num : (46 : ℝ) ≠ 0) (by positivity), log_pow] at he
  norm_num at he
  linarith

theorem log_12q {x q : ℝ} (hx : 0 < x) (hq : 0 < q) (hu : q ≤ 23 * x ^ 2) :
    log (q * 12) ≤ 2 * log x + 6 := by
  have h : log 276 ≤ 6 := by exact_mod_cast log_small (a := 276) (by norm_num) (k := 6) (by norm_num)
  have he := log_le_log (show 0 < q * 12 by positivity) (show q * 12 ≤ 276 * x ^ 2 by linarith)
  rw [log_mul (by norm_num : (276 : ℝ) ≠ 0) (by positivity), log_pow] at he
  norm_num at he
  linarith

theorem error_budget {x : ℝ} (hx : 460000 ≤ x) :
    (13 * log x + 54) * √x + 16 * (3 * log x + 8) ^ 2 ≤ 43 / 100 * x := by
  have hs := sqrt_lower hx
  have hL := log_upper hx
  have hL' := log_nonneg (show 1 ≤ x by linarith)
  have h₁ : 13 * log x + 54 ≤ 0.341 * √x := by linarith
  have h₂ : 3 * log x + 8 ≤ 0.072 * √x := by linarith
  have hp := sq_sqrt (show 0 ≤ x by linarith)
  nlinarith only [mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg x),
    pow_le_pow_left₀ (show 0 ≤ 3 * log x + 8 by linarith) h₂ 2, hp, hx]

theorem pp_budget {x : ℝ} (hx : 460000 ≤ x) :
    log 4 * √(top x) + 2 * (top x) ^ (1 / 3 : ℝ) * log (top x) ≤ x / 100 := by
  have hp : 0 < x := by linarith
  have ht := above hp.le
  have ht' := below hp.le
  have hs := sqrt_lower hx
  have hq := sq_sqrt hp.le
  have hq' := sq_sqrt (show 0 ≤ top x by linarith)
  have hs' : √(top x) ≤ 1.3 * √x := by nlinarith
  have hc : (top x) ^ (1 / 3 : ℝ) ≤ √(top x) / 8 := by
    have he : 8 ≤ (top x) ^ (1/6 : ℝ) := by
      calc
        (8 : ℝ) = ((8 : ℝ) ^ (6 : ℕ)) ^ (1/6 : ℝ) := by
          rw [← rpow_natCast, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]
          norm_num
        _ ≤ _ := rpow_le_rpow (by positivity) (by norm_num; linarith) (by norm_num)
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    calc
      _ ≤ (top x) ^ (1 / 3 : ℝ) * (top x) ^ (1 / 6 : ℝ) :=
        mul_le_mul_of_nonneg_left he (rpow_nonneg (by linarith) _)
      _ = _ := by rw [← rpow_add (by linarith : 0 < top x), show (1:ℝ)/3+1/6=1/2 by norm_num,
        sqrt_eq_rpow]
  have hlogt : log (top x) ≤ 0.021 * √x := by
    rw [top_log hp]
    linarith [log_upper hx]
  have h4 : log 4 ≤ 1.4 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lt_d9]
  have h₁ := mul_le_mul h4 hs' (sqrt_nonneg _) (by norm_num)
  have h₂ := mul_le_mul (show 2 * (top x) ^ (1 / 3 : ℝ) ≤ 0.325 * √x by linarith)
    hlogt (log_nonneg (by linarith)) (by positivity)
  nlinarith only [h₁,h₂,hq, mul_le_mul_of_nonneg_right hs (sqrt_nonneg x),hx]

theorem exceptional_budget {x d : ℝ} (hx : 460000 ≤ x) (hd : 0 < d) (hu : d ≤ 67 * x ^ 2) :
    log d ≤ x / 1000 := by
  have hp : 0 < x := by linarith
  have h : log 67 ≤ 5 := by exact_mod_cast log_small (a := 67) (by norm_num) (k := 5) (by norm_num)
  have he := log_le_log hd hu
  rw [log_mul (by norm_num : (67 : ℝ) ≠ 0) (by positivity), log_pow] at he
  norm_num at he
  nlinarith [log_upper hx, sqrt_lower hx, sq_sqrt hp.le]

end Polygonal345.PrimeSum

end

noncomputable section
namespace Polygonal345.PrimeSum
open Finset Real

theorem zero_free (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (hs : 1 / 2 < s.re) (h : χ ≠ 1 ∨ s ≠ 1) : χ.LFunction s ≠ 0 := by
  rcases lt_or_ge s.re 1 with h₁|h₁
  · intro hz
    exact hs.ne' (LFunction_eq_zero_re q χ s (by linarith) h₁ hz)
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ h h₁

variable {x : ℝ} {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

def Zeros (χ : DirichletCharacter ℂ q) (T : ℝ) (Z : Finset ℂ) : Prop :=
  ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ χ.LFunction s = 0

def mult (χ : DirichletCharacter ℂ q) (s : ℂ) : ℝ :=
  (analyticOrderNatAt χ.LFunction s : ℕ)

lemma mult_nonneg (χ : DirichletCharacter ℂ q) (s : ℂ) : 0 ≤ mult χ s := by
  unfold mult
  positivity

def ker (s : ℂ) : ℂ :=
  let δ : ℝ := 1/2
  ((Complex.exp (((δ / 2 : ℝ) : ℂ) * s) - Complex.exp (((-(δ / 2) : ℝ) : ℂ) * s)) /
    ((δ : ℂ) * s)) ^ 2

def term (χ : DirichletCharacter ℂ q) (x : ℝ) (s : ℂ) : ℂ :=
  ((analyticOrderNatAt χ.LFunction s : ℕ) : ℂ) * (x : ℂ) ^ s * ker s / s

theorem count_le {Z : Finset ℂ} {T : ℝ} (hχ : χ.IsPrimitive) (hz : Zeros χ T Z)
    (ht : 2 ≤ T) (hu : T ≤ 12) (hq : 2 ≤ q) :
    ∑ s ∈ Z, mult χ s ≤ T / 3 * log q + 0.35 * log (q * T) + 6.5 := by
  obtain ⟨Z',hz',he⟩ := Conjectures.Goldbach.GmDirichletZeroCount q χ hχ T ht
  have heq : Z' = Z := by ext s; exact (hz' s).trans (hz s).symm
  subst Z'
  have hq' : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have h₁ : 0 < (q : ℝ) := by linarith
  have h₂ : 0 < T := by linarith
  have hp := Real.pi_gt_three
  have hh : T ≤ 2 * π * exp 1 := by nlinarith [exp_one_gt_d9]
  have hl : log (q * T / (2 * π * exp 1)) ≤ log q := by
    apply log_le_log (by positivity)
    rw [div_le_iff₀ (by positivity : 0 < 2 * π * exp 1)]
    exact mul_le_mul_of_nonneg_left hh h₁.le
  have hr : T / π ≤ T / 3 := by gcongr
  have he' := mul_le_mul_of_nonneg_left hl (show 0 ≤ T / π by positivity)
  have he'' := mul_le_mul_of_nonneg_right hr (log_nonneg (show 1 ≤ (q : ℝ) by linarith))
  have hb := (abs_le.mp he).2
  unfold mult
  rw [← Nat.cast_sum]
  linarith only [hb, he',he'']

theorem ker_le {s : ℂ} (hs : s.re = 1 / 2) : ‖ker s‖ ≤ 13 / 10 := by
  have hn : s ≠ 0 := by intro e; rw [e, Complex.zero_re] at hs; norm_num at hs
  obtain ⟨he,h⟩ := Conjectures.Goldbach.GmSmoothingKernelMellin (1 / 2) s (by norm_num) hn
  unfold ker
  dsimp only
  rw [← he]
  have h₀ := h.trans (min_le_left _ _)
  rw [hs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    show (1 : ℝ) / 2 * (1 / 2) = 1 / 4 by norm_num] at h₀
  exact h₀.trans exp_quarter

theorem weighted_zero {s : ℂ} {L : Finset ℂ} (hx : 0 < x)
    (hL : Zeros χ 2 L) (hs : 0 < s.re) (hs' : s.re < 1) (h₀ : χ.LFunction s = 0) :
    ‖term χ x s‖ ≤ (13 / 20 * mult χ s + (if s ∈ L then 39 / 20 * mult χ s else 0)) * √x := by
  classical
  have hr := LFunction_eq_zero_re q χ s hs hs' h₀
  have hn : 1 / 2 ≤ ‖s‖ := by linarith [s.re_le_norm]
  have hm := mult_nonneg χ s
  have hg : ‖ker s‖ / ‖s‖ ≤ 13 / 20 + (if s ∈ L then 39 / 20 else 0) := by
    rw [div_le_iff₀ (by linarith : 0 < ‖s‖)]
    split
    · linarith [ker_le hr]
    · rename_i h
      have hi : 2 < |s.im| := lt_of_not_ge fun h' => h ((hL s).mpr ⟨hs,hs',h',h₀⟩)
      linarith [s.abs_im_le_norm, ker_le hr]
  rw [term, norm_div, norm_mul, norm_mul, Complex.norm_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, hr, ← sqrt_eq_rpow]
  have he := mul_le_mul_of_nonneg_left hg (mul_nonneg hm (sqrt_nonneg x))
  change mult χ s * √x * ‖ker s‖ / ‖s‖ ≤ _
  rw [mul_div_assoc]
  apply he.trans
  split <;> exact le_of_eq (by ring)

theorem zeros_le {Z : Finset ℂ} (hx : 460000 ≤ x) (hq : 2 ≤ q) (hu : (q : ℝ) ≤ 23 * x ^ 2)
    (hχ : χ.IsPrimitive) (hz : Zeros χ 12 Z) :
    ‖∑ s ∈ Z, term χ x s‖ ≤ (10 * log x + 39) * √x := by
  classical
  have hp : 0 < x := by linarith
  have hq' : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  obtain ⟨L,hL,_⟩ := Conjectures.Goldbach.GmDirichletZeroCount q χ hχ 2 le_rfl
  have hl : Zeros χ 2 L := hL
  have h₂ := log_2q hp hq' hu
  have h₁₂ := log_12q hp hq' hu
  have hlq : log (q : ℝ) ≤ 2 * log x + 4 :=
    (log_le_log hq' (by linarith : (q : ℝ) ≤ q * 2)).trans h₂
  have hLp := log_nonneg (by linarith : 1 ≤ x)
  have h₃ : ∑ s ∈ L, mult χ s ≤ 2.1 * log x + 11 := by
    linarith only [count_le hχ hl le_rfl (by norm_num) hq,h₂,hlq,hLp]
  have h₄ : ∑ s ∈ Z, mult χ s ≤ 9 * log x + 25 := by
    linarith only [count_le hχ hz (by norm_num) le_rfl hq,h₁₂,hlq,hLp]
  have hsub : Z.filter (· ∈ L) = L := by
    ext s
    rw [Finset.mem_filter]
    refine ⟨And.right, fun h => ⟨?_,h⟩⟩
    obtain ⟨a,b,c,d⟩ := (hl s).mp h
    exact (hz s).mpr ⟨a,b,by linarith,d⟩
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ s ∈ Z, (13 / 20 * mult χ s + (if s ∈ L then 39 / 20 * mult χ s else 0)) * √x := by
      apply sum_le_sum
      intro s hs
      obtain ⟨a,b,_,d⟩ := (hz s).mp hs
      exact weighted_zero hp hl a b d
    _ ≤ _ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_filter, hsub,
        ← Finset.mul_sum, ← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg x)
      linarith only [h₃,h₄,hLp]

end Polygonal345.PrimeSum

end

/-! A uniform bound for the smoothed, twisted Mangoldt sum. -/

noncomputable section
namespace Polygonal345.PrimeSum
open Finset Real

def phi (w : ℝ) : ℝ :=
  let δ : ℝ := 1/2
  if w ≤ -δ then 1 else if w ≤ 0 then 1 - (w + δ) ^ 2 / (2 * δ ^ 2)
    else if w < δ then (δ - w) ^ 2 / (2 * δ ^ 2) else 0

def weight (x : ℝ) (n : ℕ) :=
  ArithmeticFunction.vonMangoldt n * phi (log ((n : ℝ) / x))

def window (x : ℝ) := Icc 1 ⌊top x⌋₊

def twist {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) :=
  ∑ n ∈ window x, ((weight x n : ℝ) : ℂ) * χ (n : ZMod q)

lemma tail_le {x q : ℝ} (hx : 460000 ≤ x) (hq : 2 ≤ q) (hu : q ≤ 23 * x ^ 2) :
    32 * √x * exp (1 / 2 / 2) * (log (q * 12) + 6) / ((1/2) ^ 2 * 12 ^ 2) +
    16 * (log (q * x / (1/2)) + 4) ^ 2 ≤
    (3 * log x + 15) * √x + 16 * (3 * log x + 8) ^ 2 := by
  have hp : 0 < x := by linarith
  have hq' : 0 < q := by linarith
  have hL := log_nonneg (show 1 ≤ x by linarith)
  have h₁ := log_12q hp hq' hu
  have h₂ := log_2q hp hq' hu
  rw [show (1:ℝ)/2/2=1/4 by norm_num, show q*x/(1/2) = q*2*x by ring,
      log_mul (by positivity) hp.ne']
  apply add_le_add
  · have h₃ := mul_le_mul exp_quarter (add_le_add_left h₁ 6)
      (by linarith [log_nonneg (show 1 ≤ q * 12 by linarith)]) (by norm_num)
    have h₄ : 32 / 36 * (exp (1/4) * (log (q * 12) + 6)) ≤ 3 * log x + 15 := by
      linarith
    linarith only [mul_le_mul_of_nonneg_right h₄ (sqrt_nonneg x)]
  · have hl := log_nonneg (show 1 ≤ q * 2 by linarith)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (by linarith) _) (by norm_num)

theorem twist_le {x : ℝ} {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hx : 460000 ≤ x) (hq : 2 ≤ q) (hu : (q : ℝ) ≤ 23 * x ^ 2)
    (hχ : χ.IsPrimitive) : ‖twist χ x‖ ≤ 43 / 100 * x := by
  obtain ⟨Z,hz,he⟩ := Conjectures.Goldbach.GmSmoothedExplicitFormula zero_free q χ hq hχ
    x (1/2) 12 (by linarith) (by norm_num) le_rfl (by norm_num)
  have h := he.trans (tail_le hx (by exact_mod_cast hq) hu)
  have hz' := zeros_le hx hq hu hχ (show Zeros χ 12 Z from hz)
  have h₀ : ‖twist χ x + ∑ s ∈ Z, term χ x s‖ ≤
      (3 * log x + 15) * √x + 16 * (3 * log x + 8) ^ 2 := h
  apply le_trans _ (error_budget hx)
  have hs := norm_sub_le (twist χ x + ∑ s ∈ Z, term χ x s) (∑ s ∈ Z, term χ x s)
  rw [add_sub_cancel_right] at hs
  linarith only [hs,h₀,hz']

end Polygonal345.PrimeSum

end

/-! Lower bound from the main term. -/

noncomputable section
namespace Polygonal345.PrimeSum
open Finset Real ArithmeticFunction

lemma phi_bounds (w : ℝ) : 0 ≤ phi w ∧ phi w ≤ 1 := by
  unfold phi
  dsimp only
  rw [show 2 * ((1:ℝ) / 2) ^ 2 = 1/2 by norm_num]
  split_ifs <;> constructor <;> nlinarith [sq_nonneg (w+1/2),sq_nonneg (1/2-w)]

lemma phi_half {w : ℝ} (hw : w ≤ 0) : 1 / 2 ≤ phi w := by
  unfold phi
  dsimp only
  rw [show 2 * ((1:ℝ) / 2) ^ 2 = 1/2 by norm_num]
  split_ifs <;> nlinarith

lemma phi_one {x a : ℝ} (hx : 0 < x) (ha : 0 < a) (hu : a ≤ 3/5*x) :
    phi (log (a / x)) = 1 := by
  have hl : log (a / x) ≤ -(1/2) := by
    rw [log_le_iff_le_exp (by positivity),exp_neg,le_inv_comm₀ (by positivity) (by positivity),
      inv_div,le_div_iff₀ ha]
    nlinarith [mul_le_mul_of_nonneg_right exp_half ha.le]
  simp only [phi,ite_eq_left hl]

lemma weight_nonneg (x : ℝ) (n : ℕ) : 0 ≤ weight x n :=
  mul_nonneg vonMangoldt_nonneg (phi_bounds _).1

lemma weight_le (x : ℝ) (n : ℕ) : weight x n ≤ vonMangoldt n :=
  mul_le_of_le_one_right vonMangoldt_nonneg (phi_bounds _).2

lemma coe_limit {x : ℝ} {n : ℕ} (h : n ∈ Icc 1 ⌊x⌋₊) (hx : 0 ≤ x) :
    0 < (n : ℝ) ∧ (n : ℝ) ≤ x := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
  exact ⟨by exact_mod_cast (show 0 < n by omega), (Nat.le_floor_iff hx).mp h₂⟩

lemma psi_sum {x : ℝ} (hx : 8 ≤ x) :
    69 / 100 * (x-1) ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, vonMangoldt n := by
  have h : 7 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mpr (by norm_num; linarith)
  have hl := Chebyshev.psi_ge_of_seven_le h
  rw [← Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi,
      show Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ by ext; simp only [mem_Ioc,mem_Icc]; omega] at hl
  rw [mul_comm] at hl
  refine le_trans ?_ hl
  exact mul_le_mul (by linarith [log_two_gt_d9]) (by linarith [Nat.lt_floor_add_one x])
    (by linarith) (by linarith [log_two_gt_d9])

lemma weight_inner {x : ℝ} (hx : 0 < x) {n : ℕ} (h : n ∈ Icc 1 ⌊x⌋₊) :
    vonMangoldt n + (if n ≤ ⌊3/5*x⌋₊ then vonMangoldt n else 0) ≤ 2 * weight x n := by
  obtain ⟨hp,hu⟩ := coe_limit h hx.le
  rw [weight]
  split
  · rename_i hl
    have h' := (Nat.le_floor_iff (show 0 ≤ 3/5*x by positivity)).mp hl
    rw [phi_one hx hp h']
    linarith
  · have hv := phi_half (log_nonpos (by positivity : 0 ≤ (n:ℝ)/x)
      ((div_le_one hx).mpr hu))
    linarith only [mul_le_mul_of_nonneg_left hv (vonMangoldt_nonneg (n := n))]

theorem mass {x : ℝ} (hx : 460000 ≤ x) : 55/100*x ≤ ∑ n ∈ window x, weight x n := by
  have hp : 0 < x := by linarith
  have hsub : Icc 1 ⌊x⌋₊ ⊆ window x :=
    Icc_subset_Icc_right (Nat.floor_mono (above hp.le))
  have heq : (Icc 1 ⌊x⌋₊).filter (· ≤ ⌊3/5*x⌋₊) = Icc 1 ⌊3/5*x⌋₊ := by
    have hf := Nat.floor_mono (show 3/5*x ≤ x by linarith)
    ext n
    rw [mem_filter,mem_Icc,mem_Icc]
    omega
  have h := sum_le_sum (s := Icc 1 ⌊x⌋₊) (fun _ hn => weight_inner hp hn)
  rw [sum_add_distrib, ← sum_filter, heq, ← mul_sum] at h
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => weight_nonneg x n)
  linarith only [hx,h,psi_sum (show 8 ≤ x by linarith),psi_sum (show 8 ≤ 3/5*x by linarith)]

def boosted {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) (n : ℕ) :=
  weight x n * (1 + (χ (n : ZMod q)).re)

lemma boosted_le {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) (n : ℕ) :
    boosted χ x n ≤ 2 * vonMangoldt n := by
  have h := (Complex.re_le_norm _).trans (χ.norm_le_one (n : ZMod q))
  rw [boosted]
  nlinarith [weight_le x n,weight_nonneg x n]

theorem boosted_mass {x : ℝ} {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hx : 460000 ≤ x) (hq : 2 ≤ q) (hu : (q : ℝ) ≤ 23 * x ^ 2)
    (hχ : χ.IsPrimitive) : 12 / 100 * x ≤ ∑ n ∈ window x, boosted χ x n := by
  have h := (Complex.abs_re_le_norm _).trans (twist_le hx hq hu hχ)
  rw [twist,Complex.re_sum] at h
  simp only [boosted,mul_add,mul_one,Finset.sum_add_distrib]
  simp only [Complex.re_ofReal_mul] at h
  linarith only [(abs_le.mp h).1,mass hx]

end Polygonal345.PrimeSum

end
