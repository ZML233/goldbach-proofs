import Conjectures.TriangleLogSaving.Am114.Bridge
import Mathlib.Analysis.Fourier.AddCircle

namespace Conjectures.TriangleLogSaving.By22

open MeasureTheory Set Filter AM110Seed AnalyticNumberTheory.RiemannZeta
open scoped Interval

noncomputable section

def b : ℝ := Real.log 2

def g (v : ℝ) : ℝ := Real.sinh (max (b - |v|) 0)

def ig : ℝ := (15 / 16 : ℝ) - b

def phi (z : ℂ) : ℂ :=
  ∫ v : ℝ in Set.Icc (-b) b, (g v : ℂ) * Complex.exp (z * (v : ℂ))

def coeff (k : ℕ) : ℂ :=
  ∫ v : ℝ in Set.Icc (-b) b,
    (g v : ℂ) * Complex.exp (((1 / 2 : ℂ) - (k : ℂ) * Complex.I) * (v : ℂ))

lemma coeff_eq_phi (k : ℕ) :
    coeff k = phi ((1 / 2 : ℂ) - (k : ℂ) * Complex.I) := rfl

lemma b_pos : 0 < b := Real.log_pos one_lt_two

lemma b_gt_half : (1 / 2 : ℝ) < b := by
  unfold b; linarith [Real.log_two_gt_d9]

lemma b_lt_one : b < 1 := by
  unfold b; linarith [Real.log_two_lt_d9]

lemma b_lt_pi : b < Real.pi := by
  linarith [b_lt_one, Real.pi_gt_three]

lemma ig_pos : 0 < ig := by
  unfold ig b; linarith [Real.log_two_lt_d9]

lemma exp_b : Real.exp b = 2 := by
  unfold b; exact Real.exp_log zero_lt_two

lemma exp_neg_b : Real.exp (-b) = 1 / 2 := by
  rw [Real.exp_neg, exp_b]; norm_num

lemma g_cont : Continuous g := by
  unfold g; fun_prop

lemma g_even (v : ℝ) : g (-v) = g v := by
  unfold g; rw [abs_neg]

lemma g_nonneg (v : ℝ) : 0 ≤ g v := by
  unfold g
  rw [Real.sinh_eq]
  have h : Real.exp (-(max (b - |v|) 0)) ≤ Real.exp (max (b - |v|) 0) :=
    Real.exp_le_exp.mpr (by linarith [le_max_right (b - |v|) 0])
  linarith

lemma g_out {v : ℝ} (hv : b ≤ |v|) : g v = 0 := by
  unfold g
  rw [max_eq_right (by linarith), Real.sinh_zero]

lemma g_in {v : ℝ} (hv : |v| ≤ b) :
    g v = Real.exp (-|v|) - (1 / 4 : ℝ) * Real.exp |v| := by
  unfold g
  rw [max_eq_left (by linarith), Real.sinh_eq]
  have h1 : Real.exp (b - |v|) = 2 * Real.exp (-|v|) := by
    rw [sub_eq_add_neg, Real.exp_add, exp_b]
  have h2 : Real.exp (-(b - |v|)) = (1 / 2 : ℝ) * Real.exp |v| := by
    rw [neg_sub, sub_eq_neg_add, Real.exp_add, exp_neg_b]
  rw [h1, h2]
  ring

lemma g_le (v : ℝ) : g v ≤ 3 / 4 := by
  by_cases hv : |v| ≤ b
  · rw [g_in hv]
    have h1 : Real.exp (-|v|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg v])
    have h2 : 1 ≤ Real.exp |v| := Real.one_le_exp_iff.mpr (abs_nonneg v)
    linarith
  · rw [g_out (le_of_not_ge hv)]
    norm_num

lemma g_ne_zero_iff {v : ℝ} : g v ≠ 0 ↔ |v| < b := by
  constructor
  · intro h
    by_contra hge
    exact h (g_out (not_lt.mp hge))
  · intro hlt
    unfold g
    rw [max_eq_left (by linarith), Real.sinh_eq]
    have h : Real.exp (-(b - |v|)) < Real.exp (b - |v|) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith

lemma phi_eq_intervalIntegral (z : ℂ) :
    phi z = ∫ v in (-b)..b, (g v : ℂ) * MEdge.jet z v := by
  unfold phi MEdge.jet
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [b_pos] : -b ≤ b)]

lemma phi_even (z : ℂ) : phi (-z) = phi z := by
  rw [phi_eq_intervalIntegral, phi_eq_intervalIntegral]
  have h := intervalIntegral.integral_comp_neg
    (fun v : ℝ => (g v : ℂ) * MEdge.jet z v) (a := -b) (b := b)
  rw [neg_neg] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun v _ => ?_
  simp only [g_even, MEdge.jet]
  congr 2
  push_cast
  ring

lemma phi_id (z : ℂ) :
    (1 - z ^ 2) * phi z = (5 / 2 : ℂ) - MEdge.jet z b - MEdge.jet z (-b) := by
  have hb0 : -b ≤ 0 := by linarith [b_pos]
  have h0b : 0 ≤ b := b_pos.le
  let f : ℝ → ℂ := fun v => (g v : ℂ) * MEdge.jet z v
  have hf : Continuous f :=
    (Complex.continuous_ofReal.comp g_cont).mul (MEdge.jet_cont z)
  have hsplit_raw : phi z = (∫ v in (-b)..0, f v) + (∫ v in (0 : ℝ)..b, f v) := by
    rw [phi_eq_intervalIntegral]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-b) 0) (hf.intervalIntegrable 0 b)).symm
  have hL_eq : (∫ v in (-b)..0, f v) =
      (∫ v in (-b)..0, MEdge.jet (z + 1) v) -
      (1 / 4 : ℂ) * (∫ v in (-b)..0, MEdge.jet (z - 1) v) := by
    rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub ((MEdge.jet_cont (z + 1)).intervalIntegrable _ _)
          (((MEdge.jet_cont (z - 1)).const_mul (1 / 4 : ℂ)).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hb0] at hv
    have habs : |v| = -v := abs_of_nonpos hv.2
    have hv_le : |v| ≤ b := by rw [habs]; linarith [hv.1]
    dsimp only [f]
    rw [g_in hv_le, habs, neg_neg]
    push_cast
    simp only [MEdge.jet]
    rw [sub_mul, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
    congr 2
    · ring
    · congr 1; ring
  have hR_eq : (∫ v in (0 : ℝ)..b, f v) =
      (∫ v in (0 : ℝ)..b, MEdge.jet (z - 1) v) -
      (1 / 4 : ℂ) * (∫ v in (0 : ℝ)..b, MEdge.jet (z + 1) v) := by
    rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub ((MEdge.jet_cont (z - 1)).intervalIntegrable _ _)
          (((MEdge.jet_cont (z + 1)).const_mul (1 / 4 : ℂ)).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le h0b] at hv
    have habs : |v| = v := abs_of_nonneg hv.1
    have hv_le : |v| ≤ b := by rw [habs]; exact hv.2
    dsimp only [f]
    rw [g_in hv_le, habs]
    push_cast
    simp only [MEdge.jet]
    rw [sub_mul, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
    congr 2
    · ring
    · congr 1; ring
  have hsplit : phi z =
      ((∫ v in (-b)..0, MEdge.jet (z + 1) v) -
        (1 / 4 : ℂ) * (∫ v in (-b)..0, MEdge.jet (z - 1) v)) +
      ((∫ v in (0 : ℝ)..b, MEdge.jet (z - 1) v) -
        (1 / 4 : ℂ) * (∫ v in (0 : ℝ)..b, MEdge.jet (z + 1) v)) := by
    rw [hsplit_raw, hL_eq, hR_eq]
  have hj0 (w : ℂ) : MEdge.jet w 0 = 1 := by simp [MEdge.jet]
  have he1 : MEdge.jet (z + 1) (-b) = (1 / 2 : ℂ) * MEdge.jet z (-b) := by
    have h2 : ((1 / 2 : ℝ) : ℂ) = Complex.exp (-(b : ℂ)) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, exp_neg_b]
    have hcp : ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hcp, h2]
    unfold MEdge.jet
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have he2 : MEdge.jet (z - 1) (-b) = (2 : ℂ) * MEdge.jet z (-b) := by
    have h2 : (2 : ℂ) = Complex.exp (b : ℂ) := by
      rw [← Complex.ofReal_exp, exp_b]; push_cast; rfl
    rw [h2]
    unfold MEdge.jet
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have he3 : MEdge.jet (z - 1) b = (1 / 2 : ℂ) * MEdge.jet z b := by
    have h2 : ((1 / 2 : ℝ) : ℂ) = Complex.exp (-(b : ℂ)) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, exp_neg_b]
    have hcp : ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hcp, h2]
    unfold MEdge.jet
    rw [← Complex.exp_add]
    congr 1; ring
  have he4 : MEdge.jet (z + 1) b = (2 : ℂ) * MEdge.jet z b := by
    have h2 : (2 : ℂ) = Complex.exp (b : ℂ) := by
      rw [← Complex.ofReal_exp, exp_b]; push_cast; rfl
    rw [h2]
    unfold MEdge.jet
    rw [← Complex.exp_add]
    congr 1; ring
  have h1 := MEdge.jet_ftc (-b) 0 (z + 1)
  have h2 := MEdge.jet_ftc (-b) 0 (z - 1)
  have h3 := MEdge.jet_ftc 0 b (z - 1)
  have h4 := MEdge.jet_ftc 0 b (z + 1)
  rw [hj0, he1] at h1
  rw [hj0, he2] at h2
  rw [hj0, he3] at h3
  rw [hj0, he4] at h4
  linear_combination
    (1 - z ^ 2) * hsplit + (1 - z) * h1 + (1 / 4 : ℂ) * (1 + z) * h2 -
    (1 + z) * h3 - (1 / 4 : ℂ) * (1 - z) * h4

lemma phi_num_bound (z : ℂ) :
    ‖1 - z ^ 2‖ * ‖phi z‖ ≤ 5 / 2 + Real.exp (z.re * b) + Real.exp (-(z.re * b)) := by
  rw [← norm_mul, phi_id]
  have h1 := norm_sub_le ((5 / 2 : ℂ) - MEdge.jet z b) (MEdge.jet z (-b))
  have h2 := norm_sub_le (5 / 2 : ℂ) (MEdge.jet z b)
  have h52 : ‖(5 / 2 : ℂ)‖ = 5 / 2 := by norm_num
  have hj1 : ‖MEdge.jet z b‖ = Real.exp (z.re * b) := MEdge.jet_norm z b
  have hj2 : ‖MEdge.jet z (-b)‖ = Real.exp (-(z.re * b)) := by
    rw [MEdge.jet_norm, mul_neg]
  linarith

lemma exp_half_b_bounds :
    Real.exp ((1 / 2 : ℝ) * b) + Real.exp (-((1 / 2 : ℝ) * b)) < 9 / 4 := by
  have hsq : Real.exp ((1 / 2 : ℝ) * b) = Real.sqrt 2 := by
    have hpos : 0 < Real.exp ((1 / 2 : ℝ) * b) := Real.exp_pos _
    rw [← Real.sqrt_sq hpos.le, sq, ← Real.exp_add,
        show (1 / 2 : ℝ) * b + (1 / 2 : ℝ) * b = b by ring, exp_b]
  have hneg : Real.exp (-((1 / 2 : ℝ) * b)) = Real.sqrt 2 / 2 := by
    rw [Real.exp_neg, hsq]
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hne]
    linarith
  rw [hsq, hneg]
  have hsum : Real.sqrt 2 + Real.sqrt 2 / 2 = (3 / 2 : ℝ) * Real.sqrt 2 := by ring
  rw [hsum]
  have hlt_sq : ((3 / 2 : ℝ) * Real.sqrt 2) ^ 2 < (9 / 4 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 2]

lemma coeff_zero_norm_ge : (1 / 3 : ℝ) ≤ ‖coeff 0‖ := by
  rw [coeff_eq_phi]
  simp only [Nat.cast_zero, zero_mul, sub_zero]
  have hid := phi_id (1 / 2 : ℂ)
  have h1 : (1 : ℂ) - (1 / 2 : ℂ) ^ 2 = (3 / 4 : ℂ) := by norm_num
  have hj_pos : MEdge.jet (1 / 2 : ℂ) b = (Real.exp ((1 / 2 : ℝ) * b) : ℂ) := by
    unfold MEdge.jet
    rw [Complex.ofReal_exp]; push_cast; rfl
  have hj_neg : MEdge.jet (1 / 2 : ℂ) (-b) = (Real.exp (-((1 / 2 : ℝ) * b)) : ℂ) := by
    unfold MEdge.jet
    rw [Complex.ofReal_exp]; push_cast; congr 1; ring
  rw [h1, hj_pos, hj_neg] at hid
  have hre : ((5 / 2 : ℂ) - (Real.exp ((1 / 2 : ℝ) * b) : ℂ) -
      (Real.exp (-((1 / 2 : ℝ) * b)) : ℂ)) =
      (((5 / 2 : ℝ) - (Real.exp ((1 / 2 : ℝ) * b) + Real.exp (-((1 / 2 : ℝ) * b))) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hre] at hid
  have hn := congrArg norm hid
  rw [norm_mul, show ‖(3 / 4 : ℂ)‖ = 3 / 4 by norm_num, Complex.norm_real, Real.norm_eq_abs] at hn
  have hval : (1 / 4 : ℝ) < (5 / 2 : ℝ) -
      (Real.exp ((1 / 2 : ℝ) * b) + Real.exp (-((1 / 2 : ℝ) * b))) := by
    linarith [exp_half_b_bounds]
  rw [abs_of_pos (by linarith)] at hn
  linarith

lemma coeff_zero_ne_zero : coeff 0 ≠ 0 := by
  intro h0
  have := coeff_zero_norm_ge
  rw [h0, norm_zero] at this
  linarith

lemma coeff_norm_le (k : ℕ) : ‖coeff k‖ ≤ 8 / (1 + (k : ℝ) ^ 2) := by
  rw [coeff_eq_phi]
  set z : ℂ := (1 / 2 : ℂ) - (k : ℂ) * Complex.I
  have hzre : z.re = 1 / 2 := by
    simp [z, Complex.sub_re, Complex.mul_re]
  have hden : (3 / 4 : ℝ) * (1 + (k : ℝ) ^ 2) ≤ ‖1 - z ^ 2‖ := by
    have hre_val : (1 - z ^ 2).re = 3 / 4 + (k : ℝ) ^ 2 := by
      dsimp only [z]
      simp [sq, Complex.sub_re, Complex.mul_re, Complex.mul_im]
      ring
    have habs := Complex.abs_re_le_norm (1 - z ^ 2)
    rw [hre_val, abs_of_pos (by positivity)] at habs
    nlinarith [sq_nonneg (k : ℝ)]
  have hnum := phi_num_bound z
  rw [hzre] at hnum
  have hnum5 : 5 / 2 + Real.exp ((1 / 2 : ℝ) * b) + Real.exp (-((1 / 2 : ℝ) * b)) ≤ 5 := by
    linarith [exp_half_b_bounds]
  rw [le_div_iff₀ (by positivity)]
  have hmul : (3 / 4 : ℝ) * (1 + (k : ℝ) ^ 2) * ‖phi z‖ ≤ 5 := by
    calc
      (3 / 4 : ℝ) * (1 + (k : ℝ) ^ 2) * ‖phi z‖
        ≤ ‖1 - z ^ 2‖ * ‖phi z‖ := mul_le_mul_of_nonneg_right hden (norm_nonneg _)
      _ ≤ 5 := hnum.trans hnum5
  linarith [mul_nonneg (norm_nonneg (phi z)) (by positivity : 0 ≤ 1 + (k : ℝ) ^ 2)]

lemma coeff_ratio_norm_le (k : ℕ) : ‖coeff k / coeff 0‖ ≤ 24 / (1 + (k : ℝ) ^ 2) := by
  rw [norm_div]
  have h0 : (1 / 3 : ℝ) ≤ ‖coeff 0‖ := coeff_zero_norm_ge
  have hk := coeff_norm_le k
  calc
    ‖coeff k‖ / ‖coeff 0‖
      ≤ ‖coeff k‖ / (1 / 3 : ℝ) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) h0
    _ = 3 * ‖coeff k‖ := by ring
    _ ≤ 3 * (8 / (1 + (k : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hk (by norm_num)
    _ = 24 / (1 + (k : ℝ) ^ 2) := by ring

lemma phi_imag_bound (ξ : ℝ) : ‖phi ((ξ : ℂ) * Complex.I)‖ ≤ 18 / (4 + ξ ^ 2) := by
  set z : ℂ := (ξ : ℂ) * Complex.I
  have hzre : z.re = 0 := by simp [z, Complex.mul_re]
  have h1z : 1 - z ^ 2 = ((1 + ξ ^ 2 : ℝ) : ℂ) := by
    dsimp only [z]
    rw [mul_pow, Complex.I_sq]
    push_cast; ring
  have hnorm_den : ‖1 - z ^ 2‖ = 1 + ξ ^ 2 := by
    rw [h1z, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hnum := phi_num_bound z
  rw [hzre, zero_mul, neg_zero, Real.exp_zero, hnorm_den] at hnum
  rw [le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg (phi z), sq_nonneg ξ]

lemma phi_line_bound (s t : ℝ) :
    ‖phi (AM110Seed.line t + MEdge.cz s)‖ ≤ 99 * (1 + |s|) ^ 2 / (1 + |t|) ^ 2 := by
  let z : ℂ := AM110Seed.line t + MEdge.cz s
  have hz : z.re = 3 / 2 := by simp [z, AM110Seed.line, MEdge.cz, Complex.mul_re]
  have hn := phi_num_bound z
  rw [hz] at hn
  have hexp1 : Real.exp ((3 / 2 : ℝ) * b) ≤ 4 := by
    calc
      Real.exp ((3 / 2 : ℝ) * b) ≤ Real.exp (2 * b) :=
        Real.exp_le_exp.mpr (by linarith [b_pos])
      _ = (Real.exp b) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ = 4 := by rw [exp_b]; norm_num
  have hexp2 : Real.exp (-((3 / 2 : ℝ) * b)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [b_pos])
  have hn11 : ‖1 - z ^ 2‖ * ‖phi z‖ ≤ 11 := by linarith
  have hd := MEdge.denom_min z (by rw [hz]; norm_num) (by rw [hz]; norm_num)
  rw [le_div_iff₀ (by positivity : 0 < (1 + |t|) ^ 2)]
  calc
    ‖phi z‖ * (1 + |t|) ^ 2
      ≤ ‖phi z‖ * ((1 + |s|) ^ 2 * (1 + |z.im|) ^ 2) := by
        rw [← mul_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (MEdge.move t s) 2) (norm_nonneg _)
    _ ≤ ‖phi z‖ * ((1 + |s|) ^ 2 * (9 * ‖1 - z ^ 2‖)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hd (by positivity)) (norm_nonneg _)
    _ = 9 * (1 + |s|) ^ 2 * (‖1 - z ^ 2‖ * ‖phi z‖) := by ring
    _ ≤ 9 * (1 + |s|) ^ 2 * 11 :=
        mul_le_mul_of_nonneg_left hn11 (by positivity)
    _ = 99 * (1 + |s|) ^ 2 := by ring

lemma trivial_phi_bound {u : ℝ} (hu : b ≤ u) (s : ℝ) (n : ℕ) :
    ‖Complex.exp ((trivialZetaZero n - 1 / 2) * (u : ℂ)) *
        phi (trivialZetaZero n - 1 / 2 + MEdge.cz s)‖ ≤
      5 * Real.exp (-2 * (u - b)) * (1 / ((n : ℝ) + 1) ^ 2) := by
  let w : ℂ := trivialZetaZero n
  let z : ℂ := w - 1 / 2 + MEdge.cz s
  have hz : z.re = -2 * ((n : ℝ) + 1) - 1 / 2 := by
    norm_num [z, w, trivialZetaZero, MEdge.cz, Complex.mul_re]
  have hwre : (w - 1 / 2).re = z.re := by
    simp [z, MEdge.cz, Complex.mul_re]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : (n : ℝ) + 1 ≤ ‖1 - z‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm (1 - z))
    rw [Complex.sub_re, Complex.one_re, hz]
    exact le_trans (by linarith) (le_abs_self _)
  have h2 : (n : ℝ) + 1 ≤ ‖1 + z‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm (1 + z))
    rw [Complex.add_re, Complex.one_re, hz]
    exact le_trans (by linarith) (neg_le_abs _)
  have hd : ((n : ℝ) + 1) ^ 2 ≤ ‖1 - z ^ 2‖ := by
    rw [show (1 : ℂ) - z ^ 2 = (1 - z) * (1 + z) by ring, norm_mul, sq]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hexp_norm : ‖Complex.exp ((w - 1 / 2) * (u : ℂ))‖ = Real.exp (z.re * u) := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, hwre]
  rw [norm_mul, hexp_norm, ← mul_div_assoc, mul_one,
      le_div_iff₀ (by positivity : 0 < ((n : ℝ) + 1) ^ 2)]
  have hnum := phi_num_bound z
  have hprod : Real.exp (z.re * u) * ‖phi z‖ * ((n : ℝ) + 1) ^ 2 ≤
      Real.exp (z.re * u) * (5 / 2 + Real.exp (z.re * b) + Real.exp (-(z.re * b))) := by
    calc
      Real.exp (z.re * u) * ‖phi z‖ * ((n : ℝ) + 1) ^ 2
        ≤ Real.exp (z.re * u) * ‖phi z‖ * ‖1 - z ^ 2‖ :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ = Real.exp (z.re * u) * (‖1 - z ^ 2‖ * ‖phi z‖) := by ring
      _ ≤ Real.exp (z.re * u) * (5 / 2 + Real.exp (z.re * b) + Real.exp (-(z.re * b))) :=
          mul_le_mul_of_nonneg_left hnum (Real.exp_pos _).le
  refine hprod.trans ?_
  have hz_neg : z.re ≤ -2 := by rw [hz]; linarith
  have he_zb : Real.exp (z.re * b) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [b_pos])
  have he_u : Real.exp (z.re * u) ≤ Real.exp (z.re * (u - b)) :=
    Real.exp_le_exp.mpr (by nlinarith [b_pos])
  have he_diff : Real.exp (z.re * u) * Real.exp (-(z.re * b)) = Real.exp (z.re * (u - b)) := by
    rw [← Real.exp_add]; congr 1; ring
  have he_ub : Real.exp (z.re * (u - b)) ≤ Real.exp (-2 * (u - b)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz_neg (by linarith))
  nlinarith [Real.exp_pos (z.re * u), Real.exp_pos (z.re * (u - b))]

end

end Conjectures.TriangleLogSaving.By22
