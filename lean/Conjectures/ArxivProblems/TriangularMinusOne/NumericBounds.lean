import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Numeric and trigonometric bounds (Appendix A) for the Erdős–Oler conjecture proof,
following G. Wang, J. Yue, and X. Zeng, A proof of the Erdős–Oler conjecture
(arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real

/-! ### Exact rational bounds on π and square roots -/

lemma pi_gt_314159 : (3.14159 : ℝ) < Real.pi := by
  have h := Real.pi_gt_d6
  linarith

lemma pi_lt_314160 : Real.pi < (3.14160 : ℝ) := by
  have h := Real.pi_lt_d6
  linarith

lemma sqrt_gt_of_sq_lt {a x : ℝ} (ha : 0 ≤ a) (h : a ^ 2 < x) : a < Real.sqrt x := by
  rw [← Real.sqrt_sq ha]
  exact Real.sqrt_lt_sqrt (sq_nonneg a) h

lemma sqrt_lt_of_lt_sq {b x : ℝ} (hb : 0 < b) (h : x < b ^ 2) : Real.sqrt x < b := by
  by_cases hx : 0 ≤ x
  · rw [← Real.sqrt_sq (le_of_lt hb)]
    exact Real.sqrt_lt_sqrt hx h
  · push Not at hx
    rw [Real.sqrt_eq_zero_of_nonpos (le_of_lt hx)]
    exact hb

lemma sqrt2_gt : (1.4142 : ℝ) < Real.sqrt 2 := sqrt_gt_of_sq_lt (by norm_num) (by norm_num)
lemma sqrt2_lt : Real.sqrt 2 < (1.4143 : ℝ) := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)

lemma sqrt3_gt : (1.73205 : ℝ) < Real.sqrt 3 := sqrt_gt_of_sq_lt (by norm_num) (by norm_num)
lemma sqrt3_lt : Real.sqrt 3 < (1.73206 : ℝ) := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)

lemma sqrt5_gt : (2.23606 : ℝ) < Real.sqrt 5 := sqrt_gt_of_sq_lt (by norm_num) (by norm_num)
lemma sqrt5_lt : Real.sqrt 5 < (2.23607 : ℝ) := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)

lemma sqrt6_gt : (2.4494 : ℝ) < Real.sqrt 6 := sqrt_gt_of_sq_lt (by norm_num) (by norm_num)
lemma sqrt6_lt : Real.sqrt 6 < (2.4495 : ℝ) := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)

lemma sqrt7_gt : (2.6457 : ℝ) < Real.sqrt 7 := sqrt_gt_of_sq_lt (by norm_num) (by norm_num)
lemma sqrt7_lt : Real.sqrt 7 < (2.6458 : ℝ) := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)

/-! ### Alternating Taylor bounds for sin and cos on [0, ∞) -/

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (h0 : 0 ≤ f 0)
    (hd : ∀ x, 0 ≤ x → 0 ≤ f' x) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hcont : ContinuousOn f (Set.Icc 0 x) :=
    fun y _ => (hf y).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Set.Icc 0 x) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x) hcont
      (fun y _ => (hf y).hasDerivWithinAt)
      (fun y hy => hd y (by
        rw [interior_Icc] at hy
        exact le_of_lt hy.1))
  exact le_trans h0 (hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx)

/-- Even Taylor polynomial `C_{2n}(x) = ∑_{j=0}^{n} (-1)^j x^(2j) / (2j)!`. -/
noncomputable def cosTaylor : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, x => cosTaylor n x + (-1 : ℝ) ^ (n + 1) * x ^ (2 * n + 2) / (Nat.factorial (2 * n + 2) : ℝ)

/-- Odd Taylor polynomial `S_{2n+1}(x) = ∑_{j=0}^{n} (-1)^j x^(2j+1) / (2j+1)!`. -/
noncomputable def sinTaylor : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x => sinTaylor n x + (-1 : ℝ) ^ (n + 1) * x ^ (2 * n + 3) / (Nat.factorial (2 * n + 3) : ℝ)

private lemma hasDerivAt_sinTaylor (n : ℕ) (x : ℝ) :
    HasDerivAt (sinTaylor n) (cosTaylor n x) x := by
  induction n with
  | zero =>
    exact hasDerivAt_id x
  | succ n ih =>
    have hpow : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ (n + 1) * t ^ (2 * n + 3) /
        (Nat.factorial (2 * n + 3) : ℝ))
        ((-1 : ℝ) ^ (n + 1) * x ^ (2 * n + 2) / (Nat.factorial (2 * n + 2) : ℝ)) x := by
      have h1 := ((hasDerivAt_pow (2 * n + 3) x).const_mul ((-1 : ℝ) ^ (n + 1))).div_const
        (Nat.factorial (2 * n + 3) : ℝ)
      convert h1 using 1
      have hfac : (Nat.factorial (2 * n + 3) : ℝ) = ((2 * n + 3 : ℕ) : ℝ) * (Nat.factorial (2 * n + 2) : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hne : ((2 * n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hfac]
      have hsub : 2 * n + 3 - 1 = 2 * n + 2 := by omega
      rw [hsub]
      field_simp [hne]
    exact ih.add hpow

private lemma hasDerivAt_cosTaylor (n : ℕ) (x : ℝ) :
    HasDerivAt (cosTaylor (n + 1)) (-sinTaylor n x) x := by
  induction n with
  | zero =>
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + (-1 : ℝ) ^ 1 * t ^ 2 / (Nat.factorial 2 : ℝ)) (-x) x := by
      have hp := ((hasDerivAt_pow 2 x).const_mul ((-1 : ℝ) ^ 1)).div_const (Nat.factorial 2 : ℝ)
      convert (hasDerivAt_const x (1 : ℝ)).add hp using 1
      norm_num [Nat.factorial]
      ring
    exact h1
  | succ n ih =>
    have hpow : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ (n + 2) * t ^ (2 * n + 4) /
        (Nat.factorial (2 * n + 4) : ℝ))
        (-((-1 : ℝ) ^ (n + 1) * x ^ (2 * n + 3) / (Nat.factorial (2 * n + 3) : ℝ))) x := by
      have h1 := ((hasDerivAt_pow (2 * n + 4) x).const_mul ((-1 : ℝ) ^ (n + 2))).div_const
        (Nat.factorial (2 * n + 4) : ℝ)
      convert h1 using 1
      have hfac : (Nat.factorial (2 * n + 4) : ℝ) = ((2 * n + 4 : ℕ) : ℝ) * (Nat.factorial (2 * n + 3) : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hne : ((2 * n + 4 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hfac]
      have hsub : 2 * n + 4 - 1 = 2 * n + 3 := by omega
      rw [hsub]
      rw [pow_succ]
      field_simp [hne]
      ring
    have hadd : HasDerivAt (cosTaylor (n + 2))
        (-sinTaylor n x + -((-1 : ℝ) ^ (n + 1) * x ^ (2 * n + 3) / (Nat.factorial (2 * n + 3) : ℝ))) x :=
      ih.add hpow
    convert hadd using 1
    show -(sinTaylor n x + (-1 : ℝ) ^ (n + 1) * x ^ (2 * n + 3) / (Nat.factorial (2 * n + 3) : ℝ)) = _
    ring

private lemma cosTaylor_zero (n : ℕ) : cosTaylor n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cosTaylor, ih]

private lemma sinTaylor_zero (n : ℕ) : sinTaylor n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sinTaylor, ih]

lemma cos_sin_taylor_alternating (k : ℕ) :
    (∀ x, 0 ≤ x → Real.cos x ≤ cosTaylor (2 * k) x) ∧
    (∀ x, 0 ≤ x → Real.sin x ≤ sinTaylor (2 * k) x) ∧
    (∀ x, 0 ≤ x → cosTaylor (2 * k + 1) x ≤ Real.cos x) ∧
    (∀ x, 0 ≤ x → sinTaylor (2 * k + 1) x ≤ Real.sin x) := by
  induction k with
  | zero =>
    have hc0 : ∀ x, 0 ≤ x → Real.cos x ≤ cosTaylor 0 x := fun x _ => Real.cos_le_one x
    have hs0 : ∀ x, 0 ≤ x → Real.sin x ≤ sinTaylor 0 x := fun x hx => by
      have h := nonneg_of_deriv_nonneg
        (f := fun t => sinTaylor 0 t - Real.sin t)
        (f' := fun t => cosTaylor 0 t - Real.cos t)
        (fun t => (hasDerivAt_sinTaylor 0 t).sub (Real.hasDerivAt_sin t))
        (by simp [sinTaylor_zero])
        (fun t ht => sub_nonneg.mpr (hc0 t ht)) x hx
      linarith
    have hc1 : ∀ x, 0 ≤ x → cosTaylor 1 x ≤ Real.cos x := fun x hx => by
      have h := nonneg_of_deriv_nonneg
        (f := fun t => Real.cos t - cosTaylor 1 t)
        (f' := fun t => sinTaylor 0 t - Real.sin t)
        (fun t => by
          convert (Real.hasDerivAt_cos t).sub (hasDerivAt_cosTaylor 0 t) using 1
          ring)
        (by simp [cosTaylor_zero])
        (fun t ht => sub_nonneg.mpr (hs0 t ht)) x hx
      linarith
    have hs1 : ∀ x, 0 ≤ x → sinTaylor 1 x ≤ Real.sin x := fun x hx => by
      have h := nonneg_of_deriv_nonneg
        (f := fun t => Real.sin t - sinTaylor 1 t)
        (f' := fun t => Real.cos t - cosTaylor 1 t)
        (fun t => (Real.hasDerivAt_sin t).sub (hasDerivAt_sinTaylor 1 t))
        (by simp [sinTaylor_zero])
        (fun t ht => sub_nonneg.mpr (hc1 t ht)) x hx
      linarith
    exact ⟨hc0, hs0, hc1, hs1⟩
  | succ k ih =>
    have hc2 : ∀ x, 0 ≤ x → Real.cos x ≤ cosTaylor (2 * (k + 1)) x := fun x hx => by
      have h := nonneg_of_deriv_nonneg
        (f := fun t => cosTaylor (2 * k + 2) t - Real.cos t)
        (f' := fun t => Real.sin t - sinTaylor (2 * k + 1) t)
        (fun t => by
          convert (hasDerivAt_cosTaylor (2 * k + 1) t).sub (Real.hasDerivAt_cos t) using 1
          ring)
        (by simp [cosTaylor_zero])
        (fun t ht => sub_nonneg.mpr (ih.2.2.2 t ht)) x hx
      rw [show 2 * (k + 1) = 2 * k + 2 by omega]
      linarith
    have hs2 : ∀ x, 0 ≤ x → Real.sin x ≤ sinTaylor (2 * (k + 1)) x := fun x hx => by
      have h := nonneg_of_deriv_nonneg
        (f := fun t => sinTaylor (2 * k + 2) t - Real.sin t)
        (f' := fun t => cosTaylor (2 * k + 2) t - Real.cos t)
        (fun t => (hasDerivAt_sinTaylor (2 * k + 2) t).sub (Real.hasDerivAt_sin t))
        (by simp [sinTaylor_zero])
        (fun t ht => sub_nonneg.mpr (by rw [← show 2 * (k + 1) = 2 * k + 2 by omega]; exact hc2 t ht)) x hx
      rw [show 2 * (k + 1) = 2 * k + 2 by omega]
      linarith
    have hc3 : ∀ x, 0 ≤ x → cosTaylor (2 * (k + 1) + 1) x ≤ Real.cos x := fun x hx => by
      have h := nonneg_of_deriv_nonneg
        (f := fun t => Real.cos t - cosTaylor (2 * k + 3) t)
        (f' := fun t => sinTaylor (2 * k + 2) t - Real.sin t)
        (fun t => by
          convert (Real.hasDerivAt_cos t).sub (hasDerivAt_cosTaylor (2 * k + 2) t) using 1
          ring)
        (by simp [cosTaylor_zero])
        (fun t ht => sub_nonneg.mpr (by rw [← show 2 * (k + 1) = 2 * k + 2 by omega]; exact hs2 t ht)) x hx
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
      linarith
    have hs3 : ∀ x, 0 ≤ x → sinTaylor (2 * (k + 1) + 1) x ≤ Real.sin x := fun x hx => by
      have h := nonneg_of_deriv_nonneg
        (f := fun t => Real.sin t - sinTaylor (2 * k + 3) t)
        (f' := fun t => Real.cos t - cosTaylor (2 * k + 3) t)
        (fun t => (Real.hasDerivAt_sin t).sub (hasDerivAt_sinTaylor (2 * k + 3) t))
        (by simp [sinTaylor_zero])
        (fun t ht => sub_nonneg.mpr (by rw [← show 2 * (k + 1) + 1 = 2 * k + 3 by omega]; exact hc3 t ht)) x hx
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
      linarith
    exact ⟨hc2, hs2, hc3, hs3⟩

lemma sin_ge_S11 {x : ℝ} (hx : 0 ≤ x) : sinTaylor 5 x ≤ Real.sin x :=
  (cos_sin_taylor_alternating 2).2.2.2 x hx

lemma sin_le_S13 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ sinTaylor 6 x :=
  (cos_sin_taylor_alternating 3).2.1 x hx

lemma cos_ge_C10 {x : ℝ} (hx : 0 ≤ x) : cosTaylor 5 x ≤ Real.cos x :=
  (cos_sin_taylor_alternating 2).2.2.1 x hx

lemma cos_le_C12 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ cosTaylor 6 x :=
  (cos_sin_taylor_alternating 3).1 x hx

lemma sin_ge_S3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := (cos_sin_taylor_alternating 0).2.2.2 x hx
  simp only [sinTaylor, Nat.factorial] at h
  linarith

lemma cos_ge_C2 {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := (cos_sin_taylor_alternating 0).2.2.1 x hx
  simp only [cosTaylor, Nat.factorial] at h
  linarith

/-! ### Degree-measure trig helpers and Appendix A rational bounds -/

noncomputable def deg (t : ℝ) : ℝ := t * Real.pi / 180
noncomputable def sind (t : ℝ) : ℝ := Real.sin (deg t)
noncomputable def cosd (t : ℝ) : ℝ := Real.cos (deg t)
noncomputable def cotd (t : ℝ) : ℝ := cosd t / sind t
noncomputable def arcsind (u : ℝ) : ℝ := Real.arcsin u * 180 / Real.pi

lemma deg_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ deg t := by
  unfold deg; positivity

lemma deg_le_pi_div_two {t : ℝ} (ht : t ≤ 90) : deg t ≤ Real.pi / 2 := by
  unfold deg
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

lemma deg_bounds {t : ℝ} (ht : 0 < t) :
    t * 3.14159 / 180 < deg t ∧ deg t < t * 3.14160 / 180 := by
  unfold deg
  have h1 := pi_gt_314159
  have h2 := pi_lt_314160
  constructor <;> nlinarith

lemma sin_monotone_Icc {a b : ℝ} (ha : -(Real.pi / 2) ≤ a) (hb : b ≤ Real.pi / 2) (hab : a ≤ b) :
    Real.sin a ≤ Real.sin b :=
  Real.strictMonoOn_sin.monotoneOn ⟨ha, by linarith⟩ ⟨by linarith, hb⟩ hab

lemma cos_antitone_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ Real.pi) (hab : a ≤ b) :
    Real.cos b ≤ Real.cos a :=
  Real.strictAntiOn_cos.antitoneOn ⟨ha, by linarith⟩ ⟨by linarith, hb⟩ hab

lemma sin_pos_of_Ioo {x : ℝ} (h0 : 0 < x) (hpi : x < Real.pi) : 0 < Real.sin x :=
  Real.sin_pos_of_pos_of_lt_pi h0 hpi

private lemma sind_bounds_via_taylor {t lo hi : ℝ} (ht0 : 0 < t) (ht90 : t < 90)
    (hlo_x : 0 ≤ t * 3.14159 / 180)
    (hhi_x : t * 3.14160 / 180 ≤ Real.pi / 2)
    (hlo : lo < sinTaylor 5 (t * 3.14159 / 180))
    (hhi : sinTaylor 6 (t * 3.14160 / 180) < hi) :
    lo < sind t ∧ sind t < hi := by
  have ⟨hd1, hd2⟩ := deg_bounds ht0
  have hd_le : deg t ≤ Real.pi / 2 := deg_le_pi_div_two (le_of_lt ht90)
  have hpi := Real.pi_pos
  constructor
  · have hm : Real.sin (t * 3.14159 / 180) ≤ Real.sin (deg t) :=
      sin_monotone_Icc (by linarith) hd_le (le_of_lt hd1)
    have ht11 := sin_ge_S11 hlo_x
    unfold sind; linarith
  · have hm : Real.sin (deg t) ≤ Real.sin (t * 3.14160 / 180) :=
      sin_monotone_Icc (by linarith [deg_nonneg (le_of_lt ht0)]) hhi_x (le_of_lt hd2)
    have ht13 := sin_le_S13 (by linarith : 0 ≤ t * 3.14160 / 180)
    unfold sind; linarith

private lemma cosd_bounds_via_taylor {t lo hi : ℝ} (ht0 : 0 < t) (ht90 : t < 90)
    (hhi_x : t * 3.14160 / 180 ≤ Real.pi)
    (hlo : lo < cosTaylor 5 (t * 3.14160 / 180))
    (hhi : cosTaylor 6 (t * 3.14159 / 180) < hi) :
    lo < cosd t ∧ cosd t < hi := by
  have ⟨hd1, hd2⟩ := deg_bounds ht0
  have hd_nonneg : 0 ≤ deg t := deg_nonneg (le_of_lt ht0)
  have hd_le_pi : deg t ≤ Real.pi := by linarith [deg_le_pi_div_two (le_of_lt ht90), Real.pi_pos]
  constructor
  · have hm : Real.cos (t * 3.14160 / 180) ≤ Real.cos (deg t) :=
      cos_antitone_Icc hd_nonneg hhi_x (le_of_lt hd2)
    have ht10 := cos_ge_C10 (by linarith : 0 ≤ t * 3.14160 / 180)
    unfold cosd; linarith
  · have hm : Real.cos (deg t) ≤ Real.cos (t * 3.14159 / 180) :=
      cos_antitone_Icc (by linarith : 0 ≤ t * 3.14159 / 180) hd_le_pi (le_of_lt hd1)
    have ht12 := cos_le_C12 (by linarith : 0 ≤ t * 3.14159 / 180)
    unfold cosd; linarith

lemma sind_33_75_lt : sind (33.75 : ℝ) < 0.56 :=
  (sind_bounds_via_taylor (t := 33.75) (lo := 0.55) (hi := 0.56)
    (by norm_num) (by norm_num) (by norm_num) (by linarith [pi_gt_314159])
    (by norm_num [sinTaylor, Nat.factorial]) (by norm_num [sinTaylor, Nat.factorial])).2

lemma cosd_33_75_gt : (0.83 : ℝ) < cosd (33.75 : ℝ) :=
  (cosd_bounds_via_taylor (t := 33.75) (lo := 0.83) (hi := 0.84)
    (by norm_num) (by norm_num) (by linarith [pi_gt_314159])
    (by norm_num [cosTaylor, Nat.factorial]) (by norm_num [cosTaylor, Nat.factorial])).1

lemma cotd_33_75_gt : (1.45 : ℝ) < cotd (33.75 : ℝ) := by
  unfold cotd
  have hs_pos : 0 < sind 33.75 := sin_pos_of_Ioo (by unfold deg; positivity)
    (by linarith [deg_le_pi_div_two (t := 33.75) (by norm_num), Real.pi_pos])
  rw [lt_div_iff₀ hs_pos]
  linarith [sind_33_75_lt, cosd_33_75_gt]

lemma sind_40_tight : (0.64275 : ℝ) < sind 40 ∧ sind 40 < (0.64282 : ℝ) :=
  sind_bounds_via_taylor (t := 40) (lo := 0.64275) (hi := 0.64282)
    (by norm_num) (by norm_num) (by norm_num) (by linarith [pi_gt_314159])
    (by norm_num [sinTaylor, Nat.factorial]) (by norm_num [sinTaylor, Nat.factorial])

lemma sind_40_bounds : (0.6427 : ℝ) < sind 40 ∧ sind 40 < (0.6429 : ℝ) := by
  have h := sind_40_tight; constructor <;> linarith

lemma cosd_40_tight : (0.76602 : ℝ) < cosd 40 ∧ cosd 40 < (0.76607 : ℝ) :=
  cosd_bounds_via_taylor (t := 40) (lo := 0.76602) (hi := 0.76607)
    (by norm_num) (by norm_num) (by linarith [pi_gt_314159])
    (by norm_num [cosTaylor, Nat.factorial]) (by norm_num [cosTaylor, Nat.factorial])

lemma cotd_40_bounds : (1.1915 : ℝ) < cotd 40 ∧ cotd 40 < (1.192 : ℝ) := by
  have hs := sind_40_tight
  have hc := cosd_40_tight
  have hs_pos : 0 < sind 40 := by linarith
  unfold cotd
  constructor
  · rw [lt_div_iff₀ hs_pos]; nlinarith
  · rw [div_lt_iff₀ hs_pos]; nlinarith

lemma sind_41_gt : (0.656 : ℝ) < sind 41 :=
  (sind_bounds_via_taylor (t := 41) (lo := 0.656) (hi := 0.657)
    (by norm_num) (by norm_num) (by norm_num) (by linarith [pi_gt_314159])
    (by norm_num [sinTaylor, Nat.factorial]) (by norm_num [sinTaylor, Nat.factorial])).1

lemma sind_49_lt : sind 49 < (0.7548 : ℝ) :=
  (sind_bounds_via_taylor (t := 49) (lo := 0.754) (hi := 0.7548)
    (by norm_num) (by norm_num) (by norm_num) (by linarith [pi_gt_314159])
    (by norm_num [sinTaylor, Nat.factorial]) (by norm_num [sinTaylor, Nat.factorial])).2

lemma cosd_49_gt : (0.6560 : ℝ) < cosd 49 :=
  (cosd_bounds_via_taylor (t := 49) (lo := 0.6560) (hi := 0.657)
    (by norm_num) (by norm_num) (by linarith [pi_gt_314159])
    (by norm_num [cosTaylor, Nat.factorial]) (by norm_num [cosTaylor, Nat.factorial])).1

lemma cotd_49_gt : (0.869 : ℝ) < cotd 49 := by
  unfold cotd
  have hs_pos : 0 < sind 49 := sin_pos_of_Ioo (by unfold deg; positivity)
    (by linarith [deg_le_pi_div_two (t := 49) (by norm_num), Real.pi_pos])
  rw [lt_div_iff₀ hs_pos]
  nlinarith [sind_49_lt, cosd_49_gt]

lemma sind_72_gt : (0.951 : ℝ) < sind 72 :=
  (sind_bounds_via_taylor (t := 72) (lo := 0.951) (hi := 0.952)
    (by norm_num) (by norm_num) (by norm_num) (by linarith [pi_gt_314159])
    (by norm_num [sinTaylor, Nat.factorial]) (by norm_num [sinTaylor, Nat.factorial])).1

lemma cosd_72_gt : (0.309 : ℝ) < cosd 72 :=
  (cosd_bounds_via_taylor (t := 72) (lo := 0.309) (hi := 0.310)
    (by norm_num) (by norm_num) (by linarith [pi_gt_314159])
    (by norm_num [cosTaylor, Nat.factorial]) (by norm_num [cosTaylor, Nat.factorial])).1

lemma sind_80_gt : (0.98 : ℝ) < sind 80 :=
  (sind_bounds_via_taylor (t := 80) (lo := 0.98) (hi := 0.99)
    (by norm_num) (by norm_num) (by norm_num) (by linarith [pi_gt_314159])
    (by norm_num [sinTaylor, Nat.factorial]) (by norm_num [sinTaylor, Nat.factorial])).1

lemma cosd_80_lt : cosd 80 < (0.18 : ℝ) :=
  (cosd_bounds_via_taylor (t := 80) (lo := 0.17) (hi := 0.18)
    (by norm_num) (by norm_num) (by linarith [pi_gt_314159])
    (by norm_num [cosTaylor, Nat.factorial]) (by norm_num [cosTaylor, Nat.factorial])).2

lemma sind_82_gt : (0.98 : ℝ) < sind 82 :=
  (sind_bounds_via_taylor (t := 82) (lo := 0.98) (hi := 0.995)
    (by norm_num) (by norm_num) (by norm_num) (by linarith [pi_gt_314159])
    (by norm_num [sinTaylor, Nat.factorial]) (by norm_num [sinTaylor, Nat.factorial])).1

lemma sind_180_sub (t : ℝ) : sind (180 - t) = sind t := by
  unfold sind deg
  have h : (180 - t) * Real.pi / 180 = Real.pi - t * Real.pi / 180 := by ring
  rw [h, Real.sin_pi_sub]

lemma sind_98_gt : (0.98 : ℝ) < sind 98 := by
  have h : sind 98 = sind 82 := by
    have := sind_180_sub 82; norm_num at this; exact this
  rw [h]; exact sind_82_gt

lemma sind_108_gt : (0.951 : ℝ) < sind 108 := by
  have h : sind 108 = sind 72 := by
    have := sind_180_sub 72; norm_num at this; exact this
  rw [h]; exact sind_72_gt

lemma cosd_12_gt : (0.978 : ℝ) < cosd 12 :=
  (cosd_bounds_via_taylor (t := 12) (lo := 0.978) (hi := 0.979)
    (by norm_num) (by norm_num) (by linarith [pi_gt_314159])
    (by norm_num [cosTaylor, Nat.factorial]) (by norm_num [cosTaylor, Nat.factorial])).1

lemma cosd_6_gt : (0.994 : ℝ) < cosd 6 :=
  (cosd_bounds_via_taylor (t := 6) (lo := 0.994) (hi := 0.995)
    (by norm_num) (by norm_num) (by linarith [pi_gt_314159])
    (by norm_num [cosTaylor, Nat.factorial]) (by norm_num [cosTaylor, Nat.factorial])).1

lemma cosd_18_gt : (0.951 : ℝ) < cosd 18 :=
  (cosd_bounds_via_taylor (t := 18) (lo := 0.951) (hi := 0.952)
    (by norm_num) (by norm_num) (by linarith [pi_gt_314159])
    (by norm_num [cosTaylor, Nat.factorial]) (by norm_num [cosTaylor, Nat.factorial])).1

lemma sind_18_eq : sind 18 = (Real.sqrt 5 - 1) / 4 := by
  unfold sind deg
  set θ := (18 : ℝ) * Real.pi / 180
  have h5 : 2 * θ + 3 * θ = Real.pi / 2 := by simp only [θ]; ring
  have hsin2 : Real.sin (2 * θ) = Real.cos (3 * θ) := by
    have : 2 * θ = Real.pi / 2 - 3 * θ := by linarith
    rw [this, Real.sin_pi_div_two_sub]
  have h2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have h3 : Real.cos (3 * θ) = Real.cos θ * (4 * (Real.cos θ) ^ 2 - 3) := by
    have := Real.cos_three_mul θ
    linarith
  have hc_pos : 0 < Real.cos θ := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> simp only [θ] <;> linarith [Real.pi_pos]
  have hs_pos : 0 < Real.sin θ := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> simp only [θ] <;> linarith [Real.pi_pos]
  have hquad : 4 * (Real.sin θ) ^ 2 + 2 * Real.sin θ - 1 = 0 := by
    have hc2 : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have hmul : Real.cos θ * (4 * (Real.sin θ) ^ 2 + 2 * Real.sin θ - 1) = 0 := by
      nlinarith
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hc_pos)
  have hsq : (4 * Real.sin θ + 1) ^ 2 = (Real.sqrt 5) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    linarith
  have hpos1 : 0 ≤ 4 * Real.sin θ + 1 := by linarith
  have hpos2 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have heq : 4 * Real.sin θ + 1 = Real.sqrt 5 := by nlinarith
  linarith

lemma arcsind_lt_of_lt_sind {u t : ℝ} (hu : -1 ≤ u) (ht0 : 0 ≤ t)
    (h : u < sind t) : arcsind u < t := by
  unfold arcsind
  have hpi := Real.pi_pos
  rw [div_lt_iff₀ hpi]
  have hlt : Real.arcsin u < deg t := by
    by_contra hge
    push Not at hge
    have hle : Real.sin (deg t) ≤ Real.sin (Real.arcsin u) :=
      sin_monotone_Icc (by linarith [deg_nonneg ht0]) (Real.arcsin_le_pi_div_two u) hge
    have hsu : Real.sin (Real.arcsin u) = u := by
      apply Real.sin_arcsin hu
      have hst : sind t ≤ 1 := Real.sin_le_one _
      linarith
    unfold sind at h
    linarith
  unfold deg at hlt
  linarith

lemma arcsind_inv_sqrt8_lt : arcsind (1 / Real.sqrt 8) < 21 := by
  apply arcsind_lt_of_lt_sind (by have h : (0 : ℝ) ≤ 1 / Real.sqrt 8 := div_nonneg zero_le_one (Real.sqrt_nonneg _); linarith) (by norm_num)
  have hs : (0.354 : ℝ) < sind 21 :=
    (sind_bounds_via_taylor (t := 21) (lo := 0.354) (hi := 0.36)
      (by norm_num) (by norm_num) (by norm_num) (by linarith [pi_gt_314159])
      (by norm_num [sinTaylor, Nat.factorial]) (by norm_num [sinTaylor, Nat.factorial])).1
  have h8 : (2.828 : ℝ) < Real.sqrt 8 := sqrt_gt_of_sq_lt (by norm_num) (by norm_num)
  have hinv : 1 / Real.sqrt 8 < 0.354 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  linarith

end Conjectures.ArxivProblems.TriangularMinusOneAux
