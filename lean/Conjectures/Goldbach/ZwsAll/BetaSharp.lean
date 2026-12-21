import Conjectures.Goldbach.ZwsAll.BetaSharpPart02

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/
/- Copyright 2026 Change of Basis Project. Apache-2.0. Modified for this proof. -/

/- BetaSharp -/
section
noncomputable section

open Filter Function MeasureTheory Set

namespace BetaKernel

def base (X u : ℝ) : ℝ :=
  max 0 ((Real.exp u / X) * (1 - Real.exp u / X))

def auxA (X : ℝ) : ℝ := (8 / 3) * (2 - X) / X ^ 2

def auxB (X : ℝ) : ℝ := 6 * (X - 4 / 3) / X ^ 2

def window (X u : ℝ) : ℝ :=
  base X u - auxA X * base (4 / 3) u - auxB X * base 2 u

theorem betalap_base_eq_poly {X u : ℝ} (hX : 0 < X) (hu : u ≤ Real.log X) :
    base X u = (Real.exp u / X) * (1 - Real.exp u / X) := by
  have he : Real.exp u ≤ X := by
    simpa [Real.exp_log hX] using Real.exp_le_exp.mpr hu
  have hq : Real.exp u / X ≤ 1 := (div_le_iff₀ hX).2 (by simpa using he)
  exact max_eq_right (mul_nonneg (div_nonneg (Real.exp_pos _).le hX.le) (sub_nonneg.mpr hq))

theorem betalap_base_eq_zero {X u : ℝ} (hX : 0 < X) (hu : Real.log X ≤ u) :
    base X u = 0 := by
  have he : X ≤ Real.exp u := by
    simpa [Real.exp_log hX] using Real.exp_le_exp.mpr hu
  have hq : 1 ≤ Real.exp u / X := (le_div_iff₀ hX).2 (by simpa using he)
  exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (Real.exp_pos _).le hX.le) (sub_nonpos.mpr hq))

private theorem betalap_cut_exp (a c : ℂ) (t : ℝ) (ha : 0 < a.re) :
    Integrable ((Iic t).indicator (fun u : ℝ => c * Complex.exp (a * (u : ℂ)))) ∧
    (∫ u : ℝ, (Iic t).indicator (fun v : ℝ => c * Complex.exp (a * (v : ℂ))) u) =
      c * (Complex.exp (a * (t : ℂ)) / a) := by
  refine ⟨(integrable_indicator_iff measurableSet_Iic).2
    ((integrableOn_exp_mul_complex_Iic ha t).const_mul c), ?_⟩
  rw [integral_indicator measurableSet_Iic, integral_const_mul, integral_exp_mul_complex_Iic ha]

theorem betalap_base_transform (X : ℝ) (s : ℂ) (hX : 0 < X) (hs : -1 < s.re) :
    Integrable (fun u : ℝ => (base X u : ℂ) * Complex.exp (s * (u : ℂ))) ∧
    (∫ u : ℝ, (base X u : ℂ) * Complex.exp (s * (u : ℂ))) =
      (X : ℂ) ^ s / ((s + 1) * (s + 2)) := by
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have h1 : 0 < (s + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have h2 : 0 < (s + 2).re := by norm_num [Complex.add_re]; linarith
  obtain ⟨hi1, hL1⟩ := betalap_cut_exp (s + 1) ((X : ℂ)⁻¹) (Real.log X) h1
  obtain ⟨hi2, hL2⟩ := betalap_cut_exp (s + 2) (((X : ℂ) ^ 2)⁻¹) (Real.log X) h2
  have he (u : ℝ) : (base X u : ℂ) * Complex.exp (s * (u : ℂ)) =
      (Iic (Real.log X)).indicator
        (fun v : ℝ => (X : ℂ)⁻¹ * Complex.exp ((s + 1) * (v : ℂ))) u -
      (Iic (Real.log X)).indicator
        (fun v : ℝ => ((X : ℂ) ^ 2)⁻¹ * Complex.exp ((s + 2) * (v : ℂ))) u := by
    by_cases hu : u ≤ Real.log X
    · simp only [indicator_of_mem (show u ∈ Iic (Real.log X) from hu)]
      rw [betalap_base_eq_poly hX hu]
      push_cast
      simp only [add_mul, one_mul, two_mul, Complex.exp_add, div_eq_mul_inv]
      ring
    · simp [indicator_of_notMem (show u ∉ Iic (Real.log X) from hu),
        betalap_base_eq_zero hX (le_of_not_ge hu)]
  refine ⟨(hi1.sub hi2).congr (Eventually.of_forall fun u => (he u).symm), ?_⟩
  simp_rw [he]
  rw [integral_sub hi1 hi2, hL1, hL2]
  have hlog : Complex.exp (Real.log X : ℂ) = (X : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hX]
  have hn1 : s + 1 ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at h1
    exact (lt_irrefl 0) h1
  have hn2 : s + 2 ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at h2
    exact (lt_irrefl 0) h2
  rw [Complex.cpow_def_of_ne_zero hXc, ← Complex.ofReal_log hX.le,
    mul_comm (Real.log X : ℂ) s]
  simp only [add_mul, one_mul, two_mul, Complex.exp_add, hlog]
  field_simp [hXc, hn1, hn2]; ring

theorem betalap_base_integrable (X : ℝ) (s : ℂ) (hX : 0 < X) (hs : -1 < s.re) :
    Integrable (fun u : ℝ => (base X u : ℂ) * Complex.exp (s * (u : ℂ))) :=
  (betalap_base_transform X s hX hs).1

theorem betalap_base_laplace (X : ℝ) (s : ℂ) (hX : 0 < X) (hs : -1 < s.re) :
    (∫ u : ℝ, (base X u : ℂ) * Complex.exp (s * (u : ℂ))) =
      (X : ℂ) ^ s / ((s + 1) * (s + 2)) :=
  (betalap_base_transform X s hX hs).2

theorem betalap_window_transform (X : ℝ) (s : ℂ) (hX : 0 < X) (hs : -1 < s.re) :
    Integrable (fun u : ℝ => (window X u : ℂ) * Complex.exp (s * (u : ℂ))) ∧
    (∫ u : ℝ, (window X u : ℂ) * Complex.exp (s * (u : ℂ))) =
      ((X : ℂ) ^ s - (auxA X : ℂ) * ((4 : ℂ) / 3) ^ s -
        (auxB X : ℂ) * (2 : ℂ) ^ s) / ((s + 1) * (s + 2)) := by
  obtain ⟨hi1, hL1⟩ := betalap_base_transform X s hX hs
  obtain ⟨hi2, hL2⟩ := betalap_base_transform (4 / 3) s (by norm_num) hs
  obtain ⟨hi3, hL3⟩ := betalap_base_transform 2 s (by norm_num) hs
  have he (u : ℝ) : (window X u : ℂ) * Complex.exp (s * (u : ℂ)) =
      (base X u : ℂ) * Complex.exp (s * (u : ℂ)) -
        (auxA X : ℂ) * ((base (4 / 3) u : ℂ) * Complex.exp (s * (u : ℂ))) -
        (auxB X : ℂ) * ((base 2 u : ℂ) * Complex.exp (s * (u : ℂ))) := by
    unfold window
    push_cast
    ring
  have hiA := hi2.const_mul (auxA X : ℂ)
  have hiB := hi3.const_mul (auxB X : ℂ)
  refine ⟨((hi1.sub hiA).sub hiB).congr
    (Eventually.of_forall fun u => (he u).symm), ?_⟩
  simp_rw [he]
  have hsub := integral_sub (hi1.sub hiA) hiB
  simp only [Pi.sub_apply] at hsub
  rw [hsub, integral_sub hi1 hiA, integral_const_mul, integral_const_mul, hL1, hL2, hL3]
  push_cast
  ring

theorem betalap_window_laplace (X : ℝ) (s : ℂ) (hX : 0 < X) (hs : -1 < s.re) :
    (∫ u : ℝ, (window X u : ℂ) * Complex.exp (s * (u : ℂ))) =
      ((X : ℂ) ^ s - (auxA X : ℂ) * ((4 : ℂ) / 3) ^ s -
        (auxB X : ℂ) * (2 : ℂ) ^ s) / ((s + 1) * (s + 2)) :=
  (betalap_window_transform X s hX hs).2

theorem betalap_window_continuous (X : ℝ) : Continuous (window X) := by
  unfold window base
  fun_prop

theorem betalap_window_zero_left {X u : ℝ} (hX : 2 ≤ X)
    (hu : u ≤ Real.log (4 / 3)) : window X u = 0 := by
  have hXp : 0 < X := by linarith
  have h4 : (0 : ℝ) < 4 / 3 := by norm_num
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hu2 : u ≤ Real.log 2 := hu.trans (Real.log_le_log h4 (by norm_num))
  have huX : u ≤ Real.log X := hu2.trans (Real.log_le_log h2 hX)
  rw [window, betalap_base_eq_poly hXp huX, betalap_base_eq_poly h4 hu,
    betalap_base_eq_poly h2 hu2, auxA, auxB]
  field_simp [hXp.ne']; ring

theorem betalap_window_zero_right {X u : ℝ} (hX : 2 ≤ X)
    (hu : Real.log X ≤ u) : window X u = 0 := by
  have hXp : 0 < X := by linarith
  have h4 : (0 : ℝ) < 4 / 3 := by norm_num
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hu2 : Real.log 2 ≤ u := (Real.log_le_log h2 hX).trans hu
  have hu4 : Real.log (4 / 3) ≤ u := (Real.log_le_log h4 (by norm_num)).trans hu2
  rw [window, betalap_base_eq_zero hXp hu, betalap_base_eq_zero h4 hu4,
    betalap_base_eq_zero h2 hu2]
  ring

theorem betalap_window_support {X : ℝ} (hX : 2 ≤ X) :
    tsupport (window X) ⊆ Icc (Real.log (4 / 3)) (Real.log X) := by
  apply closure_minimal _ isClosed_Icc
  intro u hu
  exact ⟨le_of_not_gt (fun h => hu (betalap_window_zero_left hX h.le)),
    le_of_not_gt (fun h => hu (betalap_window_zero_right hX h.le))⟩

theorem betalap_window_log_eq_base (X n : ℝ) (hn : 2 ≤ n) :
    window X (Real.log n) = base X (Real.log n) := by
  have h4 : (0 : ℝ) < 4 / 3 := by norm_num
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hl := Real.log_le_log h2 hn
  have hl4 : Real.log (4 / 3) ≤ Real.log n := (Real.log_le_log h4 (by norm_num)).trans hl
  rw [window, betalap_base_eq_zero h4 hl4, betalap_base_eq_zero h2 hl]
  ring

theorem betalap_window_compactSupport {X : ℝ} (hX : 2 ≤ X) :
    HasCompactSupport (window X) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (betalap_window_support hX)

theorem betalap_window_integrable (X : ℝ) (s : ℂ) (hX : 2 ≤ X) :
    Integrable (fun u : ℝ => (window X u : ℂ) * Complex.exp (s * (u : ℂ))) := by
  apply Continuous.integrable_of_hasCompactSupport
    ((Complex.continuous_ofReal.comp (betalap_window_continuous X)).mul (by fun_prop))
  exact (betalap_window_compactSupport hX).mono (fun u hu h => hu (by simp [h]))

theorem betalap_aux_bound {X : ℝ} (hX : 2 ≤ X) :
    Real.sqrt (4 / 3) * |auxA X| + Real.sqrt 2 * |auxB X| < 12 / X := by
  have hXp : 0 < X := by linarith
  have hA : |auxA X| ≤ (8 / 3) / X := by
    unfold auxA
    rw [abs_div, abs_of_nonneg (sq_nonneg X), abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ 8 / 3 by norm_num), abs_of_nonpos (sub_nonpos.mpr hX)]
    calc
      _ ≤ (8 / 3) * X / X ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg X)
      _ = _ := by field_simp [hXp.ne']
  have hB : |auxB X| ≤ 6 / X := by
    unfold auxB
    rw [abs_div, abs_of_nonneg (sq_nonneg X), abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ 6 by norm_num),
      abs_of_nonneg (show 0 ≤ X - 4 / 3 by linarith)]
    calc
      _ ≤ 6 * X / X ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg X)
      _ = _ := by field_simp [hXp.ne']
  have hs4 : Real.sqrt (4 / 3) ≤ 6 / 5 := Real.sqrt_le_iff.mpr (by norm_num)
  have hs2 : Real.sqrt 2 ≤ 10 / 7 := Real.sqrt_le_iff.mpr (by norm_num)
  calc
    _ ≤ (6 / 5) * ((8 / 3) / X) + (10 / 7) * (6 / X) := by
      exact add_le_add
        (mul_le_mul hs4 hA (abs_nonneg _) (by norm_num))
        (mul_le_mul hs2 hB (abs_nonneg _) (by norm_num))
    _ = ((6 / 5) * (8 / 3) + (10 / 7) * 6) / X := by ring
    _ < _ := (div_lt_div_iff_of_pos_right hXp).2 (by norm_num)

end BetaKernel

namespace BetaWindow

open Real Set

noncomputable def base (X u : ℝ) : ℝ :=
  max 0 (Real.exp u / X * (1 - Real.exp u / X))

noncomputable def coefA (X : ℝ) : ℝ := (8/3)*(2-X)/X^2
noncomputable def coefB (X : ℝ) : ℝ := 6*(X-4/3)/X^2
noncomputable def win (X u : ℝ) : ℝ := base X u - coefA X*base (4/3) u - coefB X*base 2 u

theorem base_full {X u : ℝ} (hX : 0 < X) (hx : exp u ≤ X) :
    base X u = exp u/X*(1-exp u/X) := by
  unfold base
  rw [max_eq_right]
  exact mul_nonneg (div_nonneg (exp_pos _).le hX.le) (sub_nonneg.mpr ((div_le_one hX).mpr hx))

theorem base_empty {X u : ℝ} (hX : 0 < X) (hx : X ≤ exp u) : base X u = 0 := by
  unfold base
  rw [max_eq_left]
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (exp_pos _).le hX.le)
    (sub_nonpos.mpr ((one_le_div hX).mpr hx))

theorem window_low {X u : ℝ} (hX : 2 ≤ X) (ht : exp u ≤ 4/3) : win X u = 0 := by
  have hx : 0 < X := by linarith
  unfold win
  rw [base_full hx (by linarith), base_full (by norm_num : 0 < (4/3:ℝ)) ht,
    base_full (by norm_num : 0 < (2:ℝ)) (by linarith)]
  unfold coefA coefB
  field_simp [hx.ne']
  ring

theorem window_middle {X u : ℝ} (hX : 2 ≤ X) (hl : 4/3 ≤ exp u) (hu : exp u ≤ 2) :
    win X u = (X-2)*(exp u)*(3*(exp u)-4)/(2*X^2) := by
  have hx : 0 < X := by linarith
  unfold win
  rw [base_full hx (hu.trans hX), base_empty (by norm_num : 0 < (4/3:ℝ)) hl,
    base_full (by norm_num : 0 < (2:ℝ)) hu]
  unfold coefB
  field_simp [hx.ne']; ring

theorem window_high {X u : ℝ} (ht : 2 ≤ exp u) : win X u = base X u := by
  unfold win
  rw [base_empty (by norm_num : 0 < (4/3:ℝ)) (by linarith),
      base_empty (by norm_num : 0 < (2:ℝ)) ht]
  ring

theorem bounds {X : ℝ} (hX : 2 ≤ X) (u : ℝ) : 0 ≤ win X u ∧ win X u ≤ base X u := by
  have hpos : 0 ≤ base X u := le_max_left _ _
  by_cases hl : exp u ≤ 4/3
  · rw [window_low hX hl]
    exact ⟨le_rfl,hpos⟩
  by_cases hu : exp u ≤ 2
  · constructor
    · rw [window_middle hX (le_of_not_ge hl) hu]
      exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (exp_pos _).le) (by linarith)) (by positivity)
    · unfold win
      rw [base_empty (by norm_num : 0 < (4/3:ℝ)) (le_of_not_ge hl),mul_zero,sub_zero]
      have hb : 0 ≤ coefB X := div_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
      exact sub_le_self _ (mul_nonneg hb (le_max_left _ _))
  · rw [window_high (le_of_not_ge hu)]
    exact ⟨hpos,le_rfl⟩

theorem quarter (X u : ℝ) : base X u ≤ 1/4 := by
  unfold base
  apply max_le (by norm_num)
  nlinarith only [sq_nonneg (exp u/X-1/2)]

theorem continuous (X : ℝ) : Continuous (win X) := by
  unfold win base
  fun_prop

theorem support {X : ℝ} (hx : 2 ≤ X) :
    tsupport (fun u => (win X u : ℂ)) ⊆ Icc (log (4/3 : ℝ)) (log X) := by
  apply closure_minimal _ isClosed_Icc
  intro u hu
  have hmem : (win X u : ℂ) ≠ 0 := hu
  constructor
  · by_contra! h
    have ht : exp u ≤ 4/3 := (lt_of_lt_of_eq (exp_lt_exp.mpr h) (exp_log (by norm_num))).le
    exact hmem (by rw [window_low hx ht]; norm_num)
  · by_contra! h
    have hp : 0 < X := by linarith
    have ht : X ≤ exp u := by simpa [exp_log hp] using (exp_le_exp.mpr h.le)
    exact hmem (by rw [window_high (hx.trans ht),base_empty hp ht]; norm_num)

theorem integer_weight {X : ℝ} {n : ℕ} (hX : 0 < X) (hn : 2 ≤ n) :
    win X (log (n:ℝ)) = if (n:ℝ) ≤ X then ((n:ℝ)/X)*(1-(n:ℝ)/X) else 0 := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [window_high (by rw [exp_log hn0]; exact_mod_cast hn)]
  split_ifs with h
  · rw [base_full hX (by simpa [exp_log hn0] using h),exp_log hn0]
  · exact base_empty hX (by rw [exp_log hn0]; exact le_of_not_ge h)

theorem correction {X : ℝ} (hX : 2 ≤ X) :
    |coefA X| * sqrt (4/3:ℝ) + |coefB X| * sqrt 2 ≤ 12/X := by
  have hx : 0 < X := by linarith
  have hA : coefA X ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (by norm_num) (by linarith)) (sq_nonneg X)
  have hB : 0 ≤ coefB X := div_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
  have hs1 : sqrt (4/3:ℝ) ≤ 7/6 := by nlinarith [sq_sqrt (by norm_num : 0 ≤ (4/3:ℝ))]
  have hs2 : sqrt 2 ≤ 10/7 := by nlinarith [sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
  calc
    _ ≤ |coefA X| * (7/6) + |coefB X| * (10/7) := add_le_add
      (mul_le_mul_of_nonneg_left hs1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left hs2 (abs_nonneg _))
    _ ≤ _ := by
      rw [abs_of_nonpos hA,abs_of_nonneg hB]
      unfold coefA coefB
      field_simp [hx.ne']
      nlinarith only [hX, sq_nonneg X, mul_nonneg (show 0 ≤ X by linarith) (show 0 ≤ X-2 by linarith)]

end BetaWindow

namespace PrimitiveQuadraticBound

open Real Set MeasureTheory BetaKernel SmoothingLimit DirichletPoisson PrimitiveQuadratic
open scoped BigOperators

noncomputable def W (X : ℝ) (u : ℝ) : ℂ := (window X u : ℂ)

private theorem window_transform {X : ℝ} (hx : 2 ≤ X) {s : ℂ} (hs : s.re = 1/2) :
    ‖smoothlimit_laplace (W X) s‖ ≤ (sqrt X + 12/X)/((193/100 : ℝ)^2+s.im^2) := by
  have hX : 0 < X := by linarith
  have heq := betalap_window_laplace X s hX (by linarith)
  change ‖(∫ u : ℝ, (window X u : ℂ)*Complex.exp (s*(u:ℂ)))‖ ≤ _
  rw [heq,div_eq_mul_inv,norm_mul]
  let U : ℂ := (X : ℂ)^s
  let V : ℂ := (auxA X : ℂ)*((4:ℂ)/3)^s
  let T : ℂ := (auxB X : ℂ)*(2:ℂ)^s
  have hpos (v : ℝ) (hv : 0 < v) : ‖(v:ℂ)^s‖ = Real.sqrt v := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hv, hs, ← Real.sqrt_eq_rpow]
  have hu : ‖U‖ = sqrt X := hpos X hX
  have hv : ‖V‖ = |auxA X| * sqrt (4/3:ℝ) := by
    dsimp [V]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    congr 1
    simpa using hpos (4/3) (by norm_num)
  have ht : ‖T‖ = |auxB X| * sqrt 2 := by
    dsimp [T]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    congr 1
    simpa using hpos 2 (by norm_num)
  have hn : ‖U - V - T‖ ≤ sqrt X+12/X := by
    have h₁ := norm_sub_le (U-V) T
    have h₂ := norm_sub_le U V
    rw [ht] at h₁
    rw [hu,hv] at h₂
    have hc := betalap_aux_bound hx
    linarith only [h₁,h₂,hc]
  change ‖U-V-T‖*‖primitive_beta s‖ ≤ _
  have hb := mul_le_mul hn (primitive_beta_norm_le s hs) (norm_nonneg _) (by positivity)
  convert hb using 1; ring

theorem critical_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) {X : ℝ} (hx : 2 ≤ X) :
    let F := GoldbachR581.dirichletCriticalZeroTerm χ (smoothlimit_laplace (W X))
    Summable (fun z : ℂ => ‖F z‖) ∧
      (∑' z : ℂ, ‖F z‖) ≤ (sqrt X+12/X)*(100/193)*poisson_mass χ (193/100) := by
  classical
  let B := sqrt X+12/X
  let a : ℝ := 193/100
  have ha : 0<a := by norm_num [a]
  have hpX : 0<X := by linarith
  have hB : 0<B := by unfold B; positivity
  let S := {s : ℂ | 0<s.re ∧ s.re<1 ∧ χ.LFunction s = 0}
  let G := fun z : ℂ => (analyticOrderNatAt χ.LFunction z : ℝ)*(B/(a^2+z.im^2))
  let F := GoldbachR581.dirichletCriticalZeroTerm χ (smoothlimit_laplace (W X))
  have hg : Summable (S.indicator G) :=
    (summable_subtype_iff_indicator (s := S)).mp (poisson_zero_envelope hp ha hB)
  have hle (z : ℂ) : ‖F z‖ ≤ S.indicator G z := by
    change ‖GoldbachR581.dirichletCriticalZeroTerm χ _ z‖ ≤ _
    rw [←smoothlimit_gm_term_eq]
    by_cases h : z ∈ S
    · have hz : 0<z.re ∧ z.re<1 ∧ χ.LFunction z=0 := h
      rw [indicator_of_mem h, smoothlimit_gm_multiplicity, ite_eq_left hz, norm_mul,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (window_transform hx (smoothlimit_gm_line grh hp hz))
        (Nat.cast_nonneg _)
    · have hz : ¬(0<z.re ∧ z.re<1 ∧ χ.LFunction z=0) := h
      simp [indicator_of_notMem h,smoothlimit_gm_multiplicity,hz]
  have hf : Summable (fun z : ℂ => ‖F z‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hg
  refine ⟨hf, (hf.tsum_le_tsum hle hg).trans_eq ?_⟩
  rw [←tsum_subtype S G]
  unfold poisson_mass
  rw [←tsum_mul_left]
  congr 1
  funext z
  dsimp only [G,B,a]
  ring

noncomputable def psi {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) *
    ((((n : ℝ)/(X:ℝ)) * (1-(n:ℝ)/X) : ℝ) : ℂ)

theorem integer_sum {q : ℕ} (χ : DirichletCharacter ℂ q) {X : ℕ} (hx : 2 ≤ X) :
    smoothlimit_primeSum (smoothlimit_gm_coefficient χ) (W X) = psi χ X := by
  classical
  have hX : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  unfold smoothlimit_primeSum psi
  rw [tsum_eq_sum (s := Finset.Icc 1 X)]
  · apply Finset.sum_congr rfl
    intro n hn
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hn).1 with h | h
    · subst n
      simp [smoothlimit_gm_coefficient]
    · have hw := BetaWindow.integer_weight (X := (X:ℝ)) hX (show 2 ≤ n by omega)
      have hnx : (n:ℝ) ≤ X := by exact_mod_cast (Finset.mem_Icc.mp hn).2
      rw [ite_eq_left hnx] at hw
      change smoothlimit_gm_coefficient χ n * (BetaWindow.win X (log (n:ℝ)) : ℂ) = _
      rw [hw]
      rfl
  · intro n hn
    by_cases h : n = 0
    · subst n
      simp [smoothlimit_gm_coefficient]
    · have hbig : X < n := by simp only [Finset.mem_Icc,not_and] at hn; exact lt_of_not_ge (hn (by omega))
      have hw := BetaWindow.integer_weight (X := (X:ℝ)) hX (show 2 ≤ n by omega)
      have hl : ¬(n:ℝ) ≤ X := not_le.mpr (by exact_mod_cast hbig)
      rw [ite_eq_right hl] at hw
      change _ * (BetaWindow.win X (log (n:ℝ)) : ℂ) = 0
      rw [hw,Complex.ofReal_zero,mul_zero]

theorem beta_explicit {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) {X : ℕ} (hx : 2 ≤ X) :
    psi χ X = (if q=1 then smoothlimit_laplace (W X) 1 else 0) -
      (∑' j, smoothlimit_laplace (W X) (GoldbachR581.dirichletTrivialZero χ j)) -
      ∑' z, GoldbachR581.dirichletCriticalZeroTerm χ (smoothlimit_laplace (W X)) z := by
  have hx' : (2:ℝ) ≤ X := by exact_mod_cast hx
  rw [←integer_sum χ hx]
  exact smoothlimit_gm_continuous_formula grh hp (Complex.continuous_ofReal.comp (betalap_window_continuous X))
    (Real.log_pos (by norm_num : (1:ℝ)<4/3)) (BetaWindow.support hx') (critical_bound grh hp hx').1

end PrimitiveQuadraticBound

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

private def poissonlimit_k (u : ℝ) : ℝ := (1 + u ^ 2)⁻¹

private def poissonlimit_w (u : ℝ) : ℝ := 2 * u / (1 + u ^ 2) ^ 2

private theorem poissonlimit_k_pos (u : ℝ) : 0 < poissonlimit_k u := by
  unfold poissonlimit_k
  positivity

private theorem poissonlimit_w_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ poissonlimit_w u := by
  unfold poissonlimit_w
  positivity

private theorem poissonlimit_k_deriv (u : ℝ) :
    HasDerivAt poissonlimit_k (-poissonlimit_w u) u := by
  have hd := (((hasDerivAt_id u).pow 2).const_add 1).inv
    (show (1 : ℝ) + u ^ 2 ≠ 0 by positivity)
  convert hd using 1
  · rfl
  · simp [poissonlimit_w, neg_div]

private theorem poissonlimit_k_cont : Continuous poissonlimit_k :=
  continuous_iff_continuousAt.mpr (fun u => (poissonlimit_k_deriv u).continuousAt)

private theorem poissonlimit_k_tendsto : Tendsto poissonlimit_k atTop (𝓝 0) := by
  have hh : Tendsto (fun u : ℝ => 1 + u ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun u => (show u ≤ 1 + u ^ 2 by nlinarith [sq_nonneg (u - 1)])) tendsto_id
  exact tendsto_inv_atTop_zero.comp hh

private theorem poissonlimit_w_tail {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn poissonlimit_w (Ioi a) ∧
      (∫ u in Ioi a, poissonlimit_w u) = poissonlimit_k a := by
  have hd (u : ℝ) (_hu : u ∈ Ici a) : HasDerivAt (-poissonlimit_k) (poissonlimit_w u) u := by
    simpa only [neg_neg] using (poissonlimit_k_deriv u).neg
  have hp (u : ℝ) (hu : u ∈ Ioi a) : 0 ≤ poissonlimit_w u :=
    poissonlimit_w_nonneg (ha.trans (mem_Ioi.mp hu).le)
  have ht : Tendsto (fun u => -poissonlimit_k u) atTop (𝓝 0) := by
    simpa using poissonlimit_k_tendsto.neg
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp ht,
    by simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht⟩

private theorem poissonlimit_uw_bound (u : ℝ) :
    u * poissonlimit_w u ≤ 2 * poissonlimit_k u := by
  unfold poissonlimit_w poissonlimit_k
  have h : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
  rw [← sub_nonneg]
  calc
    2 * (1 + u ^ 2)⁻¹ - u * (2 * u / (1 + u ^ 2) ^ 2) =
        2 / (1 + u ^ 2) ^ 2 := by field_simp [h]; ring
    _ ≥ 0 := by positivity

private def poissonlimit_logK (u : ℝ) : ℝ := Real.log u * poissonlimit_k u

private theorem poissonlimit_logK_inv {u : ℝ} (hu : 0 < u) :
    |-(u ^ 2)⁻¹| • poissonlimit_logK u⁻¹ = -poissonlimit_logK u := by
  simp only [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg u)), smul_eq_mul,
    poissonlimit_logK, Real.log_inv, poissonlimit_k]
  have h : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
  have hi : (1 : ℝ) + (u⁻¹) ^ 2 ≠ 0 := by positivity
  field_simp [hu.ne', h, hi]; ring

private theorem poissonlimit_logK_integrable : IntegrableOn poissonlimit_logK (Ioi (0 : ℝ)) := by
  have hsmall : IntegrableOn poissonlimit_logK (Ioc (0 : ℝ) 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    exact intervalIntegral.intervalIntegrable_log'.mul_continuousOn poissonlimit_k_cont.continuousOn
  have himage : (fun x : ℝ => x⁻¹) '' Ioi 1 = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨inv_pos.mpr (zero_lt_one.trans (mem_Ioi.mp hy)), inv_lt_one_of_one_lt₀ hy⟩
    · intro hx
      exact ⟨x⁻¹, (one_lt_inv₀ hx.1).mpr hx.2, inv_inv x⟩
  have hd (x : ℝ) (hx : x ∈ Ioi 1) :
      HasDerivWithinAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) (Ioi 1) x :=
    (hasDerivAt_inv (zero_lt_one.trans (mem_Ioi.mp hx)).ne').hasDerivWithinAt
  have himg : IntegrableOn poissonlimit_logK ((fun x : ℝ => x⁻¹) '' Ioi 1) := by
    rw [himage]
    exact hsmall.mono_set (fun _ h => ⟨h.1, h.2.le⟩)
  have hi := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd
    inv_injective.injOn poissonlimit_logK).mp himg
  have hlarge : IntegrableOn poissonlimit_logK (Ioi (1 : ℝ)) := by
    apply (hi.congr_fun (fun x hx => poissonlimit_logK_inv (zero_lt_one.trans (mem_Ioi.mp hx)))
      measurableSet_Ioi).neg.congr_fun _ measurableSet_Ioi
    intro x _
    simp
  have hcover : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext x
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (h | h)
      · exact h.1
      · linarith
    · intro hx
      rcases le_or_gt x 1 with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
  rw [← hcover, integrableOn_union]
  exact ⟨hsmall, hlarge⟩

private theorem poissonlimit_logK_integral : (∫ u in Ioi (0 : ℝ), poissonlimit_logK u) = 0 := by
  have himage : (fun x : ℝ => x⁻¹) '' Ioi 0 = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact mem_Ioi.mpr (inv_pos.mpr (mem_Ioi.mp hy))
    · intro hx
      exact ⟨x⁻¹, mem_Ioi.mpr (inv_pos.mpr (mem_Ioi.mp hx)), inv_inv x⟩
  have hd (x : ℝ) (hx : x ∈ Ioi 0) :
      HasDerivWithinAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) (Ioi 0) x :=
    (hasDerivAt_inv (mem_Ioi.mp hx).ne').hasDerivWithinAt
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd
    inv_injective.injOn poissonlimit_logK
  rw [himage, setIntegral_congr_fun measurableSet_Ioi
    (fun u hu => poissonlimit_logK_inv hu), integral_neg] at h
  linarith

private def poissonlimit_model (c u : ℝ) : ℝ := (c - 1) * u + u * Real.log u

private theorem poissonlimit_model_cont (c : ℝ) : Continuous (poissonlimit_model c) :=
  (continuous_const.mul continuous_id).add Real.continuous_mul_log

private theorem poissonlimit_model_mul_k_tendsto (c : ℝ) :
    Tendsto (fun u => poissonlimit_model c u * poissonlimit_k u) atTop (𝓝 0) := by
  have hl : Tendsto (fun u : ℝ => Real.log u / u) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hi : Tendsto (fun u : ℝ => (c - 1) * u⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (c - 1)
  have h : Tendsto (fun u => ((c - 1) * u⁻¹ + Real.log u / u) * (1 - poissonlimit_k u))
      atTop (𝓝 0) := by
    simpa using (hi.add hl).mul (poissonlimit_k_tendsto.const_sub 1)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  unfold poissonlimit_model poissonlimit_k
  field_simp [hu.ne', show (1 : ℝ) + u ^ 2 ≠ 0 by positivity]; ring

private theorem poissonlimit_model_moment (c : ℝ) :
    IntegrableOn (fun u => poissonlimit_w u * poissonlimit_model c u) (Ioi 0) ∧
    (∫ u in Ioi 0, poissonlimit_w u * poissonlimit_model c u) = c * (Real.pi / 2) := by
  have hk : IntegrableOn poissonlimit_k (Ioi (0 : ℝ)) := integrable_inv_one_add_sq.integrableOn
  have hklog : IntegrableOn (fun u => c * poissonlimit_k u + poissonlimit_logK u) (Ioi 0) :=
    (hk.const_mul c).add poissonlimit_logK_integrable
  have hmajor : IntegrableOn (fun u => 2 * ((|c - 1| * poissonlimit_k u) + |poissonlimit_logK u|))
      (Ioi 0) := ((hk.const_mul |c - 1|).add poissonlimit_logK_integrable.abs).const_mul 2
  have hwmodel : IntegrableOn (fun u => poissonlimit_w u * poissonlimit_model c u) (Ioi 0) := by
    refine hmajor.mono' ?_ ?_
    · exact ((show Continuous poissonlimit_w from
          (continuous_const.mul continuous_id).div₀ ((continuous_const.add (continuous_id.pow 2)).pow 2)
            (fun u : ℝ => by positivity)).mul
        (poissonlimit_model_cont c)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := (mem_Ioi.mp hu).le
      have hw : 0 ≤ poissonlimit_w u := poissonlimit_w_nonneg hu0
      have h := poissonlimit_uw_bound u
      calc
        ‖poissonlimit_w u * poissonlimit_model c u‖ ≤
            (u * poissonlimit_w u) * (|c - 1| + |Real.log u|) := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
          have he : poissonlimit_model c u = u * ((c - 1) + Real.log u) := by
            unfold poissonlimit_model
            ring
          rw [he, abs_mul, abs_of_nonneg hu0, ← mul_assoc, mul_comm (poissonlimit_w u) u]
          exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (mul_nonneg hu0 hw)
        _ ≤ _ := by
          refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
          simp only [poissonlimit_logK, abs_mul, abs_of_pos (poissonlimit_k_pos u)]
          ring
  refine ⟨hwmodel, ?_⟩
  have hd (u : ℝ) (hu : u ∈ Ioi 0) :
      HasDerivAt (fun x => poissonlimit_model c x * poissonlimit_k x)
        (c * poissonlimit_k u + poissonlimit_logK u - poissonlimit_w u * poissonlimit_model c u) u := by
    have hg : HasDerivAt (poissonlimit_model c) ((c - 1) * 1 + (Real.log u + 1)) u :=
      ((hasDerivAt_id u).const_mul (c - 1)).add
        (Real.hasDerivAt_mul_log (mem_Ioi.mp hu).ne')
    convert hg.mul (poissonlimit_k_deriv u) using 1
    unfold poissonlimit_logK
    ring
  have hcont := (poissonlimit_model_cont c).mul poissonlimit_k_cont
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousAt.continuousWithinAt hd
    (hklog.sub hwmodel) (poissonlimit_model_mul_k_tendsto c)
  rw [integral_sub hklog hwmodel, integral_add (hk.const_mul c) poissonlimit_logK_integrable,
    integral_const_mul, poissonlimit_logK_integral] at h
  have hk_eval : (∫ u in Ioi (0 : ℝ), poissonlimit_k u) = Real.pi / 2 := by
    simp [poissonlimit_k]
  rw [hk_eval] at h
  exact (sub_eq_zero.mp (by simpa [poissonlimit_model] using h)).symm

end

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

abbrev poissonlimit_zeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :=
  {z : ℂ // 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0}

private def poissonlimit_m {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (z : poissonlimit_zeros χ) : ℝ := (analyticOrderNatAt χ.LFunction z.val : ℝ)

private theorem poissonlimit_m_nonneg {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (z : poissonlimit_zeros χ) : 0 ≤ poissonlimit_m z := Nat.cast_nonneg _

private def poissonlimit_window {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (t : ℝ) : Finset (poissonlimit_zeros χ) := by
  classical
  let Z := (Conjectures.Goldbach.GmDirichletZeroCount q χ hχ (max 2 t) (le_max_left _ _)).choose
  exact (Z.filter (fun z => |z.im| ≤ t)).subtype _

private theorem poissonlimit_mem_window {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (t : ℝ) (z : poissonlimit_zeros χ) :
    z ∈ poissonlimit_window χ hχ t ↔ |z.val.im| ≤ t := by
  classical
  unfold poissonlimit_window
  simp only [Finset.mem_subtype, Finset.mem_filter]
  have hZ := (Conjectures.Goldbach.GmDirichletZeroCount q χ hχ (max 2 t) (le_max_left _ _)).choose_spec.1
  rw [hZ]
  exact ⟨And.right, fun hz => ⟨⟨z.property.1, z.property.2.1,
    hz.trans (le_max_right _ _), z.property.2.2⟩, hz⟩⟩

private theorem poissonlimit_countable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : Countable (poissonlimit_zeros χ) := by
  apply Set.countable_univ_iff.mp
  have hcover : (⋃ n : ℕ, (poissonlimit_window χ hχ (n : ℝ) : Set (poissonlimit_zeros χ))) = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨n, hn⟩ := exists_nat_ge |z.val.im|
    exact Set.mem_iUnion.mpr ⟨n, (poissonlimit_mem_window hχ n z).mpr hn⟩
  rw [← hcover]
  exact Set.countable_iUnion (fun n => (poissonlimit_window χ hχ (n : ℝ)).finite_toSet.countable)

private def poissonlimit_count {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (t : ℝ) : ℝ :=
  ∑ z ∈ poissonlimit_window χ hχ t, poissonlimit_m z

private theorem poissonlimit_count_nonneg {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (t : ℝ) : 0 ≤ poissonlimit_count hχ t :=
  Finset.sum_nonneg (fun z _ => poissonlimit_m_nonneg z)

private theorem poissonlimit_count_mono {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : Monotone (poissonlimit_count hχ) := by
  intro s t hst
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => (poissonlimit_mem_window hχ t z).mpr
    (((poissonlimit_mem_window hχ s z).mp hz).trans hst)) (fun z _ _ => poissonlimit_m_nonneg z)

private def poissonlimit_main (d t : ℝ) : ℝ :=
  (t / Real.pi) * Real.log (d * t / (2 * Real.pi * Real.exp 1))

private theorem poissonlimit_main_scaled {d A u : ℝ} (hd : 0 < d) (hA : 0 < A) (hu : 0 < u) :
    poissonlimit_main d (A * u) = A / Real.pi *
      poissonlimit_model (Real.log (d * A / (2 * Real.pi))) u := by
  unfold poissonlimit_main poissonlimit_model
  rw [show d * (A * u) / (2 * Real.pi * Real.exp 1) =
      (d * A / (2 * Real.pi)) * u / Real.exp 1 by ring,
    Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_mul (by positivity) hu.ne']
  ring

private theorem poissonlimit_count_error_large {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {t : ℝ} (ht : 2 ≤ t) :
    |poissonlimit_count hχ t - poissonlimit_main q t| ≤ 0.35 * Real.log ((q : ℝ) * t) + 6.5 := by
  classical
  obtain ⟨Z, hZ, h⟩ := Conjectures.Goldbach.GmDirichletZeroCount q χ hχ t ht
  let e : poissonlimit_zeros χ ↪ ℂ := ⟨Subtype.val, Subtype.val_injective⟩
  have he : (poissonlimit_window χ hχ t).map e = Z := by
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
      exact (hZ w.val).mpr ⟨w.property.1, w.property.2.1,
        (poissonlimit_mem_window hχ t w).mp hw, w.property.2.2⟩
    · intro hz
      obtain ⟨h₀, h₁, h₂, h₃⟩ := (hZ z).mp hz
      exact Finset.mem_map.mpr ⟨⟨z, h₀, h₁, h₃⟩, (poissonlimit_mem_window hχ t _).mpr h₂, rfl⟩
  rw [← he, Nat.cast_sum, Finset.sum_map] at h
  exact h

private theorem poissonlimit_count_error {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ t > 0, |poissonlimit_count hχ t - poissonlimit_main q t| ≤ C * (1 + Real.sqrt t) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hc := ((poissonlimit_model_cont (Real.log ((q : ℝ) / (2 * Real.pi)))).const_mul (1 / Real.pi)).abs
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 2).Nonempty from ⟨0, le_rfl, by norm_num⟩) hc.continuousOn
  let B := |1 / Real.pi * poissonlimit_model (Real.log ((q : ℝ) / (2 * Real.pi))) b|
  let D := |Real.log (q : ℝ)| + 8
  let C := poissonlimit_count hχ 2 + B + D
  have hB : 0 ≤ B := abs_nonneg _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 ≤ C := by dsimp [C]; linarith [poissonlimit_count_nonneg hχ 2]
  refine ⟨C, hC, fun t ht => ?_⟩
  by_cases hlarge : 2 ≤ t
  · have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht)
    rw [Real.log_sqrt ht.le] at hl
    have hlarge' := poissonlimit_count_error_large hχ hlarge
    rw [Real.log_mul hq.ne' ht.ne'] at hlarge'
    have hC' : D ≤ C := by dsimp [C]; linarith [poissonlimit_count_nonneg hχ 2]
    calc
      _ ≤ D * (1 + Real.sqrt t) := by
        dsimp [D]
        have ha := le_abs_self (Real.log (q : ℝ))
        have hb := mul_nonneg (abs_nonneg (Real.log (q : ℝ))) (Real.sqrt_nonneg t)
        nlinarith only [hlarge', hl, ha, hb, abs_nonneg (Real.log (q : ℝ)), Real.sqrt_nonneg t]
      _ ≤ C * (1 + Real.sqrt t) := mul_le_mul_of_nonneg_right hC' (by positivity)
  · have ht2 : t ≤ 2 := le_of_not_ge hlarge
    have ht' : t ∈ Icc (0 : ℝ) 2 := ⟨ht.le, ht2⟩
    have hmodel := hmax ht'
    have hM := poissonlimit_main_scaled hq (A := 1) one_pos ht
    simp only [one_mul, mul_one] at hM
    have hcount := poissonlimit_count_mono hχ ht2
    calc
      _ ≤ |poissonlimit_count hχ t| + |poissonlimit_main q t| := abs_sub _ _
      _ ≤ C := by
        rw [hM, abs_of_nonneg (poissonlimit_count_nonneg hχ t)]
        change |1 / Real.pi * poissonlimit_model (Real.log ((q : ℝ) / (2 * Real.pi))) t| ≤ B at hmodel
        dsimp [C]
        linarith
      _ ≤ _ := by
        have hh := mul_nonneg hC (Real.sqrt_nonneg t)
        nlinarith only [hh]

end

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

private theorem poissonlimit_w_bound {u : ℝ} (_hu : 0 ≤ u) :
    poissonlimit_w u * (1 + u) ≤ 4 * poissonlimit_k u := by
  unfold poissonlimit_w poissonlimit_k
  have hp : 0 < (1 : ℝ) + u ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hp)]
  have he : 4 * (1 + u ^ 2)⁻¹ * (1 + u ^ 2) ^ 2 = 4 * (1 + u ^ 2) := by
    field_simp [hp.ne']
  rw [he]
  nlinarith only [sq_nonneg (u - 1)]

private theorem poissonlimit_sqrt_bound {A u : ℝ} (hA : 0 ≤ A) (hu : 0 ≤ u) :
    1 + Real.sqrt (A * u) ≤ (1 + Real.sqrt A) * (1 + u) := by
  have hs : Real.sqrt u ≤ 1 + u := by
    nlinarith only [sq_nonneg (Real.sqrt u - 1), Real.sq_sqrt hu, hu]
  rw [Real.sqrt_mul hA]
  calc
    _ ≤ 1 + Real.sqrt A * (1 + u) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg A))
    _ ≤ _ := by nlinarith only [hu]

private theorem poissonlimit_w_cont : Continuous poissonlimit_w :=
  (continuous_const.mul continuous_id).div₀ ((continuous_const.add (continuous_id.pow 2)).pow 2)
    (fun u : ℝ => by positivity)

private theorem poissonlimit_average_error {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {C : ℝ} (hC : 0 ≤ C)
    (hcount : ∀ t > 0, |poissonlimit_count hχ t - poissonlimit_main q t| ≤ C * (1 + Real.sqrt t))
    {A : ℝ} (hA : 0 < A) :
    let F := fun u => poissonlimit_w u * poissonlimit_count hχ (A * u)
    IntegrableOn F (Ioi 0) ∧
      |A⁻¹ * (∫ u in Ioi 0, F u) - (1 / 2) * Real.log ((q : ℝ) * A / (2 * Real.pi))| ≤
        C * (2 * Real.pi) * (A⁻¹ + (Real.sqrt A)⁻¹) := by
  intro F
  let c := Real.log ((q : ℝ) * A / (2 * Real.pi))
  let G := fun u => A / Real.pi * (poissonlimit_w u * poissonlimit_model c u)
  let E := fun u => F u - G u
  let D := C * (1 + Real.sqrt A)
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hE (u : ℝ) (hu : 0 < u) : E u =
      poissonlimit_w u * (poissonlimit_count hχ (A * u) - poissonlimit_main q (A * u)) := by
    dsimp [E, F, G, c]
    rw [poissonlimit_main_scaled hq hA hu]
    ring
  have hbound : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ‖E u‖ ≤ D * (4 * poissonlimit_k u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := mem_Ioi.mp hu
    have hw := poissonlimit_w_nonneg hu'.le
    rw [hE u hu', Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    calc
      _ ≤ poissonlimit_w u * (C * (1 + Real.sqrt (A * u))) :=
        mul_le_mul_of_nonneg_left (hcount _ (mul_pos hA hu')) hw
      _ ≤ poissonlimit_w u * (C * ((1 + Real.sqrt A) * (1 + u))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (poissonlimit_sqrt_bound hA.le hu'.le) hC) hw
      _ = D * (poissonlimit_w u * (1 + u)) := by dsimp [D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (poissonlimit_w_bound hu'.le) hD
  have hkint : IntegrableOn poissonlimit_k (Ioi (0 : ℝ)) := integrable_inv_one_add_sq.integrableOn
  have hmajor : IntegrableOn (fun u => D * (4 * poissonlimit_k u)) (Ioi 0) :=
    (hkint.const_mul 4).const_mul D
  have hG : IntegrableOn G (Ioi 0) := (poissonlimit_model_moment c).1.const_mul _
  have hEm : AEStronglyMeasurable E (volume.restrict (Ioi 0)) := by
    have hmeas : Measurable (fun u : ℝ => poissonlimit_count hχ (A * u)) :=
      (poissonlimit_count_mono hχ).measurable.comp (continuous_const.mul continuous_id).measurable
    exact (poissonlimit_w_cont.measurable.mul hmeas).aestronglyMeasurable.sub hG.aestronglyMeasurable
  have hiE := hmajor.mono' hEm hbound
  have hiEG : IntegrableOn (fun u => E u + G u) (Ioi 0) := hiE.add hG
  have hF : IntegrableOn F (Ioi 0) := by
    apply hiEG.congr_fun _ measurableSet_Ioi
    intro u _
    exact sub_add_cancel (F u) (G u)
  refine ⟨hF, ?_⟩
  have hGint : (∫ u in Ioi 0, G u) = A * (c / 2) := by
    dsimp only [G]
    rw [integral_const_mul, (poissonlimit_model_moment c).2]
    field_simp [Real.pi_ne_zero]
  have hEint : (∫ u in Ioi 0, E u) = (∫ u in Ioi 0, F u) - A * (c / 2) := by
    rw [show E = fun u => F u - G u from rfl, integral_sub hF hG, hGint]
  have hnorm := norm_integral_le_of_norm_le hmajor hbound
  have hk : (∫ u in Ioi (0 : ℝ), poissonlimit_k u) = Real.pi / 2 := by
    simp [poissonlimit_k]
  rw [Real.norm_eq_abs, integral_const_mul, integral_const_mul, hk] at hnorm
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hsAsq : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
  change |A⁻¹ * (∫ u in Ioi 0, F u) - (1 / 2) * c| ≤ _
  calc
    _ = A⁻¹ * |∫ u in Ioi 0, E u| := by
      have he : A⁻¹ * (∫ u in Ioi 0, F u) - (1 / 2) * c = A⁻¹ * (∫ u in Ioi 0, E u) := by
        rw [hEint]
        field_simp [hA.ne']
      rw [he, abs_mul, abs_of_pos (inv_pos.mpr hA)]
    _ ≤ A⁻¹ * (D * (4 * (Real.pi / 2))) := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hA.le)
    _ = _ := by
      have hs : A⁻¹ * Real.sqrt A = (Real.sqrt A)⁻¹ := by
        field_simp [hA.ne', hsA.ne']
        nlinarith only [hsAsq]
      dsimp only [D]
      rw [show A⁻¹ * (C * (1 + Real.sqrt A) * (4 * (Real.pi / 2))) =
          C * (2 * Real.pi) * (A⁻¹ + A⁻¹ * Real.sqrt A) by ring, hs]

def poissonlimit_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (A : ℝ) : ℝ :=
  ∑' z : poissonlimit_zeros χ,
    (analyticOrderNatAt χ.LFunction z.val : ℝ) * (A / (A ^ 2 + z.val.im ^ 2))

private theorem poissonlimit_layer {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {A : ℝ} (hA : 0 < A)
    (hF : IntegrableOn (fun u => poissonlimit_w u * poissonlimit_count hχ (A * u)) (Ioi 0)) :
    (Summable fun z : poissonlimit_zeros χ =>
      (analyticOrderNatAt χ.LFunction z.val : ℝ) * (A / (A ^ 2 + z.val.im ^ 2))) ∧
    poissonlimit_sum χ A = A⁻¹ * ∫ u in Ioi 0, poissonlimit_w u * poissonlimit_count hχ (A * u) := by
  classical
  let : Countable (poissonlimit_zeros χ) := poissonlimit_countable hχ
  let r : poissonlimit_zeros χ → ℝ := fun z => |z.val.im| / A
  let f : poissonlimit_zeros χ → ℝ → ℝ := fun z =>
    (Ici (r z)).indicator (fun u => poissonlimit_m z * poissonlimit_w u)
  let F : ℝ → ℝ := fun u => poissonlimit_w u * poissonlimit_count hχ (A * u)
  have hr (z : poissonlimit_zeros χ) : 0 ≤ r z := by dsimp [r]; positivity
  have hfi (z : poissonlimit_zeros χ) : IntegrableOn (f z) (Ioi 0) :=
    ((poissonlimit_w_tail (a := 0) le_rfl).1.const_mul _).indicator measurableSet_Ici
  have hf_nonneg (z : poissonlimit_zeros χ) (u : ℝ) (_hu : u ∈ Ioi (0 : ℝ)) : 0 ≤ f z u := by
    apply indicator_nonneg
    intro y hy
    exact mul_nonneg (poissonlimit_m_nonneg z)
      (poissonlimit_w_nonneg ((hr z).trans (mem_Ici.mp hy)))
  have hnorm (z : poissonlimit_zeros χ) : (∫ u in Ioi 0, ‖f z u‖) = ∫ u in Ioi 0, f z u := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    exact Real.norm_of_nonneg (hf_nonneg z u hu)
  have h_at (z : poissonlimit_zeros χ) (u : ℝ) :
      r z ≤ u ↔ z ∈ poissonlimit_window χ hχ (A * u) := by
    rw [poissonlimit_mem_window, show r z = |z.val.im| / A from rfl,
      div_le_iff₀ hA, mul_comm u A]
  have hzero (u : ℝ) (z : poissonlimit_zeros χ)
      (hz : z ∉ poissonlimit_window χ hχ (A * u)) : f z u = 0 :=
    indicator_of_notMem (fun h => hz ((h_at z u).mp h)) _
  have hpoint (u : ℝ) : ∑' z, f z u = F u := by
    rw [tsum_eq_sum (hzero u)]
    dsimp only [F, poissonlimit_count]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    rw [show f z u = poissonlimit_m z * poissonlimit_w u from
      indicator_of_mem ((h_at z u).mpr hz) _, mul_comm]
  have hsum : Summable (fun z => ∫ u in Ioi 0, ‖f z u‖) := by
    refine summable_of_sum_le (fun z => integral_nonneg (fun _ => norm_nonneg _))
      (c := ∫ u in Ioi 0, F u) (fun S => ?_)
    simp_rw [hnorm]
    rw [← integral_finsetSum S (fun z _ => hfi z)]
    refine integral_mono_ae (integrable_finsetSum S (fun z _ => hfi z)) hF ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [← hpoint]
    exact (summable_of_ne_finset_zero (hzero u)).sum_le_tsum S (fun z _ => hf_nonneg z u hu)
  have hfint (z : poissonlimit_zeros χ) :
      (∫ u in Ioi 0, f z u) = poissonlimit_m z * poissonlimit_k (r z) := by
    have hi : Ici (0 : ℝ) ∩ Ici (r z) = Ici (r z) := inter_eq_right.mpr
      (fun _ hu => (hr z).trans (mem_Ici.mp hu))
    dsimp only [f]
    rw [← integral_Ici_eq_integral_Ioi, setIntegral_indicator measurableSet_Ici, hi,
      integral_Ici_eq_integral_Ioi, integral_const_mul, (poissonlimit_w_tail (hr z)).2]
  have hker (z : poissonlimit_zeros χ) : A⁻¹ * (∫ u in Ioi 0, f z u) =
      (analyticOrderNatAt χ.LFunction z.val : ℝ) * (A / (A ^ 2 + z.val.im ^ 2)) := by
    rw [hfint]
    dsimp only [poissonlimit_m, poissonlimit_k, r]
    rw [div_pow, sq_abs]
    field_simp [hA.ne', show A ^ 2 + z.val.im ^ 2 ≠ 0 by positivity,
      show 1 + z.val.im ^ 2 / A ^ 2 ≠ 0 by positivity]
  refine ⟨((hsum.congr hnorm).mul_left A⁻¹).congr hker, ?_⟩
  unfold poissonlimit_sum
  simp_rw [← hker]
  rw [tsum_mul_left, integral_tsum_of_summable_integral_norm hfi hsum]
  exact congrArg (A⁻¹ * ·) (setIntegral_congr_fun measurableSet_Ioi (fun u _ => hpoint u))

theorem poissonlimit_summable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {A : ℝ} (hA : 0 < A) :
    Summable fun z : poissonlimit_zeros χ =>
      (analyticOrderNatAt χ.LFunction z.val : ℝ) * (A / (A ^ 2 + z.val.im ^ 2)) := by
  obtain ⟨C, hC, hcount⟩ := poissonlimit_count_error hχ
  exact (poissonlimit_layer hχ hA (poissonlimit_average_error hχ hC hcount hA).1).1

theorem poissonlimit_tendsto {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    Tendsto (fun A : ℝ => poissonlimit_sum χ A - (1 / 2) * Real.log ((q : ℝ) * A / (2 * Real.pi)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hcount⟩ := poissonlimit_count_error hχ
  have hb : Tendsto (fun A : ℝ => C * (2 * Real.pi) * (A⁻¹ + (Real.sqrt A)⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.add
      (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)).const_mul (C * (2 * Real.pi))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hb
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
  have h := poissonlimit_average_error hχ hC hcount hA
  rw [Real.norm_eq_abs, (poissonlimit_layer hχ hA h.1).2]
  exact h.2

theorem poissonlimit_at_R {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    Tendsto (fun R : ℝ => poissonlimit_sum χ (R - 1 / 2) -
      (1 / 2) * Real.log ((q : ℝ) * (R - 1 / 2) / (2 * Real.pi))) atTop (𝓝 0) := by
  exact (poissonlimit_tendsto χ hχ).comp
    (tendsto_atTop_add_const_right atTop (-(1 / 2 : ℝ)) tendsto_id)

theorem poissonlimit_conj_average_tendsto {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    Tendsto (fun A : ℝ => (poissonlimit_sum χ A + poissonlimit_sum χ⁻¹ A) / 2 -
      (1 / 2) * Real.log ((q : ℝ) * A / (2 * Real.pi))) atTop (𝓝 0) := by
  have h := ((poissonlimit_tendsto χ hχ).add (poissonlimit_tendsto χ⁻¹ hχ.inv)).div_const 2
  simp only [zero_add, zero_div] at h
  apply h.congr
  intro A
  ring

end

open Filter
open scoped BigOperators Topology Classical

namespace DigammaBounds

private theorem digamma_step_lower {x : ℝ} (hx : 0 < x) :
    (x + 1)⁻¹ ≤ Real.log (x + 1) - Real.log x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (by positivity : 0 < x + 1))
  rw [Real.log_div hx.ne' (by positivity : 0 < x + 1).ne'] at h
  have he : x / (x + 1) - 1 = -(x + 1)⁻¹ := by
    field_simp
    ring
  rw [he] at h
  linarith

private theorem digamma_step_upper {x : ℝ} (hx : 0 < x) :
    Real.log (x + 1) - Real.log x ≤ (x⁻¹ + (x + 1)⁻¹) / 2 := by
  let u : ℝ := 1 / (2 * x + 1)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu' : u < 1 := by
    dsimp [u]
    exact (div_lt_iff₀ (by positivity)).2 (by linarith)
  have hr : (1 + u) / (1 - u) = (x + 1) / x := by
    dsimp [u]
    field_simp [hx.ne', (show 2 * x + 1 ≠ 0 by positivity)]
    ring
  have h := Real.log_div_le_sum_range_add hu hu' 0
  rw [hr, Real.log_div (by positivity : 0 < x + 1).ne' hx.ne'] at h
  norm_num at h
  have he : u / (1 - u ^ 2) = (x⁻¹ + (x + 1)⁻¹) / 4 := by
    have hd : 0 < 1 - u ^ 2 := by
      have hmul := mul_nonneg hu (sub_nonneg.mpr hu'.le)
      nlinarith
    apply (div_eq_iff hd.ne').2
    dsimp [u]
    field_simp [hx.ne', (show x + 1 ≠ 0 by positivity),
      (show 2 * x + 1 ≠ 0 by positivity)]
    ring
  rw [he] at h
  linarith

private theorem digamma_sum_bounds {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Real.log (t + n) - Real.log t + (t⁻¹ + (t + n)⁻¹) / 2 ≤
      ∑ j ∈ Finset.range (n + 1), (t + (j : ℝ))⁻¹ ∧
    (∑ j ∈ Finset.range (n + 1), (t + (j : ℝ))⁻¹) ≤
      Real.log (t + n) - Real.log t + t⁻¹ := by
  induction n with
  | zero =>
    simp

  | succ n ih =>
    have hx : 0 < t + (n : ℝ) := by positivity
    have hl := digamma_step_lower hx
    have hu := digamma_step_upper hx
    rw [Finset.sum_range_succ]
    simp only [Nat.cast_succ, ← add_assoc]
    constructor
    · linarith [ih.1]
    · linarith [ih.2]

private theorem digamma_euler_cast (t : ℝ) (n : ℕ) :
    ((Real.log (n : ℝ) - ∑ j ∈ Finset.range (n + 1), (t + (j : ℝ))⁻¹ : ℝ) : ℂ) =
      Complex.log (n : ℂ) - ∑ j ∈ Finset.range (n + 1), ((t : ℂ) + (j : ℂ))⁻¹ := by
  simp only [Complex.ofReal_sub, Complex.natCast_log, Complex.ofReal_sum,
    Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast]

private theorem digamma_euler_real {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) -
      ∑ j ∈ Finset.range (n + 1), (t + (j : ℝ))⁻¹)
      atTop (𝓝 (Complex.digamma (t : ℂ)).re) := by
  have h := GoldbachR581.tendsto_euler_digamma (z := (t : ℂ)) (by simpa using ht)
  have hc : Tendsto (fun n : ℕ =>
      ((Real.log (n : ℝ) - ∑ j ∈ Finset.range (n + 1), (t + (j : ℝ))⁻¹ : ℝ) : ℂ))
      atTop (𝓝 (Complex.digamma (t : ℂ))) :=
    h.congr (fun n => (digamma_euler_cast t n).symm)
  have hr := (Complex.continuous_re.continuousAt (x := Complex.digamma (t : ℂ))).tendsto.comp hc
  simpa only [Function.comp_def, Complex.ofReal_re] using hr

theorem digamma_ofReal_eq {t : ℝ} (ht : 0 < t) :
    Complex.digamma (t : ℂ) = ((Complex.digamma (t : ℂ)).re : ℂ) := by
  have h := GoldbachR581.tendsto_euler_digamma (z := (t : ℂ)) (by simpa using ht)
  exact tendsto_nhds_unique h
    ((digamma_euler_real ht).ofReal.congr (digamma_euler_cast t))

theorem digamma_bounds {t : ℝ} (ht : 0 < t) :
    Real.log t - 1 / t ≤ (Complex.digamma (t : ℂ)).re ∧
    (Complex.digamma (t : ℂ)).re ≤ Real.log t - 1 / (2 * t) := by
  have he := digamma_euler_real ht
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n : ℕ => Real.log (n : ℝ) - Real.log (t + n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_comm, neg_sub, neg_zero] using
      ((Real.tendsto_log_comp_add_sub_log t).comp hn).neg
  have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) - Real.log (t + n) +
      (Real.log t - 1 / t)) atTop (𝓝 (Real.log t - 1 / t)) := by
    simpa only [zero_add] using hd.add (tendsto_const_nhds (x := Real.log t - 1 / t))
  have h2 : Tendsto (fun n : ℕ => Real.log (n : ℝ) - Real.log (t + n) +
      (Real.log t - 1 / (2 * t))) atTop (𝓝 (Real.log t - 1 / (2 * t))) := by
    simpa only [zero_add] using hd.add (tendsto_const_nhds (x := Real.log t - 1 / (2 * t)))
  constructor
  · apply le_of_tendsto_of_tendsto' h1 he
    intro n
    have h := (digamma_sum_bounds ht n).2
    simp only [one_div] at *
    linarith
  · apply le_of_tendsto_of_tendsto' he h2
    intro n
    have h := (digamma_sum_bounds ht n).1
    have hp : 0 ≤ (t + (n : ℝ))⁻¹ := by positivity
    have hhalf : 1 / (2 * t) = t⁻¹ / 2 := by
      field_simp

    rw [hhalf]
    linarith

theorem digamma_tendsto_re_sub_log :
    Tendsto (fun t : ℝ => (Complex.digamma (t : ℂ)).re - Real.log t) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun t : ℝ => -t⁻¹) (h := fun _ : ℝ => 0)
    (by simpa only [neg_zero] using h.neg) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hl := (digamma_bounds ht).1
    rw [one_div] at hl
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hu := (digamma_bounds ht).2
    have hp : 0 ≤ 1 / (2 * t) := by positivity
    linarith

theorem digamma_tendsto_sub_log :
    Tendsto (fun t : ℝ => Complex.digamma (t : ℂ) - (Real.log t : ℂ))
      atTop (𝓝 0) := by
  have h := digamma_tendsto_re_sub_log.ofReal
  simp only [Complex.ofReal_zero, Complex.ofReal_sub] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← digamma_ofReal_eq ht]

theorem digamma_tendsto_shifted_re_sub_log (k : ℝ) :
    Tendsto (fun R : ℝ => (Complex.digamma (((R + k) / 2 : ℝ) : ℂ)).re -
      Real.log (R / 2)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun R : ℝ => (R + k) / 2) atTop atTop := by
    refine tendsto_atTop_atTop.mpr (fun b => ⟨2 * b - k, fun a ha => ?_⟩)
    linarith
  have h₂ : Tendsto (fun R : ℝ => R / 2) atTop atTop := by
    refine tendsto_atTop_atTop.mpr (fun b => ⟨2 * b, fun a ha => ?_⟩)
    linarith
  have h₃ := digamma_tendsto_re_sub_log.comp h₁
  have h₄ := (Real.tendsto_log_comp_add_sub_log (k / 2)).comp h₂
  have h₅ := h₃.add h₄
  simp only [zero_add, Function.comp_def] at h₅
  apply h₅.congr
  intro R
  rw [show R / 2 + k / 2 = (R + k) / 2 by ring]
  ring

theorem digamma_gammaFee_bound {t : ℝ} (ht : 0 < t) (ht' : t ≤ 343 / 200) :
    ((Complex.digamma (t : ℂ)).re - Real.log Real.pi) / 2 ≤ -(448 : ℝ) / 1000 := by
  have h := (digamma_bounds ht).2
  have hlogt := Real.log_le_log ht ht'
  have hlogπ : Real.log (314 / 100) ≤ Real.log Real.pi :=
    Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_d2])
  have hinv : 1 / (2 * (343 / 200 : ℝ)) ≤ 1 / (2 * t) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hr := Real.sum_range_le_log_div (x := (285 : ℝ) / 971) (by norm_num) (by norm_num) 3
  have hratio : (1 + (285 : ℝ) / 971) / (1 - (285 : ℝ) / 971) =
      (314 / 100 : ℝ) / (343 / 200 : ℝ) := by norm_num
  rw [hratio, Real.log_div (by norm_num) (by norm_num)] at hr
  norm_num [Finset.sum_range_succ] at hr
  norm_num at h hlogt hlogπ hinv ⊢
  linarith

theorem digamma_gammaFee_even :
    ((Complex.digamma ((243 : ℂ) / 200)).re - Real.log Real.pi) / 2 ≤ -(448 : ℝ) / 1000 := by
  have h := digamma_gammaFee_bound (t := 243 / 200) (by norm_num) (by norm_num)
  push_cast at h
  exact h

theorem digamma_gammaFee_odd :
    ((Complex.digamma ((343 : ℂ) / 200)).re - Real.log Real.pi) / 2 ≤ -(448 : ℝ) / 1000 := by
  have h := digamma_gammaFee_bound (t := 343 / 200) (by norm_num) (by norm_num)
  push_cast at h
  exact h

theorem digamma_gammaFee_character {N : ℕ} (χ : DirichletCharacter ℂ N) :
    ((Complex.digamma (((243 : ℂ) / 100 + (if χ.Even then (0 : ℂ) else 1)) / 2)).re -
      Real.log Real.pi) / 2 ≤ -(448 : ℝ) / 1000 := by
  classical
  by_cases h : χ.Even
  · simpa [h, show ((243 : ℂ) / 100) / 2 = 243 / 200 by norm_num] using digamma_gammaFee_even
  · simpa [h, show ((243 : ℂ) / 100 + 1) / 2 = 343 / 200 by norm_num] using digamma_gammaFee_odd

end DigammaBounds

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace EulerFactorBounds

private noncomputable def eulerprice_f (x : ℝ) : ℝ :=
  Real.log x * x ^ (-(243 / 100) : ℝ)

private noncomputable def eulerprice_F (x : ℝ) : ℝ :=
  x ^ (-(143 / 100) : ℝ) * (Real.log x / (143 / 100) + 1 / (143 / 100 : ℝ) ^ 2)

private theorem eulerprice_f_eq_div {x : ℝ} (hx : 0 ≤ x) :
    eulerprice_f x = Real.log x / x ^ (243 / 100 : ℝ) := by
  rw [eulerprice_f, Real.rpow_neg hx]
  exact (div_eq_mul_inv _ _).symm

private theorem eulerprice_f_nonneg {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ eulerprice_f x :=
  mul_nonneg (Real.log_nonneg hx) (Real.rpow_nonneg (by linarith) _)

private theorem eulerprice_pow_mul_self {x : ℝ} (hx : 0 < x) (a : ℝ) :
    x ^ a * x = x ^ (a + 1) := by
  calc
    x ^ a * x = x ^ a * x ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = x ^ (a + 1) := (Real.rpow_add hx _ _).symm

private theorem eulerprice_f_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt eulerprice_f
      (x ^ (-(343 / 100) : ℝ) * (1 - (243 / 100) * Real.log x)) x := by
  have he : x ^ (-(243 / 100) : ℝ) = x ^ (-(343 / 100) : ℝ) * x := by
    rw [eulerprice_pow_mul_self hx]
    norm_num
  have h := (Real.hasDerivAt_log hx.ne').mul
    (Real.hasDerivAt_rpow_const (p := -(243 / 100 : ℝ)) (Or.inl hx.ne'))
  convert h using 1 <;> try rfl
  rw [show -(243 / 100 : ℝ) - 1 = -(343 / 100) by norm_num, he]
  field_simp [hx.ne']; ring

private theorem eulerprice_F_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => -eulerprice_F x) (eulerprice_f x) x := by
  have he : x ^ (-(143 / 100) : ℝ) = x ^ (-(243 / 100) : ℝ) * x := by
    rw [eulerprice_pow_mul_self hx]
    norm_num
  have h := (Real.hasDerivAt_rpow_const (p := -(143 / 100 : ℝ)) (Or.inl hx.ne')).mul
    (((Real.hasDerivAt_log hx.ne').div_const (143 / 100 : ℝ)).add_const
      (1 / (143 / 100 : ℝ) ^ 2))
  convert h.neg using 1 <;> try rfl
  rw [eulerprice_f, show -(143 / 100 : ℝ) - 1 = -(243 / 100) by norm_num, he]
  field_simp [hx.ne']; ring

private theorem eulerprice_antitone : AntitoneOn eulerprice_f (Ici (16 : ℝ)) := by
  have hd (x : ℝ) (hx : x ∈ Ici (16 : ℝ)) :
      HasDerivAt eulerprice_f
        (x ^ (-(343 / 100) : ℝ) * (1 - (243 / 100) * Real.log x)) x :=
    eulerprice_f_deriv (lt_of_lt_of_le (by norm_num) hx)
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have hx' := mem_Ici.mp (interior_subset hx)
  have hlog : (1 / 2 : ℝ) ≤ Real.log x := by
    have h := (Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num))
    have h' := Real.log_le_log (show (0 : ℝ) < 2 by norm_num) (show 2 ≤ x by linarith)
    linarith
  rw [(hd x (interior_subset hx)).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by linarith) _) (by linarith)

private theorem eulerprice_F_limit :
    Tendsto (fun x => -eulerprice_F x) atTop (𝓝 0) := by
  have hp : Tendsto (fun x : ℝ => x ^ (-(143 / 100) : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hl : Tendsto (fun x : ℝ => Real.log x * x ^ (-(143 / 100) : ℝ)) atTop (𝓝 0) := by
    refine (isLittleO_log_rpow_atTop (r := 143 / 100) (by norm_num)).tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    change Real.log x / x ^ (143 / 100 : ℝ) = Real.log x * x ^ (-(143 / 100) : ℝ)
    rw [Real.rpow_neg hx, div_eq_mul_inv]
  have ht := (((hl.div_const (143 / 100 : ℝ)).add
    (hp.div_const ((143 / 100 : ℝ) ^ 2))).neg)
  simp only [zero_div, zero_add, neg_zero] at ht
  refine ht.congr' (Eventually.of_forall fun x => ?_)
  change -(Real.log x * x ^ (-(143 / 100) : ℝ) / (143 / 100) +
    x ^ (-(143 / 100) : ℝ) / (143 / 100 : ℝ) ^ 2) = -eulerprice_F x
  unfold eulerprice_F
  ring

private theorem eulerprice_tail_nonneg (x : ℝ) (hx : x ∈ Ioi (16 : ℝ)) :
    0 ≤ eulerprice_f x :=
  eulerprice_f_nonneg (le_trans (by norm_num : (1 : ℝ) ≤ 16) (mem_Ioi.mp hx).le)

private theorem eulerprice_tail_deriv (x : ℝ) (hx : x ∈ Ici (16 : ℝ)) :
    HasDerivAt (fun x => -eulerprice_F x) (eulerprice_f x) x :=
  eulerprice_F_deriv (lt_of_lt_of_le (by norm_num) hx)

private theorem eulerprice_integrable :
    IntegrableOn eulerprice_f (Ioi (16 : ℝ)) :=
  integrableOn_Ioi_deriv_of_nonneg' eulerprice_tail_deriv eulerprice_tail_nonneg eulerprice_F_limit

private theorem eulerprice_tail :
    ∑' n : ℕ, eulerprice_f ((n + 17 : ℕ) : ℝ) ≤ eulerprice_F 16 := by
  have hi : ∫ x in Ioi (16 : ℝ), eulerprice_f x = eulerprice_F 16 := by
    simpa only [sub_neg_eq_add, zero_add] using
      integral_Ioi_of_hasDerivAt_of_nonneg' eulerprice_tail_deriv eulerprice_tail_nonneg eulerprice_F_limit
  rw [← hi]
  simpa only [Nat.add_assoc, Nat.cast_ofNat] using
    eulerprice_antitone.tsum_comp_add_le_integral 16 eulerprice_integrable eulerprice_tail_nonneg

private theorem eulerprice_summable : Summable (fun n : ℕ => eulerprice_f (n : ℝ)) :=
  eulerprice_antitone.summable_of_integrableOn_Ioi (N := 16)
    eulerprice_integrable eulerprice_tail_nonneg

private theorem eulerprice_log_rat {x l : ℝ} (hx : 0 < x) (hl : 0 ≤ l)
    (h : x ≤ ∑ i ∈ Finset.range 22, l ^ i / (i.factorial : ℝ)) : Real.log x ≤ l :=
  (Real.log_le_iff_le_exp hx).2 (h.trans (Real.sum_le_exp_of_nonneg hl 22))

private theorem eulerprice_rpow_rat {x p : ℝ} {m : ℕ} (hx : 0 ≤ x)
    (h : p ^ (100 : ℕ) ≤ x ^ m) : p ≤ x ^ ((m : ℝ) / 100) := by
  refine le_of_pow_le_pow_left₀ (by decide : (100 : ℕ) ≠ 0) (Real.rpow_nonneg hx _) ?_
  have he : (x ^ ((m : ℝ) / 100)) ^ (100 : ℕ) = x ^ m := by
    rw [← Real.rpow_natCast (x ^ ((m : ℝ) / 100)) 100, ← Real.rpow_mul hx,
      show (m : ℝ) / 100 * ((100 : ℕ) : ℝ) = (m : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rwa [he]

private theorem eulerprice_term_rat (x l p b : ℝ) (hx : 0 < x) (hl : 0 ≤ l) (hp : 0 < p)
    (hlog : x ≤ ∑ i ∈ Finset.range 22, l ^ i / (i.factorial : ℝ))
    (hpow : p ^ (100 : ℕ) ≤ x ^ (243 : ℕ)) (hquot : l / p ≤ b) :
    eulerprice_f x ≤ b := by
  rw [eulerprice_f_eq_div hx.le]
  exact ((div_le_div_of_nonneg_right (eulerprice_log_rat hx hl hlog)
    (Real.rpow_nonneg hx.le _)).trans
    (div_le_div_of_nonneg_left hl hp (eulerprice_rpow_rat hx.le hpow))).trans hquot

private noncomputable def eulerprice_rat : ℕ → ℝ
  | 2 => 12862428 / 100000000
  | 3 => 7610970 / 100000000
  | 4 => 4773641 / 100000000
  | 5 => 3222384 / 100000000
  | 6 => 2303416 / 100000000
  | 7 => 1720025 / 100000000
  | 8 => 1328735 / 100000000
  | 9 => 1054546 / 100000000
  | 10 => 855492 / 100000000
  | 11 => 706718 / 100000000
  | 12 => 592789 / 100000000
  | 13 => 503729 / 100000000
  | 14 => 432871 / 100000000
  | 15 => 375626 / 100000000
  | 16 => 328757 / 100000000
  | _ => 0

set_option maxHeartbeats 2000000 in
private theorem eulerprice_prefix_term (n : ℕ) (hn : n < 17) :
    eulerprice_f (n : ℝ) ≤ eulerprice_rat n := by
  interval_cases n
  · simp [eulerprice_f, eulerprice_rat]
  · simp [eulerprice_f, eulerprice_rat]
  · exact eulerprice_term_rat 2 (6931472 / 10000000) (538893 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 3 (10986123 / 10000000) (1443459 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 4 (13862944 / 10000000) (2904061 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 5 (16094380 / 10000000) (4994558 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 6 (17917595 / 10000000) (7778709 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 7 (19459102 / 10000000) (11313272 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 8 (20794416 / 10000000) (15649795 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 9 (21972246 / 10000000) (20835757 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 10 (23025851 / 10000000) (26915348 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 11 (23978953 / 10000000) (33930028 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 12 (24849067 / 10000000) (41918953 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 13 (25649494 / 10000000) (50919290 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 14 (26390574 / 10000000) (60966480 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 15 (27080503 / 10000000) (72094437 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 16 (27725888 / 10000000) (84335720 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])

private theorem eulerprice_prefix_bound :
    ∑ n ∈ Finset.range 17, eulerprice_f (n : ℝ) ≤ (38672127 / 100000000 : ℝ) := by
  calc
    _ ≤ ∑ n ∈ Finset.range 17, eulerprice_rat n :=
      Finset.sum_le_sum fun n hn => eulerprice_prefix_term n (Finset.mem_range.mp hn)
    _ = _ := by norm_num [Finset.sum_range_succ, eulerprice_rat]

private theorem eulerprice_tail_bound : eulerprice_F 16 ≤ (4606153 / 100000000 : ℝ) := by
  have hl : Real.log 16 ≤ (27725888 / 10000000 : ℝ) :=
    eulerprice_log_rat (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hp : (5270982 / 100000 : ℝ) ≤ (16 : ℝ) ^ (143 / 100 : ℝ) :=
    eulerprice_rpow_rat (m := 143) (by norm_num) (by norm_num)
  rw [eulerprice_F, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16), ← div_eq_inv_mul]
  calc
    _ ≤ ((27725888 / 10000000 : ℝ) / (143 / 100) + 1 / (143 / 100 : ℝ) ^ 2) /
        (5270982 / 100000) := by
      have hd := div_le_div_of_nonneg_right hl (by norm_num : (0 : ℝ) ≤ 143 / 100)
      have hnum : Real.log 16 / (143 / 100) + 1 / (143 / 100 : ℝ) ^ 2 ≤
          (27725888 / 10000000 : ℝ) / (143 / 100) + 1 / (143 / 100 : ℝ) ^ 2 := by
        linarith only [hd]
      exact (div_le_div_of_nonneg_right hnum (Real.rpow_nonneg (by norm_num) _)).trans
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) hp)
    _ ≤ _ := by norm_num

private theorem eulerprice_majorant :
    ∑' n : ℕ, eulerprice_f (n : ℝ) ≤ (43279 / 100000 : ℝ) := by
  rw [← eulerprice_summable.sum_add_tsum_nat_add 17]
  linarith only [eulerprice_prefix_bound, eulerprice_tail, eulerprice_tail_bound]

private noncomputable def eulerprice_coeff {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  χ (n : ZMod N) * (ArithmeticFunction.vonMangoldt n : ℂ)

private theorem eulerprice_series {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z : ℂ} (hz : 1 < z.re) :
    LSeries (eulerprice_coeff χ) z = -logDeriv χ.LFunction z := by
  rw [logDeriv_apply, χ.deriv_LFunction_eq_deriv_LSeries hz, χ.LFunction_eq_LSeries hz, ← neg_div]
  exact χ.LSeries_twist_vonMangoldt_eq hz

private theorem eulerprice_term_le {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    ‖LSeries.term (eulerprice_coeff χ) ((243 / 100 : ℝ) : ℂ) n‖ ≤
      eulerprice_f (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [eulerprice_f]
  rw [LSeries.norm_term_eq, ite_eq_right hn, Complex.ofReal_re, eulerprice_f_eq_div (Nat.cast_nonneg n)]
  have hm := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  rw [eulerprice_coeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left hm (χ.norm_le_one _)).trans ArithmeticFunction.vonMangoldt_le_log)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem eulerprice_norm_logDeriv_le_of_re_ge {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {z : ℂ} (hz : (243 / 100 : ℝ) ≤ z.re) :
    ‖logDeriv χ.LFunction z‖ ≤ (43279 / 100000 : ℝ) := by
  have hz1 : 1 < z.re := lt_of_lt_of_le (by norm_num) hz
  have hs : LSeriesSummable (eulerprice_coeff χ) z := χ.LSeriesSummable_twist_vonMangoldt hz1
  rw [← norm_neg (logDeriv χ.LFunction z), ← eulerprice_series χ hz1, LSeries]
  refine ((norm_tsum_le_tsum_norm hs.norm).trans
    (hs.norm.tsum_le_tsum (fun n => ?_) eulerprice_summable)).trans eulerprice_majorant
  exact (LSeries.norm_term_le_of_re_le_re _ (by simpa using hz) n).trans
    (eulerprice_term_le χ n)

theorem eulerprice_norm_logDeriv_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ‖logDeriv χ.LFunction (243 / 100 : ℂ)‖ ≤ (43279 / 100000 : ℝ) :=
  eulerprice_norm_logDeriv_le_of_re_ge χ (by norm_num [Complex.div_re])

theorem eulerprice_re_logDeriv_add_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (c : ℝ) :
    c + (logDeriv χ.LFunction (243 / 100 : ℂ)).re ≤ c + 43279 / 100000 := by
  have h := (Complex.re_le_norm _).trans (eulerprice_norm_logDeriv_le χ)
  linarith only [h]

private theorem eulerprice_term_limit {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    Tendsto (fun R : ℝ => LSeries.term (eulerprice_coeff χ) (R : ℂ) n) atTop (𝓝 0) := by
  rcases n with _ | n
  · simp
  rcases n with _ | n
  · simp [eulerprice_coeff]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbase : 1 < ((n + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < n + 1 + 1 by omega)
  have h := (tendsto_rpow_atTop_of_base_gt_one _ hbase).inv_tendsto_atTop
  simpa only [LSeries.norm_term_eq, Nat.succ_ne_zero, ite_false, Complex.ofReal_re, Pi.inv_apply,
    div_eq_mul_inv, mul_zero] using h.const_mul ‖eulerprice_coeff χ (n + 1 + 1)‖

theorem eulerprice_tendsto_logDeriv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    Tendsto (fun R : ℝ => logDeriv χ.LFunction (R : ℂ)) atTop (𝓝 0) := by
  have hseries : Tendsto (fun R : ℝ => LSeries (eulerprice_coeff χ) (R : ℂ)) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence
      (f := fun R : ℝ => LSeries.term (eulerprice_coeff χ) (R : ℂ))
      (g := fun _ : ℕ => (0 : ℂ)) eulerprice_summable (eulerprice_term_limit χ) ?_
    · simpa only [tsum_zero, LSeries] using h
    · filter_upwards [eventually_ge_atTop (243 / 100 : ℝ)] with R hR n
      exact (LSeries.norm_term_le_of_re_le_re _ (by simpa using hR) n).trans
        (eulerprice_term_le χ n)
  refine (show Tendsto (fun R : ℝ => -LSeries (eulerprice_coeff χ) (R : ℂ)) atTop (𝓝 0) by
    simpa only [neg_zero] using hseries.neg).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
  rw [eulerprice_series χ (by simpa using hR), neg_neg]

theorem eulerprice_logDeriv_completed {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {z : ℂ} (hz : 1 < z.re) :
    logDeriv χ.completedLFunction z = logDeriv χ.LFunction z + logDeriv χ.gammaFactor z := by
  have hg {w : ℂ} (hw : 0 < w.re) : χ.gammaFactor w ≠ 0 := by
    classical
    unfold DirichletCharacter.gammaFactor
    split_ifs
    · exact Complex.Gammaℝ_ne_zero_of_re_pos hw
    · apply Complex.Gammaℝ_ne_zero_of_re_pos
      simp only [Complex.add_re, Complex.one_re]
      linarith
  have hGamma {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ Complex.Gammaℝ w := by
    have hi := (Complex.differentiable_Gammaℝ_inv w).inv
      (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hw))
    change DifferentiableAt ℂ (fun v : ℂ => ((Complex.Gammaℝ v)⁻¹)⁻¹) w at hi
    simpa only [inv_inv] using hi
  have hgd : DifferentiableAt ℂ χ.gammaFactor z := by
    classical
    unfold DirichletCharacter.gammaFactor
    split_ifs
    · exact hGamma (by linarith)
    · have hp : 0 < (z + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
      exact (hGamma hp).comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + 1) z)
  have he : χ.completedLFunction =ᶠ[𝓝 z] fun w => χ.LFunction w * χ.gammaFactor w := by
    have hmem : {w : ℂ | (1 : ℝ) < w.re} ∈ 𝓝 z :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show z ∈ {w : ℂ | 1 < w.re} from hz)
    filter_upwards [hmem] with w hw
    change 1 < w.re at hw
    have hw0 : w ≠ 0 := by intro h; norm_num [h] at hw
    rw [χ.LFunction_eq_completed_div_gammaFactor w (Or.inl hw0), div_mul_cancel₀ _ (hg (by linarith))]
  have hz1 : z ≠ 1 := by intro h; simp [h] at hz
  rw [(logDeriv_congr_nhds he).eq_of_nhds]
  exact logDeriv_fun_mul z (χ.LFunction_ne_zero_of_one_le_re (Or.inr hz1) hz.le)
    (hg (by linarith)) (χ.differentiableAt_LFunction z (Or.inl hz1)) hgd

theorem eulerprice_re_completed_add_le {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    Real.log (N : ℝ) / 2 + (logDeriv χ.completedLFunction (243 / 100 : ℂ)).re ≤
      Real.log (N : ℝ) / 2 + (logDeriv χ.gammaFactor (243 / 100 : ℂ)).re + 43279 / 100000 := by
  rw [eulerprice_logDeriv_completed χ (z := (243 / 100 : ℂ)) (by norm_num [Complex.div_re]),
    Complex.add_re]
  linarith only [eulerprice_re_logDeriv_add_le χ 0]

end EulerFactorBounds

namespace PoissonMassBound

open Real Filter DirichletCharacter DirichletPoisson DigammaBounds EulerFactorBounds SmoothingLimit
open scoped Topology

private noncomputable def parity {q : ℕ} (χ : DirichletCharacter ℂ q) : ℝ := by
  classical
  exact if χ.Even then 0 else 1

private theorem gamma_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {r : ℝ} (hr : 1 < r) :
    (logDeriv χ.gammaFactor (r : ℂ)).re =
      ((Complex.digamma (((r + parity χ)/2 : ℝ) : ℂ)).re - log π)/2 := by
  classical
  have h := GoldbachR581.logDeriv_gammaFactor_eq_digamma (χ := χ) (z := (r:ℂ))
    (GoldbachR581.gammaFactor_ne_zero_of_re_pos χ (by simpa using zero_lt_one.trans hr))
  rw [h]
  have he : (((r + parity χ)/2 : ℝ) : ℂ) = ((r:ℂ)+(if χ.Even then (0:ℂ) else 1))/2 := by
    by_cases ho : χ.Even <;> simp [parity,ho]
  rw [he]
  rw [Complex.div_ofNat_re,Complex.add_re,Complex.neg_re,Complex.log_re,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  ring

private theorem completed_at {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {r : ℝ} (hr : 1 < r) :
    (logDeriv χ.completedLFunction (r : ℂ)).re =
      (logDeriv χ.LFunction (r : ℂ)).re + ((Complex.digamma (((r + parity χ)/2 : ℝ) : ℂ)).re - log π)/2 := by
  rw [eulerprice_logDeriv_completed χ (by simpa only [Complex.ofReal_re] using hr), Complex.add_re, gamma_re χ hr]

theorem poisson_identity {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh) {σ : ℝ} (hσ : 1 < σ) :
    poisson_mass χ (σ-1/2) = log (q:ℝ)/2 + (logDeriv χ.completedLFunction (σ:ℂ)).re := by
  classical
  let B : ℝ → ℝ := fun A => poisson_mass χ A - (1/2)*log ((q:ℝ)*A/(2*π))
  let E : ℝ → ℝ := fun A => (logDeriv χ.LFunction ((A + 1/2 : ℝ):ℂ)).re
  let G : ℝ → ℝ := fun A =>
    (Complex.digamma (((A+(1/2 + parity χ))/2:ℝ):ℂ)).re - log (A/2)
  have hB : Tendsto B atTop (𝓝 0) := poissonlimit_tendsto χ hp
  have hE : Tendsto E atTop (𝓝 0) := by
    have hL := (Complex.continuous_re.tendsto (0:ℂ)).comp (eulerprice_tendsto_logDeriv χ)
    have hA : Tendsto (fun A : ℝ => A + 1/2) atTop atTop :=
      tendsto_atTop_add_const_right atTop (1/2:ℝ) (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
    exact hL.comp hA
  have hG : Tendsto G atTop (𝓝 0) := digamma_tendsto_shifted_re_sub_log (1/2 + parity χ)
  let K := poisson_mass χ (σ-1/2) - (logDeriv χ.completedLFunction (σ:ℂ)).re
  have lim : Tendsto (fun A : ℝ => B A - E A - G A/2 + log (q:ℝ)/2) atTop (𝓝 (log (q:ℝ)/2)) := by
    simpa using (((hB.sub hE).sub (hG.div_const 2)).add_const (log (q:ℝ)/2))
  have agree : (fun A : ℝ => B A - E A - G A/2 + log (q:ℝ)/2) =ᶠ[atTop] fun _ => K := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with A hA
    have hr : 1 < A+1/2 := by linarith
    have d := poisson_difference hq hp grh hσ hr
    rw [show A+1/2-1/2 = A by ring, completed_at χ hr] at d
    let x := (logDeriv χ.completedLFunction (σ:ℂ)).re
    have hq' : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
    have hA' : 0 < A := by linarith
    have hlog : log ((q:ℝ)*A/(2*π)) = log (q:ℝ) + log (A/2) - log π := by
      rw [log_div (mul_pos hq' hA').ne' (mul_pos (by norm_num) pi_pos).ne', log_mul hq'.ne' hA'.ne',
        log_mul (by norm_num) pi_pos.ne', log_div hA'.ne' (by norm_num)]
      ring
    dsimp only [B,E,G,K]
    rw [hlog, show A+(1/2 + parity χ) = A+1/2+parity χ by ring]
    linarith only [d]
  have hK : K = log (q:ℝ)/2 := tendsto_nhds_unique
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => K) atTop (𝓝 K)) (lim.congr' agree)
  dsimp [K] at hK
  linarith only [hK]

theorem primitive_mass_price {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh) :
    poisson_mass χ (193/100) ≤ log (q:ℝ)/2 := by
  classical
  have ident := poisson_identity hq hp grh (σ := 243/100) (by norm_num)
  rw [show (243/100:ℝ)-1/2 = 193/100 by norm_num] at ident
  have hc := eulerprice_re_completed_add_le χ
  have hg := digamma_gammaFee_character χ
  have hge := gamma_re χ (r := 243/100) (by norm_num)
  have hcast : ((((243/100:ℝ) + parity χ)/2 : ℝ):ℂ) =
      ((243:ℂ)/100+(if χ.Even then (0:ℂ) else 1))/2 := by
    by_cases h : χ.Even <;> simp [parity,h]
  rw [hcast] at hge
  push_cast at ident hge
  linarith only [ident,hc,hg,hge]

end PoissonMassBound

noncomputable section

open MeasureTheory

namespace BetaKernel

private theorem betatrivial_base_mass {X : ℝ} (hX : 2 ≤ X) :
    Integrable (base X) ∧ (∫ u : ℝ, base X u) = 1 / 2 := by
  have hXpos : 0 < X := by linarith only [hX]
  have hRe : -1 < (0 : ℂ).re := by norm_num
  have hi := (betalap_base_integrable X 0 hXpos hRe).norm
  have hb (u : ℝ) : 0 ≤ base X u := le_max_left _ _
  have hm : (∫ u : ℝ, (base X u : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
    push_cast
    simpa using betalap_base_laplace X 0 hXpos hRe
  have hc : (∫ u : ℝ, (base X u : ℂ)) = Complex.ofReal (∫ u : ℝ, base X u) :=
    integral_complex_ofReal
  exact ⟨by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg, hb] using hi,
    by simpa only [Complex.ofReal_re] using congrArg Complex.re (hc.symm.trans hm)⟩

private theorem betatrivial_zero_re {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) :
    (GoldbachR581.dirichletTrivialZero χ j).re ≤ -(2 * (j : ℝ)) := by
  classical
  unfold GoldbachR581.dirichletTrivialZero
  split_ifs <;> simp [Complex.mul_re]

private theorem betatrivial_exp_bound {s : ℂ} {j : ℕ} {u : ℝ}
    (hs : s.re ≤ -(2 * (j : ℝ))) (hu : Real.log (4 / 3) ≤ u) :
    ‖Complex.exp (s * (u : ℂ))‖ ≤ (9 / 16 : ℝ) ^ j := by
  have hlog : 0 ≤ Real.log (4 / 3) := Real.log_nonneg (by norm_num)
  have hj : -(2 * (j : ℝ)) ≤ 0 := neg_nonpos.mpr (by positivity)
  have hr : Real.exp (-(Real.log (4 / 3) + Real.log (4 / 3))) = (9 / 16 : ℝ) := by
    rw [Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)]
    norm_num
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  calc
    _ ≤ Real.exp (-(2 * (j : ℝ)) * Real.log (4 / 3)) :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hs (hlog.trans hu)).trans
        (mul_le_mul_of_nonpos_left hu hj))
    _ = _ := by
      rw [show -(2 * (j : ℝ)) * Real.log (4 / 3) =
        (j : ℝ) * (-(Real.log (4 / 3) + Real.log (4 / 3))) by ring, Real.exp_nat_mul, hr]

theorem betatrivial_term_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) {X : ℝ}
    (hX : 2 ≤ X) (j : ℕ) :
    ‖∫ u : ℝ, (window X u : ℂ) * Complex.exp (GoldbachR581.dirichletTrivialZero χ j * (u : ℂ))‖ ≤
      (9 / 16 : ℝ) ^ j / 2 := by
  let s := GoldbachR581.dirichletTrivialZero χ j
  let r : ℝ := (9 / 16) ^ j
  change ‖∫ u : ℝ, (window X u : ℂ) * Complex.exp (s * (u : ℂ))‖ ≤ r / 2
  have hr : 0 ≤ r := by dsimp [r]; positivity
  obtain ⟨hb, hm⟩ := betatrivial_base_mass hX
  calc
    _ ≤ ∫ u : ℝ, ‖(window X u : ℂ) * Complex.exp (s * (u : ℂ))‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, r * base X u := by
      apply integral_mono (betalap_window_integrable X s hX).norm (hb.const_mul r)
      intro u
      change ‖(window X u : ℂ) * Complex.exp (s * (u : ℂ))‖ ≤ r * base X u
      have hbounds : 0 ≤ window X u ∧ window X u ≤ base X u := BetaWindow.bounds hX u
      by_cases hu : u ≤ Real.log (4 / 3)
      · rw [betalap_window_zero_left hX hu, Complex.ofReal_zero, zero_mul, norm_zero]
        exact mul_nonneg hr (le_max_left _ _)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hbounds.1]
        calc
          _ ≤ window X u * r :=
            mul_le_mul_of_nonneg_left
              (betatrivial_exp_bound (betatrivial_zero_re χ j) (le_of_not_ge hu)) hbounds.1
          _ ≤ r * base X u := by
            rw [mul_comm (window X u)]
            exact mul_le_mul_of_nonneg_left hbounds.2 hr
    _ = _ := by simp only [integral_const_mul, hm, div_eq_mul_inv, one_mul]

theorem betatrivial {q : ℕ} (χ : DirichletCharacter ℂ q) {X : ℝ} (hX : 2 ≤ X) :
    let F := fun j : ℕ =>
      ∫ u : ℝ, (window X u : ℂ) * Complex.exp (GoldbachR581.dirichletTrivialZero χ j * (u : ℂ))
    Summable (fun j => ‖F j‖) ∧ (∑' j, ‖F j‖) ≤ 8 / 7 ∧ ‖∑' j, F j‖ ≤ 8 / 7 := by
  intro F
  let r : ℝ := 9 / 16
  have hr₀ : 0 ≤ r := by norm_num [r]
  have hr₁ : r < 1 := by norm_num [r]
  have hg := summable_geometric_of_lt_one hr₀ hr₁
  have hg' : Summable (fun j : ℕ => (1 / 2 : ℝ) * r ^ j) := hg.mul_left _
  have hle (j : ℕ) : ‖F j‖ ≤ (1 / 2 : ℝ) * r ^ j := by
    calc
      ‖F j‖ ≤ (9 / 16 : ℝ) ^ j / 2 := betatrivial_term_norm_le χ hX j
      _ = (1 / 2 : ℝ) * r ^ j := by dsimp [r]; ring
  have hs : Summable (fun j => ‖F j‖) := hg'.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have ht : (∑' j, ‖F j‖) ≤ 8 / 7 := by
    calc
      _ ≤ ∑' j : ℕ, (1 / 2 : ℝ) * r ^ j := hs.tsum_le_tsum hle hg'
      _ = _ := by rw [hg.tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁]; norm_num [r]
  exact ⟨hs, ht, (norm_tsum_le_tsum_norm hs).trans ht⟩

end BetaKernel

namespace PrimitiveQuadraticBound

open Real SmoothingLimit BetaKernel DirichletPoisson PoissonMassBound

theorem primitive_quadratic {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hq : q ≠ 1) (hp : χ.IsPrimitive) {X : ℕ} (hx : 2 ≤ X) :
    ‖psi χ X‖ ≤ (50/193 : ℝ)*log (q:ℝ)*(sqrt (X:ℝ)+12/(X:ℝ)) + 8/7 := by
  let F := GoldbachR581.dirichletCriticalZeroTerm χ (smoothlimit_laplace (W X))
  let T := fun j => smoothlimit_laplace (W X) (GoldbachR581.dirichletTrivialZero χ j)
  have hx' : (2:ℝ) ≤ X := by exact_mod_cast hx
  have h := critical_bound grh hp hx'
  have hs := (norm_tsum_le_tsum_norm h.1).trans h.2
  change ‖∑' z, F z‖ ≤ (sqrt (X:ℝ)+12/(X:ℝ))*(100/193)*poisson_mass χ (193/100) at hs
  have hnum := mul_le_mul_of_nonneg_left (primitive_mass_price hq hp grh)
    (show 0 ≤ (sqrt (X:ℝ)+12/(X:ℝ))*(100/193) by positivity)
  have ht : ‖∑' j, T j‖ ≤ 8/7 := (betatrivial χ hx').2.2
  have hpsi := beta_explicit grh hp hx
  rw [ite_eq_right hq, zero_sub] at hpsi
  change psi χ X = -(∑' j, T j) - ∑' z, F z at hpsi
  have hsum := norm_sub_le (-(∑' j, T j)) (∑' z, F z)
  rw [norm_neg] at hsum
  rw [hpsi]
  linarith only [hs,hnum,ht,hsum]

theorem primitive_quadratic_budget {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hq : q ≠ 1) (hp : χ.IsPrimitive) {X : ℕ}
    (hx : 2 ≤ X) (hqX : q ≤ X) :
    ‖psi χ X‖ ≤ ((50/193 : ℝ)*log (q:ℝ))*sqrt (X:ℝ) + 3*(log (X:ℝ))^2+30*log (X:ℝ)+50 := by
  have h := primitive_quadratic grh hq hp hx
  have hx' : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : 0 < (X:ℝ) := by linarith
  have hlq : 0 ≤ log (q:ℝ) := log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hl : log (q:ℝ) ≤ log (X:ℝ) := log_le_log (by exact_mod_cast NeZero.pos q) (by exact_mod_cast hqX)
  have hr : 12/(X:ℝ) ≤ 6 := (div_le_iff₀ hx0).mpr (by linarith)
  have he := mul_le_mul_of_nonneg_left hr (show 0 ≤ (50/193:ℝ)*log (q:ℝ) by positivity)
  nlinarith only [h,he,hl,hlq,sq_nonneg (log (X:ℝ))]

end PrimitiveQuadraticBound

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace EulerFactorBounds

private noncomputable def eulersharp_term (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (243 / 100 : ℝ)

private theorem eulersharp_nonneg (n : ℕ) : 0 ≤ eulersharp_term n :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem eulersharp_term_le_log (n : ℕ) : eulersharp_term n ≤ eulerprice_f (n : ℝ) := by
  rw [eulersharp_term, eulerprice_f_eq_div (Nat.cast_nonneg n)]
  exact div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem eulersharp_summable : Summable eulersharp_term :=
  .of_nonneg_of_le eulersharp_nonneg eulersharp_term_le_log eulerprice_summable

private theorem eulersharp_log_rat {x l : ℝ} (hx : 0 < x) (hl : 0 ≤ l)
    (h : x ≤ ∑ i ∈ Finset.range 28, l ^ i / (i.factorial : ℝ)) : Real.log x ≤ l :=
  (Real.log_le_iff_le_exp hx).2 (h.trans (Real.sum_le_exp_of_nonneg hl 28))

private noncomputable def eulersharp_rat : ℕ → ℝ
  | 2 => 1286241661 / 10000000000
  | 3 => 761096639 / 10000000000
  | 4 => 238682008 / 10000000000
  | 5 => 322238270 / 10000000000
  | 7 => 172002416 / 10000000000
  | 8 => 44291134 / 10000000000
  | 9 => 52727255 / 10000000000
  | 11 => 70671773 / 10000000000
  | 13 => 50372842 / 10000000000
  | 16 => 8218904 / 10000000000
  | 17 => 28992683 / 10000000000
  | 19 => 22994889 / 10000000000
  | 23 => 15392437 / 10000000000
  | 25 => 6451787 / 10000000000
  | 27 => 3652839 / 10000000000
  | 29 => 9411398 / 10000000000
  | 31 => 8161872 / 10000000000
  | 32 => 1525145 / 10000000000
  | 37 => 5583255 / 10000000000
  | 41 => 4474321 / 10000000000
  | 43 => 4036437 / 10000000000
  | 47 => 3328738 / 10000000000
  | _ => 0

private theorem eulersharp_term_zero_le (n : ℕ) (hn : ¬ IsPrimePow n)
    (hb : 0 ≤ eulersharp_rat n) : eulersharp_term n ≤ eulersharp_rat n := by
  simpa only [eulersharp_term, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn, zero_div]
    using hb

private theorem eulersharp_term_two_factors (n p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n)
    (hb : 0 ≤ eulersharp_rat n) : eulersharp_term n ≤ eulersharp_rat n := by
  apply eulersharp_term_zero_le n ?_ hb
  intro hn
  obtain ⟨r, _, hu⟩ := isPrimePow_iff_unique_prime_dvd.mp hn
  exact hpq ((hu p ⟨hp, hpn⟩).trans (hu q ⟨hq, hqn⟩).symm)

private theorem eulersharp_term_rat (n p k : ℕ) (l d : ℝ)
    (hp : p.Prime) (hk : k ≠ 0) (hn : p ^ k = n) (hl : 0 ≤ l) (hd : 0 < d)
    (hlog : (p : ℝ) ≤ ∑ i ∈ Finset.range 28, l ^ i / (i.factorial : ℝ))
    (hpow : d ^ (100 : ℕ) ≤ (n : ℝ) ^ (243 : ℕ))
    (hq : l / d ≤ eulersharp_rat n) : eulersharp_term n ≤ eulersharp_rat n := by
  have hm : ArithmeticFunction.vonMangoldt n = Real.log (p : ℝ) := by
    rw [← hn, ArithmeticFunction.vonMangoldt_apply_pow hk, ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  rw [eulersharp_term, hm]
  exact ((div_le_div_of_nonneg_right (eulersharp_log_rat hp' hl hlog)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
    (div_le_div_of_nonneg_left hl hd (eulerprice_rpow_rat (Nat.cast_nonneg _) hpow))).trans hq

set_option maxHeartbeats 4000000 in
private theorem eulersharp_prefix_term (n : ℕ) (hn : n < 49) :
    eulersharp_term n ≤ eulersharp_rat n := by
  interval_cases n
  · exact eulersharp_term_zero_le 0 not_isPrimePow_zero (by norm_num [eulersharp_rat])
  · exact eulersharp_term_zero_le 1 not_isPrimePow_one (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 2 2 1 (693147181 / 1000000000) (5388934307 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 3 3 1 (1098612289 / 1000000000) (14434596523 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 4 2 2 (693147181 / 1000000000) (29040612970 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 5 5 1 (1609437913 / 1000000000) (49945585719 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 6 2 3 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 7 7 1 (1945910150 / 1000000000) (113132722196 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 8 2 3 (693147181 / 1000000000) (156497955544 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 9 3 2 (1098612289 / 1000000000) (208357576797 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 10 2 5 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 11 11 1 (2397895273 / 1000000000) (339300285388 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 12 2 3 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 13 13 1 (2564949358 / 1000000000) (509192907885 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 14 2 7 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 15 3 5 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 16 2 4 (693147181 / 1000000000) (843357201681 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 17 17 1 (2833213345 / 1000000000) (977216697239 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 18 2 3 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 19 19 1 (2944438980 / 1000000000) (1280475432223 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 20 2 5 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 21 3 7 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 22 2 11 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 23 23 1 (3135494216 / 1000000000) (2037035705828 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 24 2 3 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 25 5 2 (1609437913 / 1000000000) (2494561532911 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 26 2 13 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 27 3 3 (1098612289 / 1000000000) (3007557553699 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 28 2 7 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 29 29 1 (3367295830 / 1000000000) (3577891240465 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 30 2 3 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 31 31 1 (3433987205 / 1000000000) (4207352659438 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 32 2 5 (693147181 / 1000000000) (4544796557589 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 33 3 11 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 34 2 17 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 35 5 7 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 36 2 3 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 37 37 1 (3610917913 / 1000000000) (6467406957049 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 38 2 19 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 39 3 13 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 40 2 5 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 41 41 1 (3713572067 / 1000000000) (8299745428850 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 42 2 3 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 43 43 1 (3761200116 / 1000000000) (9318121030038 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 44 2 11 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 45 3 5 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 46 2 23 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 47 47 1 (3850147602 / 1000000000) (11566389010877 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 48 2 3 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])

private theorem eulersharp_prefix_bound :
    ∑ n ∈ Finset.range 49, eulersharp_term n ≤ (3120548703 / 10000000000 : ℝ) := by
  calc
    _ ≤ ∑ n ∈ Finset.range 49, eulersharp_rat n :=
      Finset.sum_le_sum fun n hn => eulersharp_prefix_term n (Finset.mem_range.mp hn)
    _ = _ := by norm_num [Finset.sum_range_succ, eulersharp_rat]

private theorem eulersharp_tail_integral :
    ∑' n : ℕ, eulerprice_f ((n + 49 : ℕ) : ℝ) ≤ eulerprice_F 48 := by
  have hd (x : ℝ) (hx : x ∈ Ici (48 : ℝ)) :
      HasDerivAt (fun y => -eulerprice_F y) (eulerprice_f x) x :=
    eulerprice_F_deriv (lt_of_lt_of_le (by norm_num) (mem_Ici.mp hx))
  have hn (x : ℝ) (hx : x ∈ Ioi (48 : ℝ)) : 0 ≤ eulerprice_f x :=
    eulerprice_f_nonneg (le_trans (by norm_num) (mem_Ioi.mp hx).le)
  have hi : ∫ x in Ioi (48 : ℝ), eulerprice_f x = eulerprice_F 48 := by
    simpa only [sub_neg_eq_add, zero_add] using
      integral_Ioi_of_hasDerivAt_of_nonneg' hd hn eulerprice_F_limit
  have ha : AntitoneOn eulerprice_f (Ici (48 : ℝ)) :=
    eulerprice_antitone.mono (Ici_subset_Ici.mpr (by norm_num))
  rw [← hi]
  simpa only [Nat.add_assoc, Nat.cast_ofNat] using ha.tsum_comp_add_le_integral 48
    (integrableOn_Ioi_deriv_of_nonneg' hd hn eulerprice_F_limit) hn

private theorem eulersharp_tail_bound :
    ∑' n : ℕ, eulersharp_term (n + 49) ≤ (126023887 / 10000000000 : ℝ) := by
  have htail : eulerprice_F 48 ≤ (126023887 / 10000000000 : ℝ) := by
    have hl : Real.log 48 ≤ (3871201011 / 1000000000 : ℝ) :=
      eulersharp_log_rat (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have hp : (253615019406 / 1000000000 : ℝ) ≤ (48 : ℝ) ^ (143 / 100 : ℝ) :=
      eulerprice_rpow_rat (m := 143) (by norm_num) (by norm_num)
    rw [eulerprice_F, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 48), ← div_eq_inv_mul]
    calc
      _ ≤ ((3871201011 / 1000000000 : ℝ) / (143 / 100) + 1 / (143 / 100 : ℝ) ^ 2) /
          (253615019406 / 1000000000) := by
        have hnum : Real.log 48 / (143 / 100) + 1 / (143 / 100 : ℝ) ^ 2 ≤
            (3871201011 / 1000000000 : ℝ) / (143 / 100) + 1 / (143 / 100 : ℝ) ^ 2 := by
          have hdiv := div_le_div_of_nonneg_right hl (by norm_num : (0 : ℝ) ≤ 143 / 100)
          linarith only [hdiv]
        exact (div_le_div_of_nonneg_right hnum (Real.rpow_nonneg (by norm_num) _)).trans
          (div_le_div_of_nonneg_left (by positivity) (by norm_num) hp)
      _ ≤ _ := by norm_num
  have hshift : Function.Injective (fun n : ℕ => n + 49) := by
    intro a b h
    exact Nat.add_right_cancel h
  exact ((eulersharp_summable.comp_injective hshift).tsum_le_tsum
    (fun n => eulersharp_term_le_log (n + 49))
    (eulerprice_summable.comp_injective hshift)).trans (eulersharp_tail_integral.trans htail)

theorem eulersharp_vonMangoldt_tsum_le :
    (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (243 / 100 : ℝ)) ≤
      (3246573 / 10000000 : ℝ) := by
  change ∑' n : ℕ, eulersharp_term n ≤ _
  rw [← eulersharp_summable.sum_add_tsum_nat_add 49]
  linarith only [eulersharp_prefix_bound, eulersharp_tail_bound]

private theorem eulersharp_norm_term_le {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    ‖LSeries.term (eulerprice_coeff χ) ((243 / 100 : ℝ) : ℂ) n‖ ≤ eulersharp_term n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using eulersharp_nonneg 0
  rw [LSeries.norm_term_eq, ite_eq_right hn, Complex.ofReal_re, eulersharp_term]
  have hm := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  rw [eulerprice_coeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hm (χ.norm_le_one _))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem eulersharp_norm_logDeriv_le_of_re_ge {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {z : ℂ} (hz : (243 / 100 : ℝ) ≤ z.re) :
    ‖logDeriv χ.LFunction z‖ ≤ (3246573 / 10000000 : ℝ) := by
  have hz1 : 1 < z.re := lt_of_lt_of_le (by norm_num) hz
  have hs : LSeriesSummable (eulerprice_coeff χ) z := χ.LSeriesSummable_twist_vonMangoldt hz1
  rw [← norm_neg (logDeriv χ.LFunction z), ← eulerprice_series χ hz1, LSeries]
  refine ((norm_tsum_le_tsum_norm hs.norm).trans
    (hs.norm.tsum_le_tsum (fun n => ?_) eulersharp_summable)).trans eulersharp_vonMangoldt_tsum_le
  exact (LSeries.norm_term_le_of_re_le_re _ (by simpa using hz) n).trans
    (eulersharp_norm_term_le χ n)

theorem eulersharp_norm_logDeriv_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ‖logDeriv χ.LFunction (243 / 100 : ℂ)‖ ≤ (3246573 / 10000000 : ℝ) :=
  eulersharp_norm_logDeriv_le_of_re_ge χ (by norm_num [Complex.div_re])

theorem eulersharp_re_completed_add_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    Real.log (N : ℝ) / 2 + (logDeriv χ.completedLFunction (243 / 100 : ℂ)).re ≤
      Real.log (N : ℝ) / 2 + (logDeriv χ.gammaFactor (243 / 100 : ℂ)).re + 3246573 / 10000000 := by
  rw [eulerprice_logDeriv_completed χ (z := (243 / 100 : ℂ)) (by norm_num [Complex.div_re]),
    Complex.add_re]
  have h := (Complex.re_le_norm _).trans (eulersharp_norm_logDeriv_le χ)
  linarith only [h]

end EulerFactorBounds

noncomputable section

open MeasureTheory Set

namespace BetaKernel

private theorem trivsharp_window_le_exp {X : ℝ} (hX : 2 ≤ X) (u : ℝ) :
    window X u ≤ Real.exp u / X := by
  have hb : 0 ≤ Real.exp u / X := div_nonneg (Real.exp_pos u).le (by linarith)
  exact (BetaWindow.bounds hX u).2.trans
    (max_le hb (mul_le_of_le_one_right hb (sub_le_self 1 hb)))

private theorem trivsharp_integrand_norm {X : ℝ} (hX : 2 ≤ X) (u : ℝ) (z : ℂ) :
    ‖(window X u : ℂ) * Complex.exp (z * (u : ℂ))‖ =
      window X u * Real.exp (z.re * u) := by
  have hw : 0 ≤ window X u := (BetaWindow.bounds hX u).1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem trivsharp_first {X : ℝ} (hX : 2 ≤ X) {z : ℂ} (hz : z.re ≤ 0) :
    ‖∫ u : ℝ, (window X u : ℂ) * Complex.exp (z * (u : ℂ))‖ ≤ 1 / 2 := by
  have hXpos : 0 < X := by linarith only [hX]
  have hRe : -1 < (0 : ℂ).re := by norm_num
  have hb (u : ℝ) : 0 ≤ base X u := le_max_left _ _
  have hib : Integrable (base X) := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg, hb] using
      (betalap_base_integrable X 0 hXpos hRe).norm
  have hcast : (∫ u : ℝ, (base X u : ℂ)) = Complex.ofReal (∫ u : ℝ, base X u) :=
    integral_complex_ofReal
  have hmass : (∫ u : ℝ, base X u) = 1 / 2 := by
    have hm : (∫ u : ℝ, (base X u : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
      push_cast
      simpa using betalap_base_laplace X 0 hXpos hRe
    simpa only [Complex.ofReal_re] using congrArg Complex.re (hcast.symm.trans hm)
  calc
    _ ≤ ∫ u : ℝ, ‖(window X u : ℂ) * Complex.exp (z * (u : ℂ))‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, base X u := by
      apply integral_mono (betalap_window_integrable X z hX).norm hib
      intro u
      change ‖(window X u : ℂ) * Complex.exp (z * (u : ℂ))‖ ≤ base X u
      by_cases hu : u ≤ Real.log (4 / 3)
      · rw [betalap_window_zero_left hX hu, Complex.ofReal_zero, zero_mul, norm_zero]
        exact hb u
      · have hu₀ : 0 ≤ u :=
          (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4 / 3)).trans (le_of_not_ge hu)
        have he : Real.exp (z.re * u) ≤ 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg hz hu₀)
        rw [trivsharp_integrand_norm hX]
        exact (mul_le_of_le_one_right (BetaWindow.bounds hX u).1 he).trans
          (BetaWindow.bounds hX u).2
    _ = 1 / 2 := hmass

private theorem trivsharp_tail_term {X : ℝ} (hX : 2 ≤ X) (j : ℕ) {z : ℂ}
    (hz : z.re ≤ -(2 * ((j : ℝ) + 1))) :
    ‖∫ u : ℝ, (window X u : ℂ) * Complex.exp (z * (u : ℂ))‖ ≤
      ((3 / 4 : ℝ) / X) * (9 / 16 : ℝ) ^ j := by
  let a : ℝ := Real.log (4 / 3)
  let c : ℝ := (9 / 16 : ℝ) ^ j / X
  let g : ℝ → ℝ := (Ioi a).indicator (fun u : ℝ => Real.exp (-u))
  have hXpos : 0 < X := by linarith only [hX]
  have ha : 0 ≤ a := Real.log_nonneg (by norm_num)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hg : Integrable g :=
    (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_exp_neg_Ioi a)
  have haexp : Real.exp (-a) = 3 / 4 := by
    rw [show a = Real.log (4 / 3) from rfl, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hgeom : Real.exp (-(a + a)) = 9 / 16 := by
    rw [neg_add, Real.exp_add, haexp]
    norm_num
  calc
    _ ≤ ∫ u : ℝ, ‖(window X u : ℂ) * Complex.exp (z * (u : ℂ))‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, c * g u := by
      apply integral_mono (betalap_window_integrable X z hX).norm (hg.const_mul c)
      intro u
      change ‖(window X u : ℂ) * Complex.exp (z * (u : ℂ))‖ ≤ c * g u
      by_cases hu : a < u
      · have harg : (z.re + 1) * u ≤ -u + (j : ℝ) * (-(a + a)) := by
          have hj : -(2 * (j : ℝ)) ≤ 0 := neg_nonpos.mpr (by positivity)
          calc
            _ ≤ (-(2 * ((j : ℝ) + 1)) + 1) * u :=
              mul_le_mul_of_nonneg_right (add_le_add_left hz 1) (ha.trans hu.le)
            _ = -u + (-(2 * (j : ℝ))) * u := by ring
            _ ≤ -u + (-(2 * (j : ℝ))) * a := by
              exact add_le_add_right (mul_le_mul_of_nonpos_left hu.le hj) _
            _ = _ := by ring
        rw [trivsharp_integrand_norm hX]
        calc
          _ ≤ (Real.exp u / X) * Real.exp (z.re * u) :=
            mul_le_mul_of_nonneg_right (trivsharp_window_le_exp hX u) (Real.exp_pos _).le
          _ = Real.exp ((z.re + 1) * u) / X := by
            rw [add_mul, one_mul, Real.exp_add]
            ring
          _ ≤ Real.exp (-u + (j : ℝ) * (-(a + a))) / X :=
            div_le_div_of_nonneg_right (Real.exp_le_exp.mpr harg) hXpos.le
          _ = c * g u := by
            rw [Real.exp_add, Real.exp_nat_mul, hgeom]
            simp only [g, indicator_of_mem (show u ∈ Ioi a from hu)]
            dsimp [c]
            ring
      · rw [betalap_window_zero_left hX (le_of_not_gt hu), Complex.ofReal_zero, zero_mul,
          norm_zero]
        simp only [g, indicator_of_notMem (show u ∉ Ioi a from hu), mul_zero]
        exact le_rfl
    _ = _ := by
      rw [integral_const_mul]
      change c * (∫ u : ℝ, (Ioi a).indicator (fun v : ℝ => Real.exp (-v)) u) = _
      rw [integral_indicator measurableSet_Ioi, integral_exp_neg_Ioi, haexp]
      dsimp [c]
      ring

theorem trivsharp_of_re_le (z : ℕ → ℂ) (hz : ∀ j, (z j).re ≤ -(2 * (j : ℝ)))
    {X : ℝ} (hX : 2 ≤ X) :
    let F := fun j : ℕ => ∫ u : ℝ, (window X u : ℂ) * Complex.exp (z j * (u : ℂ))
    Summable (fun j => ‖F j‖) ∧ (∑' j, ‖F j‖) ≤ 1 / 2 + 12 / (7 * X) ∧
      ‖∑' j, F j‖ ≤ 1 / 2 + 12 / (7 * X) := by
  intro F
  let r : ℝ := 9 / 16
  have hr₀ : 0 ≤ r := by norm_num [r]
  have hr₁ : r < 1 := by norm_num [r]
  have hXpos : 0 < X := by linarith only [hX]
  have hg := summable_geometric_of_lt_one hr₀ hr₁
  have hcomp : Summable (fun j : ℕ => ((3 / 4 : ℝ) / X) * r ^ j) :=
    hg.mul_left _
  have hle (j : ℕ) : ‖F (j + 1)‖ ≤ ((3 / 4 : ℝ) / X) * r ^ j :=
    trivsharp_tail_term hX j (by simpa only [Nat.cast_add, Nat.cast_one] using hz (j + 1))
  have htail : Summable (fun j : ℕ => ‖F (j + 1)‖) :=
    hcomp.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have hs : Summable (fun j => ‖F j‖) := (summable_nat_add_iff 1).mp htail
  have hzero : ‖F 0‖ ≤ 1 / 2 :=
    trivsharp_first hX (by simpa using hz 0)
  have hcap : (∑' j, ‖F (j + 1)‖) ≤ 12 / (7 * X) := by
    calc
      _ ≤ ∑' j : ℕ, ((3 / 4 : ℝ) / X) * r ^ j := htail.tsum_le_tsum hle hcomp
      _ = _ := by
        rw [hg.tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁]
        dsimp [r]
        field_simp [hXpos.ne']
        ring
  have ht : (∑' j, ‖F j‖) ≤ 1 / 2 + 12 / (7 * X) := by
    calc
      _ = ‖F 0‖ + (∑' j, ‖F (j + 1)‖) := by
        simpa only [Finset.sum_range_one] using (hs.sum_add_tsum_nat_add 1).symm
      _ ≤ _ := add_le_add hzero hcap
  exact ⟨hs, ht, (norm_tsum_le_tsum_norm hs).trans ht⟩

end BetaKernel

noncomputable section

open MeasureTheory

namespace BetaKernel

theorem trivsharp {q : ℕ} (χ : DirichletCharacter ℂ q) {X : ℝ} (hX : 2 ≤ X) :
    let F := fun j : ℕ =>
      ∫ u : ℝ, (window X u : ℂ) * Complex.exp (GoldbachR581.dirichletTrivialZero χ j * (u : ℂ))
    Summable (fun j => ‖F j‖) ∧ (∑' j, ‖F j‖) ≤ 1 / 2 + 12 / (7 * X) ∧
      ‖∑' j, F j‖ ≤ 1 / 2 + 12 / (7 * X) := by
  refine trivsharp_of_re_le (GoldbachR581.dirichletTrivialZero χ) (fun j => ?_) hX
  classical
  unfold GoldbachR581.dirichletTrivialZero
  split_ifs <;> simp [Complex.mul_re]

end BetaKernel

namespace PrimitiveQuadraticBound

open Real Finset SmoothingLimit DirichletPoisson BetaKernel EulerFactorBounds DigammaBounds PoissonMassBound

theorem mass_sharp {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hq : q ≠ 1) (hp : χ.IsPrimitive) :
    poisson_mass χ (193/100) ≤ log (q:ℝ)/2 - (193/100)/16 := by
  classical
  have ident := poisson_identity hq hp grh (σ := 243/100) (by norm_num)
  rw [show (243/100:ℝ)-1/2 = 193/100 by norm_num] at ident
  have he := eulersharp_re_completed_add_le χ
  have hg := digamma_gammaFee_character χ
  have hf := GoldbachR581.logDeriv_gammaFactor_eq_digamma (χ := χ) (z := (243/100:ℂ))
    (GoldbachR581.gammaFactor_ne_zero_of_re_pos χ (by norm_num [Complex.div_re]))
  have hf' := congrArg Complex.re hf
  rw [Complex.div_ofNat_re,Complex.add_re,Complex.neg_re,Complex.log_re,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos] at hf'
  push_cast at ident
  linarith only [ident,he,hg,hf']

noncomputable def psiReal {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) *
    ((((n:ℝ)/x)*(1-(n:ℝ)/x):ℝ):ℂ)

theorem real_sum {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 2 ≤ x) :
    smoothlimit_primeSum (smoothlimit_gm_coefficient χ) (W x) = psiReal χ x := by
  classical
  have hx0 : 0<x := by linarith
  unfold smoothlimit_primeSum psiReal
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊)]
  · apply Finset.sum_congr rfl
    intro n hn
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hn).1 with h | h
    · subst n; simp [smoothlimit_gm_coefficient]
    · have hw := BetaWindow.integer_weight hx0 (show 2≤n by omega)
      rw [ite_eq_left ((Nat.le_floor_iff hx0.le).mp (Finset.mem_Icc.mp hn).2)] at hw
      change smoothlimit_gm_coefficient χ n * (BetaWindow.win x (log (n:ℝ)) : ℂ) = _
      rw [hw]
      rfl
  · intro n hn
    by_cases hz : n=0
    · subst n; simp [smoothlimit_gm_coefficient]
    · have hf : ⌊x⌋₊<n := by
        simp only [Finset.mem_Icc,not_and] at hn
        exact lt_of_not_ge (hn (by omega))
      have h₂ : 2≤⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx : ((2:ℕ):ℝ)≤x)
      have hw := BetaWindow.integer_weight hx0 (show 2 ≤ n by omega)
      rw [ite_eq_right (not_le.mpr ((Nat.floor_lt hx0.le).mp hf))] at hw
      change _ * (BetaWindow.win x (log (n:ℝ)) : ℂ) = 0
      rw [hw,Complex.ofReal_zero,mul_zero]

theorem cubic_correction {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hq : q≠1) (hp : χ.IsPrimitive) {x : ℝ} (hx : 2≤x) :
    ‖psiReal χ x‖ ≤ ((50/193:ℝ)*log (q:ℝ)-1/16)*(sqrt x+12/x)+1/2+12/(7*x) := by
  let F := GoldbachR581.dirichletCriticalZeroTerm χ (smoothlimit_laplace (W x))
  let T := fun j => smoothlimit_laplace (W x) (GoldbachR581.dirichletTrivialZero χ j)
  have hh := critical_bound grh hp hx
  have hn := (norm_tsum_le_tsum_norm hh.1).trans hh.2
  change ‖∑' z, F z‖ ≤ _ at hn
  have hx0 : 0<x := by linarith
  have hc := mul_le_mul_of_nonneg_left (mass_sharp grh hq hp)
    (show 0 ≤ (sqrt x+12/x)*(100/193) by positivity)
  have ht : ‖∑' j, T j‖ ≤ 1/2+12/(7*x) := (trivsharp χ hx).2.2
  have hpsi := smoothlimit_gm_continuous_formula grh hp (Complex.continuous_ofReal.comp (betalap_window_continuous x))
    (Real.log_pos (by norm_num : (1:ℝ)<4/3)) (BetaWindow.support hx) hh.1
  change smoothlimit_primeSum (smoothlimit_gm_coefficient χ) (W x) = _ at hpsi
  rw [real_sum χ hx, ite_eq_right hq,zero_sub] at hpsi
  change psiReal χ x = -(∑' j,T j) - (∑' z,F z) at hpsi
  have hsum := norm_sub_le (-(∑' j,T j)) (∑' z,F z)
  rw [norm_neg] at hsum
  rw [hpsi]
  linarith only [hn,hc,ht,hsum]

private theorem small_quad {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x : ℝ}
    (hx : 0<x) (hsmall : x≤16) : ‖psiReal χ x‖ ≤ 16 := by
  have hlog16 : log (16:ℝ) ≤ 4 := by
    rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have hbound : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      ‖χ (n:ZMod q)*(ArithmeticFunction.vonMangoldt n:ℂ)*
        ((((n:ℝ)/x)*(1-(n:ℝ)/x):ℝ):ℂ)‖ ≤ 1 := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hn
    have hnx := (Nat.le_floor_iff hx.le).mp h₂
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hl := ArithmeticFunction.vonMangoldt_le_log (n := n)
    have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    have h4 := (log_le_log hn0 (hnx.trans hsmall)).trans hlog16
    have hq : 0≤(n:ℝ)/x*(1-(n:ℝ)/x) := mul_nonneg (div_nonneg hn0.le hx.le)
      (sub_nonneg.mpr ((div_le_one hx).mpr hnx))
    have hw : (n:ℝ)/x*(1-(n:ℝ)/x) ≤ 1/4 := by nlinarith only [sq_nonneg ((n:ℝ)/x-1/2)]
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hq, abs_of_nonneg hΛ]
    have hc := mul_le_of_le_one_left hΛ (χ.norm_le_one (n:ZMod q))
    have h5 := mul_le_mul hc hw hq hΛ
    linarith only [h5,hl,h4]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum hbound).trans
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one,Nat.card_Icc]
  have hfloor := Nat.floor_le hx.le
  norm_num
  exact_mod_cast (show ⌊x⌋₊ ≤ 16 by exact_mod_cast hfloor.trans hsmall)

theorem primitive_quad_all_real {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hq : q ≠ 1) (hp : χ.IsPrimitive) {x : ℝ} (hx : 0 < x) :
    ‖psiReal χ x‖ ≤ ((50/193:ℝ)*log (q:ℝ)-1/16)*sqrt x +
      1/2 + (log (q:ℝ)+70)*x^(-(1/4 : ℝ)) := by
  have hq₂ : (2:ℝ) ≤ q := by exact_mod_cast (show 2≤q by have := NeZero.pos q; omega)
  have hlog := (log_le_log (by norm_num : (0:ℝ)<2) hq₂)
  have hlq : 0≤ log (q:ℝ) := by linarith only [hlog,log_two_gt_d9]
  have hc : 0 ≤ (50/193:ℝ)*log (q:ℝ)-1/16 := by linarith only [hlog,log_two_gt_d9]
  have hpow : (16:ℝ)^(1/4:ℝ) = 2 := by
    rw [show (16:ℝ)=2^(4:ℕ) by norm_num,←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    norm_num
  by_cases hlarge : 16 ≤ x
  · have h := cubic_correction grh hq hp (show 2≤x by linarith)
    have h4 : (4:ℝ) ≤ x^(3/4:ℝ) := by
      calc
        _ ≤ (16:ℝ)^(3/4:ℝ) := by
          rw [show (3/4:ℝ) = (1/4:ℝ)*(3:ℕ) by norm_num,rpow_mul (by norm_num : (0:ℝ)≤16),hpow]
          norm_num
        _ ≤ _ := rpow_le_rpow (by norm_num) hlarge (by norm_num)
    have h4x : 4/x ≤ x^(-(1/4:ℝ)) := by
      apply (div_le_iff₀ hx).mpr
      calc
        4 ≤ x^(3/4:ℝ) := h4
        _ = x^(-(1/4:ℝ) + 1) := by norm_num
        _ = x^(-(1/4:ℝ))*x := by rw [rpow_add hx, rpow_one]
    have hT : 12/(7*x) ≤ 70*(4/x) := by
      rw [show 12/(7*x)=(12/7)/x by ring,←mul_div_assoc]
      exact div_le_div_of_nonneg_right (by norm_num) hx.le
    have hm : ((50/193:ℝ)*log (q:ℝ)-1/16)*(12/x) ≤ log (q:ℝ)*(4/x) := by
      rw [←mul_div_assoc,←mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [hlq]) hx.le
    have hm' := mul_le_mul_of_nonneg_left h4x (show 0≤log (q:ℝ)+70 by linarith)
    linarith only [h,hT,hm,hm']
  · have hs := small_quad χ hx (le_of_not_ge hlarge)
    have hr := rpow_le_rpow_of_nonpos hx (le_of_not_ge hlarge) (by norm_num : -(1/4:ℝ)≤0)
    rw [rpow_neg (by norm_num : (0:ℝ)≤16),hpow] at hr
    have hM := mul_le_mul_of_nonneg_left hr (show 0≤log (q:ℝ)+70 by linarith)
    linarith only [hs,hM,mul_nonneg hc (sqrt_nonneg x),hlq]

end PrimitiveQuadraticBound
end
end
end
end
end
