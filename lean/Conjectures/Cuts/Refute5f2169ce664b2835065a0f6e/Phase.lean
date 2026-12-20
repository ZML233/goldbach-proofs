import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Derivs

namespace Winding
open Real Set
noncomputable section

/- Translate the basic phase by ω so that a stationary value contains
exactly ω log k. Subtraction of the staircase changes its real lift.
The small constant offset 1/L makes the normalized mismatch positive. -/
def atT (X ω t : ℝ) := ω + X*(2*π*t)
def start (X ω : ℝ) := atT X ω (7/8)
def width (X : ℝ) := π*X
def domain (X ω : ℝ) := Icc (start X ω) (start X ω + width X)
def loc (X ω y : ℝ) := X⁻¹*(y-ω)
def form (X L ω t : ℝ) := X * baseWave t - stairs L ω t
def B (X L ω y : ℝ) := (π/4 + 1/L) +
  (form X L ω (loc X ω y) - log X * (y-ω))
def Y (X L ω y : ℝ) := exp (-deriv (B X L ω) y)

variable {X L ω r y : ℝ}

lemma width_pos (xp : 0 < X) : 0 < width X := mul_pos pi_pos xp
lemma at_end (X ω : ℝ) : start X ω + width X = atT X ω (11/8) := by
  unfold start width atT
  ring

lemma loc_atT (xp : 0 < X) (ω t : ℝ) : loc X ω (atT X ω t) = 2*π*t := by
  unfold loc atT
  field_simp
  ring

lemma loc_mem (xp : 0 < X) (hy : y ∈ domain X ω) :
    loc X ω y ∈ Icc π (4*π) := by
  obtain ⟨hl,hu⟩ := hy
  unfold start atT at hl hu
  unfold width at hu
  unfold loc
  rw [mem_Icc,inv_mul_eq_div,le_div_iff₀ xp,div_le_iff₀ xp]
  constructor <;> linarith [mul_pos pi_pos xp]

lemma form_smooth (X L ω : ℝ) (j : ℕ) : ContDiff ℝ j (form X L ω) :=
  (contDiff_const.mul (baseWave_smooth j)).sub (stairs_smooth L ω j)

lemma B_smooth (X L ω : ℝ) (j : ℕ) : ContDiff ℝ j (B X L ω) := by
  have hf := form_smooth X L ω j
  unfold B loc
  fun_prop

lemma Y_cont (X L ω : ℝ) : Continuous (Y X L ω) :=
  Real.continuous_exp.comp ((B_smooth X L ω 2).continuous_deriv (by norm_num)).neg

lemma B_diff (X L ω y : ℝ) (j : ℕ) (hj : 0 < j) :
    iteratedDeriv j (B X L ω) y =
      (X⁻¹)^j * (X * iteratedDeriv j baseWave (loc X ω y) -
        iteratedDeriv j (stairs L ω) (loc X ω y)) -
      log X * (if j = 1 then 1 else 0) := by
  have hf := form_smooth X L ω j
  have h1 : ContDiff ℝ j (fun z => form X L ω (X⁻¹ * z)) := by fun_prop
  have h2 : ContDiff ℝ j (fun z => log X * z) := by fun_prop
  have h3 : ContDiff ℝ j (fun z => X * baseWave z) :=
    contDiff_const.mul (baseWave_smooth j)
  unfold B loc
  rw [iteratedDeriv_const_add hj,
    iteratedDeriv_comp_sub_const j (fun z => form X L ω (X⁻¹*z) - log X*z)]
  dsimp only
  rw [iteratedDeriv_fun_sub h1.contDiffAt h2.contDiffAt, iteratedDeriv_comp_const_mul hf,
    iteratedDeriv_const_mul_field (log X) (fun z => z),iteratedDeriv_fun_id,
    ite_eq_right hj.ne']
  dsimp only
  unfold form
  rw [iteratedDeriv_fun_sub h3.contDiffAt (stairs_smooth L ω j).contDiffAt,
    iteratedDeriv_const_mul_field]

lemma B_deriv (xp : 0 < X) (hl : 1 < loc X ω y) (L : ℝ) :
    -deriv (B X L ω) y =
      log (loc X ω y / (2*π)) + log X + deriv (stairs L ω) (loc X ω y)/X := by
  have h := B_diff X L ω y 1 (by decide)
  simp only [iteratedDeriv_one,pow_one,ite_true,mul_one,baseWave_d hl] at h
  rw [h]
  field_simp
  ring

lemma B_second (xp : 0 < X) (hl : 1 < loc X ω y) (L : ℝ) :
    -iteratedDeriv 2 (B X L ω) y =
      (1 / loc X ω y + iteratedDeriv 2 (stairs L ω) (loc X ω y)/X)/X := by
  rw [B_diff _ _ _ _ 2 (by decide),baseWave_d2 hl]
  have hp : 0 < loc X ω y := by linarith
  norm_num
  field_simp
  ring

lemma Y_value (xp : 0 < X) (hl : 1 < loc X ω y) (L : ℝ) :
    Y X L ω y =
      loc X ω y / (2*π) * X * exp (deriv (stairs L ω) (loc X ω y)/X) := by
  have hp : 0 < loc X ω y := by linarith
  rw [Y,B_deriv xp hl,Real.exp_add,Real.exp_add,Real.exp_log xp,
    Real.exp_log (by positivity)]

lemma Y_diff (X L ω y : ℝ) :
    deriv (Y X L ω) y = -iteratedDeriv 2 (B X L ω) y * Y X L ω y := by
  have hd := (B_smooth X L ω 2).differentiable_deriv_two y
  have hm := hd.hasDerivAt.neg.exp
  rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
  unfold Y
  simpa only [Function.comp_def,Pi.neg_apply,mul_comm] using hm.deriv

lemma speed_formula (xp : 0 < X) (hl : 1 < loc X ω y) (L : ℝ) :
    2*π*deriv (Y X L ω) y =
    (1 + loc X ω y * (iteratedDeriv 2 (stairs L ω) (loc X ω y)/X)) *
      exp (deriv (stairs L ω) (loc X ω y)/X) := by
  have hp : 0 < loc X ω y := by linarith
  rw [Y_diff, B_second xp hl,Y_value xp hl]
  field_simp

lemma speed (xp : 0 < X) (hs : Slow X L ω) (y : ℝ) (hy : y ∈ domain X ω) :
    5/7 ≤ 2*π*deriv (Y X L ω) y ∧ 2*π*deriv (Y X L ω) y ≤ 5/3 := by
  obtain ⟨hl,hu⟩ := loc_mem xp hy
  rw [speed_formula xp (by linarith [Real.pi_gt_three])]
  obtain ⟨h₁,h₂⟩ := hs (loc X ω y)
  have h (t : ℝ) (ht : |t| ≤ X/1000) : |t/X| ≤ 1/1000 := by
    rw [abs_div,abs_of_pos xp,div_le_iff₀ xp]
    linarith
  have hb := h _ h₁
  have he := Real.abs_exp_sub_one_le (by linarith : |deriv (stairs L ω) (loc X ω y)/X| ≤ 1)
  have hg := abs_le.mp (he.trans (mul_le_mul_of_nonneg_left hb (by norm_num)))
  have hd := abs_le.mp (h _ h₂)
  have hp : 0 ≤ loc X ω y := pi_pos.le.trans hl
  have ha := mul_le_mul_of_nonneg_left hd.1 hp
  have hc := mul_le_mul_of_nonneg_left hd.2 hp
  have lo : 9/10 ≤ 1 + loc X ω y * (iteratedDeriv 2 (stairs L ω) (loc X ω y)/X) :=
    by linarith [Real.pi_lt_four]
  have hi : 1 + loc X ω y * (iteratedDeriv 2 (stairs L ω) (loc X ω y)/X) ≤ 11/10 :=
    by linarith [Real.pi_lt_four]
  constructor
  · apply le_trans (b := (9/10:ℝ)*(9/10)) (by norm_num)
    exact mul_le_mul lo (by linarith [hg.1]) (by norm_num) (by linarith)
  · apply le_trans _ (show (11/10:ℝ)*(11/10) ≤ 5/3 by norm_num)
    exact mul_le_mul hi (by linarith [hg.2]) (Real.exp_pos _).le (by norm_num)

end
end Winding
