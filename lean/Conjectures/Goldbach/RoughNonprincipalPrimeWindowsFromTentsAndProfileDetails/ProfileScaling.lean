import Mathlib
import Conjectures.Goldbach.RoughNonprincipalPrimeWindowsFromTentsAndProfileDetails.FaberSchauder

namespace RoughNonprincipalPrimeWindows

open scoped BigOperators

/-- Smooth scaling factor `a / (a + δ x)` clamped away from zero for `x ∉ [-1, 1]`. -/
noncomputable def scaleWeight (a δ x : ℝ) : ℝ :=
  a / max (a / 2) (a + δ * x)

/-- Scaled profile `g(x) = f(x) * a / (a + δ x)` on `[-1, 1]`. -/
noncomputable def scaledProfile (a δ : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  f x * (scaleWeight a δ x : ℂ)

lemma scaleWeight_continuous {a : ℝ} (ha : 1 ≤ a) (δ : ℝ) : Continuous (scaleWeight a δ) := by
  unfold scaleWeight
  refine continuous_const.div (continuous_const.max (continuous_const.add (continuous_const.mul continuous_id))) ?_
  intro x
  exact ne_of_gt (lt_of_lt_of_le (by linarith : (0 : ℝ) < a / 2) (le_max_left (a / 2) (a + δ * x)))

lemma scaledProfile_continuous {a : ℝ} (ha : 1 ≤ a) (δ : ℝ) {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (scaledProfile a δ f) :=
  hf.mul (Complex.continuous_ofReal.comp (scaleWeight_continuous ha δ))

lemma scaledProfile_eq_zero_of_abs_ge_one (a δ : ℝ) {f : ℝ → ℂ}
    (hf_bd : ∀ x : ℝ, 1 ≤ |x| → f x = 0) {x : ℝ} (hx : 1 ≤ |x|) :
    scaledProfile a δ f x = 0 := by
  unfold scaledProfile
  rw [hf_bd x hx, zero_mul]

lemma scaleWeight_eq_div_on_Icc {a δ x : ℝ} (ha : 1 ≤ a) (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hx1 : -1 ≤ x) (_hx2 : x ≤ 1) :
    scaleWeight a δ x = a / (a + δ * x) := by
  unfold scaleWeight
  have hge : a / 2 ≤ a + δ * x := by nlinarith
  rw [max_eq_right hge]

lemma scaleWeight_nonneg_le_two {a δ x : ℝ} (ha : 1 ≤ a) :
    0 ≤ scaleWeight a δ x ∧ scaleWeight a δ x ≤ 2 := by
  unfold scaleWeight
  have hden : a / 2 ≤ max (a / 2) (a + δ * x) := le_max_left _ _
  have hden_pos : 0 < max (a / 2) (a + δ * x) := by linarith
  constructor
  · exact div_nonneg (by linarith) hden_pos.le
  · rw [div_le_iff₀ hden_pos]
    linarith

lemma scaledProfile_mul_log_eq {a δ y : ℝ} (ha : 1 ≤ a) (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    {f : ℝ → ℂ} (hf_bd : ∀ x : ℝ, 1 ≤ |x| → f x = 0) :
    scaledProfile a δ f ((y - a) / δ) * (y : ℂ) = f ((y - a) / δ) * (a : ℂ) := by
  by_cases hx : 1 ≤ |(y - a) / δ|
  · rw [scaledProfile_eq_zero_of_abs_ge_one a δ hf_bd hx, hf_bd _ hx, zero_mul, zero_mul]
  · have hx_lt : |(y - a) / δ| < 1 := lt_of_not_ge hx
    rw [abs_lt] at hx_lt
    unfold scaledProfile
    rw [scaleWeight_eq_div_on_Icc ha hδ0 hδhalf hx_lt.1.le hx_lt.2.le]
    have hlin : a + δ * ((y - a) / δ) = y := by
      field_simp [hδ0.ne']
      ring
    have hy_pos : 0 < y := by nlinarith [hx_lt.1]
    rw [hlin]
    push_cast
    have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
    field_simp [hyC]

/-- Discrete total variation of `f` on the level-`j` dyadic grid. -/
noncomputable def gridVar (f : ℝ → ℂ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2 ^ j), ‖f (grid j (i + 1)) - f (grid j i)‖

lemma gridVar_zero (f : ℝ → ℂ) (hf_bd : ∀ x : ℝ, 1 ≤ |x| → f x = 0) :
    gridVar f 0 = 0 := by
  unfold gridVar
  simp only [pow_zero, Finset.range_one, Finset.sum_singleton]
  have h0 : f (grid 0 0) = 0 := hf_bd _ (by rw [grid_zero]; norm_num)
  have h1 : f (grid 0 1) = 0 := hf_bd _ (by rw [show (1 : ℕ) = 2 ^ 0 by norm_num, grid_top]; norm_num)
  rw [h0, h1, sub_self, norm_zero]

lemma gridVar_succ_le (f : ℝ → ℂ) (j : ℕ) :
    gridVar f (j + 1) ≤ gridVar f j + 2 * ∑ i ∈ Finset.range (2 ^ j), ‖detail f j i‖ := by
  unfold gridVar
  have hpair : (∑ k ∈ Finset.range (2 ^ (j + 1)), ‖f (grid (j + 1) (k + 1)) - f (grid (j + 1) k)‖) =
      ∑ i ∈ Finset.range (2 ^ j),
        (‖f (grid (j + 1) (2 * i + 1)) - f (grid (j + 1) (2 * i))‖ +
         ‖f (grid (j + 1) (2 * i + 2)) - f (grid (j + 1) (2 * i + 1))‖) := by
    rw [show 2 ^ (j + 1) = 2 * 2 ^ j by ring]
    induction (2 ^ j) with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]
  rw [hpair, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h2i2 : 2 * i + 2 = 2 * (i + 1) := by omega
  rw [grid_succ_even, grid_succ_odd, h2i2, grid_succ_even]
  set a0 := f (grid j i)
  set a1 := f (grid j (i + 1))
  set am := f ((grid j i + grid j (i + 1)) / 2)
  have hleft : am - a0 = (a1 - a0) / 2 + detail f j i := by
    unfold detail; dsimp only [a0, a1, am]; ring
  have hright : a1 - am = (a1 - a0) / 2 - detail f j i := by
    unfold detail; dsimp only [a0, a1, am]; ring
  have h1 : ‖am - a0‖ ≤ ‖a1 - a0‖ / 2 + ‖detail f j i‖ := by
    rw [hleft]
    calc
      ‖(a1 - a0) / 2 + detail f j i‖ ≤ ‖(a1 - a0) / 2‖ + ‖detail f j i‖ := norm_add_le _ _
      _ = ‖a1 - a0‖ / 2 + ‖detail f j i‖ := by rw [norm_div]; norm_num
  have h2 : ‖a1 - am‖ ≤ ‖a1 - a0‖ / 2 + ‖detail f j i‖ := by
    rw [hright]
    calc
      ‖(a1 - a0) / 2 - detail f j i‖ ≤ ‖(a1 - a0) / 2‖ + ‖detail f j i‖ := norm_sub_le _ _
      _ = ‖a1 - a0‖ / 2 + ‖detail f j i‖ := by rw [norm_div]; norm_num
  linarith

lemma gridVar_le {f : ℝ → ℂ} {K ρ : ℝ} (hK : 0 ≤ K) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hf_bd : ∀ x : ℝ, 1 ≤ |x| → f x = 0)
    (hdet : ∀ j : ℕ, (∑ i ∈ Finset.range (2 ^ j), ‖detail f j i‖) ≤ K * ρ ^ j) :
    ∀ j : ℕ, gridVar f j ≤ 2 * K / (1 - ρ) := by
  have hgeom : ∀ j : ℕ, gridVar f j ≤ 2 * K * ∑ m ∈ Finset.range j, ρ ^ m := by
    intro j
    induction j with
    | zero => rw [gridVar_zero f hf_bd]; simp
    | succ j ih =>
      rw [Finset.sum_range_succ, mul_add]
      have h1 := gridVar_succ_le f j
      have h2 := hdet j
      linarith
  intro j
  refine (hgeom j).trans ?_
  have h1m : 0 < 1 - ρ := by linarith
  have hsum : (∑ m ∈ Finset.range j, ρ ^ m) ≤ 1 / (1 - ρ) := by
    have hid : (1 - ρ) * (∑ m ∈ Finset.range j, ρ ^ m) = 1 - ρ ^ j := by
      induction j with
      | zero => simp
      | succ j ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    rw [le_div_iff₀ h1m]
    have hnn : 0 ≤ ρ ^ j := pow_nonneg hρ0.le j
    linarith
  calc
    2 * K * ∑ m ∈ Finset.range j, ρ ^ m ≤ 2 * K * (1 / (1 - ρ)) :=
      mul_le_mul_of_nonneg_left hsum (by linarith)
    _ = 2 * K / (1 - ρ) := by ring

/-- Exact algebraic product rule for midpoint Faber-Schauder details. -/
private lemma detail_mul_identity (f : ℝ → ℂ) (w : ℝ → ℝ) (j i : ℕ) :
    let x0 := grid j i
    let x1 := grid j (i + 1)
    let xm := (x0 + x1) / 2
    detail (fun x => f x * (w x : ℂ)) j i =
      (w xm : ℂ) * detail f j i +
        ((f x0 + f x1) / 2) * ((w xm - (w x0 + w x1) / 2 : ℝ) : ℂ) -
        ((f x1 - f x0) * ((w x1 - w x0 : ℝ) : ℂ)) / 4 := by
  intro x0 x1 xm
  unfold detail
  dsimp only [x0, x1, xm]
  push_cast
  ring

/-- Detail decay bound for the scaled profile `g(x) = f(x) * a / (a + δ x)`. -/
theorem scaledProfile_detail_sum_le {a δ ρ K : ℝ} {f : ℝ → ℂ}
    (ha : 1 ≤ a) (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hK : 0 ≤ K)
    (hf_bd : ∀ x : ℝ, 1 ≤ |x| → f x = 0)
    (hf_le1 : ∀ x : ℝ, ‖f x‖ ≤ 1)
    (hdet : ∀ j : ℕ, (∑ i ∈ Finset.range (2 ^ j), ‖detail f j i‖) ≤ K * ρ ^ j)
    (j : ℕ) :
    (∑ i ∈ Finset.range (2 ^ j), ‖detail (scaledProfile a δ f) j i‖) ≤
      2 * K * ρ ^ j + (2 + 2 * K / (1 - ρ)) * (1 / 2 : ℝ) ^ j := by
  let w : ℝ → ℝ := scaleWeight a δ
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hterm : ∀ i ∈ Finset.range (2 ^ j),
      ‖detail (scaledProfile a δ f) j i‖ ≤
        2 * ‖detail f j i‖ + 2 / ((2 : ℝ) ^ j) ^ 2 +
          (1 / (2 : ℝ) ^ j) * ‖f (grid j (i + 1)) - f (grid j i)‖ := by
    intro i hi
    have hi_lt : i < 2 ^ j := Finset.mem_range.mp hi
    set x0 := grid j i
    set x1 := grid j (i + 1)
    set xm := (x0 + x1) / 2
    have hx0_mem : x0 ∈ Set.Icc (-1 : ℝ) 1 := grid_mem_Icc j i hi_lt.le
    have hx1_mem : x1 ∈ Set.Icc (-1 : ℝ) 1 := grid_mem_Icc j (i + 1) hi_lt
    have hxm_mem : xm ∈ Set.Icc (-1 : ℝ) 1 := by
      dsimp only [xm]
      constructor <;> linarith [hx0_mem.1, hx0_mem.2, hx1_mem.1, hx1_mem.2]
    have hw0 : w x0 = a / (a + δ * x0) := scaleWeight_eq_div_on_Icc ha hδ0 hδhalf hx0_mem.1 hx0_mem.2
    have hw1 : w x1 = a / (a + δ * x1) := scaleWeight_eq_div_on_Icc ha hδ0 hδhalf hx1_mem.1 hx1_mem.2
    have hwm : w xm = a / (a + δ * xm) := scaleWeight_eq_div_on_Icc ha hδ0 hδhalf hxm_mem.1 hxm_mem.2
    have hd0 : a / 2 ≤ a + δ * x0 := by nlinarith [hx0_mem.1]
    have hd1 : a / 2 ≤ a + δ * x1 := by nlinarith [hx1_mem.1]
    have hdm : a / 2 ≤ a + δ * xm := by nlinarith [hxm_mem.1]
    have hd0_pos : 0 < a + δ * x0 := by linarith
    have hd1_pos : 0 < a + δ * x1 := by linarith
    have hdm_pos : 0 < a + δ * xm := by linarith
    have hstep : x1 - x0 = 2 / (2 : ℝ) ^ j := grid_step j i
    have hhalf : xm - x0 = 1 / (2 : ℝ) ^ j := grid_mid_sub_left j i
    have hhalf2 : x1 - xm = 1 / (2 : ℝ) ^ j := grid_right_sub_mid j i
    -- Bound term 1: `‖(w xm : ℂ) * detail f j i‖ ≤ 2 * ‖detail f j i‖`
    have hb1 : ‖(w xm : ℂ) * detail f j i‖ ≤ 2 * ‖detail f j i‖ := by
      have hw_bd := scaleWeight_nonneg_le_two (a := a) (δ := δ) (x := xm) ha
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_bd.1]
      exact mul_le_mul_of_nonneg_right hw_bd.2 (norm_nonneg _)
    -- Bound term 2: `|w xm - (w x0 + w x1) / 2| ≤ 2 / (2 ^ j) ^ 2`
    have hw_curv : |w xm - (w x0 + w x1) / 2| ≤ 2 / ((2 : ℝ) ^ j) ^ 2 := by
      rw [hwm, hw0, hw1]
      have hdiff_id : a / (a + δ * xm) - (a / (a + δ * x0) + a / (a + δ * x1)) / 2 =
          -(a * δ ^ 2 * (1 / (2 : ℝ) ^ j) ^ 2) /
            ((a + δ * xm) * (a + δ * x0) * (a + δ * x1)) := by
        have h1 : a / (a + δ * xm) - (a / (a + δ * x0) + a / (a + δ * x1)) / 2 =
            a * (2 * (a + δ * x0) * (a + δ * x1) - (a + δ * xm) * ((a + δ * x1) + (a + δ * x0))) /
              (2 * (a + δ * xm) * (a + δ * x0) * (a + δ * x1)) := by
          field_simp [hdm_pos.ne', hd0_pos.ne', hd1_pos.ne']
        have hnum : 2 * (a + δ * x0) * (a + δ * x1) - (a + δ * xm) * ((a + δ * x1) + (a + δ * x0)) =
            -(2 * δ ^ 2 * (1 / (2 : ℝ) ^ j) ^ 2) := by
          have hx0_eq : x0 = xm - 1 / (2 : ℝ) ^ j := by linarith
          have hx1_eq : x1 = xm + 1 / (2 : ℝ) ^ j := by linarith
          rw [hx0_eq, hx1_eq]
          ring
        rw [h1, hnum]
        have hden : (a + δ * xm) * (a + δ * x0) * (a + δ * x1) ≠ 0 := by positivity
        field_simp [hden]
      rw [hdiff_id, abs_div, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ a * δ ^ 2 * (1 / (2 : ℝ) ^ j) ^ 2),
        abs_of_pos (mul_pos (mul_pos hdm_pos hd0_pos) hd1_pos)]
      have hden_ge : a ^ 3 / 8 ≤ (a + δ * xm) * (a + δ * x0) * (a + δ * x1) := by
        have h1 : (a / 2) * (a / 2) ≤ (a + δ * xm) * (a + δ * x0) :=
          mul_le_mul hdm hd0 (by linarith) (by linarith)
        have h2 : (a / 2) * (a / 2) * (a / 2) ≤ (a + δ * xm) * (a + δ * x0) * (a + δ * x1) :=
          mul_le_mul h1 hd1 (by linarith) (by positivity)
        linarith
      have hnum_le : a * δ ^ 2 * (1 / (2 : ℝ) ^ j) ^ 2 ≤ a * (1 / 4) * (1 / ((2 : ℝ) ^ j) ^ 2) := by
        have hδsq : δ ^ 2 ≤ 1 / 4 := by nlinarith
        have hsq : (1 / (2 : ℝ) ^ j) ^ 2 = 1 / ((2 : ℝ) ^ j) ^ 2 := by ring
        rw [hsq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδsq (by linarith)) (by positivity)
      calc
        a * δ ^ 2 * (1 / (2 : ℝ) ^ j) ^ 2 / ((a + δ * xm) * (a + δ * x0) * (a + δ * x1))
            ≤ a * (1 / 4) * (1 / ((2 : ℝ) ^ j) ^ 2) / (a ^ 3 / 8) := by
          exact div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = (2 / a ^ 2) / ((2 : ℝ) ^ j) ^ 2 := by
          field_simp [(show a ≠ 0 by linarith), h2j_pos.ne']
          ring
        _ ≤ 2 / ((2 : ℝ) ^ j) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have ha2 : 1 ≤ a ^ 2 := by nlinarith
          exact div_le_self (by norm_num) ha2
    have hb2 : ‖((f x0 + f x1) / 2) * ((w xm - (w x0 + w x1) / 2 : ℝ) : ℂ)‖ ≤
        2 / ((2 : ℝ) ^ j) ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hfavg : ‖(f x0 + f x1) / 2‖ ≤ 1 := by
        rw [norm_div]
        have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [h2n]
        have hadd : ‖f x0 + f x1‖ ≤ 2 := by
          calc ‖f x0 + f x1‖ ≤ ‖f x0‖ + ‖f x1‖ := norm_add_le _ _
            _ ≤ 1 + 1 := add_le_add (hf_le1 x0) (hf_le1 x1)
            _ = 2 := by norm_num
        linarith
      calc
        ‖(f x0 + f x1) / 2‖ * |w xm - (w x0 + w x1) / 2|
            ≤ 1 * (2 / ((2 : ℝ) ^ j) ^ 2) :=
          mul_le_mul hfavg hw_curv (abs_nonneg _) zero_le_one
        _ = 2 / ((2 : ℝ) ^ j) ^ 2 := one_mul _
    -- Bound term 3: `|w x1 - w x0| ≤ 4 / 2 ^ j`
    have hw_lip : |w x1 - w x0| ≤ 4 / (2 : ℝ) ^ j := by
      rw [hw1, hw0]
      have hdiff : a / (a + δ * x1) - a / (a + δ * x0) =
          -(a * δ * (2 / (2 : ℝ) ^ j)) / ((a + δ * x1) * (a + δ * x0)) := by
        have h1 : a / (a + δ * x1) - a / (a + δ * x0) =
            -(a * δ * (x1 - x0)) / ((a + δ * x1) * (a + δ * x0)) := by
          field_simp [hd1_pos.ne', hd0_pos.ne']
          ring
        rw [h1, hstep]
      rw [hdiff, abs_div, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ a * δ * (2 / (2 : ℝ) ^ j)),
        abs_of_pos (mul_pos hd1_pos hd0_pos)]
      have hden_ge : a ^ 2 / 4 ≤ (a + δ * x1) * (a + δ * x0) := by
        have := mul_le_mul hd1 hd0 (by linarith) (by linarith)
        linarith
      have hnum_le : a * δ * (2 / (2 : ℝ) ^ j) ≤ a / (2 : ℝ) ^ j := by
        have h1 : δ * 2 ≤ 1 := by linarith
        have h2 : a * δ * (2 / (2 : ℝ) ^ j) = (δ * 2) * (a / (2 : ℝ) ^ j) := by ring
        rw [h2]
        have : 0 ≤ a / (2 : ℝ) ^ j := by positivity
        nlinarith
      calc
        a * δ * (2 / (2 : ℝ) ^ j) / ((a + δ * x1) * (a + δ * x0))
            ≤ (a / (2 : ℝ) ^ j) / (a ^ 2 / 4) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = (4 / a) / (2 : ℝ) ^ j := by
          field_simp [(show a ≠ 0 by linarith), h2j_pos.ne']
        _ ≤ 4 / (2 : ℝ) ^ j := by
          apply div_le_div_of_nonneg_right _ h2j_pos.le
          exact div_le_self (by norm_num) ha
    have hb3 : ‖((f x1 - f x0) * ((w x1 - w x0 : ℝ) : ℂ)) / 4‖ ≤
        (1 / (2 : ℝ) ^ j) * ‖f x1 - f x0‖ := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h4n : ‖(4 : ℂ)‖ = 4 := by norm_num
      rw [h4n]
      calc
        ‖f x1 - f x0‖ * |w x1 - w x0| / 4
            ≤ ‖f x1 - f x0‖ * (4 / (2 : ℝ) ^ j) / 4 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hw_lip (norm_nonneg _)
        _ = (1 / (2 : ℝ) ^ j) * ‖f x1 - f x0‖ := by ring
    have hid := detail_mul_identity f w j i
    dsimp only at hid
    change ‖detail (fun x => f x * (w x : ℂ)) j i‖ ≤ _
    rw [hid]
    calc
      ‖(w xm : ℂ) * detail f j i +
          ((f x0 + f x1) / 2) * ((w xm - (w x0 + w x1) / 2 : ℝ) : ℂ) -
          ((f x1 - f x0) * ((w x1 - w x0 : ℝ) : ℂ)) / 4‖
          ≤ ‖(w xm : ℂ) * detail f j i +
              ((f x0 + f x1) / 2) * ((w xm - (w x0 + w x1) / 2 : ℝ) : ℂ)‖ +
            ‖((f x1 - f x0) * ((w x1 - w x0 : ℝ) : ℂ)) / 4‖ := norm_sub_le _ _
      _ ≤ ‖(w xm : ℂ) * detail f j i‖ +
            ‖((f x0 + f x1) / 2) * ((w xm - (w x0 + w x1) / 2 : ℝ) : ℂ)‖ +
            ‖((f x1 - f x0) * ((w x1 - w x0 : ℝ) : ℂ)) / 4‖ := by
        linarith [norm_add_le ((w xm : ℂ) * detail f j i)
          (((f x0 + f x1) / 2) * ((w xm - (w x0 + w x1) / 2 : ℝ) : ℂ))]
      _ ≤ 2 * ‖detail f j i‖ + 2 / ((2 : ℝ) ^ j) ^ 2 + (1 / (2 : ℝ) ^ j) * ‖f x1 - f x0‖ := by
        linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hconst_sum : (∑ _i ∈ Finset.range (2 ^ j), (2 : ℝ) / ((2 : ℝ) ^ j) ^ 2) =
      2 * (1 / 2 : ℝ) ^ j := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, one_div_pow]
    field_simp [h2j_pos.ne']
  have hpow_half : (1 : ℝ) / (2 : ℝ) ^ j = (1 / 2 : ℝ) ^ j := by
    rw [one_div_pow]
  have hvar := gridVar_le hK hρ0 hρ1 hf_bd hdet j
  have hdet_j := hdet j
  unfold gridVar at hvar
  rw [hconst_sum, hpow_half] at hsum
  have h1 : 2 * ∑ i ∈ Finset.range (2 ^ j), ‖detail f j i‖ ≤ 2 * K * ρ ^ j := by linarith
  have h3 : (1 / 2 : ℝ) ^ j * ∑ i ∈ Finset.range (2 ^ j), ‖f (grid j (i + 1)) - f (grid j i)‖ ≤
      (2 * K / (1 - ρ)) * (1 / 2 : ℝ) ^ j := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hvar (by positivity)
  linarith

end RoughNonprincipalPrimeWindows
