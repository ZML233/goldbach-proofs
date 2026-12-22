import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open MeasureTheory
theorem Conjectures.Bsd.ClosureMomentsPosPowAffine : (by classical exact ∀ {r : ℕ} (hr : 0 < r) {h c : ℝ} (hc : 0 < c) (hh : h ≤ c), (∫ t : ℝ, max (h - c * t) 0 ^ r ∂(MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioc 0 1))) = max h 0 ^ (r + 1) / ((r + 1) * c)) := by
  intro r hr h c hc hh
  let f : ℝ → ℝ := fun x => max x 0 ^ r
  have cont : Continuous f := (continuous_id.max continuous_const).pow r
  have neg (a b : ℝ) (hab : a ≤ b) (hb : b ≤ 0) : (∫ x in a..b, f x) = 0 := by
    have hz : (∫ x in a..b, f x) = ∫ _x in a..b, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      exact (congrArg (fun y : ℝ => y^r) (max_eq_right (hx.2.trans hb))).trans
        (zero_pow hr.ne')
    rw [hz]
    simp
  rw [← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  change (∫ x in (0:ℝ)..1, f (h-c*x)) = _
  rw [intervalIntegral.integral_comp_sub_mul f hc.ne' h, mul_one, mul_zero, sub_zero,
      smul_eq_mul]
  rcases le_total h 0 with h0 | h0
  · rw [neg _ _ (sub_le_self _ hc.le) h0, max_eq_right h0, zero_pow (Nat.succ_ne_zero r),
        mul_zero, zero_div]
  have pos : (∫ x in (0:ℝ)..h, f x) = ∫ x in (0:ℝ)..h, x^r := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le h0] at hx
    exact congrArg (fun y : ℝ => y^r) (max_eq_left hx.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cont.intervalIntegrable (h-c) 0) (cont.intervalIntegrable 0 h),
    neg _ _ (sub_nonpos.mpr hh) le_rfl, zero_add, pos, integral_pow,
    zero_pow (Nat.succ_ne_zero r), sub_zero, max_eq_left h0, mul_comm, ← div_eq_mul_inv,
    div_div]
