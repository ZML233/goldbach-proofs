import Conjectures.TriangleLogSaving.B05bV2.Mass
import Conjectures.TriangleLogSaving.B05bV2.Comparison

/-! Integrating both error bounds against the same absolute density. -/

noncomputable section
namespace TLSJoin
open Real MeasureTheory

theorem short_change (n : ℕ) (F : ℝ → ℝ) :
    (∫ x in endpoint n..halfX n, F x) =
      ∫ u in (0:ℝ)..width n, F (leftPoint n u)*leftPoint n u := by
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := width n)
    (fun t => F (exp t)*exp t) (L n)
  rw [sub_zero,← exp_change] at he
  exact he.symm

theorem distant_integral {n : ℕ} (h : Active n) :
    |∫ x in (1:ℝ)..endpoint n, crossTerm (halfX n) x| ≤
    rate n * ∫ x in (1:ℝ)..endpoint n, |g x| := by
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs (endpoint_ge h)).trans ?_
  apply intervalIntegral.integral_mono_on (endpoint_ge h) (crossTerm_int _ _ _).abs
    ((g_int _ _).abs.const_mul _)
  intro x hx
  rw [crossTerm,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (distant_prim h hx.1 hx.2) (abs_nonneg _)

theorem left_cont (n : ℕ) : Continuous (leftPoint n) := by unfold leftPoint; fun_prop

theorem near_integral {n : ℕ} (h : Active n) :
    |(∫ x in endpoint n..halfX n, crossTerm (halfX n) x) -
      halfX n * (∫ u in (0:ℝ)..width n, interaction n u)| ≤
    rate n * (∫ x in endpoint n..halfX n, |g x|) + width n*localError n := by
  have hw := (width_pos n).le
  have hc : ContinuousOn (g ∘ leftPoint n) (Set.uIcc 0 (width n)) := by
    rw [Set.uIcc_of_le hw]
    exact g_cont.comp (left_cont n).continuousOn fun _ hu => left_ge h (hu.2.trans (width_le n))
  have h₁ : IntervalIntegrable
      (fun u => crossTerm (halfX n) (leftPoint n u)*leftPoint n u) volume 0 (width n) :=
    ((hc.mul (prim_cont.comp (continuous_const.sub (left_cont n))).continuousOn).mul
      (left_cont n).continuousOn).intervalIntegrable
  have h₂ := ((interaction_cont n).intervalIntegrable (μ := volume) 0 (width n)).const_mul
    (halfX n)
  have h₃ : IntervalIntegrable (fun u => rate n * (|g (leftPoint n u)| * leftPoint n u))
      volume 0 (width n) :=
    (hc.abs.mul (left_cont n).continuousOn).intervalIntegrable.const_mul _
  have h₄ : IntervalIntegrable (fun _ => localError n) volume 0 (width n) :=
    intervalIntegrable_const
  rw [short_change,short_change,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub h₁ h₂]
  refine (intervalIntegral.abs_integral_le_integral_abs hw).trans ?_
  refine (intervalIntegral.integral_mono_on hw (h₁.sub h₂).abs (h₃.add h₄)
    (fun u hu => near_error h hu.1 hu.2)).trans ?_
  rw [intervalIntegral.integral_add h₃ h₄,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem cross_error {n : ℕ} (h : Active n) :
    |(∫ x in (1:ℝ)..halfX n, crossTerm (halfX n) x) -
      halfX n * (∫ u in (0:ℝ)..width n, interaction n u)| ≤
    (220*(allowance+2)+2) * (halfX n * budget n) := by
  have ha := halfX_pos n
  have hb := budget_pos n
  have h₁ := mul_le_mul_of_nonneg_left (mass_bound h) (rate_pos n).le
  rw [show rate n * (110 * T n * budget n) = 220*(allowance+2)*(halfX n*budget n) by
    rw [rate,← T_sq]; ring] at h₁
  have h₂ : width n * localError n ≤ 2 * (halfX n*budget n) := by
    have he := mul_le_mul_of_nonneg_right (width_small n) (mul_nonneg ha.le hb.le)
    unfold localError
    linarith [mul_pos ha hb]
  rw [← intervalIntegral.integral_add_adjacent_intervals (crossTerm_int _ _ (endpoint n))
    (crossTerm_int _ _ _),add_sub_assoc]
  refine (abs_add_le _ _).trans ((add_le_add (distant_integral h) (near_integral h)).trans ?_)
  rw [← add_assoc,← mul_add,intervalIntegral.integral_add_adjacent_intervals
    (g_int _ _).abs (g_int _ _).abs,add_mul]
  exact add_le_add h₁ h₂

end TLSJoin
