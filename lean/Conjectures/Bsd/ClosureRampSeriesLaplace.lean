import Mathlib
import Conjectures.Bsd.ClosureLaplaceTsum
open MeasureTheory
namespace Ramps

lemma bound (a y x : ℝ) : |a*max (x-y) 0| ≤ (|a| * Real.exp (-y))*Real.exp x := by
  rw [abs_mul, abs_of_nonneg (le_max_right (x-y) 0), mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [show -y+x = x-y by ring]
  exact max_le (by linarith [Real.add_one_le_exp (x-y)]) (Real.exp_pos _).le

lemma lap (a y s : ℝ) (hy : 0 ≤ y) (hs : 1 < s) :
    (∫ x in Set.Ioi (0:ℝ), a*max (x-y) 0 * Real.exp (-s*x)) =
      a*Real.exp (-s*y) / s^2 := by
  let g := (Set.Ioi (0:ℝ)).indicator (fun x => x * Real.exp (-(s*x)))
  have he : (∫ x, g x) = 1 / s^2 := by
    unfold g
    rw [integral_indicator measurableSet_Ioi]
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (show (0:ℝ) < 2 by norm_num) (show 0 < s by linarith)
    norm_num [Real.Gamma_nat_eq_factorial,Real.Gamma_add_one] at h
    simpa [one_div] using h
  have eq (x) : (Set.Ioi (0:ℝ)).indicator (fun t => a * max (t-y) 0 * Real.exp (-s*t)) x =
      a*Real.exp (-s*y) * g (x-y) := by
    by_cases h : 0 < x-y
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (show 0 < x by linarith)),max_eq_left h.le]
      unfold g
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h)]
      rw [show -s*x = -s*y + -(s*(x-y)) by ring,Real.exp_add]; ring
    unfold g
    rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp h),mul_zero]
    simp [Set.indicator,max_eq_right (le_of_not_gt h)]
  rw [← integral_indicator measurableSet_Ioi]
  simp_rw [eq]
  rw [integral_const_mul,integral_sub_right_eq_self,he]
  ring

end Ramps

theorem Conjectures.Bsd.ClosureRampSeriesLaplace : (by
  classical
  exact
    ∀ {ι : Type*} [Countable ι] (a y : ι → ℝ),
      (∀ i, 0 ≤ y i) → Summable (fun i => |a i| * Real.exp (-y i)) →
      ∀ s : ℝ, 1 < s →
        let T : ℝ → ℝ := fun x => ∑' i, a i * max (x - y i) 0
        Continuous T ∧
        MeasureTheory.IntegrableOn (fun x => T x * Real.exp (-s * x)) (Set.Ioi 0) ∧
        (∫ x in Set.Ioi (0 : ℝ), T x * Real.exp (-s * x)) =
          (∑' i, a i * Real.exp (-s * y i)) / s ^ 2) := by
  intro ι _ a y hy ha s hs T
  have hsum : Summable fun i => a i * Real.exp (-s*y i) := by
    refine Summable.of_norm_bounded ha fun i => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hy i])) (abs_nonneg _)
  apply Conjectures.Bsd.ClosureLaplaceTsum hs
    (fun i x => a i * max (x-y i) 0) _ _ _ ha _ hsum.hasSum
  · intro i
    refine ⟨by fun_prop,?_,Ramps.lap _ _ _ (hy i) hs⟩
    apply Integrable.mono' ((integrableOn_exp_mul_Ioi
      (show 1-s < 0 by linarith) 0).integrable.const_mul (|a i| * Real.exp (-y i)))
      (Continuous.aestronglyMeasurable (by fun_prop))
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    have h := mul_le_mul_of_nonneg_right (Ramps.bound (a i) (y i) x) (Real.exp_pos (-s*x)).le
    rw [mul_assoc (|a i| * _),← Real.exp_add,show x + -s*x = (1-s)*x by ring] at h
    exact h
  · intro i x
    exact (Ramps.bound _ _ _).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (le_abs_self _)) (by positivity))
