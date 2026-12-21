import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FunProp

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

open MeasureTheory Set

namespace Oeis.A060748

theorem class_number_kernel_le {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) / x + (∫ t : ℝ in Ioi x, Real.exp (-t) / t) ≤
      2 * (Real.exp (-x) / x) := by
  have hdom : IntegrableOn (fun t : ℝ => Real.exp (-t) / x) (Ioi x) :=
    (integrableOn_exp_neg_Ioi x).div_const x
  have hle (t : ℝ) (ht : t ∈ Ioi x) : Real.exp (-t) / t ≤ Real.exp (-t) / x :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le hx (le_of_lt ht)
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Ioi x) := by
    have hmeas : Measurable (fun t : ℝ => Real.exp (-t) / t) := by fun_prop
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := x))] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (hx.trans ht).le)]
    exact hle t ht
  have he := setIntegral_mono_on hint hdom measurableSet_Ioi hle
  rw [integral_div, integral_exp_neg_Ioi] at he
  rw [two_mul]
  exact add_le_add_right he _

end Oeis.A060748
