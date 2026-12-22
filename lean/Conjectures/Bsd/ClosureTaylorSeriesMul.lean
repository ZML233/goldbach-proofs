import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp

theorem Conjectures.Bsd.ClosureTaylorSeriesMul : (by classical exact ∀ {x : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x), PowerSeries.mk (fun n => iteratedDeriv n (f * g) x / n.factorial) = PowerSeries.mk (fun n => iteratedDeriv n f x / n.factorial) * PowerSeries.mk (fun n => iteratedDeriv n g x / n.factorial)) := by
  intro x f g hf hg
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mk, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have h : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [PowerSeries.coeff_mk, Nat.cast_choose ℂ h]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hi' : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hj : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  field_simp
