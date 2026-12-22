import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
open Finset
theorem Conjectures.Bsd.ClosureSmallpolyMass : (by classical exact ∀ {P : Nat.Primes → Prop}, (∀ᶠ q in Filter.cofinite, P q) → ∀ (L : ℕ), ∃ S : Finset Nat.Primes, (∀ q ∈ S, P q) ∧ (∑ q ∈ S, Real.log (q.val : ℝ) / (q.val : ℝ)) ∈ Set.Icc ((L : ℝ) ^ 2) (((L : ℝ) ^ 2) + 1)) := by
  classical
  intro P hP L
  let w := fun q : Nat.Primes => Real.log (q.val : ℝ) / (q.val : ℝ)
  have hp (q : Nat.Primes) : (2:ℝ) ≤ q.val := by exact_mod_cast q.property.two_le
  have hpos (q : Nat.Primes) : 0 < (q.val : ℝ) := by exact_mod_cast q.property.pos
  by_contra h
  have bound (s : Finset Nat.Primes) (hs : ∀ q ∈ s, P q) : (∑ q ∈ s, w q) ≤ (L:ℝ)^2 := by
    induction s using Finset.induction_on with
    | empty => simpa using sq_nonneg (L:ℝ)
    | @insert q s hq ih =>
      specialize ih (fun p hmem => hs p (mem_insert_of_mem hmem))
      by_contra! hn
      apply h
      refine ⟨insert q s, hs, hn.le, ?_⟩
      change (∑ p ∈ insert q s, w p) ≤ _
      rw [sum_insert hq]
      have hw : w q ≤ 1 := (div_le_one (hpos q)).mpr
        ((Real.log_le_sub_one_of_pos (hpos q)).trans (sub_le_self _ zero_le_one))
      linarith
  have ha : Summable (fun q => if P q then w q else 0) := by
    apply summable_of_sum_le (c := (L:ℝ)^2)
    · intro q
      change 0 ≤ if P q then w q else 0
      split
      · exact div_nonneg (Real.log_nonneg (one_le_two.trans (hp q))) (hpos q).le
      · exact le_rfl
    · intro s
      rw [← sum_filter]
      exact bound _ (fun q hq => (mem_filter.mp hq).2)
  have hb : Summable w := ha.congr_cofinite (hP.mono fun q hq => if_pos hq)
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  apply Nat.Primes.not_summable_one_div
  refine Summable.of_nonneg_of_le (fun q => div_nonneg zero_le_one (hpos q).le) ?_
    (hb.div_const (Real.log 2))
  intro q
  change 1 / (q.val : ℝ) ≤ w q / Real.log 2
  rw [le_div_iff₀ h2, div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (hp q)) (hpos q).le
