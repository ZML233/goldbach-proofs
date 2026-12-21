import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Bound
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp

namespace BoxUnsigned
open Filter

-- The estimate follows the exponential comparison in Char3UnsignedClosure05.
theorem decay {C r ε : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hε : 0 < ε) :
    ∃ κ₀ > 0, ∀ κ, 0 < κ → κ ≤ κ₀ →
      C / κ ^ 10 * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ Nat.floor (r / κ)) ≤ ε := by
  have h1 : Tendsto (fun x : ℝ => x ^ 10 * Real.exp (-x)) atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 10
  have h2 : Tendsto (fun x : ℝ => (C * 4 * (3 : ℝ) ^ 11 / r ^ 10) * (x ^ 10 * Real.exp (-x)))
      atTop (nhds 0) := by
    simpa only [mul_zero] using h1.const_mul (C * 4 * (3 : ℝ) ^ 11 / r ^ 10)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp h2).2 ε hε)
  let M' : ℝ := max M 1
  have hM'pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨r / M', div_pos hr hM'pos, fun κ hκ0 hκle => ?_⟩
  have hgeM : M ≤ r / κ := by
    have h1' : M' ≤ r / κ := (le_div_iff₀ hκ0).mpr (by
      have := (le_div_iff₀ hM'pos).mp hκle; linarith)
    exact (le_max_left M 1).trans h1'
  have hboundM := hM (r / κ) hgeM
  -- Show `1 / 4^⌊r/κ⌋ ≤ 4 * exp(-(r/κ))` via `exp 1 ≤ 3 < 4`.
  have hfour_inv : ((4 : ℝ) ^ Nat.floor (r / κ))⁻¹ ≤ 4 * Real.exp (-(r / κ)) := by
    have hlt : r / κ - 1 < (Nat.floor (r / κ) : ℝ) := by
      have := Nat.lt_floor_add_one (r / κ); linarith
    have hexp_le : Real.exp (r / κ) ≤ 4 * (4 : ℝ) ^ Nat.floor (r / κ) := by
      calc
        Real.exp (r / κ) = Real.exp 1 * Real.exp (r / κ - 1) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ 4 * Real.exp ((Nat.floor (r / κ) : ℕ) : ℝ) :=
            mul_le_mul (by linarith [Real.exp_one_lt_three])
              (Real.exp_le_exp.mpr hlt.le) (Real.exp_pos _).le (by norm_num)
        _ = 4 * (Real.exp 1) ^ Nat.floor (r / κ) := by
            rw [← Real.exp_nat_mul, mul_one]
        _ ≤ 4 * (4 : ℝ) ^ Nat.floor (r / κ) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_three]) _) (by norm_num)
    rw [Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
    linarith
  have hEq : (C * 4 * (3 : ℝ) ^ 11 / r ^ 10) * ((r / κ) ^ 10 * Real.exp (-(r / κ))) =
      C / κ ^ 10 * ((3 : ℝ) ^ 11 * (4 * Real.exp (-(r / κ)))) := by
    rw [div_pow]; field_simp [hr.ne', hκ0.ne']
  calc
    C / κ ^ 10 * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ Nat.floor (r / κ))
      = C / κ ^ 10 * ((3 : ℝ) ^ 11 * ((4 : ℝ) ^ Nat.floor (r / κ))⁻¹) := by ring
    _ ≤ C / κ ^ 10 * ((3 : ℝ) ^ 11 * (4 * Real.exp (-(r / κ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfour_inv (by positivity)) (by positivity)
    _ = (C * 4 * (3 : ℝ) ^ 11 / r ^ 10) * ((r / κ) ^ 10 * Real.exp (-(r / κ))) := hEq.symm
    _ ≤ ε := hboundM.le

private lemma four_pow_le_factorial (n : ℕ) : (4 : ℝ)^n ≤ 256 * (n.factorial : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases hs : n < 3
    · interval_cases n <;> norm_num [Nat.factorial]
    have hn : (4 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (show 4 ≤ n + 1 by omega)
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (256 * (n.factorial : ℝ)) * ((n : ℝ) + 1) :=
        mul_le_mul ih hn (by norm_num) (by positivity)
      _ = _ := by ring

lemma model_factorial_decay {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      (10 / κ) / ((⌊1 / (8 * κ)⌋₊).factorial : ℝ) * (8 * (2 / κ)^8) ≤ ε := by
  obtain ⟨k,hk,hdec⟩ := decay (C := 32) (r := 1/8) (by norm_num) (by norm_num) hε
  refine ⟨min k 1, lt_min hk zero_lt_one, ?_⟩
  intro κ hκ hκk
  obtain ⟨hκk,hκ1⟩ := le_min_iff.mp hκk
  let N := ⌊1 / (8 * κ)⌋₊
  have ht := hdec κ hκ hκk
  rw [div_div (1 : ℝ) 8 κ] at ht
  have hpow : κ * (4 : ℝ)^N ≤ 256 * (N.factorial : ℝ) :=
    (mul_le_of_le_one_left (by positivity) hκ1).trans (four_pow_le_factorial N)
  have hbound : (20480 : ℝ) * (κ * 4^N) ≤ (32 * 3^11) * (N.factorial : ℝ) := by
    linarith only [hpow, Nat.cast_nonneg (α := ℝ) N.factorial]
  refine le_trans ?_ ht
  change (10 / κ) / (N.factorial : ℝ) * (8 * (2 / κ)^8) ≤
    32 / κ^10 * ((3 : ℝ)^11 / 4^N)
  calc
    _ = 20480 / (κ^9 * (N.factorial : ℝ)) := by field_simp <;> ring
    _ ≤ (32 * (3 : ℝ)^11) / (κ^10 * 4^N) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      convert mul_le_mul_of_nonneg_left hbound (pow_nonneg hκ.le 9) using 1 <;> ring
    _ = _ := by rw [div_mul_div_comm]

end BoxUnsigned
