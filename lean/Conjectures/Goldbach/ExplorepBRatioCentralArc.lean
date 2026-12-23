import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.ExplorepBRatioCentralArc : (by
  classical
  exact ∀ N : ℕ, 4 ≤ N → Even N →
    let S := ((Finset.range N) ×ˢ (Finset.range N)).filter (fun a => a.1.Prime ∧ a.2.Prime ∧ a.1 ≤ a.2 ∧ a.1 * a.2 < N ∧ (N - a.1 * a.2).Prime)
    let x : ℕ × ℕ → ℝ := fun a => Real.pi * (1 - |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ))
    let K : ℕ → ℝ → ℝ := fun h t => (∑ j ∈ Finset.range h, Real.cos ((j : ℝ)*t))^2 + (∑ j ∈ Finset.range h, Real.sin ((j : ℝ)*t))^2
    ∀ h : ℕ, 0 < h →
      let A := S.filter (fun a => (h : ℝ) * x a ≤ 1)
      (A.card : ℝ) * (h : ℝ)^2 ≤ 4 * ∑ a ∈ S, K h (x a)) := by
  classical
  dsimp only
  intro N hN4 _hEven h _hh
  set S : Finset (ℕ × ℕ) :=
    ((Finset.range N) ×ˢ (Finset.range N)).filter
      (fun a => a.1.Prime ∧ a.2.Prime ∧ a.1 ≤ a.2 ∧ a.1 * a.2 < N ∧ (N - a.1 * a.2).Prime)
  let x : ℕ × ℕ → ℝ := fun a =>
    Real.pi * (1 - |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ))
  let K : ℕ → ℝ → ℝ := fun h t =>
    (∑ j ∈ Finset.range h, Real.cos ((j : ℝ) * t)) ^ 2 +
    (∑ j ∈ Finset.range h, Real.sin ((j : ℝ) * t)) ^ 2
  set A : Finset (ℕ × ℕ) := S.filter (fun a => (h : ℝ) * x a ≤ 1)
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hx_nonneg : ∀ a ∈ S, 0 ≤ x a := by
    intro a ha
    have hf := (Finset.mem_filter.mp ha).2
    have hqP : a.1.Prime := hf.1
    have hrP : a.2.Prime := hf.2.1
    have hqr : a.1 ≤ a.2 := hf.2.2.1
    have hprod : a.1 * a.2 < N := hf.2.2.2.1
    have hq_pos : (0 : ℝ) < (a.1 : ℝ) := by exact_mod_cast hqP.pos
    have hr_pos : (0 : ℝ) < (a.2 : ℝ) := by exact_mod_cast hrP.pos
    have hlogq_pos : 0 < Real.log (a.1 : ℝ) :=
      Real.log_pos (by exact_mod_cast hqP.one_lt)
    have hlog_le : Real.log (a.1 : ℝ) ≤ Real.log (a.2 : ℝ) :=
      Real.log_le_log hq_pos (by exact_mod_cast hqr)
    have hr_lt_N : a.2 < N := by
      have : 1 * a.2 < N :=
        lt_of_le_of_lt (Nat.mul_le_mul_right a.2 hqP.pos) hprod
      omega
    have hlogr_lt : Real.log (a.2 : ℝ) < Real.log (N : ℝ) :=
      Real.log_lt_log hr_pos (by exact_mod_cast hr_lt_N)
    have habs_eq : |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| =
        Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ) :=
      abs_of_nonneg (sub_nonneg.mpr hlog_le)
    have hdiv_lt : |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ) < 1 := by
      rw [habs_eq, div_lt_one hlogN_pos]
      linarith
    exact mul_nonneg Real.pi_pos.le (by linarith)
  have hpointwise : ∀ a ∈ A, (h : ℝ) ^ 2 ≤ 4 * K h (x a) := by
    intro a ha
    have haS : a ∈ S := (Finset.mem_filter.mp ha).1
    have hax : (h : ℝ) * x a ≤ 1 := (Finset.mem_filter.mp ha).2
    have hx_nn : 0 ≤ x a := hx_nonneg a haS
    have hcos_sum : (h : ℝ) / 2 ≤ ∑ j ∈ Finset.range h, Real.cos ((j : ℝ) * x a) := by
      have h1 : ∑ j ∈ Finset.range h, (1 / 2 : ℝ) ≤
          ∑ j ∈ Finset.range h, Real.cos ((j : ℝ) * x a) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_le : (j : ℝ) ≤ (h : ℝ) := by
          exact_mod_cast (Finset.mem_range.mp hj).le
        have hu_nn : 0 ≤ (j : ℝ) * x a := mul_nonneg (Nat.cast_nonneg j) hx_nn
        have hu_le : (j : ℝ) * x a ≤ 1 :=
          le_trans (mul_le_mul_of_nonneg_right hj_le hx_nn) hax
        have hsq_le : ((j : ℝ) * x a) ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ hu_nn hu_le 2
          linarith
        have hlb : 1 - ((j : ℝ) * x a) ^ 2 / 2 ≤ Real.cos ((j : ℝ) * x a) :=
          Real.one_sub_sq_div_two_le_cos
        linarith
      simpa [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv] using h1
    have hsq : ((h : ℝ) / 2) ^ 2 ≤
        (∑ j ∈ Finset.range h, Real.cos ((j : ℝ) * x a)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcos_sum 2
    have hsin_nn : 0 ≤ (∑ j ∈ Finset.range h, Real.sin ((j : ℝ) * x a)) ^ 2 :=
      sq_nonneg _
    dsimp [K]
    linarith
  have hsum_A : (A.card : ℝ) * (h : ℝ) ^ 2 ≤ 4 * ∑ a ∈ A, K h (x a) := by
    calc (A.card : ℝ) * (h : ℝ) ^ 2
        = ∑ _a ∈ A, (h : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ A, 4 * K h (x a) := Finset.sum_le_sum hpointwise
      _ = 4 * ∑ a ∈ A, K h (x a) := by rw [← Finset.mul_sum]
  have hsub : ∑ a ∈ A, K h (x a) ≤ ∑ a ∈ S, K h (x a) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
      dsimp [K]
      positivity
  linarith
