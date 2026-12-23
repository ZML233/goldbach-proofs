import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Polynomial
open scoped Interval

namespace SobolevForm

noncomputable def value (g h : ℝ) (p q : ℝ[X]) : ℝ :=
  (∫ x in (-1 : ℝ)..1, p.eval x * q.eval x) / 2 +
    g * (p.eval 1 * q.eval 1 + p.eval (-1) * q.eval (-1)) +
    h * (p.derivative.eval 1 * q.derivative.eval 1 +
      p.derivative.eval (-1) * q.derivative.eval (-1))

theorem add_right (g h : ℝ) (p q r : ℝ[X]) :
    value g h p (q + r) = value g h p q + value g h p r := by
  simp only [value, eval_add, derivative_add, mul_add]
  rw [intervalIntegral.integral_add
    (f := fun x => p.eval x * q.eval x) (g := fun x => p.eval x * r.eval x)
    ((p.continuous.mul q.continuous).intervalIntegrable (-1) 1)
    ((p.continuous.mul r.continuous).intervalIntegrable (-1) 1)]
  ring

theorem symm (g h : ℝ) (p q : ℝ[X]) :
    value g h p q = value g h q p := by
  simp only [value, mul_comm (p.eval _) _, mul_comm (p.derivative.eval _) _]

theorem add_left (g h : ℝ) (p q r : ℝ[X]) :
    value g h (p + q) r = value g h p r + value g h q r := by
  rw [symm g h (p + q), add_right, symm g h r p, symm g h r q]

theorem zero_right (g h : ℝ) (p : ℝ[X]) : value g h p 0 = 0 := by
  simp [value]

theorem sum_right {ι : Type*} (g h : ℝ) (p : ℝ[X]) (s : Finset ι) (q : ι → ℝ[X]) :
    value g h p (∑ i ∈ s, q i) = ∑ i ∈ s, value g h p (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_right]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_right, ih]

theorem low_degree (g h : ℝ) (p : ℝ[X]) (n : ℕ)
    (basis : ∀ i < n, ∀ a, value g h p (monomial i a) = 0) :
    ∀ q : ℝ[X], q.natDegree < n → value g h p q = 0 := by
  intro q hq
  conv_lhs => rw [q.as_sum_range]
  rw [sum_right, Finset.sum_eq_zero]
  intro i hi
  exact basis i ((Finset.mem_range.mp hi).trans_le hq) _

theorem monomial_value (g h u v : ℝ) (i j : ℕ) :
    value g h (monomial i u) (monomial j v) =
      u * v * (((1 - (-1 : ℝ) ^ (i + j + 1)) / (i + j + 1)) / 2 +
        g * (1 + (-1 : ℝ) ^ i * (-1 : ℝ) ^ j) +
        h * (i * j + (i * j) * (-1 : ℝ) ^ (i - 1) * (-1 : ℝ) ^ (j - 1))) := by
  have hfun (x : ℝ) : (monomial i u).eval x * (monomial j v).eval x =
      (u * v) * x ^ (i + j) := by
    simp only [eval_monomial, pow_add]
    ring
  have hint : (∫ x in (-1 : ℝ)..1, (monomial i u).eval x * (monomial j v).eval x) =
      (u * v) * ((1 - (-1 : ℝ) ^ (i+j+1)) / (i+j+1)) := by
    simp only [hfun]
    rw [intervalIntegral.integral_const_mul]
    have hpow := integral_pow (a := (-1 : ℝ)) (b := 1) (n := i+j)
    rw [hpow]
    simp
  rw [value, hint]
  simp only [derivative_monomial, eval_monomial, one_pow, mul_one]
  ring

end SobolevForm


open Polynomial

namespace SobolevOuter

noncomputable def p : ℝ[X] :=
  monomial 4 1 + monomial 2 (-(54/35)) + monomial 0 (87/175)

noncomputable def q : ℝ[X] :=
  monomial 5 1 + monomial 3 (-(9410/4977)) + monomial 1 (3375/3871)

private theorem p_coeff : p.coeff 4 = 1 := by
  norm_num [p, coeff_add, coeff_monomial_apply]

private theorem q_coeff : q.coeff 5 = 1 := by
  norm_num [q, coeff_add, coeff_monomial_apply]

private theorem p_degree_le : p.natDegree ≤ 4 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  simp [p, coeff_add, coeff_monomial_apply, show 4 ≠ i by omega,
    show 2 ≠ i by omega, coeff_C, show 0 ≠ i by omega, show i ≠ 0 by omega]

private theorem q_degree_le : q.natDegree ≤ 5 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  simp [q, coeff_add, coeff_monomial_apply, show 5 ≠ i by omega,
    show 3 ≠ i by omega, show 1 ≠ i by omega]

theorem p_monic : p.Monic := monic_of_natDegree_le_of_coeff_eq_one 4 p_degree_le p_coeff

theorem q_monic : q.Monic := monic_of_natDegree_le_of_coeff_eq_one 5 q_degree_le q_coeff

theorem p_degree : p.natDegree = 4 := natDegree_eq_of_le_of_coeff_ne_zero p_degree_le (by simp [p_coeff])

theorem q_degree : q.natDegree = 5 := natDegree_eq_of_le_of_coeff_ne_zero q_degree_le (by simp [q_coeff])

theorem p_orth : ∀ f : ℝ[X], f.natDegree < 4 → SobolevForm.value 2 (1/20) p f = 0 := by
  apply SobolevForm.low_degree
  intro i hi a
  simp only [p, SobolevForm.add_left, SobolevForm.monomial_value]
  interval_cases i <;> norm_num <;> ring

theorem q_orth : ∀ f : ℝ[X], f.natDegree < 5 → SobolevForm.value 2 (1/20) q f = 0 := by
  apply SobolevForm.low_degree
  intro i hi a
  simp only [q, SobolevForm.add_left, SobolevForm.monomial_value]
  interval_cases i <;> norm_num <;> ring

private noncomputable def Q (A B z : ℝ) : ℝ := z ^ 2 - A * z + B

private theorem Q_unique {A B s t : ℝ} (hA : A < 2) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hs0 : Q A B s = 0) (ht0 : Q A B t = 0) : s = t := by
  have hz : (s - t) * (s + t - A) = 0 := by
    unfold Q at hs0 ht0
    nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by linarith))

private theorem Q_locate (A B l u : ℝ) (hlu : l ≤ u)
    (hl : Q A B l < 0) (hu : 0 < Q A B u) :
    ∃ z, l < z ∧ z < u ∧ Q A B z = 0 := by
  have hcont : Continuous (Q A B) := by unfold Q; fun_prop
  obtain ⟨z, hz, hzero⟩ :=
    intermediate_value_Icc hlu hcont.continuousOn ⟨hl.le, hu.le⟩
  refine ⟨z, lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_, hzero⟩
  · intro he
    rw [← he] at hzero
    linarith
  · intro he
    rw [he] at hzero
    linarith

private theorem eval_p (x : ℝ) : p.eval x = Q (54/35) (87/175) (x^2) := by
  simp only [p, Q, eval_add, eval_monomial]
  ring

private theorem eval_q (x : ℝ) : q.eval x = x * Q (9410/4977) (3375/3871) (x^2) := by
  simp only [q, Q, eval_add, eval_monomial]
  ring

private theorem one_le_sq_of_one_le {x : ℝ} (hx : 1 ≤ x) : 1 ≤ x^2 := by
  nlinarith [sq_nonneg (x-1)]

private theorem sqrt_sq_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.sqrt (x^2) = x :=
  Real.sqrt_sq (by linarith)

theorem roots :
    let E := fun (f : ℝ[X]) (x : ℝ) => 1 ≤ x ∧ f.eval x = 0
    (∃! x, E p x) ∧ (∃! y, E q y) ∧ ∀ x y, E p x → E q y → x < y := by
  dsimp only
  obtain ⟨s, hs1, hs2, hs0⟩ := Q_locate (54/35) (87/175) 1 (109/100)
    (by norm_num) (by norm_num [Q]) (by norm_num [Q])
  obtain ⟨t, ht1, ht2, ht0⟩ := Q_locate (9410/4977) (3375/3871) (109/100) 2
    (by norm_num) (by norm_num [Q]) (by norm_num [Q])
  have ht : 1 ≤ t := by linarith
  have hs : 1 ≤ s := hs1.le
  have hs' : 0 ≤ s := by linarith
  have ht' : 0 ≤ t := by linarith
  have hp (x : ℝ) (hx : 1 ≤ x) (hx0 : p.eval x = 0) : x = Real.sqrt s := by
    rw [eval_p] at hx0
    have he := Q_unique (by norm_num) (one_le_sq_of_one_le hx) hs hx0 hs0
    rw [← he, sqrt_sq_of_one_le hx]
  have hq (x : ℝ) (hx : 1 ≤ x) (hx0 : q.eval x = 0) : x = Real.sqrt t := by
    rw [eval_q] at hx0
    have he := Q_unique (by norm_num) (one_le_sq_of_one_le hx) ht
      ((mul_eq_zero.mp hx0).resolve_left (by linarith)) ht0
    rw [← he, sqrt_sq_of_one_le hx]
  refine ⟨⟨Real.sqrt s, ⟨Real.one_le_sqrt.2 hs, ?_⟩, fun x hx => hp x hx.1 hx.2⟩,
    ⟨Real.sqrt t, ⟨Real.one_le_sqrt.2 ht, ?_⟩, fun y hy => hq y hy.1 hy.2⟩, ?_⟩
  · rw [eval_p, Real.sq_sqrt hs', hs0]
  · rw [eval_q, Real.sq_sqrt ht', ht0, mul_zero]
  · intro x y hx hy
    rw [hp x hx.1 hx.2, hq y hy.1 hy.2]
    exact Real.sqrt_lt_sqrt hs' (hs2.trans ht1)

end SobolevOuter

theorem Conjectures.CenterManuscripts.SobolevOuterReversal : (by
  classical
  exact let O := fun (g h : ℝ) (n : ℕ) (p : Polynomial ℝ) => p.Monic ∧ p.natDegree = n ∧ ∀ q : Polynomial ℝ, q.natDegree < n → (∫ x in (-1 : ℝ)..1, p.eval x * q.eval x) / 2 + g * (p.eval 1 * q.eval 1 + p.eval (-1) * q.eval (-1)) + h * ((Polynomial.derivative p).eval 1 * (Polynomial.derivative q).eval 1 + (Polynomial.derivative p).eval (-1) * (Polynomial.derivative q).eval (-1)) = 0; let E := fun (p : Polynomial ℝ) (x : ℝ) => 1 ≤ x ∧ p.eval x = 0; ∃ p q, O 2 (1/20) 4 p ∧ O 2 (1/20) 5 q ∧ (∃! x, E p x) ∧ (∃! y, E q y) ∧ ∀ x y, E p x → E q y → x < y) := by
  dsimp only
  exact ⟨SobolevOuter.p, SobolevOuter.q, ⟨SobolevOuter.p_monic, SobolevOuter.p_degree, SobolevOuter.p_orth⟩,
    ⟨SobolevOuter.q_monic, SobolevOuter.q_degree, SobolevOuter.q_orth⟩, SobolevOuter.roots⟩
