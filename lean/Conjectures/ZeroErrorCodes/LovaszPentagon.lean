import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

namespace PentagonPacking

-- A common first coordinate and the five cyclic shifts of one row.
private def row (a b c : ℝ) : Fin 5 → Fin 6 → ℝ :=
  ![![1, a, b, c, c, b],
    ![1, b, a, b, c, c],
    ![1, c, b, a, b, c],
    ![1, c, c, b, a, b],
    ![1, b, c, c, b, a]]

private def near (i j : Fin 5) : Prop :=
  i = j ∨ (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val

private lemma diagonal (a b c : ℝ) (i : Fin 5) :
    ∑ j, row a b c i j * row a b c i j = 1 + a^2 + 2*b^2 + 2*c^2 := by
  fin_cases i <;> simp [row, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 1200000 in
private lemma separated (a b c : ℝ) (i j : Fin 5) (h : ¬ near i j) :
    ∑ l, row a b c i l * row a b c j l = 1 + 2*a*c + b^2 + 2*b*c := by
  unfold near at h
  fin_cases i <;> fin_cases j <;> first
    | exact (h (by decide)).elim
    | (simp [row, Fin.sum_univ_succ]; ring)

private lemma representation :
    ∃ v : Fin 5 → Fin 6 → ℝ, (∀ i, v i 0 = 1) ∧
      (∀ i, ∑ j, v i j * v i j = Real.sqrt 5) ∧
      ∀ i j, ¬ near i j → ∑ l, v i l * v j l = 0 := by
  let s := Real.sqrt 5
  let r := Real.sqrt ((s - 1) / 40)
  have hs : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 ≤ s := by nlinarith [show 0 ≤ s from Real.sqrt_nonneg _]
  have hr : r ^ 2 = (s - 1) / 40 := Real.sq_sqrt (by linarith)
  refine ⟨row (4*r) ((s-1)*r) ((-s-1)*r), ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> rfl
  · intro i
    rw [diagonal]
    change 1 + (4*r)^2 + 2*((s-1)*r)^2 + 2*((-s-1)*r)^2 = s
    linear_combination 4 * r^2 * hs + 40 * hr
  · intro i j hij
    rw [separated _ _ _ i j hij]
    linear_combination (-r^2 - 1/4) * hs - 10 * (s+1) * hr

-- Expanding the square and exchanging finite sums gives the total energy.
private lemma energy {X J : Type} [Fintype J] (S : Finset X) (u : X → J → ℝ)
    (d : ℝ) (diag : ∀ x ∈ S, ∑ j, u x j * u x j = d)
    (orth : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∑ j, u x j * u y j = 0) :
    ∑ j, (∑ x ∈ S, u x j)^2 = (S.card : ℝ) * d := by
  classical
  calc
    _ = ∑ j, ∑ x ∈ S, ∑ y ∈ S, u x j * u y j := by
      simp only [sq, sum_mul]
      simp only [mul_sum]
    _ = ∑ x ∈ S, ∑ j, ∑ y ∈ S, u x j * u y j := sum_comm
    _ = ∑ _x ∈ S, d := by
      refine sum_congr rfl fun x hx => ?_
      rw [sum_comm, sum_eq_single_of_mem x hx]
      · exact diag x hx
      · exact fun y hy hyx => orth x hx y hy (Ne.symm hyx)
    _ = _ := by simp

private lemma word_dot {k : ℕ} (v : Fin 5 → Fin 6 → ℝ) (x y : Fin k → Fin 5) :
    (∑ w : Fin k → Fin 6, (∏ i, v (x i) (w i)) * (∏ i, v (y i) (w i))) =
      ∏ i, ∑ j, v (x i) j * v (y i) j := by
  rw [Fintype.prod_sum (fun (i : Fin k) (j : Fin 6) => v (x i) j * v (y i) j)]
  simp only [prod_mul_distrib]

end PentagonPacking

open PentagonPacking

theorem Conjectures.ZeroErrorCodes.LovaszPentagon : (by
  classical
  exact
    let near : (m : ℕ) → Fin m → Fin m → Prop :=
      fun m s t => s = t ∨ (s.val + 1) % m = t.val ∨ (t.val + 1) % m = s.val
    let Indep : (m k : ℕ) → Finset (Fin k → Fin m) → Prop :=
      fun m k S => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i : Fin k, ¬ near m (x i) (y i)
    ∀ (k : ℕ) (S : Finset (Fin k → Fin 5)), Indep 5 k S → S.card ^ 2 ≤ 5 ^ k) := by
  classical
  intro _near _indep k S hS
  obtain ⟨v, v0, vd, vo⟩ := representation
  let u (x : Fin k → Fin 5) (w : Fin k → Fin 6) := ∏ i, v (x i) (w i)
  have diag : ∀ x ∈ S, ∑ w, u x w * u x w = (Real.sqrt 5)^k := by
    intro x _
    unfold u
    rw [word_dot]
    simp [vd]
  have orth : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∑ w, u x w * u y w = 0 := by
    intro x hx y hy hxy
    obtain ⟨i, hi⟩ := hS x hx y hy hxy
    unfold u
    rw [word_dot]
    exact prod_eq_zero (mem_univ i) (vo (x i) (y i) hi)
  have hsq : (S.card : ℝ)^2 ≤ S.card * (Real.sqrt 5)^k := by
    rw [← energy S u _ diag orth]
    have h := single_le_sum (s := univ)
      (f := fun w => (∑ x ∈ S, u x w)^2)
      (fun w _ => sq_nonneg _) (mem_univ (fun _ : Fin k => (0 : Fin 6)))
    simpa [u, v0] using h
  have hc : (S.card : ℝ) ≤ (Real.sqrt 5)^k := by
    by_cases h : S.card = 0
    · rw [h, Nat.cast_zero]
      positivity
    rw [sq] at hsq
    exact le_of_mul_le_mul_left hsq (by exact_mod_cast Nat.pos_of_ne_zero h)
  have result := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ S.card) hc 2
  rw [← pow_mul, mul_comm k, pow_mul, Real.sq_sqrt (by norm_num)] at result
  exact_mod_cast result
