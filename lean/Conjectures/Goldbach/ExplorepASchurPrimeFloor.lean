import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma cauchy_moment_bound (C : Finset ℕ) (w x : ℕ → ℝ) (hw : ∀ m ∈ C, 0 ≤ w m) :
    (∑ m ∈ C, w m * x m) ^ 2 ≤ (∑ m ∈ C, w m) * (∑ m ∈ C, w m * (x m) ^ 2) := by
  have hnonneg : 0 ≤ ∑ m ∈ C, ∑ n ∈ C, w m * w n * (x m - x n) ^ 2 := by
    refine Finset.sum_nonneg fun m hm => Finset.sum_nonneg fun n hn => ?_
    exact mul_nonneg (mul_nonneg (hw m hm) (hw n hn)) (sq_nonneg _)
  have hid : ∑ m ∈ C, ∑ n ∈ C, w m * w n * (x m - x n) ^ 2
      = 2 * ((∑ m ∈ C, w m) * (∑ m ∈ C, w m * (x m) ^ 2) - (∑ m ∈ C, w m * x m) ^ 2) := by
    have hexp : ∀ m n : ℕ, w m * w n * (x m - x n) ^ 2
        = (w m * (x m) ^ 2) * w n + w m * (w n * (x n) ^ 2)
          - 2 * ((w m * x m) * (w n * x n)) := by
      intro m n
      ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

private lemma x_eq_one_of_prime {m : ℕ} (hm : m.Prime) :
    Real.log (m.minFac : ℝ) / Real.log (m : ℝ) = 1 := by
  rw [hm.minFac_eq]
  have h1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm.one_lt
  exact div_self (ne_of_gt (Real.log_pos h1))

private lemma one_sub_two_x_nonneg_of_mul_primes {m a b : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hm : m = a * b) :
    0 ≤ 1 - 2 * (Real.log (m.minFac : ℝ) / Real.log (m : ℝ)) := by
  have hm_ge : 4 ≤ m := by
    rw [hm]
    exact Nat.mul_le_mul ha.two_le hb.two_le
  have hm_ne_one : m ≠ 1 := by omega
  have hmf_prime : m.minFac.Prime := Nat.minFac_prime hm_ne_one
  have hle_a : m.minFac ≤ a := Nat.minFac_le_of_dvd ha.two_le (hm ▸ dvd_mul_right a b)
  have hle_b : m.minFac ≤ b := Nat.minFac_le_of_dvd hb.two_le (hm ▸ dvd_mul_left b a)
  have hsq : m.minFac ^ 2 ≤ m := calc
    m.minFac ^ 2 = m.minFac * m.minFac := sq _
    _ ≤ a * b := Nat.mul_le_mul hle_a hle_b
    _ = m := hm.symm
  have hmf_pos : (0 : ℝ) < (m.minFac : ℝ) := by exact_mod_cast hmf_prime.pos
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hlog_le : Real.log ((m.minFac : ℝ) ^ 2) ≤ Real.log (m : ℝ) :=
    Real.log_le_log (sq_pos_of_pos hmf_pos) (by exact_mod_cast hsq)
  rw [Real.log_pow] at hlog_le
  have hlog_le' : 2 * Real.log (m.minFac : ℝ) ≤ Real.log (m : ℝ) := by
    simpa using hlog_le
  have hdiv : Real.log (m.minFac : ℝ) / Real.log (m : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hlog_pos]
    linarith
  linarith

private lemma algebra_schur_floor (D0 D1 D2 b : ℝ)
    (h : (D1 + b) ^ 2 ≤ (D0 + b) * (D2 + b)) :
    D1 ^ 2 - D0 * D2 ≤ b * (D0 - 2 * D1 + D2) := by
  have hid : (D0 + b) * (D2 + b) - (D1 + b) ^ 2 = b * (D0 - 2 * D1 + D2) - (D1 ^ 2 - D0 * D2) := by
    ring
  linarith

theorem Conjectures.Goldbach.ExplorepASchurPrimeFloor : (by
  classical
  exact
    ∀ N : ℕ, 8 ≤ N → Even N →
    let A := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N ∧ (N-m).Prime ∧ (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
    let x := fun m : ℕ => Real.log (m.minFac : ℝ) / Real.log (m : ℝ)
    let B := A.filter (fun m => m.Prime)
    let D := fun k : ℕ => ∑ m ∈ A, (1-2*x m)*(x m)^k
    let V := D 0 - 2*D 1 + D 2
    0 < V → (D 1)^2 - D 0 * D 2 ≤ (B.card : ℝ) * V) := by
  classical
  intro N _hN _hEven A x B D V _hV
  set C := A.filter (fun m => ¬ m.Prime)
  have hD : ∀ k : ℕ, D k + (B.card : ℝ) = ∑ m ∈ C, (1 - 2 * x m) * (x m) ^ k := by
    intro k
    have hsplit : ∑ m ∈ B, (1 - 2 * x m) * (x m) ^ k + ∑ m ∈ C, (1 - 2 * x m) * (x m) ^ k = D k :=
      Finset.sum_filter_add_sum_filter_not A (fun m => m.Prime) (fun m => (1 - 2 * x m) * (x m) ^ k)
    have hB : ∑ m ∈ B, (1 - 2 * x m) * (x m) ^ k = -(B.card : ℝ) := by
      have hterm : ∀ m ∈ B, (1 - 2 * x m) * (x m) ^ k = -1 := by
        intro m hm
        have hmp : m.Prime := (Finset.mem_filter.mp hm).2
        have hxm : x m = 1 := x_eq_one_of_prime hmp
        rw [hxm]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      ring
    linarith
  have hw : ∀ m ∈ C, 0 ≤ 1 - 2 * x m := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmA, hnotp⟩
    rcases (Finset.mem_filter.mp hmA).2 with ⟨_, _, _, _, hpm | ⟨a, b, ha, hb, hab⟩⟩
    · exact absurd hpm hnotp
    · exact one_sub_two_x_nonneg_of_mul_primes ha hb hab
  have hcs := cauchy_moment_bound C (fun m => 1 - 2 * x m) x hw
  have h0 : D 0 + (B.card : ℝ) = ∑ m ∈ C, (1 - 2 * x m) := by
    simpa using hD 0
  have h1 : D 1 + (B.card : ℝ) = ∑ m ∈ C, (1 - 2 * x m) * x m := by
    simpa using hD 1
  have h2 : D 2 + (B.card : ℝ) = ∑ m ∈ C, (1 - 2 * x m) * (x m) ^ 2 := by
    simpa using hD 2
  rw [← h0, ← h1, ← h2] at hcs
  exact algebra_schur_floor (D 0) (D 1) (D 2) (B.card : ℝ) hcs
