import Mathlib

theorem Conjectures.Goldbach.FerrLagResidueBudget : (by
  classical
  exact ∀ n : ℕ, 4 ≤ n → Even n →
    let w := fun p : ℕ => if p.Prime then Real.log (p:ℝ) else 0
    let R := fun a : ℕ => ∑ p ∈ Finset.range (a+1), w p * w (a-p)
    let L := Nat.log 2 n / 20
    let D := (((Finset.Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, (2:ℕ)^j)).filter (fun d => d < n)
    ∀ (c : ℝ), 0 < c → R n = 0 → c * (n:ℝ) * (L:ℝ)^5 ≤ ∑ d ∈ D, R (n-d) →
    ∃ r ∈ Finset.range 3, c * (n:ℝ) * (L:ℝ)^5 ≤ 3 * ∑ d ∈ D.filter (fun d => d % 3 = r), (R (n-d) - R n)) := by
  classical
  intro n hn he w R L D c hc hz h
  simp only [hz, sub_zero]
  by_contra! bad
  have eq : (∑ r ∈ Finset.range 3, ∑ d ∈ D.filter (fun d => d % 3 = r), R (n-d)) =
      ∑ d ∈ D, R (n-d) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => by simp [Nat.mod_lt d (by decide : 0 < 3)]
  have lt := Finset.sum_lt_sum_of_nonempty (show (Finset.range 3).Nonempty by decide) bad
  rw [← Finset.mul_sum, eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at lt
  norm_num at lt
  linarith
