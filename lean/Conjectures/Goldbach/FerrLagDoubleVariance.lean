import Mathlib

theorem Conjectures.Goldbach.FerrLagDoubleVariance : (by
  classical
  exact ∀ n : ℕ, 4 ≤ n → Even n →
    let w := fun p : ℕ => if p.Prime then Real.log (p:ℝ) else 0
    let R := fun a : ℕ => ∑ p ∈ Finset.range (a+1), w p * w (a-p)
    let L := Nat.log 2 n / 20
    let D := (((Finset.Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, (2:ℕ)^j)).filter (fun d => d < n)
    let Y := fun d => R (n-d) - R n
    (D.card:ℝ) * (∑ d ∈ D, Y d ^ 2) = (∑ d ∈ D, Y d)^2 + (∑ d ∈ D, ∑ e ∈ D, (Y d - Y e)^2) / 2) := by
  classical
  intro n hn he w R L D Y
  have aux (S : Finset ℕ) (f : ℕ → ℝ) :
      (∑ d ∈ S, ∑ e ∈ S, (f d - f e)^2) =
      2 * (S.card:ℝ) * (∑ d ∈ S, f d^2) - 2 * (∑ d ∈ S, f d)^2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [aux]
  ring
