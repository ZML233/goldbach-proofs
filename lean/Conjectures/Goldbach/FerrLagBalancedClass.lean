import Conjectures.Goldbach.FerrLagBalancedClass.CutConclusion
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RFullRange

theorem Conjectures.Goldbach.FerrLagBalancedClass : (by
  classical
  exact ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Even n →
    let w := fun p : ℕ => if p.Prime then Real.log (p:ℝ) else 0
    let R := fun a : ℕ => ∑ p ∈ Finset.range (a+1), w p * w (a-p)
    let L := Nat.log 2 n / 20
    let D := (((Finset.Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, (2:ℕ)^j)).filter (fun d => d < n)
    ∀ r ∈ Finset.range 3, r ≠ n % 3 → c * (n:ℝ) * (L:ℝ)^5 ≤ ∑ d ∈ D.filter (fun d => d % 3 = r), R (n-d)) := by
  exact LagBalanced.from_ordered (LagBalanced.Pivot.conclude GBLin.Alias.k11)
