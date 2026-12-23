import Conjectures.TriangleLogSaving.Fb05.DivisorMean
import Conjectures.TriangleLogSaving.Fb05.Bounded
import Conjectures.TriangleLogSaving.Fb05.Choose
import Conjectures.TriangleLogSaving.Fb05.Errors
import Conjectures.TriangleLogSaving.Fb05.Finish
import Conjectures.TriangleLogSaving.Fb05.Normal
import Conjectures.TriangleLogSaving.Fb05.RoughAnalytic
import Conjectures.TriangleLogSaving.Fb05.RoughGap
import Conjectures.TriangleLogSaving.Fb05.Tilt

/-!
Odd integers in the reflected window receive a probability proportional
to an Euler product times a Liouville perturbation. Two adjacent prime
bands have the same limiting reciprocal mass. The opposite coefficients
on these bands leave ordinary and signed divisor statistics essentially
unchanged, but they alter the ratio of marked rough integers by a fixed
positive amount.

The analytic estimates use our PF17 and FB13 results and their verified
Siegel-Walfisz and bilinear inputs. A hyperbola splitting argument gives
the necessary logarithmic savings for Liouville sums. A fourth moment
rounding argument produces one sequence of sets valid for all log powers.
-/

theorem Conjectures.TriangleLogSaving.Fb05 : (open scoped Classical in
let win := fun n : ℕ => (Finset.range n).filter fun q => n < 2*q ∧ 4*q ≤ 3*n
let rough := fun n x : ℕ =>
 ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
let hit := fun n q : ℕ => ∃ p ∈ Finset.Icc 2 n,
 Nat.Prime p ∧ n < p^3 ∧ p^5 ≤ n^2 ∧ p ∣ n-q
let scale := fun n : ℕ => (n:ℝ)/(Real.log n)^2
let keep := fun (n : ℕ) (S : Finset ℕ) => S.filter fun q => rough n (n-q)
let r := fun n S => ((keep n S).card:ℝ)
let hits := fun n S => (keep n S).filter (hit n)
let margin := fun n S => r n S - 4*((hits n S).card:ℝ)
let liou := fun t : ℕ => (-1:ℝ)^t.primeFactorsList.length
let signed := fun (n d : ℕ) (S : Finset ℕ) =>
 ∑ q ∈ S.filter (fun q => d ∣ n-q), liou ((n-q)/d)
let main := fun n : ℕ => ∫ t in ((n:ℝ)/2)..(3*(n:ℝ)/4), 1/Real.log t
let err := fun (n d : ℕ) (S : Finset ℕ) =>
 |((S.filter fun q => d ∣ n-q).card:ℝ) - main n / (Nat.totient d:ℝ)|
∃ c : ℝ, 0 < c ∧ ∃ Q : ℕ → Finset ℕ,
 ∀ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 11 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
 let n : ℕ := 2^k
 let S := Q k
 (∀ q ∈ S, q ∈ win n ∧ Odd q) ∧ c*scale n ≤ r n S ∧ margin n S ≤ -(c*r n S) ∧
 (∀ d ∈ Finset.Icc 1 n, Odd d → d^2 ≤ n →
    err n d S ≤ C*n/((d:ℝ)*(Real.log n)^K)) ∧
 (∀ d ∈ Finset.Icc 1 n, Odd d → d^3 ≤ n →
    |signed n d S| ≤ C*n/((d:ℝ)*(Real.log n)^K))) := by
  exact Band.fb05_of_ready (Band.ready
    (Band.choose_sets (Band.bounded Band.normal Band.offset_zero))
    (Band.good_wt Band.good_base Band.offset_zero)
    (Band.rough_gap Band.rough_approx Band.offset_zero) Band.normal)
