import Mathlib
import Conjectures.TriangleLogSaving.By25.Transform

/- The dyadic count is converted to a relative-gap law in Counts.
   Recovery inverts the translates of the specified weight. Geometry
   controls the change to the chord scale. The final transform connects
   the limiting law to frequency energy, with the exact projection and
   normalizations proved in Frequency and Primes. -/

theorem Conjectures.TriangleLogSaving.By25 : (open scoped Classical in
let b := Real.log 2
let g := fun v : ℝ => Real.sinh (max (b-|v|) 0)
let ig := (15/16:ℝ)-b
let coeff := fun k : ℕ =>
  ∫ v : ℝ in Set.Icc (-b) b, (g v:ℂ) * Complex.exp (((1/2:ℂ) - (k:ℂ)*Complex.I)*(v:ℂ))
let window := fun u : ℝ => (Finset.range (⌈2*Real.exp u⌉₊+1)).filter fun p =>
  Nat.Prime p ∧ Real.exp u < 2*p ∧ (p:ℝ) < 2*Real.exp u
let z := fun (T u : ℝ) (p k : ℕ) =>
  let v := Real.log ((p:ℝ)/Real.exp u)
  let d := Real.log p * g v / Real.sqrt ((p:ℝ)*T*Real.log T*ig)
  (d:ℂ) * (Complex.exp (-(k:ℂ)*Complex.I*(v:ℂ)) - coeff k / coeff 0)
let energy := fun T u : ℝ => ∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
  Complex.normSq (∑ p ∈ window u, z T u p k)
let primes := fun X : ℕ => (Finset.Ioc X (2*X)).filter Nat.Prime
let pairs := fun X : ℕ => ((primes X) ×ˢ (primes X)).filter fun pq => pq.1 < pq.2
let close := fun (X : ℕ) (t : ℝ) => (pairs X).filter fun pq =>
  ((pq.2-pq.1:ℕ):ℝ) ≤ t * Real.log X
let pairLimit : Prop := ∀ t : ℝ, 0 < t →
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    |Real.log X / X * (close X t).card - t| < ε
let critical : Prop := ∀ a lam : ℝ, 0 < a → 0 < lam →
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    |energy (lam * X / Real.log X) (Real.log (a*X)) - 1| < ε
pairLimit ↔ critical) := by
  exact PairScale.translated
