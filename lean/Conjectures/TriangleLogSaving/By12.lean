import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSieveProof
import Conjectures.TriangleLogSaving.By12.SieveBridge
import Conjectures.TriangleLogSaving.By12.OscillationProof

/-!
The quadratic large sieve used below is the verified OAI.Ostmann theorem
publishedQuadraticLargeSieve, in the form of the real character estimate of
D. R. Heath-Brown. The two sets of indices consist of odd squarefree numbers.

A table expansion separates the fair model from the nonconstant terms.
For the latter, sample distinct primes in order and sort the labels by
multiplicity. A monochromatic block with many neighbours gives a bilinear
sum of Jacobi symbols. Randomly colouring the prime pool separates the
two halves without allowing collisions. The two factorial costs of the
product map are retained through the count of exceptional positions.
-/

theorem Conjectures.TriangleLogSaving.By12 : (open scoped Classical in
let rows := fun n : ℕ => (Finset.range n).filter fun q =>
  n < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (n-q) ∧ Odd (n-q)
let a := fun i j : ℕ => if ∃ x : ℕ, x < j ∧ (x*x) % j = i % j then (0:ℕ) else 1
let pass := fun (S : Finset ℕ) (e : ℕ → ℕ → ℕ) =>
  let mul := fun (V : Finset ℕ) => S.filter fun i =>
    Odd (∑ j ∈ S.erase i, e i j * (if (i ∈ V ↔ j ∈ V) then 0 else 1))
  ∀ V ∈ S.powerset, V.Nonempty → ∃ i ∈ S,
    Odd ((if i ∈ mul (mul V) then 1 else 0) + (if i ∈ mul V then 1 else 0) + (if i ∈ V then 1 else 0) : ℕ)
let fair := fun (S : Finset ℕ) =>
  let F := ((S ×ˢ S).filter fun ij => ij.1 < ij.2).powerset
  let G := F.filter fun U => pass S (fun i j =>
    if i < j then (if (i,j) ∈ U then 1 else 0) else (if (j,i) ∈ U then 0 else 1))
  (G.card:ℝ)/F.card
∀ c η ε : ℝ, 0 < c → 0 < η → η < 1/2 → 0 < ε →
∃ N k₀ : ℕ, 3 ≤ N ∧ ∀ n k : ℕ, N ≤ n → Even n → k₀ ≤ k → Odd k →
  (k:ℝ) ≤ (n:ℝ)^(1/2-η) →
  let Q := (rows n).filter fun q => q % 8 = 3
  c*n ≤ (Q.card:ℝ)*(Real.log n)^2 → k ≤ Q.card →
  let F := Q.powersetCard k
  |(((F.filter fun S => pass S a).card:ℝ) - ∑ S ∈ F, fair S)| < ε*F.card) := by
  exact BY.by12_of_oscillation
    (BY.oscillation_from_sieve (BY.sieve_bridge OAI.Ostmann.publishedQuadraticLargeSieve))
