import Mathlib
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRedCost
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundlePassAssemble

/-!
# Uniform twin primes over finite fields of characteristic two

For fixed q the same exponent saving and constant work for all nonzero
shifts of degree less than n. The large common factors of a shift are
summed after a divisor reordering, and small common factors are charged
to their actual degree. This keeps the constants independent of the shift.

Jared Duker Lichtman's comparison of two traces in
https://github.com/primitiveprime/TwinGoldFqt motivates separating growth
under field extensions from the count of poles with multiplicities.
Here the additive character arises from the Berlekamp discriminant.
We use a graph with two extra variables, a Frobenius trace comparison,
and a filtration by independent faces and their double poles.

The arithmetic reduction and characteristic-two sign calculations adapt
work of Zach Conn, https://github.com/zpconn/char2-chowla-twin-primes
at db019c0, under Apache-2.0. Source notices are in the SignBStatements
section. The underlying geometric strategy is due to Sawin and Shusterman.
The arguments on affine and toric series use the Goldbach Proofs modules
TgfqtLong and TgfqtShort.
-/

theorem Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] [CharP F 2],
    let q := Fintype.card F
    2^19 ≤ q →
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → F)).image (fun a =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.monomial i.1 (a i))
    let L := fun f : Polynomial F =>
      if h : ∃ (p : Polynomial F) (k : ℕ), p.Monic ∧ Irreducible p ∧ 0 < k ∧ f = p^k then
        ((Classical.choose h).natDegree : ℝ) else 0
    let S := fun D : Polynomial F => ∏' p : Polynomial F, if p.Monic ∧ Irreducible p then
      if p ∣ D then (1 - 1 / (q : ℝ) ^ p.natDegree)⁻¹
      else 1 - 1 / ((q : ℝ) ^ p.natDegree - 1)^2 else 1
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ h : Polynomial F, h ≠ 0 → h.natDegree < n →
        |(∑ f ∈ M n, L f * L (f+h)) - (q : ℝ)^n * S h| ≤
          C * (q : ℝ)^((1-δ)*(n : ℝ))) := by
  exact ChowlaAndTwinPrimeOverFqT.uniform_of_pole_estimate
    (fun _ hd => ChowlaAndTwinPrimeOverFqT.Pole.estimate_of_low
      ChowlaAndTwinPrimeOverFqT.Pole.uniform_low hd)
