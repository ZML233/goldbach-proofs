import Mathlib
import Conjectures.Goldbach.DswStepRoughFourthMoment.DSWFinal5

-- Du, Shen and Wang, Theorem 6.2(i), Section 7. This is the rough fourth-moment input for the breach cut, not the entire parent theorem.
-- DswStepRamanujanRoughCoeff supplies finite-field residue and character identities; DswStepSharedPrimeFourierMarker separates shared factors.
-- The primitive weak bound full_primitive_weak, the two shell estimates, and strong_from_two_shell_bounds establish the primitive moment.
-- The gcd descent claim_of_primitive restores the unrestricted short variable while retaining the signed middle saving.
theorem Conjectures.Goldbach.DswStepRoughFourthMoment : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let V := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun x => ∑ i : Fin n, Polynomial.C (x i) * (Polynomial.X : Polynomial K) ^ i.val)
    let M := fun n : ℕ => (V n).image (fun x => Polynomial.X ^ n + x)
    ∀ ψ : K → ℂ, (∀ x y, ψ (x+y) = ψ x * ψ y) → (∀ x, ‖ψ x‖ = 1) → (∃ x, ψ x ≠ 1) →
    let E := fun c x : Polynomial K => ψ ((x % c).coeff (c.natDegree - 1))
    Odd q → ∀ κ ε : ℝ, 0 < κ → κ < 1/10 → 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a H r j : ℕ, 1 ≤ H → H ≤ a → a ≤ n → 1 ≤ r →
    ∀ ds : Multiset ℕ, (∀ d ∈ ds, κ*n < (d : ℝ)) →
    ∀ (f : Polynomial K → ℂ) (b : K → ℂ), (∀ P, ‖f P‖ ≤ 1) → (∀ x, ‖b x‖ ≤ 1) →
    let fac := fun A : Polynomial K => UniqueFactorizationMonoid.normalizedFactors A
    let den := (M a).filter (fun A => Squarefree A ∧ (fac A).map Polynomial.natDegree = ds)
    let row := fun u c w : Polynomial K =>
      ∑ A ∈ den, ∑ z ∈ (V r).filter (fun z => c ∣ A*z-1), ∑ t ∈ (V H).erase 0,
        ((fac A).map f).prod * b (t.coeff (H-1)) * E c (w*t*z) * E A (Polynomial.X^(a-H)*u*t)
    let τ := min (4*(H : ℝ)) (min (2*((a : ℝ)+H)-r) (max 0 ((r : ℝ)+H-a+j)))
    (∑ u ∈ V j, ∑ c ∈ M r, ∑ w ∈ (V r).filter (fun w => IsCoprime w c), ‖row u c w‖^4) /
      (q : ℝ)^(4*(a+H)+r+j) ≤ Real.rpow (q : ℝ) (ε*n-τ)) := by
  exact Score5Final.literal_solution
