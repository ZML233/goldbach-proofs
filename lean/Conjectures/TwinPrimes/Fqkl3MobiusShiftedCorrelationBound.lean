import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.FinalReduction
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.QUpper
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillFamily

/-
The Frobenius construction and proof strategy are by Mill (gpt-6.3-astra).
Ptolemy and Einstein (gpt-6.3-astra) contributed the rank-nine trace
formula and moment bounds. Ramanujan (gpt-6.2-sol) supplied the slope
argument. The Codex coordinator grouped the Frobenius steps, transported
the estimate to arbitrary finite fields and assembled the proof.
This uses the verified PrimeGap186Kloosterman2Correlation by gfhdhytghd,
Deligne1977HyperKloostermanKl3PrimeBound based on Google DeepMind's
formal-papers (Apache-2.0), and Fqkl3CompletedDegenerateAndFlat.
-/

theorem Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] (ψ₁ ψ₂ : AddChar F ℂ) (a b k : F),
    Odd (Fintype.card F) → ψ₁ ≠ 1 → ψ₂ ≠ 1 → a ≠ 0 → b ≠ 0 → k ≠ 0 →
    let Q : ℝ := (Fintype.card F : ℝ)
    let K : AddChar F ℂ → F → ℂ := fun ψ t => ∑ u : Fˣ, ψ ((u : F) + t * ((u⁻¹ : Fˣ) : F))
    let C : ℂ := ∑ s ∈ (Finset.univ : Finset F).filter (fun s => s ≠ 0 ∧ k * s + a ≠ 0),
      K ψ₁ s * K ψ₂ (b * s / (k * s + a))
    ‖C + ((Q : ℂ) + 1)‖ ≤ 6 * Q * Real.sqrt Q) := by
  exact Kl3Mill.reduce (Kl3Mill.field_reduction
    (fun _ _ _ _ _ hp hd hrs hunit => Kl3Mill.makeFamilyQ hp hd hrs hunit)
    (fun _ _ _ _ _ hd _ hR fam a b => Kl3Mill.centeredQ hd hR fam a b))
