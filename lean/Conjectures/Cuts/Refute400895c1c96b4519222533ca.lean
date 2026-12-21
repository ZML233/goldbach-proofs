import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Prepare
import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Finish

/- Erdős 432. We adapt the argument of OpenAI, The additive indecomposability
   of the primes (September 24, 2026), Sections 2–9. In place of covering
   all large primes, the integer moment bound controls the exceptional
   outputs of a dense sumset. Only distinct sums are required to be coprime.
   The analytic inputs are public OAI.Ostmann results and the sharp version
   of the Montgomery–Vaughan additive large sieve. -/

theorem Conjectures.Cuts.Refute400895c1c96b4519222533ca : ¬ ((
letI := Classical.propDecidable;
let S (A B : Set ℕ) : Set ℕ := {s : ℕ | ∃ a ∈ A, ∃ b ∈ B, s = a + b};
∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧
  (∀ x ∈ S A B, ∀ y ∈ S A B, x ≠ y → Nat.Coprime x y) ∧
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
    c * (N : ℝ) / Real.log (N : ℝ) ≤ (Set.ncard (S A B ∩ Set.Icc 1 N) : ℝ)
)) := by
  rintro ⟨A, B, ha, hb, hcop, hd⟩
  have h : E432.Candidate A B := ⟨ha, hb, hcop, hd⟩
  obtain ⟨P0, C, ψ, hM, hf⟩ := E432.initial_data h
  exact E432.Finisher.finish P0 C hM ψ hf
