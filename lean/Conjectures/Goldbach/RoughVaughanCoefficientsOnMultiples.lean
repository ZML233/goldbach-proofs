import Conjectures.Goldbach.RoughVaughanCoefficientsOnMultiples.Base
import Conjectures.Goldbach.RoughVaughanCoefficientsOnMultiples.Est

-- Exc by GPT-6.3 Astra, Sec by GPT-6.2 Sol in Codex.
open Vmult Finset in
theorem Conjectures.Goldbach.RoughVaughanCoefficientsOnMultiples : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∀ (Z t : ℕ) (w : ℝ), 1 ≤ t → t ≤ Z →
    let I := Finset.Icc 1 Z
    let M := fun a : ℕ => (ArithmeticFunction.moebius a : ℝ) / (a:ℝ)
    let B := (∑ a ∈ I.filter (fun a => t ∣ a), M a * (w - Real.log a)) -
      (∑ b ∈ I, (ArithmeticFunction.vonMangoldt b : ℝ) / (b:ℝ) *
        (∑ a ∈ I.filter (fun a => t ∣ a*b), M a))
    |B - (ArithmeticFunction.moebius t : ℝ) / (t.totient:ℝ)| ≤
      C * (1 + |w| + Real.log Z)^2 * (t.divisors.card:ℝ)^3 / (t:ℝ) *
        ((t:ℝ) / (Z:ℝ))^(47/100:ℝ)) := by
  obtain ⟨C, hc, h0, h1⟩ := both
  refine ⟨2*C, by linarith, ?_⟩
  intro Z t w ht hz
  exact assemble hc h0 h1 Z t w ht hz
