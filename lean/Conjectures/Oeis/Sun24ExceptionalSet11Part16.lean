import Conjectures.Oeis.Sun24ExceptionalSet11Part16.Counting
import Conjectures.Oeis.Sun24ExceptionalSet11Part16.Completion

/-!
# An exceptional-set estimate for Sun's twenty-four problem

Following the research outline for the frozen Goldbach task (OEIS
A281976), we prove the exponent eleven sixteenths with arbitrary
positive slack. The cone calculations use our own companion work on
Sun24K3ConeCollisionEnergy, included under a separate namespace.
The divisor estimate credits p60src. The analytical and arithmetic
dependencies are credited in the corresponding modules.

Proof by allezgavin with Codex (GPT-6.3-Astra and GPT-6.2-Sol).
-/

theorem Conjectures.Oeis.Sun24ExceptionalSet11Part16 : (by
  classical
  exact
    let A : ℕ → Prop := fun n =>
      ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧ IsSquare x ∧ IsSquare (x + 24 * y)
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter (fun n => ¬ A n)).card : ℝ) ≤
        C * (X : ℝ) ^ ((11 : ℝ) / 16 + ε)) := by
  exact S24.finish S24.minor_bound
