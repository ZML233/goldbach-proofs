import Conjectures.Oeis.Sun24K3ConeCollisionEnergy.Stepanov
import Conjectures.Oeis.Sun24K3ConeCollisionEnergy.Sections
import Conjectures.Oeis.Sun24K3ConeCollisionEnergy.Boxes

/-!
# Collision energy of the Sun quartic

The proof follows the suggested cone completion and amplification
strategy. The local algebraic and counting arguments are elementary.
Only Mathlib is required beyond the enclosed helpers.

Proof by allezgavin with Codex (GPT-6.3-Astra and GPT-6.2-Sol).
The frozen statement and the outline of the target are from Goldbach.
-/

namespace K3

theorem prime_sections : Local := by
  obtain ⟨M,hM,hs⟩ := SJ.estimate
  exact local_of_geo hM hs

end K3

theorem Conjectures.Oeis.Sun24K3ConeCollisionEnergy : (by
  classical
  exact
    let F : ℤ → ℤ → ℤ := fun a b => 577 * a ^ 4 - 2 * a ^ 2 * b ^ 2 + b ^ 4
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (r P : ℕ), 1 ≤ r → 1 ≤ P → Squarefree r → Nat.Coprime r (6 * 577) →
        let box := Finset.Icc (-(P : ℤ)) (P : ℤ)
        let E := (((box ×ˢ box) ×ˢ (box ×ˢ box)).filter
          (fun q => (r : ℤ) ∣ (F q.1.1 q.1.2 - F q.2.1 q.2.2))).card
        (E : ℝ) ≤ C * (r : ℝ) ^ ε *
          ((P : ℝ) ^ 4 / (r : ℝ) + (P : ℝ) * (r : ℝ) ^ ((7 : ℝ) / 8) + (P : ℝ) ^ 2)) := by
  exact K3.finish K3.prime_sections
