import Conjectures.Goldbach.FctLargepair
import Conjectures.Goldbach.FctBalanced.BEdwardsPart02
import Conjectures.Goldbach.FctBalanced.BPairPart01
import Conjectures.Erdos.Oai14Beal.TwoCubesPart01

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from Conjectures.Erdos.Oai14Beal.Conjecture to reuse the FctLargepair bridge.
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Main.lean -/
section
namespace OAI.NumberTheory.Beal

open Cyclic

theorem imbalanced_beal :
  ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c →
    3 ≤ x → 3 ≤ y → 3 ≤ z →
    a ^ x + b ^ y = c ^ z →
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c := by
  have height := global_of_spectral @Spectral.inequality localBridge
  have rationalHeightBound := rationalBounds height
  have degreeSixBound := degreeSix_of_global height
  have degreeTwelveBound := Cyclic.degreeTwelve_of_global height
  exact conjecture_of_signature_families
    (Pair.exclude rationalHeightBound degreeSixBound degreeTwelveBound)
    (exclude33k height)
    (Edwards.exclude345 degreeSixBound degreeTwelveBound)
    (Mordell.exclude34 rationalHeightBound degreeSixBound degreeTwelveBound Klein.finite347)

end OAI.NumberTheory.Beal

end
