import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiCanonicalRecoveryProperties.Ampleness.ReesPushdown
import Conjectures.EmberEdisonNumberTheory.OaiPiCanonicalRecoveryProperties.Geometry.CanonicalRecoveryProperties
import Conjectures.EmberEdisonNumberTheory.OaiPiAffineReesRecovery.Ampleness.AffineReesCanonicalRecovery

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Ampleness/AffineReesCanonicalRecovery.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiAffineReesRecovery : (∀ {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R),
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    OAI.PiExponent.CanonicalRecoveryProperties.ComapBijective (OAI.PiExponentSeshadri.ReesGrading.projection I)
      (OAI.PiExponentSeshadri.IdealPullback.specIdeal (I ^ n)) ⊤) := by
  exact OAI.PiExponent.AffineReesCanonicalRecovery.eventually_comap_bijective
