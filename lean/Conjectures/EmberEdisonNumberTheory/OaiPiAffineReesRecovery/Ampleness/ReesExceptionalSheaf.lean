import Conjectures.EmberEdisonNumberTheory.OaiPiCanonicalRecoveryProperties.Ampleness.ReesExceptional

/-
SPDX-License-Identifier: Apache-2.0
Adapt affine Rees recovery to the archived geometry library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Ampleness/ReesExceptionalSheaf.lean
-/

namespace OAI

namespace PiExponentSeshadri.ReesGrading
noncomputable section
variable {R : Type} [CommRing R] (I : Ideal R)

theorem exceptionalLineBundle_sheaf_eq :
    (exceptionalLineBundle I).sheaf = IdealModule.closedModule (exceptionalIdeal I) := rfl

end
end PiExponentSeshadri.ReesGrading

end OAI
