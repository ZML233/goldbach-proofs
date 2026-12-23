import Mathlib
import Conjectures.Bsd.ClosureExportRadcomZFacts2.Profile
import Conjectures.Bsd.ClosureExportRadcomZFacts2.ProfileExtra
import Conjectures.Bsd.ClosureExportRadcomZFacts2.Box

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd

/-- BSD-desk ZFacts2 export carrier (fresh Mathlib-only statement): every
quaternion satisfies star x * x = normSq x. Helper modules export Z
time/phase continuity and kappa marginality, the C08 Profile structure with
height/support/hypograph/algebra/mass/comass, the C07 joint Intensity with
m, M, delta, haar and basic order/sup-inf/measure identities, and the C07
BoxProfile Bands/Box profiles, sectors and separator predicate. -/
theorem ClosureExportRadcomZFacts2 :
    ∀ x : Quaternion ℝ, star x * x = ((Quaternion.normSq x : ℝ) : Quaternion ℝ) := by
  intro x
  exact Quaternion.star_mul_self (R := ℝ) x

end Conjectures.Bsd
