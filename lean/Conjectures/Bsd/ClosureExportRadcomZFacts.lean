import Mathlib
import Conjectures.Bsd.ClosureExportRadcomZFacts.Profile
import Conjectures.Bsd.ClosureExportRadcomZFacts.ProfileExtra
import Conjectures.Bsd.ClosureExportRadcomZFacts.Box

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd

/-- BSD-desk ZFacts export carrier: source ST/QField.lean mem_qReal_iff_star
(real quaternions are exactly the star-fixed quaternions), inlined. Helper
modules export Z time/phase continuity and kappa marginality, the C08 Profile
structure with height/support/hypograph/algebra/mass/comass, the C07 joint
Intensity with m, M, delta, haar and basic order/sup-inf/measure identities,
and the C07 BoxProfile Bands/Box profiles, sectors and separator predicate. -/
theorem ClosureExportRadcomZFacts :
    ∀ x : Quaternion ℝ, (∃ y : ℝ, (y : Quaternion ℝ) = x) ↔ star x = x := by
  intro x
  constructor
  · rintro ⟨y, rfl⟩
    ext <;> simp
  · intro hx
    refine ⟨x.re, ?_⟩
    ext
    · rfl
    · have h := congrArg (fun q : Quaternion ℝ => q.imI) hx
      simp at h
      have h0 : x.imI = 0 := by linarith
      simp [h0]
    · have h := congrArg (fun q : Quaternion ℝ => q.imJ) hx
      simp at h
      have h0 : x.imJ = 0 := by linarith
      simp [h0]
    · have h := congrArg (fun q : Quaternion ℝ => q.imK) hx
      simp at h
      have h0 : x.imK = 0 := by linarith
      simp [h0]

end Conjectures.Bsd
