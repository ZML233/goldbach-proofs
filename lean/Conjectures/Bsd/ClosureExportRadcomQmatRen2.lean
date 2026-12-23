import Mathlib
import Conjectures.Bsd.ClosureExportRadcomQmatRen2.RenBasic2
import Conjectures.Bsd.ClosureExportRadcomQmatRen2.Chart2

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd

/-- BSD-desk QMatRen2 export carrier: source ST/QField.lean mem_qReal_iff
(qReal membership via imaginary parts), inlined as a statement about
quaternions. The helper modules export the coordinate renaming layer
(renR, renL, ren, apply/injectivity/zero/congruence/multiplicativity),
EntriesIn.renR/renL/ren, QMat.Graded.selectOn, Pairable.chart,
HMat pull/restr lemmas (pull_adj, pull_mul, restr_eq, restr_pull_pick,
on_pull_diagId, On.pull_diagId, pull_diagId_eq_self, On.restr_pull_pick),
QMat.gdet_one/gdet_mul, and Chart.pull_J, pull_fold, restr_pull_J,
J_col, delta, delta_J. -/
theorem ClosureExportRadcomQmatRen2 :
    ∀ x : Quaternion ℝ,
      (∃ y : ℝ, (y : Quaternion ℝ) = x) ↔ x.imI = 0 ∧ x.imJ = 0 ∧ x.imK = 0 := by
  intro x
  constructor
  · rintro ⟨y, rfl⟩
    simp
  · rintro ⟨h1, h2, h3⟩
    refine ⟨x.re, ?_⟩
    ext <;> simp [h1, h2, h3]

end Conjectures.Bsd
