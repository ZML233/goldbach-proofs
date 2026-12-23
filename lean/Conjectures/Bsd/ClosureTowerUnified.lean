import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext2
import Conjectures.Bsd.ClosureExportRadcomC06Ext3
import Conjectures.Bsd.ClosureExportTowerBridge
import Conjectures.Goldbach.BsdClosureExportTowerV2
import Conjectures.Bsd.ClosureTowerUnified.Iso
import Conjectures.Bsd.ClosureTowerUnified.Unified

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd

/-- BSD-desk TowerUnified export carrier: source ST/QField.lean:100
mem_qComplex_iff_comm (qComplex = {x | imJ = 0 and imK = 0} = {x | qi * x = x * qi}),
inlined as a quaternion identity with qi := <0, 1, 0, 0>.

The helper modules export:
(1) TowerUnified.TowerEquiv, an explicit equivalence between SeedC06.Tower and
    SeedEcTower.Tower, with field compatibility lemmas (E, A, H, level, pull, pts,
    sx, sy, sz, Bpf, Pencil, curve, tensorMul) and compatibility of the matrix
    vocabulary (HMat, QMat, Color, coefficient sets, Allowed, Width, Step, Ray);
(2) C06 Pen, Tests, Diagonal.Pairable, Diagonal.Chart, MarkMap, Padded, MarkLaws,
    MarkLinear, MarkCover, Padded.MarkCompat, Padded.Laws, Padded.CoverLaws,
    StageCore and StageData built on the single tower type SeedEcTower.Tower,
    which already carries Laws, Levels, CoreBridge, Bridge and Existence. -/
theorem ClosureTowerUnified :
    ∀ x : Quaternion ℝ, x.imJ = 0 ∧ x.imK = 0 ↔
      (⟨0, 1, 0, 0⟩ : Quaternion ℝ) * x = x * ⟨0, 1, 0, 0⟩ := by
  intro x
  constructor
  · rintro ⟨hj, hk⟩
    ext <;> simp [hj, hk]
  · intro h
    have h1 := congrArg (fun q : Quaternion ℝ => q.imJ) h
    have h2 := congrArg (fun q : Quaternion ℝ => q.imK) h
    simp at h1 h2
    constructor <;> linarith

end Conjectures.Bsd
