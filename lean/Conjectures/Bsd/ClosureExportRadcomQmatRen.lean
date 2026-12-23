import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext4
import Conjectures.Bsd.ClosureExportRadcomQmatRen.Ren
import Conjectures.Bsd.ClosureExportRadcomQmatRen.Chart

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd

/-- BSD-desk QMatRen export carrier: source ST/QField.lean:74 qReal_le_qComplex
(qReal subset qComplex), inlined as a statement about real and complex quaternions.

The helper modules export:
(1) QMat finite selectors and selection on a finite subset along a map: pick, selectOn,
    rows_selectOn, cols_selectOn, selectOn_mul_adj, entriesIn_selectOn,
    entriesIn_adj_selectOn, selectOn_mul_apply, selectOn_apply, selectOn_mul,
    selectOn_id, selectOn_univ, together with unit-row/column, single, select,
    pick and diagonal support lemmas and HMat pull support (on_pull, EntriesIn.pull);
(2) Chart.fold, Chart.J, Chart.p_valid, Chart.mul_J (plus mul_fold, p_mul_fold,
    fold_cols, mul_J_left) on SeedC06.Diagonal.Chart. -/
theorem ClosureExportRadcomQmatRen :
    ∀ x : Quaternion ℝ, (∃ y : ℝ, (y : Quaternion ℝ) = x) →
      ∃ y : ℂ, (y : Quaternion ℝ) = x := by
  rintro x ⟨y, rfl⟩
  exact ⟨(y : ℂ), by simp⟩

end Conjectures.Bsd
