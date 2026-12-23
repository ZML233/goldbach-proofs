import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext4
import Conjectures.Bsd.ClosureExportRadcomQmatRen.Ren

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedC06.Diagonal

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.QMat

namespace Chart

variable (g : Chart) {p : Finset ℕ} {i : ℕ} {A : HMat ℕ}

/-- Validity of a rational width is preserved under pullback along the chart. -/
theorem p_valid (ha : (Conjectures.Bsd.SeedC04.WallDom.rat g.r).Valid A) :
    (Conjectures.Bsd.SeedC04.WallDom.rat g.l).Valid (A.pull g.P) := by
  change A.On g.r ∧ A.EntriesIn (Conjectures.Bsd.SeedC04.qRat) at ha
  change (A.pull g.P).On g.l ∧ (A.pull g.P).EntriesIn (Conjectures.Bsd.SeedC04.qRat)
  exact ⟨HMat.on_pull A g.cols, ha.2.pull g.rat⟩

/-- Collapse to non-left axes. -/
def fold : QMat ℕ ℕ := g.P.adj + diagId g.env

/-- Joint reflection (left basis rows go to right minus left). -/
def J : QMat ℕ ℕ := g.fold - diagId g.l

variable {κ : Type} {v : QMat κ ℕ}

theorem mul_fold (h : v.Cols g.env) : v * g.fold = v := by
  rw [fold, QMat.mul_add, h.mul_diagId,
    mul_eq_zero_of_disjoint_support h g.cols.adj g.disj.symm, zero_add]

theorem p_mul_fold : g.P * g.fold = diagId g.r := by
  rw [fold, QMat.mul_add, g.iso,
    mul_eq_zero_of_disjoint_support g.cols (rows_diagId _) g.disj, add_zero]

theorem fold_cols : g.fold.Cols g.env :=
  (g.rows.adj.mono g.sub).add (cols_diagId _)

theorem mul_J (h : v.Cols g.env) : v * g.J = v := by
  rw [J, QMat.mul_sub, g.mul_fold h,
    mul_eq_zero_of_disjoint_support h (rows_diagId _) g.disj.symm, sub_zero]

theorem mul_J_left (h : v.Cols g.l) : v * g.J = v * g.P.adj - v := by
  rw [J, QMat.mul_sub, fold, QMat.mul_add, h.mul_diagId,
    mul_eq_zero_of_disjoint_support h (rows_diagId _) g.disj, add_zero]

end Chart

end Conjectures.Bsd.SeedC06.Diagonal
