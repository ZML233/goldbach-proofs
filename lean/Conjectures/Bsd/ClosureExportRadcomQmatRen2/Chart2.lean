import Mathlib
import Conjectures.Bsd.ClosureExportRadcomQmatRen2.RenBasic2
import Conjectures.Bsd.ClosureExportRadcomQmatRen2.HMat2

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedC06.Diagonal

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.QMat

namespace Chart

variable (g : Chart) {p : Finset ℕ} {i : ℕ} {A : HMat ℕ}

theorem pull_J (ha : A.On g.env) : A.pull g.J = A := by
  rw [← ha.pull_diagId, ← HMat.pull_mul, g.mul_J (cols_diagId _)]

theorem pull_fold (ha : A.On g.env) : A.pull g.fold = A := by
  rw [← ha.pull_diagId, ← HMat.pull_mul, g.mul_fold (cols_diagId _)]

theorem restr_pull_J (hp : p ⊆ g.env) :
    (A.pull g.J).restr p = (A.pull g.fold).restr p := by
  have bz := mul_eq_zero_of_disjoint_support (cols_diagId g.l)
    (cols_pick p).adj (g.disj.mono_right hp)
  simp only [HMat.restr_eq, ← HMat.pull_adj, ← HMat.pull_mul, J, QMat.sub_mul, bz, sub_zero]

theorem J_col (hi : i ∈ g.l) : g.J * unitCol i = -unitCol i := by
  rw [J, QMat.sub_mul,
    mul_eq_zero_of_disjoint_support g.fold_cols (rows_unitCol hi) g.disj.symm,
    (rows_unitCol hi).diagId_mul, zero_sub]

/-- The difference row along which to freeze. -/
def delta (i : ℕ) : QRow ℕ := unitRow i * g.J

theorem delta_J (hi : i ∈ g.l) : g.delta i * g.J = unitRow i := by
  have h := cols_unitRow hi
  rw [delta, g.mul_J_left h, QMat.sub_mul, g.mul_J ((g.rows.adj.mono g.sub).mul _),
    g.mul_J_left h]
  abel

end Chart

end Conjectures.Bsd.SeedC06.Diagonal
