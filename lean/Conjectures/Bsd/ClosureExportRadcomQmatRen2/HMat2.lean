import Mathlib
import Conjectures.Bsd.ClosureExportRadcomQmatRen2.RenBasic2

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedC03

namespace HMat

variable {ι κ γ : Type}

@[simp] theorem pull_adj (A : HMat ι) (M : QMat κ ι) :
    A.pull M.adj = A.push M := by
  apply HMat.ext
  rw [HMat.mat_pull, HMat.mat_push]
  simp [QMat.adj_adj]

theorem pull_mul (A : HMat ι) (M : QMat ι κ) (N : QMat κ γ) :
    A.pull (M * N) = (A.pull M).pull N := by
  apply HMat.ext
  simp only [HMat.mat_pull, QMat.adj_mul, QMat.mul_assoc]

theorem restr_eq (A : HMat ι) (s : Finset ι) :
    A.restr s = A.push (QMat.pick s) := rfl

theorem restr_pull_pick (A : HMat ι) (s : Finset ι) :
    (A.restr s).pull (QMat.pick s) = A.pull (QMat.diagId s) := by
  rw [restr_eq, ← pull_adj, ← pull_mul, QMat.adj_mul_pick]

@[simp] theorem on_pull_diagId (A : HMat ι) (s : Finset ι) :
    (A.pull (QMat.diagId s)).On s := on_pull A (QMat.cols_diagId s)

theorem On.pull_diagId {A : HMat ι} {s : Finset ι} (ha : A.On s) :
    A.pull (QMat.diagId s) = A := by
  apply HMat.ext
  rw [HMat.mat_pull, QMat.adj_diagId, ha.1.diagId_mul, ha.2.mul_diagId]

theorem pull_diagId_eq_self {A : HMat ι} {s : Finset ι} :
    A.pull (QMat.diagId s) = A ↔ A.On s :=
  ⟨fun h => h ▸ on_pull_diagId A s, On.pull_diagId⟩

theorem On.restr_pull_pick {A : HMat ι} {s : Finset ι} (ha : A.On s) :
    (A.restr s).pull (QMat.pick s) = A :=
  (HMat.restr_pull_pick A s).trans ha.pull_diagId

end HMat

namespace QMat

lemma gdet_one {ι : Type} [Finite ι] : (1 : QMat ι ι).gdet = 1 := by
  have h : colMap (1 : QMat ι ι) = 1 := by
    apply LinearMap.ext
    intro x
    change (1 : QMat ι ι) * x = x
    exact one_mul x
  simp [gdet, h]

lemma gdet_mul {ι : Type} [Finite ι] (X Y : QMat ι ι) :
    (X * Y).gdet = X.gdet * Y.gdet := by
  have h : colMap (X * Y) = (colMap X).comp (colMap Y) := by
    apply LinearMap.ext
    intro x
    change (X * Y) * x = X * (Y * x)
    rw [QMat.mul_assoc]
  unfold gdet
  rw [h, LinearMap.det_comp, abs_mul, Real.sqrt_mul (abs_nonneg _),
    Real.sqrt_mul (Real.sqrt_nonneg _)]

end QMat

end Conjectures.Bsd.SeedC03
