import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullRunRows

/-! # 原主动壳运行的有界矩阵

表头保留程序、阶段和返回值表。各行在同一个传递界内取得局部调用证书。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Momega_run_matrix_d / momega_run_matrix_m (A u U F x n P R j V) in M using k, k.1 :=
  ⟪Momega_run_head0_d(U, F, x, n, P, R, j, V) ∧ ∀ l ∈ n, ∃ T ∈ U, Momega_run_row0_d(A, u, T, n, P, R, V, l)⟫

theoremₛ momega_run_matrix_delta_l {d} (A u U F x n P R j V : Term d) :
    (momega_run_matrix_m A u U F x n P R j V).IsDelta0 :=
  .conj (momega_run_head0_delta_l ..) (.forallMem _ (.existsMem _ (momega_run_row0_delta_l ..)))

theorem momega_run_matrix_iff_l (k : M.Models KP) (A u U F x n P R j V : M.Domain) :
    Momega_run_matrix_d k A u U F x n P R j V ↔
      Momega_run_head0_d U F x n P R j V ∧
        ∀ l, M.mem l n → ∃ T, M.mem T U ∧ Momega_run_row0_d k A u T n P R V l :=
  Iff.rfl

end YesMetaZFC.SetTheory.InnerModel
