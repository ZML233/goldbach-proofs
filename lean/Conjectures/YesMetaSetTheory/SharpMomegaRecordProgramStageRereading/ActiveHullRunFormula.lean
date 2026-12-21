import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullRunMatrix

/-! # 原主动层的运行公式

主动谓词截面和有界矩阵共用同一传递界。先在抽象的原语言公式上组合自由闭合性和
有界性，再代入各槽的运行证书和七层存在前缀。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal

noncomputable def pr_momega_run_body_m {d} (A u U F x n P R j V : Term d) : Formula 1 d :=
  .conj (pr_cut_m U A) (pr_base_m (momega_run_matrix_m A u U F x n P R j V))

theorem pr_momega_run_body_shape_l {d} (A u U F x n P R j V : Term d) :
    pr_momega_run_body_m A u U F x n P R j V =
      Definitional.Formula.conj (pr_cut_m U A)
        (pr_base_m (momega_run_matrix_m A u U F x n P R j V)) :=
  rfl

noncomputable def pr_momega_run_at_m : Formula 1 10 :=
  pr_momega_run_body_m .newest (.bound 9) (.bound 1) (.bound 8) (.bound 7) (.bound 2)
    (.bound 3) (.bound 4) (.bound 5) (.bound 6)

theorem pr_momega_run_at_shape_l :
    pr_momega_run_at_m =
      pr_momega_run_body_m .newest (.bound 9) (.bound 1) (.bound 8) (.bound 7) (.bound 2)
        (.bound 3) (.bound 4) (.bound 5) (.bound 6) :=
  rfl

noncomputable def pr_momega_run_m : Formula 1 3 := rt_exists_m 7 pr_momega_run_at_m

theorem pr_momega_run_shape_l : pr_momega_run_m = rt_exists_m 7 pr_momega_run_at_m := rfl

private theorem momega_run_body_closed_of_components_l {d} (cut p : Formula 1 d)
    (cutClosed : cut.FreeClosed) (pClosed : p.FreeClosed) :
    (Definitional.Formula.conj cut (pr_base_m p)).FreeClosed :=
  And.intro cutClosed (pr_base_closed_l p pClosed)

private theorem pr_momega_run_body_closed_l {d} (A u U F x n P R j V : Term d)
    (hA : A.freeSupport = []) (hU : U.freeSupport = [])
    (matrixClosed : (momega_run_matrix_m A u U F x n P R j V).FreeClosed) :
    (pr_momega_run_body_m A u U F x n P R j V).FreeClosed := by
  have componentsClosed := momega_run_body_closed_of_components_l (pr_cut_m U A)
    (momega_run_matrix_m A u U F x n P R j V) (pr_cut_closed_l U A hU hA) matrixClosed
  exact Eq.mpr (congrArg (fun p : Formula 1 d => p.FreeClosed)
    (pr_momega_run_body_shape_l A u U F x n P R j V)) componentsClosed

private theorem pr_momega_run_at_closed_l : pr_momega_run_at_m.FreeClosed := by
  have matrixClosed := momega_run_matrix_m_freeClosed (.newest : Term 10) (.bound 9)
    (.bound 1) (.bound 8) (.bound 7) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have bodyClosed := pr_momega_run_body_closed_l (.newest : Term 10) (.bound 9)
    (.bound 1) (.bound 8) (.bound 7) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
    rfl rfl matrixClosed
  exact Eq.mpr (congrArg (fun p : Formula 1 10 => p.FreeClosed) pr_momega_run_at_shape_l) bodyClosed

theoremₛ pr_momega_run_closed_l : pr_momega_run_m.FreeClosed := by
  have prefixClosed := (rt_exists_closed_l (d := 3) (n := 7) pr_momega_run_at_m).mpr
    pr_momega_run_at_closed_l
  exact Eq.mpr (congrArg (fun p : Formula 1 3 => p.FreeClosed) pr_momega_run_shape_l) prefixClosed

private theorem momega_run_body_delta_of_components_l {d} (U A : Term d) (p : Formula 1 d)
    (pDelta : p.IsDelta0) : Pr_delta_d (Definitional.Formula.conj (pr_cut_m U A) (pr_base_m p)) :=
  @Pr_delta_d.conj d (pr_cut_m U A) (pr_base_m p) (Pr_delta_d.cut U A) (@Pr_delta_d.pure d p pDelta)

private theorem pr_momega_run_body_delta_l {d} (A u U F x n P R j V : Term d) :
    Pr_delta_d (pr_momega_run_body_m A u U F x n P R j V) := by
  have delta := momega_run_body_delta_of_components_l U A (momega_run_matrix_m A u U F x n P R j V)
    (momega_run_matrix_delta_l A u U F x n P R j V)
  exact Eq.mpr (congrArg (fun p : Formula 1 d => Pr_delta_d p)
    (pr_momega_run_body_shape_l A u U F x n P R j V)) delta

private theorem momega_run_prefix_sigma1_l {p : Formula 1 10} (hp : Pr_sigma1_d p) :
    Pr_sigma1_d (rt_exists_m (d := 3) 7 p) :=
  .existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE hp))))))

theoremₛ pr_momega_run_sigma1_l : Pr_sigma1_d pr_momega_run_m := by
  have bodyDelta := pr_momega_run_body_delta_l (.newest : Term 10) (.bound 9) (.bound 1) (.bound 8)
    (.bound 7) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
  have atDelta : Pr_delta_d pr_momega_run_at_m :=
    Eq.mpr (congrArg (fun p : Formula 1 10 => Pr_delta_d p) pr_momega_run_at_shape_l) bodyDelta
  have prefixSigma1 := momega_run_prefix_sigma1_l (.bounded atDelta)
  exact Eq.mpr (congrArg (fun p : Formula 1 3 => Pr_sigma1_d p) pr_momega_run_shape_l) prefixSigma1

end YesMetaZFC.SetTheory.InnerModel
