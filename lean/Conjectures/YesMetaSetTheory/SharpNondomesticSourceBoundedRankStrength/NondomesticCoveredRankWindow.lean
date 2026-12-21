import YesMetaZFC.SetTheory.CumulativeRelativeAlgebra

/-! # 已覆盖的真实秩层在较长相对秩窗中的位置

目标载体已覆盖 Vη 时，从较长历史的 η 行恢复同一个 Vη。
只比较原历史的实际层值，目标载体无需满足完整 ZF。
-/
namespace YesMetaZFC.SetTheory

open Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原历史在 η 行的值就是已覆盖的真实 Vη，因而 Vη 属于较长秩窗。 -/
theoremₛ Vr_d.covered_rank_mem_l {T β Y η W}
    (rank : Vr_d T β Y) (trans : M.TransitiveSet T) (member : M.mem Y T)
    (below : M.mem η β) (low : V_d (kp_pair_l (ZF.modelsKP Z)) η W) (cover : M.MemberSubset W T) :
    M.mem W Y := by
  obtain_dep ⟨B, F, bT, _, cert⟩ := rank
  have base := cert Y member
  have fn := base.2.1
  obtain_dep ⟨U, uB, row⟩ := fn.2.1 η below
  have same : U = W := vr_compare_l Z trans (trans B bT) fn
    (base.1.transitive η below) (trans B bT U uB) low cover
    (fun γ γη H edge t ht =>
      (cert t ht).2.2.1 γ (base.1.transitive η below γ γη) H (fn.bound_l edge).2 edge)
    (fun t ht => (cert t ht).2.2.1 η below U uB row)
  subst U
  exact ((cert W (trans B bT W uB)).2.2.2).mpr
    ⟨η, below, W, uB, row, fun _ h => h⟩

end YesMetaZFC.SetTheory
