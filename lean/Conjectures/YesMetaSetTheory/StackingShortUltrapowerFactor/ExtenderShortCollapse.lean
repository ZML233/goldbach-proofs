import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderCollapse

/-! # 截短代表关系的实际传递坍塌

只保留截取界内的坐标。代表关系沿同一张矩阵读取，故长表示的
内部良基性限制到短关系。接着在背景内构造短关系的坍塌图。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

theoremₛ Dj_real_d.restrict_support_l (Z : M.Models ZF)
    {κ X lam β Y j A G T H α : M.Domain}
    (long : Dj_real_d (ZF.modelsKP Z) κ X lam β Y j A G T H)
    (sub : M.MemberSubset α β) (nonempty : ∃ ξ, M.mem ξ α)
    (joint : Dj_directed_d κ α j) :
    ∃ V F, Dj_real_d (ZF.modelsKP Z) κ X lam α Y j A G V F := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨D, R, pairs, edges, collapse⟩ := long.raw
  obtainₛ B, prod := ⟪G ×ₖ α⟫
  obtainₛ E, _rel, read := ⟪p, q ∈ B | Dj_ext_edge_d(κ, j, p, q)⟫ using I
  have includePair p (hp : M.mem p B) : M.mem p D := by
    obtain_dep ⟨f, fg, ξ, ξα, tag⟩ := (prod p).mp hp
    exact (pairs p).mpr ⟨f, fg, ξ, sub ξ ξα, tag⟩
  have wf : Wf_rel_d B E := by
    intro C small ne
    have intoLong : M.MemberSubset C D := fun p hp => includePair p (small p hp)
    obtain_dep ⟨p, hp, minimal⟩ := collapse.well_founded_l k C intoLong ne
    refine ⟨p, hp, fun q hq qp => minimal q hq ?_⟩
    exact (edges q p).mpr ⟨intoLong q hq, intoLong p hp, ((read q p).mp qp).2.2⟩
  obtain_dep ⟨V, F, shortCollapse⟩ := wc_map_exists_l Z wf
  have shortExt : Dj_ext_d k κ X lam α Y j A G :=
    ⟨long.toDj_ext_d.toDj_frame_d, fun ξ hξ => long.sub ξ (sub ξ hξ),
      nonempty, joint, long.functions, long.equal, long.member⟩
  exact ⟨V, F, ⟨shortExt, long.project, long.distinguish, ⟨B, E, prod, read, shortCollapse⟩⟩⟩

end YesMetaZFC.SetTheory.InnerModel
