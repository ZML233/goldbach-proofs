import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefHierarchyLaws
import YesMetaZFC.SetTheory.CumulativeFunction

/-! # 实际 Def 层的背景秩界 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {n : Nat} (P : UnarySchema n) (ρ : Env M n)

/-- 在同一个序数处，实际 Def 层的成员落在背景累积层中。 -/
theoremₛ jpdef_value_rank_subset_l (_wf : WellFounded M.mem) {ω a U V : M.Domain}
    (hU : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a U) (hV : V_d ((kp_pair_l (ZF.modelsKP Z))) a V) :
    M.MemberSubset U V :=
  jpdef_value_rank_subset_zf_l Z P ρ hU hV

end YesMetaZFC.SetTheory.InnerModel
