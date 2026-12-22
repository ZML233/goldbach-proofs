import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderFactorGraph
import Conjectures.YesMetaSetTheory.StackingFullSupportPassiveJensenPrefix.ExtenderPredicate

/-! # 短长扩张子坍塌的谓词因子

实际因子在两边使用同一个代表和同一枚短坐标，因而保留原序列诱导的谓词。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

namespace Dj_real_d
variable (Z : M.Models ZF) {κ X lam α β Y j A G V F T H P B C e : M.Domain}

/-- 由因子实际边的代表读法推出两个诱导集合谓词逐点相合。 -/
theoremₛ support_factor_predicate_l
    (short : Dj_real_d (ZF.modelsKP Z) κ X lam α Y j A G V F)
    (long : Dj_real_d (ZF.modelsKP Z) κ X lam β Y j A G T H)
    (sub : M.MemberSubset α β)
    (read : ∀ x y, Rd_entry_d x y e ↔ Je_common_value_d α G F H x y)
    (traces : Dj_ext_pred_traces_d κ X G P)
    (small : Dj_ext_predicate_d α G V F j P B)
    (large : Dj_ext_predicate_d β G T H j P C)
    {x y} (xy : Rd_entry_d x y e) : M.mem x B ↔ M.mem y C := by
  obtain_dep ⟨f, fg, ξ, ξα, fx, fy⟩ := (read x y).mp xy
  let a : Dj_term_m G α := ⟨f, ξ, fg, ξα⟩
  let b : Dj_term_m G β := ⟨f, ξ, fg, sub ξ ξα⟩
  exact (short.predicate_read_l Z traces small (a := a) fx).trans
    (long.predicate_read_l Z traces large (a := b) fy).symm

end Dj_real_d
end YesMetaZFC.SetTheory.InnerModel
