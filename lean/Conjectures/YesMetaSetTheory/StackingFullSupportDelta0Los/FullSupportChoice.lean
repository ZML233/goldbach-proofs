import Conjectures.YesMetaSetTheory.StackingKunenFullBranch.FullSupportEvaluation
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderChoice

/-! # 原栈的有界见证函数

在原 Jensen 层内收集真值指标，统一选择只在这些指标上需要的见证。
函数在整个 κ 上有定义，值仍在原栈，因而属于实际全长代表池。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z

theoremₛ stacking_jensen_representative_choice_l {κ a E A G : M.Domain}
    (oa : M.IsOrdinal a) (lev : Ja_value_d E a A)
    (pool : Dj_stock_d κ A G (fun f => M.mem f A)) :
    Dj_choice_d κ A G := by
  constructor
  · intro n f fg φ dp cp
    exact dj_trace_l Z oa lev pool.index f (fun r => ((pool.read _).mp (fg r)).2) φ dp cp
  · intro n f fg t ct φ dp cp
    have params r := ((pool.read _).mp (fg r)).2
    have closed := (Formula.existsMem_freeClosed t φ).mpr ⟨ct, cp⟩
    obtain_dep ⟨S, sA, read⟩ :=
      dj_trace_l Z oa lev pool.index f params (Formula.existsMem t φ) (.existsMem t dp) closed
    obtain_dep ⟨g, gA, fn, pick⟩ := dj_choose_witness_l Z oa lev pool.index sA
      (fun i hi => ((read i).mp hi).1) f params t ct φ dp cp (fun i hi => ((read i).mp hi).2)
    exact ⟨g, (pool.read g).mpr ⟨fn, gA⟩, fun i ik yes => pick i ((read i).mpr ⟨ik, yes⟩)⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
