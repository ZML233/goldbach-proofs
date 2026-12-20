import Conjectures.YesMetaSetTheory.JensenSteelJensenUltrapowerLowHeight.SmallUltrapowerHeight
import Conjectures.YesMetaSetTheory.JensenSteelJensenUltrapowerLowHeight.PredicateHeightCardinal

/-! # 低高度 Jensen 源的实际超幂

由源层的实际序数截面取得整个源载体的外部大小界。派生支撑界与它共用一个
严格小于背景基数的无限基数，因而同一坍塌超幂也在背景高度以下。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 当源是高度低于 Ω 的谓词 Jensen 层，且支撑落在 Ω 以下的序数中时，
    现有有限支撑超幂的目标高度仍严格小于 Ω。 -/
theoremₛ js_predicate_ultrapower_low_height_l
    {ω μ L X R F c d Y S j Ω A α δ supportOrdinal : M.Domain}
    (hw : M.IsOmega ω) (oα : M.IsOrdinal α) (level : Ja_value_d A α X)
    (height : Ra_height_d δ X) (δΩ : M.mem δ Ω)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d j) (family : Em_source_d ω μ L X F)
    (background : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω Ω) (supportBelow : M.mem supportOrdinal Ω)
    (supports : M.MemberSubset L supportOrdinal) :
    ∃ height, M.IsOrdinal height ∧ M.mem height Ω ∧
      ∀ a, M.mem a height ↔ M.mem a Y ∧ M.IsOrdinal a := by
  obtain ⟨χ, χΩ, infinite, heightBound, f, supportBound⟩ :=
    ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z background.1.1 background.2 δΩ supportBelow
  obtainₛ g, inclusion := ⟪L ↪ supportOrdinal⟫ using (kp_pair_l (ZF.modelsKP Z)) via supports
  have supportSize := ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) inclusion supportBound
  have sourceSize := ja_cardinal_bound_by_height_l Z hw oα level height infinite heightBound
  exact js_ultrapower_low_height_l Z hw sourceCode targetCode actual family
    background.1 χΩ infinite supportSize sourceSize

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
