import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import Conjectures.YesMetaSetTheory.JensenSteelJensenUltrapowerLowHeight.SmallUltrapowerHeight
import Conjectures.YesMetaSetTheory.JensenSteelJensenUltrapowerLowHeight.PredicateHeightCardinal
import Conjectures.YesMetaSetTheory.JensenSteelJensenUltrapowerLowHeight.JensenUltrapowerLowHeight

theorem Conjectures.YesMetaSetTheory.JensenSteelJensenUltrapowerLowHeight :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {ω μ L X R F c d Y S j Ω A α δ supportOrdinal : M.Domain},
  M.IsOmega ω →
  M.IsOrdinal α →
  YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α X →
  YesMetaZFC.SetTheory.InnerModel.Ra_height_d δ X →
  M.mem δ Ω →
  YesMetaZFC.SetTheory.Internal.Smem_d
    (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c X R →
  YesMetaZFC.SetTheory.Internal.Smem_d
    (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) d Y S →
  YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d
    (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω μ L F c d j →
  YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω μ L X F →
  M.IsUncountableCardinal
    (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω Ω →
  M.mem supportOrdinal Ω →
  M.MemberSubset L supportOrdinal →
  ∃ height, M.IsOrdinal height ∧ M.mem height Ω ∧
    ∀ a, M.mem a height ↔ M.mem a Y ∧ M.IsOrdinal a := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_predicate_ultrapower_low_height_l
