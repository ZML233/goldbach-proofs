import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHierarchy
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Coordinates
import Conjectures.YesMetaSetTheory.SharpMomegaTopExtenderEvaluationFactor.TopExtenderFactor

theorem Conjectures.YesMetaSetTheory.SharpMomegaTopExtenderEvaluationFactor :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {ω A B P Q α β X Y j κ k L K R S F J O H D p T V q C W : M.Domain},
  M.IsOrdinal α →
    M.IsOrdinal β →
      YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α X →
        YesMetaZFC.SetTheory.InnerModel.Ja_value_d B β Y →
          YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω κ K X R →
            YesMetaZFC.SetTheory.Internal.Spred_emb_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω X P Y Q j →
              YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) X j κ k →
                M.MemberSubset L k →
                  YesMetaZFC.SetTheory.LargeCardinal.Es_family_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) j κ L S F →
                    YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X F →
                      YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω κ L X R F J O H D p T V →
                        YesMetaZFC.SetTheory.Internal.Di_limit_d D p T V q C W → YesMetaZFC.SetTheory.LargeCardinal.Ee_factor_d Z j Y q C W := by
  exact @YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_top_factor_l
