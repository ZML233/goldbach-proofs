import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHierarchy
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
import Conjectures.YesMetaSetTheory.SharpMomegaDerivedTopExtenderCoherence.TopExtender

theorem Conjectures.YesMetaSetTheory.SharpMomegaDerivedTopExtenderCoherence :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {ω A B P Q α β X Y j κ k L : M.Domain},
  M.IsOmega ω →
    M.IsOrdinal α →
      M.IsOrdinal β →
        YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α X →
          YesMetaZFC.SetTheory.InnerModel.Ja_value_d B β Y →
            YesMetaZFC.SetTheory.Internal.Spred_emb_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω X P Y Q j →
              YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) X j κ k →
                M.MemberSubset L k →
                  ∃ S F,
                    YesMetaZFC.SetTheory.Fseq_space_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω L S ∧
                      YesMetaZFC.SetTheory.LargeCardinal.Es_family_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) j κ L S F ∧
                        YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X F ∧ YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω κ L X F := by
  exact @YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_top_extender_l
