import YesMetaZFC.Model.SetTheory.EM.Indiscernibles
import YesMetaZFC.Model.SetTheory.Embedding.FiniteTruthTable
import YesMetaZFC.SetTheory.InnerModel.Jensen.ZF.Model
import Conjectures.YesMetaSetTheory.SharpLInternalTailNonconstructibility.Nonconstructibility

theorem Conjectures.YesMetaSetTheory.SharpLInternalTailNonconstructibility :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {D : M.Domain},
  (let L := YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z);
    ∀ (d w : L.Domain),
      d.val = D →
        L.IsOmega w →
          ∀ (γ : (YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)).Domain),
            (YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)).IsOrdinal γ →
              ∃ κ X c R B u H E,
                (YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)).IsLimitOrdinal κ ∧
                  (YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)).mem γ κ ∧
                    YesMetaZFC.SetTheory.InnerModel.Jh_value_d κ X ∧
                      YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.InnerModel.l_model_zf_l Z))) c X R ∧
                        (YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)).MemberSubset H X ∧
                          (YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)).MemberSubset B X ∧
                            (YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)).mem u X ∧
                              YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.InnerModel.l_model_zf_l Z))) w c X B u H ∧
                                (∀ (v : (YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)).Domain),
                                    (YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)).mem v d ↔
                                      (YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)).mem v w ∧
                                        ∃ a n l F r q,
                                          (YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)).mem n w ∧
                                            YesMetaZFC.SetTheory.Internal.Sc_num_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.InnerModel.l_model_zf_l Z))) w a q ∧
                                              YesMetaZFC.SetTheory.Oc_pair_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.InnerModel.l_model_zf_l Z))) q n v ∧
                                                YesMetaZFC.SetTheory.Internal.Sformula_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.InnerModel.l_model_zf_l Z))) w a l F r ∧
                                                  YesMetaZFC.SetTheory.Internal.Sbound_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.InnerModel.l_model_zf_l Z))) F n ∧
                                                    ∀ (s : (YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)).Domain),
                                                      YesMetaZFC.SetTheory.InnerModel.Fn0_d n H s →
                                                        YesMetaZFC.SetTheory.Structure.IsIncreasingOrdinalSequence
                                                            (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.InnerModel.l_model_zf_l Z))) s n →
                                                          YesMetaZFC.SetTheory.Internal.Sft_query_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.InnerModel.l_model_zf_l Z))) w X R a s) ∧
                                  YesMetaZFC.SetTheory.Structure.IsSetBijectionFromTo (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.InnerModel.l_model_zf_l Z))) E κ H ∧
                                    YesMetaZFC.SetTheory.Structure.IsNormalOrdinalSequence (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.InnerModel.l_model_zf_l Z))) E κ ∧
                                      ∀ (β a ν : (YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)).Domain),
                                        (YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)).IsLimitOrdinal β →
                                          YesMetaZFC.SetTheory.Structure.PairMember (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.InnerModel.l_model_zf_l Z))) β a E →
                                            YesMetaZFC.SetTheory.Structure.IsInfiniteCardinal (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.InnerModel.l_model_zf_l Z))) w ν →
                                              YesMetaZFC.SetTheory.Structure.CardinalLessOrEqual (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.InnerModel.l_model_zf_l Z))) β ν →
                                                YesMetaZFC.SetTheory.Structure.CardinalLessOrEqual (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.InnerModel.l_model_zf_l Z))) a ν) →
    ¬YesMetaZFC.SetTheory.InnerModel.L_d D := by
  exact @YesMetaZFC.SetTheory.InnerModel.sharp4L_not_constructible_of_internal_tails_l
