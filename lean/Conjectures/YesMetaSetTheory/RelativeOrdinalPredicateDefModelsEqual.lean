import Conjectures.YesMetaSetTheory.TransitiveSeedDefJensenHierarchy.SeedDefClass
import Conjectures.YesMetaSetTheory.RelativeOrdinalPredicateDefModelsEqual.DefParameterAgreement

theorem Conjectures.YesMetaSetTheory.RelativeOrdinalPredicateDefModelsEqual :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {ω A S a : M.Domain} (hw : M.IsOmega ω) (tc : YesMetaZFC.SetTheory.Tc_d A S)
    (oa : M.IsOrdinal a) (subset : M.MemberSubset A a),
  YesMetaZFC.SetTheory.InnerModel.Relative.jrdef_model_l Z hw tc.1 =
    YesMetaZFC.SetTheory.InnerModel.jpdef_reduct_l Z
      YesMetaZFC.SetTheory.InnerModel.lp_set_membership_schema
      (YesMetaZFC.SetTheory.InnerModel.lp_set_membership_env_l A) hw := by
  exact @YesMetaZFC.SetTheory.InnerModel.ordinal_predicate_def_models_eq_l
