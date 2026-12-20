import Conjectures.YesMetaSetTheory.TransitiveSeedDefJensenHierarchy.SeedDefClass
import Conjectures.YesMetaSetTheory.RelativeEmptyDefModelsEqualL.DefParameterAgreement

theorem Conjectures.YesMetaSetTheory.RelativeEmptyDefModelsEqualL :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {ω E : M.Domain} (hw : M.IsOmega ω) (transitive : M.TransitiveSet E)
    (empty : ∀ x : M.Domain, ¬ M.mem x E),
  YesMetaZFC.SetTheory.InnerModel.Relative.jrdef_model_l Z hw transitive =
      YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z) ∧
    YesMetaZFC.SetTheory.InnerModel.jpdef_reduct_l Z
      YesMetaZFC.SetTheory.InnerModel.lp_set_membership_schema
      (YesMetaZFC.SetTheory.InnerModel.lp_set_membership_env_l E) hw =
      YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z) := by
  exact @YesMetaZFC.SetTheory.InnerModel.empty_def_parameter_models_eq_l
