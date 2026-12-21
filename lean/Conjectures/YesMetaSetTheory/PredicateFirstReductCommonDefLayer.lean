import Conjectures.YesMetaSetTheory.FirstReductFixedInitialLayer.Proof
import Conjectures.YesMetaSetTheory.PredicateDefJensenHierarchy
import Conjectures.YesMetaSetTheory.PredicateFirstReductCommonDefLayer.PredicateMasterCodeSuccessor
import Conjectures.YesMetaSetTheory.PredicateFirstReductCommonDefLayer.PredicateReductInDef

theorem Conjectures.YesMetaSetTheory.PredicateFirstReductCommonDefLayer :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {ω A α c C T S ρ p : M.Domain},
  let k := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l k
  M.IsOmega ω →
  M.IsOrdinal α →
  YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α C →
  YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A C T →
  YesMetaZFC.SetTheory.Internal.Spred_d I c C T S →
  (M.mem ρ C ∧ M.mem p C) →
  YesMetaZFC.SetTheory.InnerModel.Ra_p1_d k ω c C ρ p →
  ∃ β B Q d R D b W δ V,
    YesMetaZFC.SetTheory.InnerModel.Ra_r1_d k ω A α c C ρ p β B Q d R ∧
    YesMetaZFC.SetTheory.InnerModel.Jpdef_step_d I ω C T D ∧ M.mem Q D ∧
    M.IsOrdinal b ∧ M.SuccessorOf b α ∧
    YesMetaZFC.SetTheory.InnerModel.Ja_value_d A b W ∧ M.mem Q W ∧
    (∀ i X, M.mem i b → YesMetaZFC.SetTheory.InnerModel.Ja_value_d A i X → ¬ M.mem Q X) ∧
    M.IsOrdinal δ ∧ YesMetaZFC.SetTheory.InnerModel.Jpdef_value_d I
      YesMetaZFC.SetTheory.InnerModel.lp_set_membership_schema
      (YesMetaZFC.SetTheory.InnerModel.lp_set_membership_env_l A) ω δ V ∧
    M.mem W V ∧ M.mem C V ∧ M.mem T V ∧ M.mem B V ∧ M.mem Q V ∧ M.mem D V := by
  intro M Z ω A α c C T S ρ p k I hω hα hC hT hS hp hproj
  exact @YesMetaZFC.SetTheory.InnerModel.Ra_p1_d.reduct_in_def_l
    M Z ω A α c C T S ρ p hω hα hC hT hS hp.1 hp.2 hproj
