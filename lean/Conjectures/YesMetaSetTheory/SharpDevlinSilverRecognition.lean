import Conjectures.YesMetaSetTheory.SharpDevlinDefIndiscerniblesFullL.DevlinDefIndiscerniblesFullL
import Conjectures.YesMetaSetTheory.SharpDevlinSilverRecognition.DevlinIndexedTruth
import Conjectures.YesMetaSetTheory.SharpDevlinSilverRecognition.DevlinSilverRigidity
import Conjectures.YesMetaSetTheory.SharpDevlinSilverRecognition.DevlinSilverRecognition

theorem Conjectures.YesMetaSetTheory.SharpDevlinSilverRecognition :
  ∀ {M : YesMetaZFC.SetTheory.Structure} {ZC : M.Models YesMetaZFC.SetTheory.ZFC}
  {ω κ₀ κ₁ : M.Domain}
  {source₀ : YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_source_m ZC ω κ₀}
  {source₁ : YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_source_m ZC ω κ₁}
  (left : YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_l_shift_m ZC source₀)
  (right : YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_l_shift_m ZC source₁)
  (wf : WellFounded M.mem),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  source₀.real = source₁.real ∧ ¬ YesMetaZFC.SetTheory.InnerModel.L_d source₀.real ∧
  left.generator = right.generator ∧ left.map = right.map ∧ left.critical = right.critical ∧
  ∀ a : {a : M.Domain // M.IsUncountableCardinal I ω a},
    let A := left.stages a
    let B := right.stages a
    A.U = B.U ∧ A.generator_graph = B.generator_graph ∧ A.generator_range = B.generator_range ∧
    A.graph = B.graph ∧
    YesMetaZFC.SetTheory.InnerModel.Jpdef_value_d I
      YesMetaZFC.SetTheory.InnerModel.lp_set_membership_schema
      (YesMetaZFC.SetTheory.InnerModel.lp_set_membership_env_l source₀.B) ω a.val A.U ∧
    YesMetaZFC.SetTheory.Ideal.Oc_club_d a.val A.generator_range ∧
    ¬ M.CardinalLessOrEqual I A.generator_range ω ∧
    ∃ c R : M.Domain,
      YesMetaZFC.SetTheory.Internal.Smem_d I c A.U R ∧ M.mem source₀.B A.U ∧
      YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c A.U source₀.B source₀.B A.generator_range ∧
      YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d I ω A.U R A.generator_range source₀.real ∧
      YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d I ω B.U R B.generator_range source₁.real ∧
      ∀ real, YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d I ω A.U R A.generator_range real →
        ¬ YesMetaZFC.SetTheory.InnerModel.L_d real := by
  intro M ZC ω κ₀ κ₁ source₀ source₁ left right wf
  exact YesMetaZFC.SetTheory.InnerModel.sharp_devlin_silver_recognition_l left right wf
