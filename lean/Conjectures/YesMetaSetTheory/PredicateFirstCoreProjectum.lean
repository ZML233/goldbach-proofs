import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstCore
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstReduct
import Conjectures.YesMetaSetTheory.PredicateFirstCoreProjectum.PredicateCoreProjectum

theorem Conjectures.YesMetaSetTheory.PredicateFirstCoreProjectum :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {ω A α c U S ρ p H C D j b β V Q e R : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hU : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α U)
    (hs : YesMetaZFC.SetTheory.Internal.Spred_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c U A S)
    (hp : YesMetaZFC.SetTheory.InnerModel.Ra_p1_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) ω c U ρ p)
    (acc : YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) A α)
    (core : YesMetaZFC.SetTheory.InnerModel.Ra_c1_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) ω A α U ρ p H C D j b)
    (reduct : YesMetaZFC.SetTheory.InnerModel.Ra_r1_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) ω A α c U ρ p β V Q e R),
    ∃ u d T, YesMetaZFC.SetTheory.Internal.Spred_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) d C D T ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d u p j ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_pr1_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) ω d C ρ ∧ YesMetaZFC.SetTheory.InnerModel.Ra_r1_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) ω D b d C ρ u β V Q e R ∧
      (∀ x, M.mem x V → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x j) ∧ ∃ P, YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A V P ∧ YesMetaZFC.SetTheory.InnerModel.Ra_cut_d D V P := by
  intro M Z ω A α c U S ρ p H C D j b β V Q e R hw oa hU hs hp acc core reduct
  exact YesMetaZFC.SetTheory.InnerModel.Ra_c1_d.projectum_eq_of_acceptable_l Z hw oa hU hs hp acc core reduct
