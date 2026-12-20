import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateClass
import YesMetaZFC.SetTheory.InnerModel.RankModel
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordBounded
import Conjectures.YesMetaSetTheory.ClassPredicateRankCut.Proof

theorem Conjectures.YesMetaSetTheory.ClassPredicateRankCut :
    ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {n : Nat} {φ : YesMetaZFC.SetTheory.Definitional.Project.UnarySchema n} {ρ : YesMetaZFC.SetTheory.Env M n} {r V : M.Domain}, YesMetaZFC.SetTheory.V_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) r V → ∃ D, YesMetaZFC.SetTheory.InnerModel.Lp_d φ ρ D ∧ ∀ (x : M.Domain), M.mem x D ↔ M.mem x V ∧ YesMetaZFC.SetTheory.InnerModel.Lp_d φ ρ x :=
  @YesMetaZFC.SetTheory.InnerModel.lp_rank_cut_l
