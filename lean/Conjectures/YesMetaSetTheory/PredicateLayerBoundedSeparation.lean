import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTraceDelta
import Conjectures.YesMetaSetTheory.PredicateLayerBoundedSeparation.Proof

theorem Conjectures.YesMetaSetTheory.PredicateLayerBoundedSeparation :
    ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {A a C B c R D : M.Domain}, M.IsOrdinal a → YesMetaZFC.SetTheory.InnerModel.Ja_value_d A a C → ∀ (hs : YesMetaZFC.SetTheory.Internal.Spred_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c C B R), (∀ (t : M.Domain), M.mem t C → (M.mem t A ↔ M.mem t B)) → M.mem D C → ∀ {n : Nat} {p : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 (n + 1)}, YesMetaZFC.SetTheory.InnerModel.Pr_delta_d p → YesMetaZFC.SetTheory.Definitional.Formula.FreeClosed p → ∀ (σ : YesMetaZFC.SetTheory.Env (YesMetaZFC.SetTheory.Internal.smdl_structure_l (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) (R := R) hs.left.right.left) n), ∃ E, M.mem E C ∧ ∀ (x : { t // M.mem t C }), M.mem x.val E ↔ M.mem x.val D ∧ YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies (σ.push x) p :=
  @YesMetaZFC.SetTheory.InnerModel.ja_predicate_separation_l
