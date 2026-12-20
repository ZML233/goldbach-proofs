import YesMetaZFC.Model.SetTheory.Relations.CollectCode
import Conjectures.YesMetaSetTheory.ClassPredicateRankCut
import Conjectures.YesMetaSetTheory.ClassPredicateRankSeparation.Proof

theorem Conjectures.YesMetaSetTheory.ClassPredicateRankSeparation :
    ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {n : Nat} (P : YesMetaZFC.SetTheory.Definitional.Project.UnarySchema n) (π : YesMetaZFC.SetTheory.Env M n) {r V : M.Domain}, YesMetaZFC.SetTheory.V_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) r V → ∀ (D : (YesMetaZFC.SetTheory.InnerModel.lp_model_l Z P π).Domain), M.mem D.val V → let N := YesMetaZFC.SetTheory.InnerModel.lp_model_l Z P π; have I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.InnerModel.lp_model_zf_l (φ := P) (ρ := π) Z)); ∃ (U T c R : N.Domain) (spec : YesMetaZFC.SetTheory.Internal.Spred_d I c U T R), (∀ (x : N.Domain), N.mem x U ↔ M.mem x.val V) ∧ (∀ (x : N.Domain), N.mem x T ↔ N.mem x U ∧ P.denote π x.val) ∧ ∀ {m : Nat} (p : YesMetaZFC.SetTheory.Definitional.Project.UnarySchema m) (η : YesMetaZFC.SetTheory.Env (YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := R) spec.left.right.left) m), ∃ E, ∀ (x : N.Domain), N.mem x E ↔ N.mem x D ∧ ∃ hx, p.denote η ⟨x, hx⟩ :=
  @YesMetaZFC.SetTheory.InnerModel.lp_rank_predicate_separation_l
