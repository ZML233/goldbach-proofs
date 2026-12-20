import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUnion
import Conjectures.YesMetaSetTheory.EmptyParameterMembership.Proof

theorem Conjectures.YesMetaSetTheory.EmptyParameterMembership :
    ∀ {M : YesMetaZFC.SetTheory.Structure}, M.Models YesMetaZFC.SetTheory.KPi → ∀ {S x : M.Domain}, (∀ (t : M.Domain), ¬M.mem t S) → (YesMetaZFC.SetTheory.InnerModel.Relative.La_d S x ↔ YesMetaZFC.SetTheory.InnerModel.L_d x) ∧ (YesMetaZFC.SetTheory.InnerModel.Ja_member_d S x ↔ YesMetaZFC.SetTheory.InnerModel.L_d x) :=
  @YesMetaZFC.SetTheory.InnerModel.empty_parameter_membership_l
