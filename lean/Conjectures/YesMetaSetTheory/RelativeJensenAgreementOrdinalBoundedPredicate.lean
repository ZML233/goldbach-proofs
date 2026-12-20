import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateModel
import YesMetaZFC.SetTheory.InnerModel.Relative.SeedAbsoluteness
import Conjectures.YesMetaSetTheory.RelativeJensenAgreementOrdinalBoundedPredicate.PredicateSeedAgreement

theorem Conjectures.YesMetaSetTheory.RelativeJensenAgreementOrdinalBoundedPredicate :
  ∀ {M : YesMetaZFC.SetTheory.Structure},
  M.Models YesMetaZFC.SetTheory.ZF →
    ∀ {A S a : M.Domain},
      YesMetaZFC.SetTheory.Tc_d A S →
        M.IsOrdinal a →
          M.MemberSubset A a →
            ∀ (x : M.Domain),
              YesMetaZFC.SetTheory.InnerModel.Relative.La_d S x ↔ YesMetaZFC.SetTheory.InnerModel.Ja_member_d A x := by
  exact @YesMetaZFC.SetTheory.InnerModel.la_iff_ja_of_ordinal_bound_l
