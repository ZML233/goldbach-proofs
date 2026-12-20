import YesMetaZFC.Model.Forcing.Collapse.Iteration
import YesMetaZFC.Model.Forcing.Collapse.PartialFunctionCertificate
import Conjectures.YesMetaSetTheory.LevyPairOrderExists.Proof

theorem Conjectures.YesMetaSetTheory.LevyPairOrderExists :
    ∀ {M : YesMetaZFC.SetTheory.Structure} (hZF : M.Models YesMetaZFC.SetTheory.ZF) (κ Y : M.Domain), ∃ B R, (∀ (p : M.Domain), M.mem p B ↔ ∃ μ, M.mem μ κ ∧ YesMetaZFC.Model.Forcing.Internal.Coll_d (YesMetaZFC.SetTheory.kpair_interpretation_l M hZF.left (YesMetaZFC.SetTheory.KP.exists_pair (YesMetaZFC.SetTheory.ZF.modelsKP hZF))) μ κ Y p) ∧ (∀ (p q : M.Domain), YesMetaZFC.Model.Forcing.Internal.Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p) ∧ YesMetaZFC.Model.Forcing.Internal.Cond_order_d M B R B :=
  @YesMetaZFC.Model.Forcing.Internal.levy_pair_order_exists_l
