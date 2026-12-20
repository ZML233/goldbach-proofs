import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInitialAgreement
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRestriction
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstCore
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstReduct
import Conjectures.YesMetaSetTheory.FirstReductFixedInitialLayer.Proof

theorem Conjectures.YesMetaSetTheory.FirstReductFixedInitialLayer :
    ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {ω A a c U ρ p H C D j b i V Q e R : M.Domain}, M.IsOmega ω → M.IsOrdinal a → YesMetaZFC.SetTheory.InnerModel.Ja_value_d A a U → YesMetaZFC.SetTheory.InnerModel.Ra_c1_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) ω A a U ρ p H C D j b → YesMetaZFC.SetTheory.InnerModel.Ra_r1_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) ω A a c U ρ p i V Q e R → M.mem i a → M.mem i ρ → (∃ t, M.mem t i) → YesMetaZFC.SetTheory.InnerModel.Ja_value_d D i V ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d V V j ∧ (∀ (x : M.Domain), M.mem x V → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x j) ∧ ∃ T, YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A V T ∧ YesMetaZFC.SetTheory.InnerModel.Ra_cut_d D V T :=
  @YesMetaZFC.SetTheory.InnerModel.Ra_c1_d.fixed_reduct_carrier_l
