import Conjectures.YesMetaSetTheory.FirstReductFixedInitialLayer
import Conjectures.YesMetaSetTheory.FirstReductFixedSuccessorLayer.Proof

theorem Conjectures.YesMetaSetTheory.FirstReductFixedSuccessorLayer :
    ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {ω A a c U ρ p H C D j b i V Q e R W : M.Domain}, M.IsOmega ω → M.IsOrdinal a → YesMetaZFC.SetTheory.InnerModel.Ja_value_d A a U → YesMetaZFC.SetTheory.InnerModel.Ra_c1_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) ω A a U ρ p H C D j b → YesMetaZFC.SetTheory.InnerModel.Ra_r1_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) ω A a c U ρ p i V Q e R → M.mem i a → M.mem i ρ → (∃ t, M.mem t i) → YesMetaZFC.SetTheory.InnerModel.Ja_step_d A V W → YesMetaZFC.SetTheory.InnerModel.Ja_step_d D V W ∧ M.MemberSubset W H ∧ (∀ (x : M.Domain), M.mem x W → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x j) ∧ ∃ T, YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A W T ∧ YesMetaZFC.SetTheory.InnerModel.Ra_cut_d D W T :=
  @YesMetaZFC.SetTheory.InnerModel.Ra_c1_d.fixed_reduct_successor_l
