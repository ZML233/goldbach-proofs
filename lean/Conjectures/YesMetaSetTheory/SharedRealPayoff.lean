import YesMetaZFC.SetTheory.InnerModel.Relative.PayoffImage
import YesMetaZFC.SetTheory.Ord.Code.Enumeration
import YesMetaZFC.SetTheory.TransitiveClosureImage
import Conjectures.YesMetaSetTheory.SharedRealPayoff.Proof

theorem Conjectures.YesMetaSetTheory.SharedRealPayoff :
    ∀ {M : YesMetaZFC.SetTheory.Structure} {N : YesMetaZFC.SetTheory.Structure} {D : YesMetaZFC.SetTheory.Structure} (hM : M.Models YesMetaZFC.SetTheory.ZF) (hN : N.Models YesMetaZFC.SetTheory.ZF), D.Models YesMetaZFC.SetTheory.ZF → ∀ (e : M.Domain → D.Domain), Function.Injective e → (∀ (a : M.Domain) (y : D.Domain), D.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y) → ∀ (f : N.Domain → D.Domain), Function.Injective f → (∀ (a : N.Domain) (y : D.Domain), D.mem y (f a) ↔ ∃ b, N.mem b a ∧ f b = y) → ∀ {φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 4}, YesMetaZFC.SetTheory.Definitional.Formula.FreeClosed φ → ∀ {ω B S a c A : M.Domain} {ν C T b d : N.Domain}, YesMetaZFC.SetTheory.InnerModel.Relative.Lr_seed_d hM ω B S → YesMetaZFC.SetTheory.InnerModel.Relative.Lr_seed_d hN ν C T → e B = f C → e a = f b → e c = f d → N.mem b C → YesMetaZFC.SetTheory.InnerModel.Relative.Jp_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP hM)) φ S B a c A → ∃ A', YesMetaZFC.SetTheory.InnerModel.Relative.Lr_d hN A' ∧ YesMetaZFC.SetTheory.InnerModel.Relative.Jp_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP hN)) φ T C b d A' ∧ f A' = e A :=
  @YesMetaZFC.SetTheory.InnerModel.Relative.jp_common_real_payoff_l
