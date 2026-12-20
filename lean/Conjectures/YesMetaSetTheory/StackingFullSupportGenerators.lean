import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderOrdinals
import Conjectures.YesMetaSetTheory.StackingFullSupportGenerators.ExtenderOrdinalImage
import Conjectures.YesMetaSetTheory.StackingFullSupportGenerators.ExtenderGenerators

theorem Conjectures.YesMetaSetTheory.StackingFullSupportGenerators :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  ∀ {ω κ X lam Y j A G T F : M.Domain} {P : M.Domain → Prop} {Q : M.Domain}
    (long : YesMetaZFC.SetTheory.InnerModel.Dj_real_d K κ X lam lam Y j A G T F)
    (hw : M.IsOmega ω) (oκ : M.IsOrdinal κ) (ωlam : M.mem ω lam) (κlam : M.mem κ lam)
    (limit : M.IsLimitOrdinal lam)
    (strong : M.IsStrongLimitCardinal I lam)
    (pool : YesMetaZFC.SetTheory.InnerModel.Dj_stock_d κ A G P) (sq : M.IsCartesianProduct I Q κ κ)
    (cq : P Q) (full : ∀ R, M.MemberSubset R Q → P R → M.mem R X)
    (inside : M.MemberSubset κ A)
    (admissible : ∀ f, M.mem f X → YesMetaZFC.SetTheory.InnerModel.Fn0_d κ κ f → P f),
      ∃ E, M.IsCofinalSubset E lam ∧ ∀ η, M.mem η E ↔
      M.mem η lam ∧ (η = κ ∨ M.mem κ η) ∧
        ¬ ∃ ξ, M.mem ξ η ∧ ∃ f, M.mem f G ∧ YesMetaZFC.SetTheory.InnerModel.Dj_realize_d F f ξ η := by
  intro M Z K I ω κ X lam Y j A G T F P Q long hw oκ ωlam κlam limit strong pool sq cq full inside admissible
  exact YesMetaZFC.SetTheory.InnerModel.stacking_full_support_generators_l Z long hw oκ ωlam κlam limit strong pool sq cq full inside admissible
