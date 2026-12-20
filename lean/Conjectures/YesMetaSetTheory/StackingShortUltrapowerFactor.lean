import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderCollapse
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderCutpointClosure
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderFactorGraph
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderShortCollapse
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderCutpointCoordinates
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderJensenCoordinates
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderCardinalCoordinates
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderCoordinateValue
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderFactorOrdinals
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderEmptyFragment
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderEmptySupport
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderFullSupport

theorem Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {κ X lam α β Y j A G V F T H : M.Domain},
    YesMetaZFC.SetTheory.InnerModel.Dj_real_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) κ X lam α Y j A G V F →
    YesMetaZFC.SetTheory.InnerModel.Dj_real_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) κ X lam β Y j A G T H →
    M.MemberSubset α β →
    ∃ e, M.IsSetInjectionFromTo (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) e V T ∧
      (∀ x y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y e ↔
        ∃ f, M.mem f G ∧ ∃ ξ, M.mem ξ α ∧ YesMetaZFC.SetTheory.InnerModel.Dj_realize_d F f ξ x ∧ YesMetaZFC.SetTheory.InnerModel.Dj_realize_d H f ξ y) ∧
      ∀ x x' y y', YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y e → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x' y' e → (M.mem x x' ↔ M.mem y y') := by
  intro M Z κ X lam α β Y j A G V F T H short long sub
  exact YesMetaZFC.SetTheory.InnerModel.Dj_real_d.support_factor_l Z short long sub
