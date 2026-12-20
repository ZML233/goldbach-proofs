import YesMetaZFC.Model.Forcing.Collapse.Iteration
import YesMetaZFC.SetTheory.Card.BoundedComparison
import Conjectures.YesMetaSetTheory.LevyPairOrderExists
import Conjectures.YesMetaSetTheory.StackingLevyGroundSuccessor.LevyPairSuccessor

theorem Conjectures.YesMetaSetTheory.StackingLevyGroundSuccessor :
  ∀ {M : YesMetaZFC.SetTheory.Structure} {B R : M.Domain}
    {U : M.Domain → Prop} (C : M.Models YesMetaZFC.SetTheory.ZFC)
    (O : YesMetaZFC.Model.Forcing.Internal.Cond_order_d M B R B)
    (gen : YesMetaZFC.Model.Forcing.Internal.Generic_d M B R B U)
    {ω κ Y b : M.Domain},
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let E := YesMetaZFC.Model.Forcing.Internal.extension_l M Z B R B U
  let J := YesMetaZFC.SetTheory.kpair_interpretation_l E
    (YesMetaZFC.Model.Forcing.Internal.extension_ext_l O Z gen)
    (YesMetaZFC.Model.Forcing.Internal.internal_pair_l O Z gen)
  ∀ (hw : M.IsOmega ω) (wκ : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
    (Ysucc : M.IsCardinalSuccessor I Y κ)
    (conditions : ∀ p, M.mem p B ↔ ∃ μ, M.mem μ κ ∧
      YesMetaZFC.Model.Forcing.Internal.Coll_d I μ κ Y p)
    (order : ∀ p q, YesMetaZFC.Model.Forcing.Internal.Entry_d M p q R ↔
      M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    (hb : U b) (e : M.Domain → E.Domain)
    (checks : ∀ x t, YesMetaZFC.Model.Forcing.Internal.Check_d M b x t →
      YesMetaZFC.Model.Forcing.Internal.Qval_d M B R B U t (e x))
    (full : ∀ x y, E.mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)
    (inj : Function.Injective e),
    E.IsRegularCardinal J (e κ) ∧ E.IsCardinalOf J (e κ) (e Y) ∧
      ∃ η, E.IsCardinalSuccessor J η (e κ) ∧ E.mem (e Y) η := by
  intro M B R U C O gen ω κ Y b
  dsimp only
  intro hw wκ reg Ysucc conditions order hb e checks full inj
  exact YesMetaZFC.Model.Forcing.Internal.levy_pair_ground_successor_l C O gen hw wκ reg
    Ysucc conditions order hb e checks full inj
