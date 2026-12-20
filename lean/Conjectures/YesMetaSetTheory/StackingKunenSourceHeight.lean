import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.Card.PowerFunction
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity
import YesMetaZFC.SetTheory.Hereditary
import Conjectures.YesMetaSetTheory.StackingKunenSourceHeight.WeakCompactHeight

theorem Conjectures.YesMetaSetTheory.StackingKunenSourceHeight :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC),
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l C))
    ∀ {ω κ : M.Domain}
      (hw : M.IsOmega ω) (above : M.mem ω κ)
      (regular : M.IsRegularCardinal I κ) (strong : M.IsStrongLimitCardinal I κ),
      ∃ θ H, (YesMetaZFC.SetTheory.Internal.Sc_inaccessible_check_d I ω κ ∧ M.mem κ θ ∧
        M.IsRegularCardinal I θ ∧ YesMetaZFC.SetTheory.H_d I θ H ∧
        ∃ P μ, M.IsPowerSetOf P κ ∧ M.mem μ θ ∧
          M.CardinalLessOrEqual I P μ) ∧
        ∀ δ η F, M.mem δ κ → M.mem η θ → M.IsFunctionSpace I F δ η →
          ∃ μ, M.mem μ θ ∧ M.CardinalLessOrEqual I F μ := by
  exact @YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenSourceHeight.stacking_kunen_source_height_l
