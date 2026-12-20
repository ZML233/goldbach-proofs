import YesMetaZFC.SetTheory.Card.Cantor
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Card.PowerBound
import YesMetaZFC.SetTheory.Collapse.NumericReference
import YesMetaZFC.SetTheory.Hereditary
import YesMetaZFC.SetTheory.InnerModel.Recursion.Injection
import Conjectures.YesMetaSetTheory.StackingKunenHereditaryTarget.HereditaryPowerBound

theorem Conjectures.YesMetaSetTheory.StackingKunenHereditaryTarget :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC),
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l C))
    ∀ {ω θ T γ : M.Domain}
      (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω γ)
      (lim : M.IsLimitOrdinal θ) (hT : YesMetaZFC.SetTheory.H_d I θ T)
      (bound : ∃ P μ, M.IsPowerSetOf P γ ∧ M.mem μ θ ∧ M.CardinalLessOrEqual I P μ),
      ∃ χ H, M.mem χ θ ∧ M.mem χ T ∧ M.mem H T ∧
        M.IsHartogsNumber I χ γ ∧ YesMetaZFC.SetTheory.H_d I χ H := by
  exact @YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenHereditaryTarget.stacking_kunen_hereditary_target_power_l
