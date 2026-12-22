import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalMeasure
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxNormalMeasureReturn.PhalanxMeasureSequence
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxNormalMeasureReturn.PhalanxMeasureReturn

theorem Conjectures.YesMetaSetTheory.JensenSteelPhalanxNormalMeasureReturn :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω Λ K X R K' Y S κ D e U : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω Λ K X R)
    (target : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω Λ K' Y S)
    (agree : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω Λ X Y)
    (ord : M.IsOrdinal κ) (small : M.MemberSubset κ Λ)
    (hκX : M.mem κ X) (hκY : M.mem κ Y)
    (power : YesMetaZFC.SetTheory.FilterZF.Source_d X κ D)
    (eX : M.mem e X) (eY : M.mem e Y) (index : M.IsSetInjectionFromTo I e D Λ)
    (hU : M.mem U X)
    (measure : YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d
      (M := YesMetaZFC.SetTheory.InnerModel.rt_model_l X ⟨⟨κ, hκX⟩⟩) ⟨κ, hκX⟩ ⟨U, hU⟩),
    ∃ hu : M.mem U Y, YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d
      (M := YesMetaZFC.SetTheory.InnerModel.rt_model_l Y ⟨⟨κ, hκY⟩⟩) ⟨κ, hκY⟩ ⟨U, hu⟩ := by
  intro M Z
  dsimp only
  intro ω Λ K X R K' Y S κ D e U source target agree ord small hκX hκY power eX eY index hU measure
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_same_measure_return_l
    Z source target agree ord small hκX hκY power eX eY index hU measure
