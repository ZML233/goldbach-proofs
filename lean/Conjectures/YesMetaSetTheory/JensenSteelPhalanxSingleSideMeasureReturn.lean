import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalMeasure
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSingleSideMeasureReturn.PhalanxMeasureIndex
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSingleSideMeasureReturn.PhalanxMeasurableReturn

theorem Conjectures.YesMetaSetTheory.JensenSteelPhalanxSingleSideMeasureReturn :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l kp
  ∀ {ω Λ K X R K' Y S κ D e U : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω Λ K X R)
    (target : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω Λ K' Y S)
    (agree : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω Λ X Y)
    (ord : M.IsOrdinal κ) (small : M.MemberSubset κ Λ)
    (hκX : M.mem κ X) (hκY : M.mem κ Y)
    (power : YesMetaZFC.SetTheory.FilterZF.Source_d X κ D)
    (he : M.mem e X ∨ M.mem e Y) (index : M.IsSetInjectionFromTo I e D Λ)
    (hU : M.mem U X)
    (measure : YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d
      (M := YesMetaZFC.SetTheory.InnerModel.rt_model_l X ⟨⟨κ, hκX⟩⟩) ⟨κ, hκX⟩ ⟨U, hU⟩),
    M.mem D Y ∧ YesMetaZFC.SetTheory.FilterZF.Source_d Y κ D ∧ M.mem e Y ∧
    (∃ hu : M.mem U Y, YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d
      (M := YesMetaZFC.SetTheory.InnerModel.rt_model_l Y ⟨⟨κ, hκY⟩⟩) ⟨κ, hκY⟩ ⟨U, hu⟩) ∧
    (YesMetaZFC.SetTheory.LargeCardinal.Measurable_d
      (YesMetaZFC.SetTheory.Internal.rt_pair_l source.transitive ⟨⟨κ, hκX⟩⟩ Z.1 (source.algebra_l kp).pair) ⟨κ, hκX⟩ →
    YesMetaZFC.SetTheory.LargeCardinal.Measurable_d
      (YesMetaZFC.SetTheory.Internal.rt_pair_l target.transitive ⟨⟨κ, hκY⟩⟩ Z.1 (target.algebra_l kp).pair) ⟨κ, hκY⟩) := by
  intro M Z
  dsimp only
  intro ω Λ K X R K' Y S κ D e U source target agree ord small hκX hκY power he index hU measure
  obtain ⟨hDY, targetPower, heY, returned⟩ :=
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_numbered_measure_return_l
      Z source target agree ord small hκX hκY power he index hU measure
  refine ⟨hDY, targetPower, heY, returned, ?_⟩
  intro measurable
  exact (YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_numbered_measurable_return_l
    Z source target agree ord small hκX hκY power he index hU measure measurable).2
