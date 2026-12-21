import Conjectures.YesMetaSetTheory.SharpMeasurableSourceAtCardinal.PureFormulaMeasurable
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.GeneratorCodeUniqueness

theorem Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC)
    {ω κ₀ κ₁ α ell : M.Domain},
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
      (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l ZC))
    ∀ (source₀ : YesMetaZFC.SetTheory.InnerModel.Sharp_measurable_source_m ZC ω κ₀)
      (source₁ : YesMetaZFC.SetTheory.InnerModel.Sharp_measurable_source_m ZC ω κ₁)
      (wf : WellFounded M.mem) (card : M.IsUncountableCardinal I ω α)
      (alephω : M.IsAlephNumber I ω ω ell) (below : M.MemberSubset ell α)
      (height₀ : ∀ x, M.mem x κ₀ ↔ M.mem x source₀.X ∧ M.IsOrdinal x)
      (height₁ : ∀ x, M.mem x κ₁ ↔ M.mem x source₁.X ∧ M.IsOrdinal x),
      source₀.real = source₁.real := by
  exact @YesMetaZFC.SetTheory.InnerModel.sharp_measurable_pure_real_unique_l
