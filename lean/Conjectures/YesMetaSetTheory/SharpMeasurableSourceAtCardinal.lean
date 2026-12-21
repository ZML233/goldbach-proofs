import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.PureFormulaReal
import Conjectures.YesMetaSetTheory.SharpEmLongQuotientCollapse.BlueprintLongSetCollapse
import Conjectures.YesMetaSetTheory.SharpMeasurableSourceAtCardinal.PureFormulaMeasurableHeight

theorem Conjectures.YesMetaSetTheory.SharpMeasurableSourceAtCardinal :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC)
    {ω κ : M.Domain},
    let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
    let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
    M.IsOmega ω → YesMetaZFC.SetTheory.LargeCardinal.Measurable_d I κ →
    ∃ X B c R U H E T J Δ real : M.Domain,
      M.IsOmega ω ∧ M.IsCardinal I κ ∧ M.mem ω κ ∧
      YesMetaZFC.SetTheory.InnerModel.J_d κ X ∧ M.MemberSubset κ X ∧
      (∀ x, ¬ M.mem x B) ∧ YesMetaZFC.SetTheory.Internal.Smem_d I c X R ∧
      YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d κ U ∧ M.mem H U ∧
      M.IsSetBijectionFromTo I E κ H ∧ M.IsIncreasingOrdinalSequence I E κ ∧
      YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c X B B H ∧
      (∃ C S D K, YesMetaZFC.SetTheory.Internal.Wsk_d I ω c X B C S T D K) ∧
      (∃ C Q S P T' A F, YesMetaZFC.SetTheory.Internal.Mc_family_d Kp ω κ c X B B C Q S P T' J A F) ∧
      YesMetaZFC.SetTheory.Internal.Bp_set_d I ω c X B B H J Δ ∧
      YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d I ω X R H real ∧
      (∀ x, M.mem x κ ↔ M.mem x X ∧ M.IsOrdinal x) ∧ M.IsCofinalSubset H κ := by
  exact fun {M} ZC {ω κ} hw measurable => by
    obtain ⟨source, index, height, cofinal⟩ :=
      YesMetaZFC.SetTheory.InnerModel.sharp_measurable_source_at_cardinal_l ZC hw measurable
    have layer : YesMetaZFC.SetTheory.InnerModel.J_d κ source.X :=
      Eq.mp (congrArg
        (fun a : M.Domain => YesMetaZFC.SetTheory.InnerModel.J_d (M := M) a source.X)
        index) source.layer
    exact ⟨source.X, source.B, source.c, source.R, source.U, source.H, source.E,
      source.T, source.J, source.Δ, source.real, source.omega, source.cardinal, source.above,
      layer, source.ordinals, source.empty, source.src, source.measure, source.large,
      source.enumeration, source.increasing, source.indiscernible, source.weak,
      source.family, source.blueprint, source.code, height, cofinal⟩
