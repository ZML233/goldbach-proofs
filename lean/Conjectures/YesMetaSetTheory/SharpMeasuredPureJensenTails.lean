import Conjectures.YesMetaSetTheory.SharpMeasurableSourceAtCardinal.PureFormulaMeasurable
import Conjectures.YesMetaSetTheory.SharpMeasuredPureJensenTails.StretchedRealization

theorem Conjectures.YesMetaSetTheory.SharpMeasuredPureJensenTails :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC)
    {ω κ : M.Domain} (source : YesMetaZFC.SetTheory.InnerModel.Sharp_measurable_source_m ZC ω κ)
    (wf : WellFounded M.mem)
    (height : ∀ x, M.mem x κ ↔ M.mem x source.X ∧ M.IsOrdinal x),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
    (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l ZC))
  ∀ γ, M.IsOrdinal γ →
    ∃ α X c R B u H E : M.Domain,
      M.IsLimitOrdinal α ∧ M.mem γ α ∧ YesMetaZFC.SetTheory.InnerModel.Jh_value_d α X ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I c X R ∧ M.MemberSubset H X ∧
      M.MemberSubset B X ∧ M.mem u X ∧
      YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c X B u H ∧
      YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d I ω X R H source.real ∧
      M.IsSetBijectionFromTo I E α H ∧ M.IsNormalOrdinalSequence I E α ∧
      ∀ β a ν, M.IsLimitOrdinal β → M.PairMember I β a E →
        M.IsInfiniteCardinal I ω ν → M.CardinalLessOrEqual I β ν → M.CardinalLessOrEqual I a ν := by
  exact @YesMetaZFC.SetTheory.InnerModel.Sharp_measurable_source_m.pure_jensen_tails_l
