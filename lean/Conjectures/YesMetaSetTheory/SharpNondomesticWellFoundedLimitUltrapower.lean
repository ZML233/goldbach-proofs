import Conjectures.YesMetaSetTheory.SharpNondomesticLimitFullLengthMeasureRows.TopExtenderPredicateHistory
import Conjectures.YesMetaSetTheory.SharpNondomesticWellFoundedLimitUltrapower.TopExtenderClassLimit

theorem Conjectures.YesMetaSetTheory.SharpNondomesticWellFoundedLimitUltrapower :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {ω c₀ α T Q G E C : M.Domain}
    (h : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (wf : YesMetaZFC.SetTheory.LargeCardinal.It_wf_branch_d Z ω α T Q G α) (dc : YesMetaZFC.SetTheory.Dc_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω) (bounded : ∀ B, YesMetaZFC.SetTheory.InnerModel.Fn0_d ω α B → ∃ i, M.mem i α ∧ ∀ n j, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n j B → M.mem j i),
    ∃ d N W P ν J Λ A F K₀ O Z₀ D p H R q b B S,
      YesMetaZFC.SetTheory.LargeCardinal.It_cone_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω α Q G d N W P ∧ YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) d N W ∧
      M.IsCofinalOrdinalSequence (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) C α ν ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω ν J N W ∧
      M.IsOrdinal Λ ∧ M.mem ν Λ ∧ YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_d N F A ∧
      YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω ν Λ N F ∧ YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω ν Λ N F ∧
      YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω ν Λ N W F K₀ O Z₀ D p H R ∧ YesMetaZFC.SetTheory.Internal.Di_limit_d D p H R q B S ∧
      YesMetaZFC.SetTheory.Internal.Smdl_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) b B S ∧ YesMetaZFC.SetTheory.Internal.Di_elementary_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω O D p H R ∧ YesMetaZFC.SetTheory.Wf_rel_d B S ∧
      ∃ d' j, YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω ν Λ F d d' j ∧ YesMetaZFC.SetTheory.LargeCardinal.It_source_d Z ω d' := by
  exact @YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d.well_founded_limit_ultrapower_of_omega_bounded_l
