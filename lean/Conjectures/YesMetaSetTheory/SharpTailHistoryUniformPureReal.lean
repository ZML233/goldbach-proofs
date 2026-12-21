import Conjectures.YesMetaSetTheory.SharpDevlinTailHistoryCoordinates.TailCoordinates
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.PureFormulaReal
import Conjectures.YesMetaSetTheory.SharpTailHistoryUniformPureReal.TailReal

theorem Conjectures.YesMetaSetTheory.SharpTailHistoryUniformPureReal :
  ∀ {M : YesMetaZFC.SetTheory.Structure} {C : M.Domain}
    {hn : Nonempty {x // M.mem x C}}
    (ZC : M.Models YesMetaZFC.SetTheory.ZFC) {ω κ θ U F c R : M.Domain},
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
    (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l ZC))
  let N := YesMetaZFC.SetTheory.InnerModel.rt_model_l C hn
  let code (H D : M.Domain) : Prop :=
    ∀ v, M.mem v D ↔ M.mem v ω ∧
      ∃ a n l f r q, M.mem n ω ∧
        YesMetaZFC.SetTheory.Internal.Sc_num_d I ω a q ∧
        YesMetaZFC.SetTheory.Oc_pair_d I q n v ∧
        YesMetaZFC.SetTheory.Internal.Sformula_d I ω a l f r ∧
        YesMetaZFC.SetTheory.Internal.Sbound_d I f n ∧
        ∀ s, YesMetaZFC.SetTheory.InnerModel.Fn0_d n H s →
          M.IsIncreasingOrdinalSequence I s n →
          YesMetaZFC.SetTheory.Internal.Sft_query_d I ω C R a s
  M.IsOmega ω →
  YesMetaZFC.SetTheory.Internal.Omega_std_d ω →
  YesMetaZFC.SetTheory.Internal.Smem_d I c C R →
  M.IsCardinal I κ →
  M.mem ω κ →
  YesMetaZFC.SetTheory.InnerModel.Jh_value_d κ C →
  (∀ x, M.IsOrdinal x → (M.mem x C ↔ M.mem x κ)) →
  ∀ (γ : N.Domain), M.IsOrdinal γ.val →
  ∀ (e : N.Domain → N.Domain),
  YesMetaZFC.SetTheory.Pe_d e →
  M.mem γ.val (e γ).val →
  (∀ x : N.Domain, M.mem x.val γ.val → e x = x) →
  (∀ x : N.Domain, M.mem x.val U → e x = x) →
  (∀ x, M.mem x U → M.mem x κ ∧ M.IsCardinal I x) →
  YesMetaZFC.SetTheory.InnerModel.SharpTailHistory_d I θ U F →
  (∀ i V, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i V F → M.CardinalLessOrEqual I κ V) →
  M.IsLimitOrdinal θ →
  ∃ b E H, M.mem b C ∧ (∀ t, ¬ M.mem t b) ∧
    M.IsSetBijectionFromTo I E θ H ∧ M.IsIncreasingOrdinalSequence I E θ ∧
    (∀ i y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i y E ↔ M.mem i θ ∧
      YesMetaZFC.SetTheory.InnerModel.Sharp_history_coordinate_d I ω c C b γ.val F i y) ∧
    (∀ x, M.mem x H ↔ ∃ i, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x E) ∧
    (∀ x, M.mem x H → M.mem x κ ∧ M.mem γ.val x) ∧
    YesMetaZFC.SetTheory.Internal.Mc_shift_d I ω c C b b H ∧
    YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c C b b H ∧
    ∃ D, code H D ∧
    ∀ τ, M.mem τ θ → ∃ L w, M.MemberSubset L H ∧
      M.IsSetFunctionFromTo I w ω L ∧ M.IsIncreasingOrdinalSequence I w ω ∧
      (∀ x, M.mem x L ↔ ∃ i, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x w) ∧
      (∀ i x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x w ↔ M.mem i ω ∧
        ∃ a, M.IsOrdinalAddition I a τ i ∧
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a x E) ∧
      code L D := by
  intro M C hn ZC ω κ θ U F c R I N code
  intro hw standard model card wκ layer height γ critical e elementary moved
    fixedLower fixedBase base history large lim
  obtain ⟨b, E, H, D, hb, empty, bij, increasing, read, range, bounds, shift, ind, fullCode, windows⟩ :=
    @YesMetaZFC.SetTheory.InnerModel.sharp_tail_history_pure_real_l M C hn ZC ω κ θ U F c R hw standard model card wκ layer height γ critical
      e elementary moved fixedLower fixedBase base history large lim
  exact ⟨b, E, H, hb, empty, bij, increasing, read, range, bounds, shift, ind, D, fullCode, windows⟩
