import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.DevlinDefStageConverse
import Conjectures.YesMetaSetTheory.SharpDevlinInternalMinimalCofinalCollapse.DevlinCanonicalInternalCofinal
import Conjectures.YesMetaSetTheory.SharpDevlinDefStageInternalCofinalCollapse.DevlinDefStageInternalCofinal

theorem Conjectures.YesMetaSetTheory.SharpDevlinDefStageInternalCofinalCollapse :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC)
    {ω ν α A B E cA RA cB RB j γ γ' : M.Domain}
    (hw : M.IsOmega ω) (standard : YesMetaZFC.SetTheory.Internal.Omega_std_d ω),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
    (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l ZC))
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  ∀ (inf : M.IsInfiniteCardinal I ω ν)
    (lim : M.IsLimitOrdinal α) (thin : ¬ M.CardinalLessOrEqual I α ν)
    (og : M.IsOrdinal γ) (small : M.CardinalLessOrEqual I γ ν)
    (empty : ∀ x, ¬ M.mem x E)
    (source : YesMetaZFC.SetTheory.InnerModel.Jpdef_value_d I YesMetaZFC.SetTheory.InnerModel.lp_set_membership_schema (YesMetaZFC.SetTheory.InnerModel.lp_set_membership_env_l E) ω α A)
    (trB : M.TransitiveSet B) (srcA : YesMetaZFC.SetTheory.Internal.Smem_d I cA A RA) (srcB : YesMetaZFC.SetTheory.Internal.Smem_d I cB B RB)
    (elem : YesMetaZFC.SetTheory.Internal.Smap_d I ω cA cB A B j) (row : entry γ γ' j) (seed : M.mem γ γ')
    (fixed : ∀ i, M.mem i γ → entry i i j),
  ∃ θ κ Λ C X P U c R G d q Q T a Y f b S π r γ₁ c₀ R₀ : M.Domain,
    M.IsHartogsNumber I θ ω ∧ YesMetaZFC.SetTheory.InnerModel.Sharp_gamma_type_d I γ θ κ ∧ M.IsCardinalSuccessor I Λ κ ∧
    YesMetaZFC.SetTheory.InnerModel.Jh_value_d κ C ∧ YesMetaZFC.SetTheory.InnerModel.Jh_value_d Λ X ∧ YesMetaZFC.SetTheory.FilterZF.Source_d A γ P ∧
    (∀ s, M.mem s P ↔ YesMetaZFC.SetTheory.InnerModel.L_d s ∧ M.MemberSubset s γ) ∧ YesMetaZFC.SetTheory.LargeCardinal.Ed_filter_d I j γ γ U ∧ YesMetaZFC.SetTheory.FilterZF.Rel_ultra_d γ P U ∧
    YesMetaZFC.SetTheory.Internal.Smem_d I c X R ∧ YesMetaZFC.SetTheory.Internal.Rp_model_d I γ X U R d G q Q T ∧ YesMetaZFC.SetTheory.Wf_rel_d Q T ∧ YesMetaZFC.SetTheory.Wc_iso_d Q T Y f ∧
    YesMetaZFC.SetTheory.InnerModel.J_d a Y ∧ YesMetaZFC.SetTheory.Internal.Smem_d I b Y S ∧ YesMetaZFC.SetTheory.Internal.Smap_d I ω c b X Y π ∧
    (∀ x y, entry x y π ↔ M.mem x X ∧
      ∃ g t, M.mem g G ∧ YesMetaZFC.SetTheory.Internal.Rs_const_d γ x g ∧ entry g t q ∧ entry t y f) ∧
    entry C C π ∧ (∀ x y, entry x y r ↔ M.mem x C ∧ entry x y π) ∧
    YesMetaZFC.SetTheory.Internal.Smem_d I c₀ C R₀ ∧ YesMetaZFC.SetTheory.Internal.Smap_d I ω c₀ c₀ C C r ∧
    ∃ hn : Nonempty {x // M.mem x C}, ∃ δ₀ : (YesMetaZFC.SetTheory.InnerModel.rt_model_l C hn).Domain,
      ∃ e : (YesMetaZFC.SetTheory.InnerModel.rt_model_l C hn).Domain → (YesMetaZFC.SetTheory.InnerModel.rt_model_l C hn).Domain,
        δ₀.val = γ ∧ YesMetaZFC.SetTheory.Pe_d e ∧
        (∀ x y : (YesMetaZFC.SetTheory.InnerModel.rt_model_l C hn).Domain, entry x.val y.val r ↔ e x = y) ∧
        (e δ₀).val = γ₁ ∧ M.mem γ γ₁ ∧
        (∀ x : (YesMetaZFC.SetTheory.InnerModel.rt_model_l C hn).Domain, M.mem x.val γ → e x = x) ∧
        (∀ x : (YesMetaZFC.SetTheory.InnerModel.rt_model_l C hn).Domain, M.mem x.val κ → YesMetaZFC.SetTheory.InnerModel.Sharp_gamma_zero_d I γ x.val → e x = x) ∧
    ∃ G₀ d₀ E₀ H₀ real μ L H E₁ z V β W F Δ H₁ E₂ c₁ R₁ : M.Domain,
      M.mem d₀ C ∧ (∀ x, ¬ M.mem x d₀) ∧ M.MemberSubset H₀ C ∧
      M.IsSetBijectionFromTo I E₀ θ H₀ ∧ M.IsIncreasingOrdinalSequence I E₀ θ ∧
      (∀ i y, entry i y E₀ ↔
        M.mem i θ ∧ YesMetaZFC.SetTheory.InnerModel.Sharp_history_coordinate_d I ω c₀ C d₀ γ G₀ i y) ∧
      ¬ M.CardinalLessOrEqual I H₀ ω ∧
      YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c₀ C d₀ d₀ H₀ ∧ YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d I ω C R₀ H₀ real ∧
      YesMetaZFC.SetTheory.InnerModel.Devlin_tail_maps_d I ω c₀ C H₀ ∧
      YesMetaZFC.SetTheory.InnerModel.SharpTailMoves_d (fun x : (YesMetaZFC.SetTheory.InnerModel.rt_model_l C hn).Domain => M.mem x.val H₀) ∧
      M.IsLimitOrdinal μ ∧ YesMetaZFC.SetTheory.InnerModel.Jh_value_d μ L ∧ YesMetaZFC.SetTheory.Internal.Smem_d I c₁ L R₁ ∧ YesMetaZFC.SetTheory.InnerModel.Devlin_tail_maps_d I ω c₁ L H ∧
      (∀ p, M.mem p μ → ¬ YesMetaZFC.SetTheory.InnerModel.Devlin_tail_candidate_d I ω θ p) ∧
      ∃ hL : Nonempty {x // M.mem x L}, ∃ hz : M.mem z L,
        M.MemberSubset H L ∧ M.IsSetBijectionFromTo I E₁ θ H ∧
        M.IsIncreasingOrdinalSequence I E₁ θ ∧
        YesMetaZFC.SetTheory.InnerModel.SharpTailMoves_d (fun x : (YesMetaZFC.SetTheory.InnerModel.rt_model_l L hL).Domain => M.mem x.val H) ∧
        (∀ x, ¬ M.mem x z) ∧
        YesMetaZFC.SetTheory.InnerModel.SharpOrdinalHull_d hL (⟨z, hz⟩ : (YesMetaZFC.SetTheory.InnerModel.rt_model_l L hL).Domain) H V ∧
        YesMetaZFC.SetTheory.InnerModel.SharpHullCofinal_d V H ∧ YesMetaZFC.SetTheory.InnerModel.SharpTermCofinal_d hL H ∧
        YesMetaZFC.SetTheory.InnerModel.J_d β W ∧ YesMetaZFC.SetTheory.Mc_iso_d V W F ∧ M.IsOrdinal Δ ∧
        (∀ x, M.mem x Δ ↔ M.mem x W ∧ M.IsOrdinal x) ∧
        M.IsSetBijectionFromTo I E₂ θ H₁ ∧ M.IsIncreasingOrdinalSequence I E₂ θ ∧
        (∀ i y, entry i y E₂ ↔ ∃ x, entry i x E₁ ∧ entry x y F) ∧
        M.IsCofinalSubset H₁ Δ := by
  intro M ZC ω ν α A B E cA RA cB RB j γ γ' hw standard I entry
  intro inf lim thin og small empty source trB srcA srcB elem row seed fixed
  exact YesMetaZFC.SetTheory.InnerModel.sharp_devlin_def_stage_internal_cofinal_l ZC
    hw standard inf lim thin og small empty source trB srcA srcB elem row seed fixed
