import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.DevlinDefStageConverse
import Conjectures.YesMetaSetTheory.SharpDevlinInternalMinimalCofinalCollapse.DevlinCanonicalInternalCofinal

/-! # 原极限 Def 嵌入的内部限制和最小层共尾坍塌 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- Devlin V.4.3 的原迹滤及函数商给出同一张实际内部初等限制图。
    该限制的临界点产生 V.4.2 的坐标及纯公式实数，再启动 V.2.16 的内部最小候选。
    最小候选的坐标枚举经同一凝聚图成为坍塌中的共尾枚举。 -/
theoremₛ sharp_devlin_def_stage_internal_cofinal_l
    {ω ν α A B E cA RA cB RB j γ γ' : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν)
    (lim : M.IsLimitOrdinal α) (thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α ν)
    (og : M.IsOrdinal γ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ν)
    (empty : ∀ x, ¬ M.mem x E)
    (source : Jpdef_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) lp_set_membership_schema (lp_set_membership_env_l E) ω α A)
    (trB : M.TransitiveSet B) (srcA : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cA A RA) (srcB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cB B RB)
    (elem : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω cA cB A B j) (row : Rd_entry_d γ γ' j) (seed : M.mem γ γ')
    (fixed : ∀ i, M.mem i γ → Rd_entry_d i i j) :
    ∃ θ κ Λ C X P U c R G d q Q T a Y f b S π r γ₁ c₀ R₀,
      M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ ω ∧ Sharp_gamma_type_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ θ κ ∧ M.IsCardinalSuccessor (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) Λ κ ∧
      Jh_value_d κ C ∧ Jh_value_d Λ X ∧ Source_d A γ P ∧
      (∀ s, M.mem s P ↔ L_d s ∧ M.MemberSubset s γ) ∧ Ed_filter_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) j γ γ U ∧ Rel_ultra_d γ P U ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R ∧ Rp_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ X U R d G q Q T ∧ Wf_rel_d Q T ∧ Wc_iso_d Q T Y f ∧
      J_d a Y ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b Y S ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c b X Y π ∧
      (∀ x y, Rd_entry_d x y π ↔ M.mem x X ∧
        ∃ g t, M.mem g G ∧ Rs_const_d γ x g ∧ Rd_entry_d g t q ∧ Rd_entry_d t y f) ∧
      Rd_entry_d C C π ∧ (∀ x y, Rd_entry_d x y r ↔ M.mem x C ∧ Rd_entry_d x y π) ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c₀ C R₀ ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c₀ c₀ C C r ∧
      ∃ hn : Nonempty {x // M.mem x C}, ∃ δ₀ : (rt_model_l C hn).Domain,
        ∃ e : (rt_model_l C hn).Domain → (rt_model_l C hn).Domain,
          δ₀.val = γ ∧ Pe_d e ∧
          (∀ x y : (rt_model_l C hn).Domain, Rd_entry_d x.val y.val r ↔ e x = y) ∧
          (e δ₀).val = γ₁ ∧ M.mem γ γ₁ ∧
          (∀ x : (rt_model_l C hn).Domain, M.mem x.val γ → e x = x) ∧
          (∀ x : (rt_model_l C hn).Domain, M.mem x.val κ → Sharp_gamma_zero_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ x.val → e x = x) ∧
      ∃ G₀ d₀ E₀ H₀ real μ L H E₁ z V β W F Δ H₁ E₂ c₁ R₁,
        M.mem d₀ C ∧ (∀ x, ¬ M.mem x d₀) ∧ M.MemberSubset H₀ C ∧
        M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E₀ θ H₀ ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E₀ θ ∧
        (∀ i y, Rd_entry_d i y E₀ ↔
          M.mem i θ ∧ Sharp_history_coordinate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c₀ C d₀ γ G₀ i y) ∧
        ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) H₀ ω ∧
        Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c₀ C d₀ d₀ H₀ ∧ Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω C R₀ H₀ real ∧
        Devlin_tail_maps_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c₀ C H₀ ∧
        SharpTailMoves_d (fun x : (rt_model_l C hn).Domain => M.mem x.val H₀) ∧
        M.IsLimitOrdinal μ ∧ Jh_value_d μ L ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c₁ L R₁ ∧ Devlin_tail_maps_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c₁ L H ∧
        (∀ p, M.mem p μ → ¬ Devlin_tail_candidate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω θ p) ∧
        ∃ hL : Nonempty {x // M.mem x L}, ∃ hz : M.mem z L,
          M.MemberSubset H L ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E₁ θ H ∧
          M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E₁ θ ∧
          SharpTailMoves_d (fun x : (rt_model_l L hL).Domain => M.mem x.val H) ∧
          (∀ x, ¬ M.mem x z) ∧
          SharpOrdinalHull_d hL (⟨z, hz⟩ : (rt_model_l L hL).Domain) H V ∧
          SharpHullCofinal_d V H ∧ SharpTermCofinal_d hL H ∧
          J_d β W ∧ Mc_iso_d V W F ∧ M.IsOrdinal Δ ∧
          (∀ x, M.mem x Δ ↔ M.mem x W ∧ M.IsOrdinal x) ∧
          M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E₂ θ H₁ ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E₂ θ ∧
          (∀ i y, Rd_entry_d i y E₂ ↔ ∃ x, Rd_entry_d i x E₁ ∧ Rd_entry_d x y F) ∧
          M.IsCofinalSubset H₁ Δ := by
  obtain_dep ⟨θ, κ, Λ, C, X, P, U, c, R, G, d, q, Q, T, a, Y, f, b, S, π, r, γ₁,
    first, typed, succ, layerC, layerX, field, allowed, trace, ultra, sourceX, power, wellFounded,
    collapsed, layerY, sourceY, graph, original, fixedC, injection, restricted,
    hn, δ₀, e, origin, elementary, reads, image, growth, lower, zero, _⟩ :=
    sharp_devlin_def_stage_converse_l ZC hw standard inf lim thin og small empty source
      trB srcA srcB elem row seed fixed
  have self : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω := ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (fun _ h => h)
  have regular := ZFC.hartogs_regular_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ZC hw ⟨ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw, self⟩ first
  obtain_dep ⟨τ, χ, U₀, F₀, W₀, _, _, oχ, base, history, top, point⟩ :=
    sharp_gamma_type_frame_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) typed
  have critical : M.IsOrdinal δ₀.val := by simpa only [origin] using og
  have moved : M.mem δ₀.val (e δ₀).val := by simpa only [origin, image] using growth
  have fixedLower (x : (rt_model_l C hn).Domain) (h : M.mem x.val δ₀.val) : e x = x :=
    lower x (by simpa only [origin] using h)
  have fixedZero (x : (rt_model_l C hn).Domain) (h : M.mem x.val κ)
      (t : Sharp_gamma_zero_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) δ₀.val x.val) : e x = x :=
    zero x h (by simpa only [origin] using t)
  have originalRoot (x : M.Domain) :
      M.mem x U₀ ↔ M.mem x χ ∧ M.mem δ₀.val x ∧ Sharp_gamma_zero_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) δ₀.val x := by
    simpa only [origin] using base x
  obtain_dep ⟨c₀, R₀, G₀, d₀, E₀, H₀, real, μ, L, H, E₁, z, V, β, W, F, Δ, H₁, E₂, c₁, R₁,
    sourceC, dC, emptyD, inside, initialEnum, initialInc, coordinates, indiscernible, code, internalMoves,
    limit, layer, sourceL, internalTail, least, hL, hz, subset, enum, inc, moves, emptyZ, shell,
    hullCofinal, termCofinal, stage, iso, ord, height, cofinalEnum, grows, rows, cofinal⟩ :=
    sharp_devlin_canonical_internal_cofinal_l ZC hw standard regular layerC δ₀ critical e elementary
      moved fixedLower fixedZero history oχ originalRoot top point
  have trC := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) layerC
  obtain_dep ⟨r', internal, restrictRead⟩ := graph.transitive_restrict_internal_l (ZFC.models_zf_l ZC) hw
    (jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) layerX) collapsed.transitive sourceX sourceY fixedC trC trC sourceC sourceC
  have same : r' = r := Structure.IsSetRelation.eq_of_pairMember_iff (ZFC.models_zf_l ZC).1 internal.1.1.1.1
    injection.1.1.1 (fun x y => (restrictRead x y).trans (restricted x y).symm)
  have internalRestriction : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c₀ c₀ C C r := same ▸ internal
  have graphOfE (x y : (rt_model_l C hn).Domain) : Rd_entry_d x.val y.val r ↔ e x = y := by
    refine ⟨fun xy => Subtype.ext (injection.1.1.2 x.val (e x).val y.val (reads x) xy), ?_⟩
    intro equal
    rw [← equal]
    exact reads x
  have coordinateRead i y : Rd_entry_d i y E₀ ↔
      M.mem i θ ∧ Sharp_history_coordinate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c₀ C d₀ γ G₀ i y := by
    simpa only [origin] using coordinates i y
  have uncountable : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) H₀ ω := by
    rintro ⟨_, inj⟩
    exact first.not_cardinalLessOrEqual (ZF.modelsKP (ZFC.models_zf_l ZC)) (ZF.exists_compositionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) initialEnum.1 inj)
  exact ⟨θ, κ, Λ, C, X, P, U, c, R, G, d, q, Q, T, a, Y, f, b, S, π, r, γ₁, c₀, R₀,
    first, typed, succ, layerC, layerX, field, allowed, trace, ultra, sourceX, power, wellFounded,
    collapsed, layerY, sourceY, graph, original, fixedC, restricted, sourceC, internalRestriction,
    hn, δ₀, e, origin, elementary, graphOfE, image, growth, lower, zero,
    G₀, d₀, E₀, H₀, real, μ, L, H, E₁, z, V, β, W, F, Δ, H₁, E₂, c₁, R₁,
    dC, emptyD, inside, initialEnum, initialInc, coordinateRead, uncountable, indiscernible, code,
    internalMoves, internalMoves.native_l (ZFC.models_zf_l ZC) hw sourceC hn, limit, layer, sourceL, internalTail, least,
    hL, hz, subset, enum, inc, moves, emptyZ, shell, hullCofinal, termCofinal,
    stage, iso, ord, height, cofinalEnum, grows, rows, cofinal⟩

end YesMetaZFC.SetTheory.InnerModel
