import Conjectures.YesMetaSetTheory.SharpDevlinDefUltrapowerFromMovedOrdinal.DevlinDefStageLeastCritical
import Conjectures.YesMetaSetTheory.SharpDevlinDefStageInternalCofinalCollapse.DevlinDefStageInternalCofinal
import Conjectures.YesMetaSetTheory.SharpDevlinJensenSourceFullL.DevlinCofinalRemarkable

/-! # 从原 Def 图的小移动点构造全 L 移位 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- Devlin V.4.3 as a consumer of the cofinal collapse in V.2.16. A moving
    ordinal below the cardinality of the original Def layer supplies the least
    moving row of that graph. Its trace and function quotient give the actual
    internal restriction and the initial indiscernibles. The collapsed
    enumeration of the least tail candidate gives the real used on full L. -/
theoremₛ sharp_devlin_def_motion_full_l_l
    {ω α A B E cA RA cB RB j τ τ' κ₀ : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (lim : M.IsLimitOrdinal α) (empty : ∀ x, ¬ M.mem x E)
    (source : Jpdef_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) lp_set_membership_schema (lp_set_membership_env_l E) ω α A)
    (trB : M.TransitiveSet B) (srcA : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cA A RA) (srcB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cB B RB)
    (elem : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω cA cB A B j)
    (card : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ₀ α) (below : M.mem τ κ₀)
    (row : Rd_entry_d τ τ' j) (moved : τ' ≠ τ) :
    ∃ γ γ' ν θ κ Λ C X P U c R G d q Q T a Y f b S π r γ₁ c₀ R₀,
      M.IsOrdinal γ ∧ M.MemberSubset γ τ ∧ M.mem γ κ₀ ∧ M.mem ν κ₀ ∧
      M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ν ∧
      ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α ν ∧ Rd_entry_d γ γ' j ∧
      M.mem γ γ' ∧ (∀ i, M.mem i γ → Rd_entry_d i i j) ∧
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
      ∃ G₀ d₀ E₀ H₀ initialReal μ C₁ H E₁ z V β W F Δ H₁ E₂ c₁ R₁,
        M.mem d₀ C ∧ (∀ x, ¬ M.mem x d₀) ∧ M.MemberSubset H₀ C ∧
        M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E₀ θ H₀ ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E₀ θ ∧
        (∀ i y, Rd_entry_d i y E₀ ↔
          M.mem i θ ∧ Sharp_history_coordinate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c₀ C d₀ γ G₀ i y) ∧
        ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) H₀ ω ∧ Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c₀ C d₀ d₀ H₀ ∧
        Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω C R₀ H₀ initialReal ∧ Devlin_tail_maps_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c₀ C H₀ ∧
        SharpTailMoves_d (fun x : (rt_model_l C hn).Domain => M.mem x.val H₀) ∧
        M.IsLimitOrdinal μ ∧ Jh_value_d μ C₁ ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c₁ C₁ R₁ ∧ Devlin_tail_maps_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c₁ C₁ H ∧
        (∀ p, M.mem p μ → ¬ Devlin_tail_candidate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω θ p) ∧
        ∃ hC₁ : Nonempty {x // M.mem x C₁}, ∃ hz : M.mem z C₁,
          M.MemberSubset H C₁ ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E₁ θ H ∧
          M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E₁ θ ∧
          SharpTailMoves_d (fun x : (rt_model_l C₁ hC₁).Domain => M.mem x.val H) ∧
          (∀ x, ¬ M.mem x z) ∧
          SharpOrdinalHull_d hC₁ (⟨z, hz⟩ : (rt_model_l C₁ hC₁).Domain) H V ∧
          SharpHullCofinal_d V H ∧ SharpTermCofinal_d hC₁ H ∧
          J_d β W ∧ Mc_iso_d V W F ∧ M.IsOrdinal Δ ∧
          (∀ x, M.mem x Δ ↔ M.mem x W ∧ M.IsOrdinal x) ∧
          M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E₂ θ H₁ ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E₂ θ ∧
          (∀ i y, Rd_entry_d i y E₂ ↔ ∃ x, Rd_entry_d i x E₁ ∧ Rd_entry_d x y F) ∧
          M.IsCofinalSubset H₁ Δ ∧
          ∃ c₂ R₂ d₂ T₂ real, Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c₂ W R₂ ∧ M.mem d₂ W ∧ (∀ x, ¬ M.mem x d₂) ∧
            Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c₂ W d₂ d₂ H₁ ∧ Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω W R₂ H₁ real ∧
            Sharp_remarkable_formula_code_d (ZFC.models_zf_l ZC) ω T₂ real ∧
            ∃ (origin : Sharp_remarkable_source_m ZC ω Δ) (shift : Sharp_remarkable_l_shift_m ZC origin),
              origin.real = real ∧ origin.X = W ∧ origin.H = H₁ ∧ origin.T = T₂ ∧
              SharpOrderIndiscernible_d shift.generator ∧
              (∀ x : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain, SharpDefinableFrom_d (fun y => ∃ i, shift.generator i = y) x) ∧
              (∀ (h : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain → (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain), Pe_d h →
                (∀ i next, M.SuccessorOf next.val i.val → h (shift.generator i) = shift.generator next) →
                h = shift.map) := by
  obtain_dep ⟨γ, γ', ν, oγ, γτ, γκ, νκ, infinite, small, thin, leastRow, growth, fixed⟩ :=
    sharp_devlin_def_stage_least_critical_l (ZFC.models_zf_l ZC) hw source trB srcA srcB elem card below row moved
  have standard := (std_omega_acc_iff_l (ZF.modelsKP (ZFC.models_zf_l ZC)) hw).mp (wf.apply ω)
  obtain_dep ⟨θ, κ, Λ, C, X, P, U, c, R, G, d, q, Q, T, a, Y, f, b, S, π, r, γ₁, c₀, R₀,
    first, typed, succ, layerC, layerX, field, allowed, trace, ultra, srcX, power, wellFounded,
    collapsed, layerY, srcY, graph, original, fixedC, restricted, sourceC, restrictionGraph,
    hn, δ₀, e, originPoint, elementary, graphOfE, image, localGrowth, lower, zero,
    G₀, d₀, E₀, H₀, initialReal, μ, C₁, H, E₁, z, V, β, W, F, Δ, H₁, E₂, c₁, R₁,
    dC, emptyD, inside, initialEnum, initialInc, coordinateRead, uncountable, indiscernible, initialCode,
    internalMoves, movesInitial, limit, layer, sourceC₁, internalTail, least, hC₁, hz, subset, en, inc, moves,
    emptyZ, shell, hullCofinal, termCofinal, level, iso, ord, height, imageEnum, grows, rows, cofinal⟩ :=
    sharp_devlin_def_stage_internal_cofinal_l ZC hw standard infinite lim thin oγ small empty source
      trB srcA srcB elem leastRow growth fixed
  have self : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω := ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (fun _ h => h)
  have regular := ZFC.hartogs_regular_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ZC hw ⟨ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw, self⟩ first
  have cardinal : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω θ :=
    ⟨regular.isCardinal, (first.2 ω (hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC)))).mpr self⟩
  obtain_dep ⟨c₂, R₂, d₂, T₂, real, srcW, dW, emptyW, indW, code, remarkable, origin, shift,
    sameReal, sameLayer, sameGenerators, sameLabels, genInd, spans, unique⟩ :=
    sharp_devlin_cofinal_remarkable_l ZC hw wf cardinal regular.isLimitOrdinal layer level shell
      moves en inc iso imageEnum grows rows height cofinal
  exact ⟨γ, γ', ν, θ, κ, Λ, C, X, P, U, c, R, G, d, q, Q, T, a, Y, f, b, S, π, r, γ₁, c₀, R₀,
    oγ, γτ, γκ, νκ, infinite, small, thin, leastRow, growth, fixed,
    first, typed, succ, layerC, layerX, field, allowed, trace, ultra, srcX, power, wellFounded,
    collapsed, layerY, srcY, graph, original, fixedC, restricted, sourceC, restrictionGraph,
    hn, δ₀, e, originPoint, elementary, graphOfE, image, localGrowth, lower, zero,
    G₀, d₀, E₀, H₀, initialReal, μ, C₁, H, E₁, z, V, β, W, F, Δ, H₁, E₂, c₁, R₁,
    dC, emptyD, inside, initialEnum, initialInc, coordinateRead, uncountable, indiscernible, initialCode,
    internalMoves, movesInitial, limit, layer, sourceC₁, internalTail, least, hC₁, hz, subset, en, inc, moves,
    emptyZ, shell, hullCofinal, termCofinal, level, iso, ord, height, imageEnum, grows, rows, cofinal,
    c₂, R₂, d₂, T₂, real, srcW, dW, emptyW, indW, code, remarkable, origin, shift,
    sameReal, sameLayer, sameGenerators, sameLabels, genInd, spans, unique⟩

end YesMetaZFC.SetTheory.InnerModel
