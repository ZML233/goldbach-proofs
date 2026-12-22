import Conjectures.YesMetaSetTheory.SharpDevlinDefUltrapowerFromMovedOrdinal.DevlinDefStageLeastCritical
import Conjectures.YesMetaSetTheory.SharpDevlinDefStageInternalCofinalCollapse.DevlinDefStageInternalCofinal
import Conjectures.YesMetaSetTheory.SharpDevlinJensenSourceFullL.DevlinCofinalRemarkable
import Conjectures.YesMetaSetTheory.SharpDevlinDefMotionFullL.DevlinDefMotionFullL

theorem Conjectures.YesMetaSetTheory.SharpDevlinDefMotionFullL :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC)
    {ω α A B E cA RA cB RB j τ τ' κ₀ : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let L := YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)
  let ordinalNames := {a : M.Domain // M.IsOrdinal a}
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  ∀ (lim : M.IsLimitOrdinal α) (empty : ∀ x, ¬ M.mem x E)
    (source : YesMetaZFC.SetTheory.InnerModel.Jpdef_value_d I YesMetaZFC.SetTheory.InnerModel.lp_set_membership_schema (YesMetaZFC.SetTheory.InnerModel.lp_set_membership_env_l E) ω α A)
    (trB : M.TransitiveSet B) (srcA : YesMetaZFC.SetTheory.Internal.Smem_d I cA A RA) (srcB : YesMetaZFC.SetTheory.Internal.Smem_d I cB B RB)
    (elem : YesMetaZFC.SetTheory.Internal.Smap_d I ω cA cB A B j)
    (card : M.IsCardinalOf I κ₀ α) (below : M.mem τ κ₀)
    (row : entry τ τ' j) (moved : τ' ≠ τ),
    ∃ γ γ' ν θ κ Λ C X P U c R G d q Q T a Y f b S π r γ₁ c₀ R₀ : M.Domain,
      M.IsOrdinal γ ∧ M.MemberSubset γ τ ∧ M.mem γ κ₀ ∧ M.mem ν κ₀ ∧
      M.IsInfiniteCardinal I ω ν ∧ M.CardinalLessOrEqual I γ ν ∧
      ¬ M.CardinalLessOrEqual I α ν ∧ entry γ γ' j ∧
      M.mem γ γ' ∧ (∀ i, M.mem i γ → entry i i j) ∧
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
      ∃ G₀ d₀ E₀ H₀ initialReal μ C₁ H E₁ z V β W F Δ H₁ E₂ c₁ R₁ : M.Domain,
        M.mem d₀ C ∧ (∀ x, ¬ M.mem x d₀) ∧ M.MemberSubset H₀ C ∧
        M.IsSetBijectionFromTo I E₀ θ H₀ ∧ M.IsIncreasingOrdinalSequence I E₀ θ ∧
        (∀ i y, entry i y E₀ ↔
          M.mem i θ ∧ YesMetaZFC.SetTheory.InnerModel.Sharp_history_coordinate_d I ω c₀ C d₀ γ G₀ i y) ∧
        ¬ M.CardinalLessOrEqual I H₀ ω ∧ YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c₀ C d₀ d₀ H₀ ∧
        YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d I ω C R₀ H₀ initialReal ∧ YesMetaZFC.SetTheory.InnerModel.Devlin_tail_maps_d I ω c₀ C H₀ ∧
        YesMetaZFC.SetTheory.InnerModel.SharpTailMoves_d (fun x : (YesMetaZFC.SetTheory.InnerModel.rt_model_l C hn).Domain => M.mem x.val H₀) ∧
        M.IsLimitOrdinal μ ∧ YesMetaZFC.SetTheory.InnerModel.Jh_value_d μ C₁ ∧ YesMetaZFC.SetTheory.Internal.Smem_d I c₁ C₁ R₁ ∧ YesMetaZFC.SetTheory.InnerModel.Devlin_tail_maps_d I ω c₁ C₁ H ∧
        (∀ p, M.mem p μ → ¬ YesMetaZFC.SetTheory.InnerModel.Devlin_tail_candidate_d I ω θ p) ∧
        ∃ hC₁ : Nonempty {x // M.mem x C₁}, ∃ hz : M.mem z C₁,
          M.MemberSubset H C₁ ∧ M.IsSetBijectionFromTo I E₁ θ H ∧
          M.IsIncreasingOrdinalSequence I E₁ θ ∧
          YesMetaZFC.SetTheory.InnerModel.SharpTailMoves_d (fun x : (YesMetaZFC.SetTheory.InnerModel.rt_model_l C₁ hC₁).Domain => M.mem x.val H) ∧
          (∀ x, ¬ M.mem x z) ∧
          YesMetaZFC.SetTheory.InnerModel.SharpOrdinalHull_d hC₁ (⟨z, hz⟩ : (YesMetaZFC.SetTheory.InnerModel.rt_model_l C₁ hC₁).Domain) H V ∧
          YesMetaZFC.SetTheory.InnerModel.SharpHullCofinal_d V H ∧ YesMetaZFC.SetTheory.InnerModel.SharpTermCofinal_d hC₁ H ∧
          YesMetaZFC.SetTheory.InnerModel.J_d β W ∧ YesMetaZFC.SetTheory.Mc_iso_d V W F ∧ M.IsOrdinal Δ ∧
          (∀ x, M.mem x Δ ↔ M.mem x W ∧ M.IsOrdinal x) ∧
          M.IsSetBijectionFromTo I E₂ θ H₁ ∧ M.IsIncreasingOrdinalSequence I E₂ θ ∧
          (∀ i y, entry i y E₂ ↔ ∃ x, entry i x E₁ ∧ entry x y F) ∧
          M.IsCofinalSubset H₁ Δ ∧
          ∃ c₂ R₂ d₂ T₂ real : M.Domain, YesMetaZFC.SetTheory.Internal.Smem_d I c₂ W R₂ ∧ M.mem d₂ W ∧ (∀ x, ¬ M.mem x d₂) ∧
            YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c₂ W d₂ d₂ H₁ ∧ YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d I ω W R₂ H₁ real ∧
            YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_formula_code_d Z ω T₂ real ∧
            ∃ (origin : YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_source_m ZC ω Δ) (shift : YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_l_shift_m ZC origin),
              origin.real = real ∧ origin.X = W ∧ origin.H = H₁ ∧ origin.T = T₂ ∧
              YesMetaZFC.SetTheory.InnerModel.SharpOrderIndiscernible_d shift.generator ∧
              (∀ x : L.Domain, YesMetaZFC.SetTheory.InnerModel.SharpDefinableFrom_d (fun y => ∃ i, shift.generator i = y) x) ∧
              (∀ (h : L.Domain → L.Domain), YesMetaZFC.SetTheory.Pe_d h →
                (∀ i next, M.SuccessorOf next.val i.val → h (shift.generator i) = shift.generator next) →
                h = shift.map) ∧
              YesMetaZFC.SetTheory.Pe_d shift.map ∧
              M.IsOrdinal shift.critical.val ∧ M.mem shift.critical.val (shift.map shift.critical).val ∧
              (∀ x : L.Domain, M.mem x.val shift.critical.val → shift.map x = x) ∧
              ∀ {n : Nat} (φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 0 n),
                φ.FreeClosed → ∀ σ : Fin n → ordinalNames,
                  (∀ i k, i < k → M.mem (σ i).val (σ k).val) → ∀ z : L.Domain,
                  YesMetaZFC.SetTheory.InnerModel.Sharp_formula_truth_d Z ω real φ ↔
                    YesMetaZFC.SetTheory.Definitional.Semantics.satisfies
                      YesMetaZFC.SetTheory.Definitional.Project.Semantics.interpretation
                      (⟨fun i => shift.generator (σ i), fun _ => z⟩ : YesMetaZFC.SetTheory.Env L n) φ := by
  intro M ZC ω α A B E cA RA cB RB j τ τ' κ₀ hw wf
  dsimp only
  intro lim empty source trB srcA srcB elem card below row moved
  obtain ⟨γ, γ', ν, θ, κ, Λ, C, X, P, U, c, R, G, d, q, Q, T, a, Y, f, b, S, π, r, γ₁, c₀, R₀,
    oγ, γτ, γκ, νκ, infinite, small, thin, leastRow, growth, fixed,
    first, typed, succ, layerC, layerX, field, allowed, trace, ultra, srcX, power, wellFounded,
    collapsed, layerY, srcY, graph, original, fixedC, restricted, sourceC, restrictionGraph,
    hn, δ₀, e, originPoint, elementary, graphOfE, image, localGrowth, lower, zero,
    G₀, d₀, E₀, H₀, initialReal, μ, C₁, H, E₁, z, V, β, W, F, Δ, H₁, E₂, c₁, R₁,
    dC, emptyD, inside, initialEnum, initialInc, coordinateRead, uncountable, indiscernible, initialCode,
    internalMoves, movesInitial, limit, layer, sourceC₁, internalTail, least, hC₁, hz, subset, en, inc, moves,
    emptyZ, shell, hullCofinal, termCofinal, level, iso, ord, height, imageEnum, grows, rows, cofinal,
    c₂, R₂, d₂, T₂, real, srcW, dW, emptyW, indW, code, remarkable, origin, shift,
    sameReal, sameLayer, sameGenerators, sameLabels, genInd, spans, unique⟩ :=
    YesMetaZFC.SetTheory.InnerModel.sharp_devlin_def_motion_full_l_l ZC
      hw wf lim empty source trB srcA srcB elem card below row moved
  refine ⟨γ, γ', ν, θ, κ, Λ, C, X, P, U, c, R, G, d, q, Q, T, a, Y, f, b, S, π, r, γ₁, c₀, R₀,
    oγ, γτ, γκ, νκ, infinite, small, thin, leastRow, growth, fixed,
    first, typed, succ, layerC, layerX, field, allowed, trace, ultra, srcX, power, wellFounded,
    collapsed, layerY, srcY, graph, original, fixedC, restricted, sourceC, restrictionGraph,
    hn, δ₀, e, originPoint, elementary, graphOfE, image, localGrowth, lower, zero,
    G₀, d₀, E₀, H₀, initialReal, μ, C₁, H, E₁, z, V, β, W, F, Δ, H₁, E₂, c₁, R₁,
    dC, emptyD, inside, initialEnum, initialInc, coordinateRead, uncountable, indiscernible, initialCode,
    internalMoves, movesInitial, limit, layer, sourceC₁, internalTail, least, hC₁, hz, subset, en, inc, moves,
    emptyZ, shell, hullCofinal, termCofinal, level, iso, ord, height, imageEnum, grows, rows, cofinal,
    c₂, R₂, d₂, T₂, real, srcW, dW, emptyW, indW, code, remarkable, origin, shift,
    sameReal, sameLayer, sameGenerators, sameLabels, genInd, spans, unique, shift.elementary, shift.critical_ordinal,
    shift.critical_move, shift.critical_fixed, ?_⟩
  intro n φ closed σ increasing z
  rw [← sameReal]
  exact shift.truth φ closed σ increasing z
