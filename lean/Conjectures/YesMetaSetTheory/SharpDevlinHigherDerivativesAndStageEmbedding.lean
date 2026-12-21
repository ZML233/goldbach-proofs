import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.PureFormulaReal
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.TermPrefixCardinality
import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinStageConverse
import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinTypeReadback

theorem Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let typeZero := fun γ x : M.Domain =>
    M.IsLimitCardinal I x ∧ ∃ μ, M.mem γ μ ∧ M.IsCofinality I μ x
  let tailSuccessor := fun V x : M.Domain =>
    M.mem x V ∧ ∃ A : M.Domain,
      (∀ y, M.mem y A ↔ M.mem y V ∧ M.mem y x) ∧ M.CardinalLessOrEqual I x A
  let history := fun τ U F : M.Domain =>
    M.IsSequenceOfLength I F τ ∧
    ∀ i V, M.PairMember I i V F → ∀ x,
      M.mem x V ↔ M.mem x U ∧
        ∀ l W, M.mem l i → M.PairMember I l W F → tailSuccessor W x
  let typeAt := fun γ θ x : M.Domain =>
    ∃ τ χ U F V : M.Domain, M.SuccessorOf τ θ ∧ M.SuccessorOf χ x ∧
      (∀ y, M.mem y U ↔ M.mem y χ ∧ M.mem γ y ∧ typeZero γ y) ∧
      history τ U F ∧ M.PairMember I θ V F ∧ M.mem x V
  (∀ {γ θ : M.Domain}, M.IsOrdinal γ → M.IsOrdinal θ →
      ∀ b, M.IsOrdinal b → ∃ κ, M.mem b κ ∧ typeAt γ θ κ) ∧
  (∀ {ω γ b : M.Domain}, M.IsOmega ω → M.IsOrdinal γ → M.IsOrdinal b →
    ∃ θ κ τ χ U F W : M.Domain,
      M.IsHartogsNumber I θ ω ∧ M.IsLimitOrdinal θ ∧ M.mem ω κ ∧ M.mem b κ ∧
      typeAt γ θ κ ∧ M.SuccessorOf τ θ ∧ M.SuccessorOf χ κ ∧ M.IsOrdinal χ ∧
      (∀ x, M.mem x U ↔ M.mem x χ ∧ M.mem γ x ∧ typeZero γ x) ∧
      history τ U F ∧ M.PairMember I θ W F ∧ M.mem κ W ∧
      ∃ Λ, M.IsCardinalSuccessor I Λ κ ∧ M.IsRegularCardinal I Λ ∧ M.mem γ Λ) ∧
  (∀ {ω ν α A B cA RA cB RB j γ γ' : M.Domain},
    M.IsOmega ω → YesMetaZFC.SetTheory.Internal.Omega_std_d ω →
    M.IsInfiniteCardinal I ω ν → M.IsOrdinal γ → M.CardinalLessOrEqual I γ ν →
    YesMetaZFC.SetTheory.InnerModel.J_d α A → ¬ M.CardinalLessOrEqual I α ν →
    M.TransitiveSet B → YesMetaZFC.SetTheory.Internal.Smem_d I cA A RA →
    YesMetaZFC.SetTheory.Internal.Smem_d I cB B RB →
    YesMetaZFC.SetTheory.Internal.Smap_d I ω cA cB A B j → entry γ γ' j → M.mem γ γ' →
    (∀ i, M.mem i γ → entry i i j) →
    ∃ θ κ Λ C X P U c R G d q Q T a Y f b S π r γ₁ : M.Domain,
      M.IsHartogsNumber I θ ω ∧ typeAt γ θ κ ∧ M.IsCardinalSuccessor I Λ κ ∧
      YesMetaZFC.SetTheory.InnerModel.Jh_value_d κ C ∧
      YesMetaZFC.SetTheory.InnerModel.Jh_value_d Λ X ∧
      (∀ s, M.mem s P ↔ YesMetaZFC.SetTheory.InnerModel.L_d s ∧ M.MemberSubset s γ) ∧
      (∀ s, M.mem s U ↔ M.MemberSubset s γ ∧ ∃ t, M.PairMember I s t j ∧ M.mem γ t) ∧
      YesMetaZFC.SetTheory.FilterZF.Rel_ultra_d γ P U ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I c X R ∧
      YesMetaZFC.SetTheory.Internal.Rp_model_d I γ X U R d G q Q T ∧
      YesMetaZFC.SetTheory.Wf_rel_d Q T ∧ YesMetaZFC.SetTheory.Wc_iso_d Q T Y f ∧
      YesMetaZFC.SetTheory.InnerModel.J_d a Y ∧ YesMetaZFC.SetTheory.Internal.Smem_d I b Y S ∧
      YesMetaZFC.SetTheory.Internal.Smap_d I ω c b X Y π ∧
      (∀ x y, entry x y π ↔ M.mem x X ∧
        ∃ g t, M.mem g G ∧ YesMetaZFC.SetTheory.Internal.Rs_const_d γ x g ∧
          entry g t q ∧ entry t y f) ∧
      entry C C π ∧ M.IsSetInjectionFromTo I r C C ∧
      (∀ x y, entry x y r ↔ M.mem x C ∧ entry x y π) ∧
      ∃ hn : Nonempty {x // M.mem x C},
        let N := YesMetaZFC.SetTheory.InnerModel.rt_model_l C hn
        ∃ (δ : N.Domain) (e : N.Domain → N.Domain),
          δ.val = γ ∧ YesMetaZFC.SetTheory.Pe_d e ∧
          (∀ x, entry x.val (e x).val r) ∧ (e δ).val = γ₁ ∧ M.mem γ γ₁ ∧
          (∀ x : N.Domain, M.mem x.val γ → e x = x) ∧
          (∀ x : N.Domain, M.mem x.val κ → typeZero γ x.val → e x = x) ∧
          ∃ c₀ R₀ z E H D : M.Domain,
            YesMetaZFC.SetTheory.Internal.Smem_d I c₀ C R₀ ∧
            M.mem z C ∧ (∀ x, ¬ M.mem x z) ∧
            M.IsSetBijectionFromTo I E θ H ∧ M.IsIncreasingOrdinalSequence I E θ ∧
            ¬ M.CardinalLessOrEqual I H ω ∧ M.MemberSubset H C ∧
            YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c₀ C z z H ∧
            YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d I ω C R₀ H D ∧
            ∀ x y : N.Domain, M.mem x.val H → M.mem y.val H → N.mem x y →
              ∃ h : N.Domain → N.Domain, YesMetaZFC.SetTheory.Pe_d h ∧ h x = y ∧
                (∀ v, N.mem v x → h v = v) ∧
                ∀ v, M.mem v.val H → N.mem y v → h v = v) := by
  intro M ZC
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro γ θ og oθ b ob
    exact YesMetaZFC.SetTheory.InnerModel.sharp_gamma_type_unbounded_l
      (YesMetaZFC.SetTheory.InnerModel.kp_pair_l
        (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l ZC)))
      ZC og oθ b ob
  · intro ω γ b hw og ob
    obtain ⟨θ, κ, τ, χ, U, F, W, first, limit, ωκ, bκ, typed, sτ, sχ, oχ, base,
      history, top, point, successor⟩ :=
      YesMetaZFC.SetTheory.InnerModel.sharp_gamma_omegaOne_frame_above_l
        (YesMetaZFC.SetTheory.InnerModel.kp_pair_l
          (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l ZC)))
        ZC hw og ob
    exact ⟨θ, κ, τ, χ, U, F, W, first, limit, ωκ, bκ, typed, sτ, sχ, oχ, base,
      ⟨history.sequence, history.read⟩, top, point, successor⟩
  · intro ω ν α A B cA RA cB RB j γ γ' hw standard inf og small source thin trB srcA srcB
      elem row seed fixed
    obtain ⟨θ, κ, Λ, C, X, P, U, c, R, G, d, q, Q, T, a, Y, f, b, S, π, r, γ₁,
      first, typed, successor, layer, stage, measure, src, power, wf, iso,
      layerY, dst, map, original, fixesLayer, injective, read, embedding⟩ :=
      YesMetaZFC.SetTheory.InnerModel.sharp_devlin_stage_converse_l ZC hw standard inf og small
        source thin trB srcA srcB elem row seed fixed
    exact ⟨θ, κ, Λ, C, X, P, U, c, R, G, d, q, Q, T, a, Y, f, b, S, π, r, γ₁,
      first, typed, successor, layer, stage,
      measure.constructible_power_l, measure.trace, measure.ultra,
      src, power, wf, iso, layerY, dst, map, original, fixesLayer, injective, read, embedding⟩
