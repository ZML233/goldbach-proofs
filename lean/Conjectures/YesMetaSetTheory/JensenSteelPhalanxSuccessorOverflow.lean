import Conjectures.YesMetaSetTheory.JensenSteelJensenUltrapowerLowHeight.JensenUltrapowerLowHeight
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingUltrapowerHeight.UltrapowerOrdinalBound
import Conjectures.YesMetaSetTheory.SharpMomegaSmallTestsRecordReadback.ProjectumSuccessorAmenability
import YesMetaZFC.SetTheory.LargeCardinal.Extender.StrengthAgreement
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOverflow.PhalanxSuccessorNode

theorem Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOverflow :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l kp
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let membership := YesMetaZFC.SetTheory.Internal.Smem_d I
  let pred := YesMetaZFC.SetTheory.LargeCardinal.It_pred_d (M := M)
  let layer := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let height := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  let acceptable := YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d kp
  let cardinalCut := fun (X θ μ : M.Domain) =>
    M.IsLimitOrdinal θ ∧ M.IsLimitOrdinal μ ∧ M.mem θ μ ∧ M.mem μ X ∧
      (∀ f, M.mem f X → ¬ M.IsSetInjectionFromTo I f μ θ) ∧
      (∀ η, M.mem η μ → ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo I f η θ)
  let cofinalMap := fun (f η γ : M.Domain) =>
    YesMetaZFC.SetTheory.InnerModel.Fn0_d η γ f ∧
      ∀ b, M.mem b γ → ∃ i, M.mem i η ∧ ∃ y, M.mem y γ ∧ entry i y f ∧ M.mem b y
  let internalCofinality := fun (X η γ : M.Domain) =>
    M.IsOrdinal η ∧ M.mem η X ∧ M.IsLimitOrdinal γ ∧
      (∃ f, M.mem f X ∧ cofinalMap f η γ) ∧
      (∀ δ f, M.mem δ η → M.mem f X → ¬ cofinalMap f δ γ)
  ∀ {ω Ω α T Q G E c₀ i s d Y S : M.Domain},
    M.mem ω Ω → M.IsRegularCardinal I Ω →
    YesMetaZFC.SetTheory.LargeCardinal.It_tree_d Z ω c₀ α T Q G E → M.mem s α →
    M.SuccessorOf s i → entry s d Q → membership d Y S → M.TransitiveSet Y →
    (∀ h c, entry h c Q → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I c) →
    (∀ h c X R, M.mem h s → entry h c Q → membership c X R → ¬ M.mem Ω X) →
    (∀ c P R κ L F, entry i c Q → membership c P R →
      YesMetaZFC.SetTheory.LargeCardinal.It_local_d I ω P R κ L F →
      ∀ n D, M.mem n ω → M.mem D P → YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D →
        ∃ H, M.mem H P ∧ YesMetaZFC.SetTheory.FilterZF.Source_d P D H) →
    (∀ k c X R K κ, pred T k s → entry k c Q →
      YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K X R →
        (∃ A a δ, M.IsOrdinal a ∧ layer A a X ∧ height δ X ∧ M.mem δ Ω) ∨
        (∃ A a, M.IsOrdinal a ∧ layer A a X ∧ acceptable A a ∧
          ∀ b, M.mem b X → M.IsOrdinal b → ∃ β C θ μ, M.IsLimitOrdinal β ∧ M.mem β a ∧
            layer A β C ∧ height μ C ∧ cardinalCut X θ μ ∧
            M.mem μ Ω ∧ M.mem K C ∧ M.mem b C) ∨
        (∃ A a γ η, M.IsOrdinal a ∧ layer A a X ∧ acceptable A a ∧
          M.mem γ X ∧ M.mem γ Ω ∧ internalCofinality X η γ ∧
          (∀ b, M.mem b γ → ∃ β C θ μ, M.IsLimitOrdinal β ∧ M.mem β a ∧
            layer A β C ∧ height μ C ∧ cardinalCut X θ μ ∧
            M.mem μ Ω ∧ M.mem K C ∧ M.mem b C) ∧
          ∀ b, M.mem b X → M.IsOrdinal b →
            ∃ f, M.mem f X ∧ YesMetaZFC.SetTheory.Internal.Sc_index_d γ b f)) →
    M.mem Ω Y →
    ∃ k c b P R X V j p κ L F γ, pred T k s ∧ entry i c Q ∧ entry k b Q ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_map_d G k s j ∧ entry i p E ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ L F ∧ membership c P R ∧ membership b X V ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_local_d I ω P R κ L F ∧
      YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ P X ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω κ L F b d j ∧
      M.mem γ X ∧ internalCofinality X κ γ := by
  intro M Z
  dsimp only
  intro ω Ω α T Q G E c₀ i s d Y S ωΩ regular tree hs succ row my ty literal earlier powers classify overflow
  let kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l kp
  have sourceCases : ∀ k c X R K κ,
      YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T k s →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d k c Q →
      YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K X R →
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_successor_source_d kp X K Ω := by
    intro k c X R K κ pred read source
    rcases classify k c X R K κ pred read source with low | mini | collapsing
    · exact Or.inl low
    · obtain ⟨A, a, oa, layer, acceptable, cuts⟩ := mini
      refine Or.inr (Or.inl ⟨A, a, oa, layer, acceptable, ?_⟩)
      intro b bX ob
      obtain ⟨β, C, θ, μ, limit, below, cutLayer, height, cut, μΩ, KC, bC⟩ := cuts b bX ob
      obtain ⟨oθ, oμ, θμ, μX, large, small⟩ := cut
      exact ⟨β, C, θ, μ, limit, below, cutLayer, height, ⟨oθ, oμ, θμ, μX, large, small⟩, μΩ, KC, bC⟩
    · obtain ⟨A, a, γ, η, oa, layer, acceptable, γX, γΩ, cf, cuts, indices⟩ := collapsing
      obtain ⟨oη, ηX, limitγ, cofinal, least⟩ := cf
      refine Or.inr (Or.inr ⟨A, a, γ, η, oa, layer, acceptable, γX, γΩ,
        ⟨oη, ηX, limitγ, cofinal, least⟩, ?_, indices⟩)
      intro b bγ
      obtain ⟨β, C, θ, μ, limit, below, cutLayer, height, cut, μΩ, KC, bC⟩ := cuts b bγ
      obtain ⟨oθ, oμ, θμ, μX, large, small⟩ := cut
      exact ⟨β, C, θ, μ, limit, below, cutLayer, height, ⟨oθ, oμ, θμ, μX, large, small⟩, μΩ, KC, bC⟩
  obtain ⟨k, c, b, P, R, X, V, j, p, κ, L, F, γ, pred, ownerRow, parentRow, map, move, payload,
    owner, parent, localExtender, agree, ultrapower, γX, cf⟩ :=
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_successor_overflow_l
      Z ωΩ regular tree hs succ row my ty literal earlier powers sourceCases overflow
  exact ⟨k, c, b, P, R, X, V, j, p, κ, L, F, γ, pred, ownerRow, parentRow, map, move, payload,
    owner, parent, localExtender, agree, ultrapower, γX, cf.ordinal, cf.member, cf.limit, cf.cofinal, cf.least⟩
