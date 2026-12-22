import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOwnerMeasure.PhalanxSuccessorMeasure
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeCardinal
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeBound

theorem Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let pred := YesMetaZFC.SetTheory.LargeCardinal.It_pred_d (M := M)
  let payload := YesMetaZFC.SetTheory.LargeCardinal.It_payload_d (M := M)
  let membership := YesMetaZFC.SetTheory.Internal.Smem_d I
  let firstExchange := fun (T E νTable : M.Domain) =>
    ∀ i s p κ L F, M.SuccessorOf s i → entry i p E → payload p κ L F →
      ∀ k, M.mem k s → (pred T k s ↔
        (∃ ν, entry k ν νTable ∧ M.mem κ ν) ∧
        ∀ h μ, M.mem h k → entry h μ νTable → ¬ M.mem κ μ)
  let normalAt := fun (P κ U : M.Domain) (hκ : M.mem κ P) (hU : M.mem U P) =>
    YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d
      (M := YesMetaZFC.SetTheory.InnerModel.rt_model_l P ⟨⟨κ, hκ⟩⟩)
      ⟨κ, hκ⟩ ⟨U, hU⟩
  let ownerMeasure := fun (ω P κ L F H U : M.Domain) =>
    M.mem H P ∧ YesMetaZFC.SetTheory.FilterZF.Source_d P κ H ∧
      (∃ n z a D W f, M.mem n ω ∧ M.mem z n ∧
        YesMetaZFC.SetTheory.InnerModel.Fn0_d n L a ∧ entry z κ a ∧
        YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D ∧ entry a W F ∧
        M.mem f P ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_coord_d κ D z f ∧
        M.IsSetBijectionFromTo I f D κ ∧ YesMetaZFC.SetTheory.LargeCardinal.Ed_push_d D κ W f U) ∧
      ∃ hκ : M.mem κ P, ∃ hU : M.mem U P, normalAt P κ U hκ hU
  let internalSuccessor := fun (X κ δ : M.Domain) =>
    ∃ (trans : M.TransitiveSet X)
      (pairs : ∀ a b, M.mem a X → M.mem b X →
        ∃ p, M.mem p X ∧ YesMetaZFC.SetTheory.Pair_d M p a b)
      (hκ : M.mem κ X) (hδ : M.mem δ X),
      let ne : Nonempty {x // M.mem x X} := ⟨⟨κ, hκ⟩⟩
      (YesMetaZFC.SetTheory.InnerModel.rt_model_l X ne).IsCardinalSuccessor
        (YesMetaZFC.SetTheory.Internal.rt_pair_l trans ne Z.1 pairs) ⟨δ, hδ⟩ ⟨κ, hκ⟩
  ∀ {ω Ω T Q E νTable cutTable i s k c b P R X V p κ L F H U ν cut γ : M.Domain},
    M.IsOmega ω →
    (∀ h d, entry h d Q → YesMetaZFC.SetTheory.LargeCardinal.It_source_d Z ω d) →
    firstExchange T E νTable → M.IsSetFunction I νTable → M.SuccessorOf s i →
    pred T k s → M.mem k i → entry i c Q → entry k b Q →
    entry i p E → payload p κ L F → entry k ν νTable → entry k cut cutTable →
    (∀ h v l, M.mem h i → entry h v νTable → entry h l cutTable →
      M.IsOrdinal l ∧ M.MemberSubset v l ∧ M.mem l P ∧
        ∀ a f, M.mem a l → M.mem f P → ¬ M.IsSetBijectionFromTo I f a l) →
    membership c P R → M.TransitiveSet P → membership b X V → M.TransitiveSet X →
    M.IsOrdinal Ω → (¬ M.mem Ω P) → YesMetaZFC.SetTheory.InnerModel.Ra_height_d Ω X →
    YesMetaZFC.SetTheory.LargeCardinal.It_local_d I ω P R κ L F →
    YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ P X →
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cofinality_d X κ γ →
    ownerMeasure ω P κ L F H U →
    (∀ δ, internalSuccessor X κ δ → (δ = cut ∨ M.mem δ cut) →
      ∀ (hκ : M.mem κ P) (hU : M.mem U P), ¬ normalAt P κ U hκ hU) →
    False := by
  intro M Z
  dsimp only
  intro ω Ω T Q E νTable cutTable i s k c b P R X V p κ L F H U ν cut γ
  intro hω sources first funν succ pred earlier hc hb move payload νRow cutRow exchange
  intro mp tp mx tx oΩ noΩ height loc agree cf measure stable
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_exchange_overflow_obstruction_l
    Z hω sources first funν succ pred earlier hc hb move payload νRow cutRow exchange
    mp tp mx tx oΩ noΩ height loc agree cf measure stable
