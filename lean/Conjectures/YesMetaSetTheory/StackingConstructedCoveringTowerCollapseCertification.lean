import Conjectures.YesMetaSetTheory.StackingRegularCoveringChainCollapseCertification.RegularCollapseFromChain
import Conjectures.YesMetaSetTheory.StackingConstructedCoveringTowerCollapseCertification.RegularHullTowerCollapse

theorem Conjectures.YesMetaSetTheory.StackingConstructedCoveringTowerCollapseCertification :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let hereditary := YesMetaZFC.SetTheory.H_d I
  let membership := YesMetaZFC.SetTheory.Internal.Smem_d I
  let substructure := YesMetaZFC.SetTheory.Internal.Ssub_d I
  let elementary := YesMetaZFC.SetTheory.Internal.Selem_d I
  let embedding := YesMetaZFC.SetTheory.Internal.Smap_d I
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let increasing := YesMetaZFC.SetTheory.Cc_increasing_d I
  let collapse := YesMetaZFC.SetTheory.Mc_iso_d (M := M)
  let height := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  let binaryPowers := fun (γ : M.Domain) =>
    (∀ α P δ, M.mem α γ → M.IsPowerSetOf P α → M.IsCardinalOf I δ P →
      δ = γ ∨ M.mem δ γ) ∧
    (∀ β, M.mem β γ → ∃ P δ, M.IsPowerSetOf P β ∧ M.IsCardinalOf I δ P ∧ M.mem β δ)
  let certifies := fun (ω κ γ cutoff Stack E F : M.Domain) =>
    (cutoff = γ ∨ M.mem cutoff γ) ∧ M.IsRegularCardinal I γ ∧
    (∀ η W, M.mem η γ → M.IsFunctionSpace I W ω η →
      ∃ μ, M.mem μ γ ∧ M.CardinalLessOrEqual I W μ) ∧
    binaryPowers γ ∧ M.mem κ γ ∧ entry κ cutoff F ∧
    ∃ χ A H a b R S j, M.IsHartogsNumber I χ γ ∧ hereditary χ H ∧ M.TransitiveSet A ∧
      M.mem E A ∧ entry κ γ j ∧
      (∀ ξ, M.mem ξ κ → entry ξ ξ j) ∧
      membership a A R ∧ membership b H S ∧ embedding ω a b A H j ∧
      (∀ f, M.IsSetFunctionFromTo I f ω A → M.mem f A) ∧
      (∀ x, M.mem x Stack → M.MemberSubset x κ → M.mem x A) ∧
      ∀ x z, entry x z F ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
        ∃ y, entry x y j ∧ ∀ t, M.mem t z ↔ M.mem t y ∧ M.mem t cutoff
  ∀ {ω γ θ T c R η mice targetStack targetE δ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (wγ : M.mem ω γ)
    (regular : M.IsRegularCardinal I γ) (regθ : M.IsRegularCardinal I θ)
    (γθ : M.mem γ θ) (hT : hereditary θ T) (dst : membership c T R)
    (short : M.mem η γ) (family : M.IsSetFunctionFromTo I mice η T)
    (stackT : M.mem targetStack T) (extendersT : M.mem targetE T)
    (hδ : M.IsHartogsNumber I δ ω) (δγ : M.mem δ γ)
    (trTargetStack : M.TransitiveSet targetStack) (γStack : M.mem γ targetStack)
    (smallE : ∃ S, M.TransitiveSet S ∧ M.mem targetE S ∧ M.CardinalLessOrEqual I S γ)
    (powers : ∀ α U, M.mem α γ → M.IsPowerSetOf U α → M.CardinalLessOrEqual I U γ)
    (countable : ∀ a U, M.mem a γ → M.IsFunctionSpace I U ω a →
      ∃ b, M.mem b γ ∧ M.CardinalLessOrEqual I U b)
    (largeTarget : ∃ U μ, M.IsPowerSetOf U γ ∧ M.mem μ θ ∧ M.CardinalLessOrEqual I U μ),
    ∃ A B Q F,
      M.mem ω A ∧ M.mem γ A ∧ M.mem targetStack A ∧ M.mem targetE A ∧
      M.mem η A ∧ M.mem mice A ∧ (∀ i m, entry i m mice → M.mem m A) ∧
      M.IsPowerSetOf Q T ∧ M.IsSetFunctionFromTo I F γ Q ∧
      (∀ o, (∀ x, ¬ M.mem x o) → M.mem o γ → entry o B F) ∧
      increasing F ∧
      (∀ i X, entry i X F → M.IsLimitOrdinal i →
        ∀ x, M.mem x X ↔ ∃ j Y, M.mem j i ∧ entry j Y F ∧ M.mem x Y) ∧
      (∀ i j Y, M.SuccessorOf j i → entry j Y F →
        ∀ g, M.IsSetFunctionFromTo I g ω Y → M.mem g Y) ∧
      (∀ i j X Y, M.SuccessorOf j i → entry i X F → entry j Y F → M.mem X Y) ∧
      (∀ i j X Y, M.SuccessorOf j i → entry i X F → entry j Y F →
        M.MemberSubset X Y ∧ ∃ β, M.mem β γ ∧ M.mem β Y ∧
          ∀ a, M.mem a X → M.mem a γ → M.mem a β) ∧
      (∀ i X, entry i X F →
        ∃ d S μ κ, substructure c d T R X S ∧ elementary ω c d ∧ M.MemberSubset A X ∧
          M.mem μ γ ∧ M.CardinalLessOrEqual I X μ ∧ M.mem κ γ ∧
          ∀ a, M.mem a κ ↔ M.mem a γ ∧ M.mem a X) ∧
      ∀ i X, entry i X F →
        ((∃ j, M.SuccessorOf i j) ∨ (∃ ν, M.IsCofinality I ν i ∧ M.mem ω ν)) →
        ∃ κ P f k p Rp Stack E lam G D U, M.mem κ γ ∧
          (∀ a, M.mem a κ ↔ M.mem a γ ∧ M.mem a X) ∧ M.TransitiveSet P ∧ collapse X P f ∧
          membership p P Rp ∧ embedding ω p c P T k ∧
          (∀ x a, entry a x k ↔ entry x a f) ∧
          entry κ γ k ∧ (∀ a, M.mem a κ → entry a a k) ∧
          entry Stack targetStack k ∧ entry E targetE k ∧
          M.IsOrdinal lam ∧ height lam Stack ∧ M.mem lam γ ∧
          certifies ω κ γ lam Stack E G ∧ M.IsSetFunctionFromTo I G D U ∧
          (∀ x, M.mem x D ↔ M.mem x Stack ∧ M.MemberSubset x κ) ∧ M.IsPowerSetOf U lam ∧
          ∀ x z, entry x z G ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
            ∃ y, entry x y k ∧ ∀ a, M.mem a z ↔ M.mem a y ∧ M.mem a lam := by
  intro M C
  dsimp only
  intro ω γ θ T c R η mice targetStack targetE δ
  intro wf hw wγ regular regθ γθ hT dst short family stackT extendersT hδ δγ
  intro trTargetStack γStack smallE powers countable largeTarget
  obtain ⟨A, B, Q, F, wA, γA, stackA, eA, ηA, miceA, rowsA, tower⟩ :=
    YesMetaZFC.SetTheory.InnerModel.Stacking.stacking_regular_covering_tower_from_family_l
      C hw wγ regular regθ γθ hT dst.1 short family stackT extendersT hδ δγ countable
  refine ⟨A, B, Q, F, wA, γA, stackA, eA, ηA, miceA, rowsA, tower.power,
    tower.function, tower.first, tower.increasing, tower.continuous, tower.closedSuccessor,
    tower.nextMem, tower.nextGrowth, tower.stages, ?_⟩
  intro i X atStage index
  exact YesMetaZFC.SetTheory.InnerModel.Stacking.stacking_regular_covering_tower_collapse_l
    C wf hw regθ.isLimitOrdinal γθ hT dst wγ tower wA γA stackA eA atStage index
    trTargetStack γStack smallE regular powers countable largeTarget
