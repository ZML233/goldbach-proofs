import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import Conjectures.YesMetaSetTheory.StackingRegularCoveringChainCollapseCertification.RegularCollapseFromChain

theorem Conjectures.YesMetaSetTheory.StackingRegularCoveringChainCollapseCertification :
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
  ∀ {ω θ T X γ κ targetStack targetE c R d S family levels stage : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ)
    (γθ : M.mem γ θ) (hT : hereditary θ T)
    (dst : membership c T R) (sub : substructure c d T R X S) (elem : elementary ω c d)
    (γX : M.mem γ X) (moved : M.mem κ γ) (wκ : M.mem ω κ)
    (cap : ∀ a, M.mem a κ ↔ M.mem a γ ∧ M.mem a X)
    (chain : M.IsSetFunctionFromTo I family γ levels)
    (mono : increasing family) (atStage : entry stage X family)
    (continuous : ∀ i A, entry i A family → M.IsLimitOrdinal i →
      ∀ x, M.mem x A ↔ ∃ j B, M.mem j i ∧ entry j B family ∧ M.mem x B)
    (closedSuccessor : ∀ i j B, M.SuccessorOf j i → entry j B family →
      ∀ g, M.IsSetFunctionFromTo I g ω B → M.mem g B)
    (index : (∃ i, M.SuccessorOf stage i) ∨ (∃ ν, M.IsCofinality I ν stage ∧ M.mem ω ν))
    (smallX : ∃ μ, M.mem μ γ ∧ M.CardinalLessOrEqual I X μ)
    (stackX : M.mem targetStack X) (trTargetStack : M.TransitiveSet targetStack)
    (γStack : M.mem γ targetStack) (eX : M.mem targetE X)
    (smallE : ∃ Q, M.TransitiveSet Q ∧ M.mem targetE Q ∧ M.CardinalLessOrEqual I Q γ)
    (regular : M.IsRegularCardinal I γ)
    (powers : ∀ α U, M.mem α γ → M.IsPowerSetOf U α → M.CardinalLessOrEqual I U γ)
    (countable : ∀ η W, M.mem η γ → M.IsFunctionSpace I W ω η →
      ∃ μ, M.mem μ γ ∧ M.CardinalLessOrEqual I W μ)
    (largeTarget : ∃ U μ, M.IsPowerSetOf U γ ∧ M.mem μ θ ∧ M.CardinalLessOrEqual I U μ),
    ∃ P f k p Rp Stack E lam F D U, M.TransitiveSet P ∧ collapse X P f ∧
      membership p P Rp ∧ embedding ω p c P T k ∧
      (∀ x a, entry a x k ↔ entry x a f) ∧
      entry κ γ k ∧ (∀ a, M.mem a κ → entry a a k) ∧
      entry Stack targetStack k ∧ entry E targetE k ∧
      M.IsOrdinal lam ∧ height lam Stack ∧ M.mem lam γ ∧
      certifies ω κ γ lam Stack E F ∧ M.IsSetFunctionFromTo I F D U ∧
      (∀ x, M.mem x D ↔ M.mem x Stack ∧ M.MemberSubset x κ) ∧ M.IsPowerSetOf U lam ∧
      ∀ x z, entry x z F ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
        ∃ y, entry x y k ∧ ∀ a, M.mem a z ↔ M.mem a y ∧ M.mem a lam := by
  intro M C
  dsimp only
  intro ω θ T X γ κ targetStack targetE c R d S family levels stage
  intro wf hw lim γθ hT dst sub elem γX moved wκ cap
  intro chain mono atStage continuous closedSuccessor index
  intro smallX stackX trTargetStack γStack eX smallE regular powers countable largeTarget
  exact YesMetaZFC.SetTheory.InnerModel.Stacking.stacking_regular_collapse_from_chain_l
    C wf hw lim γθ hT dst sub elem γX moved wκ cap
    chain mono atStage continuous closedSuccessor index
    smallX stackX trTargetStack γStack eX smallE regular powers countable largeTarget
