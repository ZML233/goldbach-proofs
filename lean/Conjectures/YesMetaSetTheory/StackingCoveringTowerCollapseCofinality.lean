import Conjectures.YesMetaSetTheory.StackingConstructedCoveringTowerCollapseCertification.RegularHullTowerCollapse
import Conjectures.YesMetaSetTheory.StackingCollapsedStackCofinality.RegularCollapseCofinality
import Conjectures.YesMetaSetTheory.StackingCoveringTowerCollapseCofinality.RegularCollapseCoveringCofinality

theorem Conjectures.YesMetaSetTheory.StackingCoveringTowerCollapseCofinality :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let hereditary := YesMetaZFC.SetTheory.H_d I
  let membership := YesMetaZFC.SetTheory.Internal.Smem_d I
  let embedding := YesMetaZFC.SetTheory.Internal.Smap_d I
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let collapseIso := YesMetaZFC.SetTheory.Mc_iso_d (M := M)
  let height := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  let coveringTower := YesMetaZFC.SetTheory.InnerModel.Stacking.Stacking_regular_covering_tower_d I
  let certifies := YesMetaZFC.SetTheory.InnerModel.Stacking.Stacking_collapse_cert_2_2_d Z
  ∀ {ω γ θ T c R A₀ B Q towerGraph stage X targetStack targetE η δ rows heights : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ)
    (γθ : M.mem γ θ) (hT : hereditary θ T) (dst : membership c T R)
    (wγ : M.mem ω γ) (tower : coveringTower ω γ c T R A₀ B Q towerGraph)
    (wA : M.mem ω A₀) (γA : M.mem γ A₀) (stackA : M.mem targetStack A₀) (eA : M.mem targetE A₀)
    (ηA : M.mem η A₀) (rowsA : M.mem rows A₀) (short : M.mem η γ)
    (atStage : entry stage X towerGraph)
    (index : (∃ i, M.SuccessorOf stage i) ∨ (∃ ν, M.IsCofinality I ν stage ∧ M.mem ω ν))
    (trTargetStack : M.TransitiveSet targetStack) (γStack : M.mem γ targetStack)
    (targetHeight : height δ targetStack) (cf : M.IsCofinality I η δ)
    (family : M.IsSetFunctionFromTo I rows η T) (cofinal : M.IsCofinalOrdinalSequence I heights η δ)
    (row : ∀ i A, entry i A rows → M.TransitiveSet A ∧
      ∀ a, entry i a heights → height a A)
    (smallE : ∃ S, M.TransitiveSet S ∧ M.mem targetE S ∧ M.CardinalLessOrEqual I S γ)
    (regular : M.IsRegularCardinal I γ)
    (powers : ∀ a U, M.mem a γ → M.IsPowerSetOf U a → M.CardinalLessOrEqual I U γ)
    (countable : ∀ a U, M.mem a γ → M.IsFunctionSpace I U ω a →
      ∃ b, M.mem b γ ∧ M.CardinalLessOrEqual I U b)
    (largeTarget : ∃ U μ, M.IsPowerSetOf U γ ∧ M.mem μ θ ∧ M.CardinalLessOrEqual I U μ),
    ∃ κ P f k p Rp Stack E lam certGraph F G, M.mem κ γ ∧
      (∀ a, M.mem a κ ↔ M.mem a γ ∧ M.mem a X) ∧ M.TransitiveSet P ∧ collapseIso X P f ∧
      membership p P Rp ∧ embedding ω p c P T k ∧
      (∀ x a, entry a x k ↔ entry x a f) ∧
      entry κ γ k ∧ (∀ a, M.mem a κ → entry a a k) ∧
      entry Stack targetStack k ∧ entry E targetE k ∧
      M.IsOrdinal lam ∧ height lam Stack ∧ M.mem lam γ ∧
      certifies ω κ γ lam Stack E certGraph ∧
      (∀ x z, entry x z certGraph ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
        ∃ y, entry x y k ∧ ∀ a, M.mem a z ↔ M.mem a y ∧ M.mem a lam) ∧
      entry F rows k ∧ M.IsSequenceOfLength I F η ∧
      (∀ i A, entry i A F ↔ ∃ D, entry i D rows ∧ entry A D k) ∧
      (∀ i a, entry i a G ↔ M.mem i η ∧ ∃ A, entry i A F ∧ height a A) ∧
      M.IsCofinalOrdinalSequence I G η lam ∧ M.IsCofinality I η lam := by
  intro M C
  dsimp only
  intro ω γ θ T c R A₀ B Q towerGraph stage X targetStack targetE η δ rows heights
  intro wf hw lim γθ hT dst wγ tower wA γA stackA eA ηA rowsA short atStage index
  intro trTargetStack γStack targetHeight cf family cofinal row smallE regular powers countable largeTarget
  exact YesMetaZFC.SetTheory.InnerModel.Stacking.stacking_regular_covering_tower_collapse_cofinality_l
    C wf hw lim γθ hT dst wγ tower wA γA stackA eA ηA rowsA short atStage index
    trTargetStack γStack targetHeight cf family cofinal row smallE regular powers countable largeTarget
