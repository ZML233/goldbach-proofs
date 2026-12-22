import Conjectures.YesMetaSetTheory.StackingConstructedCoveringTowerCollapseCertification.RegularHullTowerCollapse
import Conjectures.YesMetaSetTheory.StackingRegularCoveringCofinalRows.RegularCoveringCofinalRows

theorem Conjectures.YesMetaSetTheory.StackingRegularCoveringCofinalRows :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let memberStructure := YesMetaZFC.SetTheory.Internal.Smem_d I
  let towerData := YesMetaZFC.SetTheory.InnerModel.Stacking.Stacking_regular_covering_tower_d I
  let collapseIso := YesMetaZFC.SetTheory.Mc_iso_d (M := M)
  let rowHeight := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  let increasing := YesMetaZFC.SetTheory.Cc_increasing_d I
  ∀ {ω γ c T R seed B Q towerGraph β Xβ Pβ fβ kβ η lam ν rows F G
      allowed H hullValues leftParams N rightParams targetStack Stackβ : M.Domain}
    (hw : M.IsOmega ω) (trT : M.TransitiveSet T) (dst : memberStructure c T R)
    (oγ : M.IsOrdinal γ)
    (tower : towerData ω γ c T R seed B Q towerGraph)
    (atβ : entry β Xβ towerGraph) (trPβ : M.TransitiveSet Pβ) (collapseβ : collapseIso Xβ Pβ fβ)
    (reverseβ : ∀ x a, entry a x kβ ↔ entry x a fβ)
    (stackInSeed : M.mem targetStack seed) (stackβ : entry Stackβ targetStack kβ)
    (rowCf : M.IsCofinality I η lam) (stageCf : M.IsCofinality I ν β)
    (different : ν ≠ η) (admissible : M.IsCofinalSubset allowed β)
    (rowFn : M.IsSequenceOfLength I F η)
    (rowRead : ∀ i A, entry i A F ↔ ∃ D, entry i D rows ∧ entry A D kβ)
    (height : M.IsCofinalOrdinalSequence I G η lam)
    (heightRead : ∀ i a, entry i a G ↔ M.mem i η ∧ ∃ A, entry i A F ∧ rowHeight a A)
    (hullFn : M.IsSetFunctionFromTo I H β hullValues) (hullMono : increasing H)
    (leftFn : M.IsSequenceOfLength I leftParams η)
    (enters : ∀ i, M.mem i η → ∃ a U A p, M.mem a β ∧ entry a U H ∧ entry i A F ∧
      entry i p leftParams ∧ M.mem A U ∧ M.mem p U)
    (rightFn : M.IsSetFunctionFromTo I N η Stackβ)
    (rightParamFn : M.IsSetFunctionFromTo I rightParams η Stackβ),
    ∃ a X U Pα fα kα Stackα transition L V selectedRows selectedHeights,
      M.mem a β ∧ M.mem a allowed ∧ entry a X towerGraph ∧ entry a U H ∧
      M.TransitiveSet Pα ∧ collapseIso X Pα fα ∧
      (∀ t x, entry x t kα ↔ entry t x fα) ∧
      entry Stackα targetStack kα ∧ M.IsSetInjectionFromTo I transition Stackα Stackβ ∧
      (∀ x y, entry x y transition ↔ M.mem x Stackα ∧
        ∃ t, M.mem t X ∧ entry x t kα ∧ entry y t kβ) ∧
      (∀ x x' y y', entry x y transition → entry x' y' transition →
        (M.mem x x' ↔ M.mem y y')) ∧
      M.IsCofinalSubset L η ∧ M.IsCofinalSubset V η ∧
      (∀ i A, entry i A selectedRows ↔ M.mem i L ∧ entry i A F) ∧
      (∀ i b, entry i b selectedHeights ↔ M.mem i L ∧ entry i b G) ∧
      (∀ i A p, entry i A selectedRows → entry i p leftParams → M.mem A U ∧ M.mem p U) ∧
      (∀ i A p, M.mem i V → entry i A N → entry i p rightParams →
        ∃ x y, entry x A transition ∧ entry y p transition) ∧
      ∀ x, M.mem x lam → ∃ i A b D, entry i A selectedRows ∧ entry i b selectedHeights ∧
        M.mem x b ∧ rowHeight b A ∧ entry i D rows ∧ entry A D kβ := by
  intro M C
  dsimp only
  intro ω γ c T R seed B Q towerGraph β Xβ Pβ fβ kβ η lam ν rows F G
  intro allowed H hullValues leftParams N rightParams targetStack Stackβ
  intro hw trT dst oγ tower atβ trPβ collapseβ reverseβ stackInSeed stackβ rowCf stageCf different admissible
  intro rowFn rowRead height heightRead hullFn hullMono leftFn enters rightFn rightParamFn
  exact YesMetaZFC.SetTheory.InnerModel.Stacking.stacking_regular_covering_cofinal_rows_l
    C hw trT dst oγ tower atβ trPβ collapseβ reverseβ stackInSeed stackβ rowCf stageCf different admissible
    rowFn rowRead height heightRead hullFn hullMono leftFn enters rightFn rightParamFn
