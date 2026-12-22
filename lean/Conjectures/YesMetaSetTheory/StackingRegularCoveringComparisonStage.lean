import Conjectures.YesMetaSetTheory.StackingConstructedCoveringTowerCollapseCertification.RegularHullTower
import Conjectures.YesMetaSetTheory.StackingFirstMissingFragmentShortLimitHeight.PrincipalRangeCofinality
import Conjectures.YesMetaSetTheory.StackingRegularCoveringComparisonStage.RegularCoveringComparisonStage

theorem Conjectures.YesMetaSetTheory.StackingRegularCoveringComparisonStage :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let towerData := YesMetaZFC.SetTheory.InnerModel.Stacking.Stacking_regular_covering_tower_d I
  let club := YesMetaZFC.SetTheory.Ideal.Oc_club_d (M := M)
  let functionGraph := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M)
  ∀ {ω γ c T R seed B Q towerGraph η μ₀ μ₁ cardinalClub P localClubs : M.Domain}
    (hw : M.IsOmega ω) (wγ : M.mem ω γ) (reg : M.IsRegularCardinal I γ)
    (wo : M.mem ω μ₀) (m₀ : M.mem μ₀ γ) (m₁ : M.mem μ₁ γ) (step : M.mem μ₀ μ₁)
    (reg₀ : M.IsRegularCardinal I μ₀) (reg₁ : M.IsRegularCardinal I μ₁)
    (tower : towerData ω γ c T R seed B Q towerGraph)
    (cardinals : club γ cardinalClub) (localFn : functionGraph γ P localClubs)
    (localClub : ∀ i A, entry i A localClubs → club γ A),
    ∃ β Xβ ν allowed, M.mem β γ ∧ M.mem β cardinalClub ∧ entry β Xβ towerGraph ∧
      M.IsCofinality I ν β ∧ M.mem ω ν ∧ ν ≠ η ∧
      (∀ x, M.mem x β ↔ M.mem x γ ∧ M.mem x Xβ) ∧
      M.IsCofinalSubset allowed β ∧
      (∀ a, M.mem a allowed →
        M.mem a cardinalClub ∧ M.IsCofinality I μ₀ a ∧
        ∀ X, entry a X towerGraph → ∀ x, M.mem x a ↔ M.mem x γ ∧ M.mem x X) ∧
      ∀ a A, M.mem a β → entry a A localClubs → M.mem β A := by
  intro M C
  dsimp only
  intro ω γ c T R seed B Q towerGraph η μ₀ μ₁ cardinalClub P localClubs
  intro hw wγ reg wo m₀ m₁ step reg₀ reg₁ tower cardinals localFn localClub
  exact YesMetaZFC.SetTheory.InnerModel.Stacking.stacking_regular_covering_comparison_stage_l
    C hw wγ reg wo m₀ m₁ step reg₀ reg₁ tower cardinals localFn localClub
