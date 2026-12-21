import Conjectures.YesMetaSetTheory.StackingKunenFullBranch.FullSupportTransport
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderEmptySupport
import Conjectures.YesMetaSetTheory.StackingFullSupportPassiveJensenPrefix.FullSupportFixedPiece
import Conjectures.YesMetaSetTheory.StackingFullSupportPassiveJensenPrefix.FullSupportLengthLayer
import Conjectures.YesMetaSetTheory.StackingFullSupportPassiveJensenPrefix.FullSupportPredicate
import Conjectures.YesMetaSetTheory.StackingFullSupportPassiveJensenPrefix.FullSupportLengthPrefix

theorem Conjectures.YesMetaSetTheory.StackingFullSupportPassiveJensenPrefix :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {ω κ lam A B j E E' a G D V R T F p h : M.Domain},
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let entry := fun (x y r : M.Domain) => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y r
  let factor := ∀ x y, entry x y h ↔ ∃ t, M.mem t D ∧ entry t x F ∧ entry t y V
  let eval := ∀ t y, entry t y V ↔ ∃ f, M.mem f G ∧ ∃ ξ, M.mem ξ lam ∧
    YesMetaZFC.SetTheory.KPair_d M t f ξ ∧ ∃ g, entry f g j ∧ entry ξ y g
  let marked := fun (P : M.Domain) =>
    ∀ x, M.mem x P ↔ M.mem x T ∧ ∃ f, M.mem f G ∧ ∃ ξ, M.mem ξ lam ∧
      YesMetaZFC.SetTheory.InnerModel.Dj_realize_d F f ξ x ∧
      ∃ U V, entry U V j ∧ M.mem ξ V ∧
        ∀ i, M.mem i U → ∃ v, M.mem v E ∧ entry i v f
  YesMetaZFC.SetTheory.InnerModel.Stacking.Stacking_stack_map_d K κ lam A B j →
  M.IsOmega ω →
  M.IsLimitOrdinal κ →
  M.IsOrdinal lam →
  M.IsOrdinal a →
  YesMetaZFC.SetTheory.InnerModel.Ja_value_d E a A →
  (∀ ⦃U W C C' : M.Domain⦄, entry U W j → entry C C' j →
    YesMetaZFC.SetTheory.InnerModel.Ra_cut_d E U C →
    YesMetaZFC.SetTheory.InnerModel.Ra_cut_d E' W C') →
  YesMetaZFC.SetTheory.InnerModel.Dj_stock_d κ A G (fun f => M.mem f A) →
  YesMetaZFC.SetTheory.InnerModel.Fn0_d D B V →
  YesMetaZFC.SetTheory.Wc_map_d D R T F →
  YesMetaZFC.SetTheory.InnerModel.Dj_real_d K κ A lam lam B j A G T F →
  YesMetaZFC.SetTheory.InnerModel.Dj_principal_d κ lam A G T F p →
  M.IsSetInjectionFromTo I h T B →
  (∀ x y u v, entry x u h → entry y v h → (M.mem x y ↔ M.mem u v)) →
  (factor ∧ eval) →
  YesMetaZFC.SetTheory.LargeCardinal.It_comp_d p h j →
  ∃ b b' U W C C' P, M.IsOrdinal b ∧ M.IsOrdinal b' ∧
    YesMetaZFC.SetTheory.InnerModel.Ja_value_d E b U ∧
    YesMetaZFC.SetTheory.InnerModel.Ra_height_d κ U ∧
    YesMetaZFC.SetTheory.InnerModel.Ja_value_d E' b' W ∧
    YesMetaZFC.SetTheory.InnerModel.Ja_value_d P b' W ∧
    YesMetaZFC.SetTheory.InnerModel.Ra_height_d lam W ∧ marked P ∧
    YesMetaZFC.SetTheory.InnerModel.Ra_cut_d E U C ∧
    YesMetaZFC.SetTheory.InnerModel.Ra_cut_d E' W C' ∧
    YesMetaZFC.SetTheory.InnerModel.Ra_cut_d P W C' ∧
    M.mem W T ∧ entry U W p ∧ entry C C' p ∧ entry W W h ∧ entry C' C' h ∧
    ∀ x, M.mem x W → entry x x h ∧ (M.mem x P ↔ M.mem x E') := by
  intro M Z ω κ lam A B j E E' a G D V R T F p h
  dsimp only
  intro stack omega limit length ordinal layer cuts pool fn collapse real principal injection membership
  intro graphs compose
  exact @YesMetaZFC.SetTheory.InnerModel.Stacking.stacking_full_support_length_prefix_l M Z ω κ lam A B j E E' a G D V R T F p h
    stack omega limit length ordinal layer cuts pool fn collapse real principal injection membership graphs.1 graphs.2 compose
