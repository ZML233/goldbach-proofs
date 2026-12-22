import Conjectures.YesMetaSetTheory.StackingRegularCoveringChainCollapseCertification.RegularCollapseCertification
import Conjectures.YesMetaSetTheory.StackingCertifiedPassiveCutpointTrace.TrueCutpointPassivePrefix
import Conjectures.YesMetaSetTheory.StackingFullSupportPassiveJensenPrefix.ExtenderPredicate
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSyntax
import Conjectures.YesMetaSetTheory.StackingRegularCutpointCommonPassivePrefix.RegularCutpointPassivePrefix

theorem Conjectures.YesMetaSetTheory.StackingRegularCutpointCommonPassivePrefix :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let triple := YesMetaZFC.SetTheory.InnerModel.Rd_triple_d (M := M)
  let realization := YesMetaZFC.SetTheory.InnerModel.Dj_real_d K
  let cutpoint := YesMetaZFC.SetTheory.InnerModel.Je_cutpoint_d (M := M)
  let directed := YesMetaZFC.SetTheory.InnerModel.Dj_directed_d (M := M)
  let select := YesMetaZFC.SetTheory.InnerModel.Dj_choice_d (M := M)
  let stock := YesMetaZFC.SetTheory.InnerModel.Dj_stock_d (M := M)
  let certificate := YesMetaZFC.SetTheory.InnerModel.Stacking.Stacking_collapse_cert_2_2_d Z
  let jensen := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let indexed := YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_indexed_d (M := M)
  let tracesOf := YesMetaZFC.SetTheory.InnerModel.Dj_ext_pred_traces_d (M := M)
  let induced := YesMetaZFC.SetTheory.InnerModel.Dj_ext_predicate_d (M := M)
  let trace := YesMetaZFC.SetTheory.InnerModel.Ra_cut_d (M := M)
  let predicateModel := YesMetaZFC.SetTheory.Internal.Spred_d I
  let principal := YesMetaZFC.SetTheory.InnerModel.Dj_principal_d (M := M)
  let fragment := YesMetaZFC.SetTheory.InnerModel.Je_fragment_d (M := M)
  let heightOf := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  let passiveCut := YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_passive_cut_d (M := M)
  ∀ {ω κ X γ lam α Y j A E ECert G T L Full D U Q B a E₀ E₁ C c R : M.Domain}
    {Pool : M.Domain → Prop}
    (long : realization κ X γ γ Y j A G T L) (oκ : M.IsOrdinal κ)
    (cut : cutpoint X κ γ j α) (above : M.mem κ α)
    (joint : directed κ α j) (choice : select κ X G)
    (pool : stock κ A G Pool) (sq : M.IsCartesianProduct I Q κ κ)
    (cq : Pool Q) (fullRel : ∀ R, M.MemberSubset R Q → Pool R → M.mem R X)
    (cover : Pool B) (atB : M.MemberSubset A B) (κA : M.mem κ A)
    (inside : M.MemberSubset κ A) (const : ∀ x, M.mem x A → Pool x)
    (fixed : ∀ x, M.mem x κ → entry x x j)
    (bound : α = lam ∨ M.mem α lam)
    (cert : certificate ω κ γ lam A ECert Full)
    (graph : M.IsSetFunctionFromTo I Full D U)
    (domain : ∀ x, M.mem x D ↔ M.mem x A ∧ M.MemberSubset x κ)
    (rows : ∀ x v, entry x v Full ↔ M.mem x A ∧ M.MemberSubset x κ ∧
      ∃ y, entry x y j ∧ ∀ t, M.mem t v ↔ M.mem t y ∧ M.mem t lam)
    (oa : M.IsOrdinal a) (levA : jensen E a A)
    (indexed₀ : indexed E₀) (indexed₁ : indexed E₁)
    (agree : ∀ i x y t, M.mem i γ → triple t i x y → (M.mem t E₀ ↔ M.mem t E₁))
    (traces : tracesOf κ X G E) (large : induced γ G T L j E C)
    (longTrace : trace E₀ T C) (src : predicateModel c A E R),
    ∃ V F e p q H, realization κ X γ α Y j A G V F ∧
      principal κ α A G V F p ∧ principal κ γ A G T L q ∧
      M.IsSetInjectionFromTo I e V T ∧
      (∀ x u v, entry x u p → entry x v q → entry u v e) ∧
      (∀ ξ, M.mem ξ α → entry ξ ξ e) ∧ entry α γ e ∧
      entry κ α p ∧ (∀ x, M.mem x κ → entry x x p) ∧
      M.IsRestrictionOf I H p D ∧ fragment α Full H ∧
      certificate ω κ γ α A ECert H ∧
      ∀ {η b B₀}, M.IsOrdinal η →
        (∀ δ, M.mem α δ → M.mem δ η → M.CardinalLessOrEqual I δ α) →
        M.IsOrdinal b → jensen E₀ b V → heightOf η V →
        induced α G V F j E B₀ → trace E₀ V B₀ →
        ∃ P B' c' S', ∃ dst : predicateModel c' V B' S',
          M.MemberSubset η γ ∧ jensen E₁ b V ∧
          passiveCut E₀ η P ∧ passiveCut E₁ η P ∧ trace P V B' ∧
          YesMetaZFC.SetTheory.InnerModel.Spred_s0map_d I c R c' S' p src.1 dst.1 := by
  intro M Z
  dsimp only
  intro ω κ X γ lam α Y j A E ECert G T L Full D U Q B a E₀ E₁ C c R Pool
  intro long oκ cut above joint choice pool sq cq fullRel cover atB κA inside const fixed
  intro bound cert graph domain rows oa levA indexed₀ indexed₁ agree traces large longTrace src
  exact YesMetaZFC.SetTheory.InnerModel.Stacking.stacking_regular_cutpoint_from_seed_l Z
    long oκ cut above joint choice pool sq cq fullRel cover atB κA inside const fixed
    bound cert graph domain rows oa levA indexed₀ indexed₁ agree traces large longTrace src
