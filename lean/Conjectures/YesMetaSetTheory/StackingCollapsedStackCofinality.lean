import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import Conjectures.YesMetaSetTheory.StackingCollapsedStackCofinality.RegularCollapseCofinality

theorem Conjectures.YesMetaSetTheory.StackingCollapsedStackCofinality :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let membership := YesMetaZFC.SetTheory.Internal.Smem_d I
  let embedding := YesMetaZFC.SetTheory.Internal.Smap_d I
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let collapseIso := YesMetaZFC.SetTheory.Mc_iso_d (M := M)
  let height := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  ∀ {ω η κ X P f k p R c T S Stack targetStack lam δ rows heights : M.Domain}
    (hw : M.IsOmega ω) (trP : M.TransitiveSet P) (trT : M.TransitiveSet T)
    (src : membership p P R) (dst : membership c T S) (map : embedding ω p c P T k)
    (collapse : collapseIso X P f) (reverse : ∀ x a, entry a x k ↔ entry x a f)
    (ordκ : M.IsOrdinal κ) (ηκ : M.mem η κ) (fixed : ∀ x, M.mem x κ → entry x x k)
    (stackEdge : entry Stack targetStack k)
    (olam : M.IsOrdinal lam) (stackHeight : height lam Stack)
    (targetHeight : height δ targetStack) (cf : M.IsCofinality I η δ)
    (rowsX : M.mem rows X) (seq : M.IsSequenceOfLength I rows η)
    (cofinal : M.IsCofinalOrdinalSequence I heights η δ)
    (row : ∀ i A, entry i A rows → M.TransitiveSet A ∧
      ∀ a, entry i a heights → height a A),
    ∃ F G, entry F rows k ∧ M.IsSequenceOfLength I F η ∧
      (∀ i A, entry i A F ↔ ∃ B, entry i B rows ∧ entry A B k) ∧
      (∀ i a, entry i a G ↔ M.mem i η ∧ ∃ A, entry i A F ∧ height a A) ∧
      M.IsCofinalOrdinalSequence I G η lam ∧ M.IsCofinality I η lam := by
  intro M C
  dsimp only
  intro ω η κ X P f k p R c T S Stack targetStack lam δ rows heights
  intro hw trP trT src dst map collapse reverse ordκ ηκ fixed stackEdge
  intro olam stackHeight targetHeight cf rowsX seq cofinal row
  exact YesMetaZFC.SetTheory.InnerModel.Stacking.stacking_regular_collapse_cofinality_l C
    hw trP trT src dst map collapse reverse ordκ ηκ fixed stackEdge
    olam stackHeight targetHeight cf rowsX seq cofinal row
