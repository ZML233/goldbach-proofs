import YesMetaZFC.SetTheory.Descriptive.Tree.TreeTail
import YesMetaZFC.SetTheory.Filter.Relative
import YesMetaZFC.Model.Forcing.Truth.Definability
import Conjectures.YesMetaSetTheory.NeemanPrikryBranchRefinement.PrikryMeasure
import Conjectures.YesMetaSetTheory.NeemanPrikryBranchRefinement.PrikryCondition
import Conjectures.YesMetaSetTheory.NeemanPrikryBranchRefinement.PrikryForcing

theorem Conjectures.YesMetaSetTheory.NeemanPrikrySameStemRefinement :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {ω F T B G P R p q c C D : M.Domain},
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let successors := fun (H s A : M.Domain) =>
    ∀ x, M.mem x A ↔ ∃ t, M.mem t H ∧ YesMetaZFC.SetTheory.Fseq_end_d I ω t s x
  let condition := fun (a E : M.Domain) =>
    (YesMetaZFC.SetTheory.Descriptive.Tree_d F E ∧ M.MemberSubset E T ∧ M.mem a E ∧
      ∀ s, M.mem s E → M.MemberSubset a s ∨ M.MemberSubset s a) ∧
    (∀ s, M.mem s E → M.MemberSubset a s →
      ∃ U A, M.PairMember I s U G ∧ successors E s A ∧ M.mem A U)
  let stronger := fun (r s : M.Domain) =>
    ∃ a E b H, YesMetaZFC.SetTheory.KPair_d M r a E ∧ YesMetaZFC.SetTheory.KPair_d M s b H ∧
      M.MemberSubset b a ∧ M.MemberSubset E H
  (YesMetaZFC.SetTheory.Descriptive.Tree_d F T ∧
    M.IsSetFunction I B ∧ M.IsDomainOf I T B ∧ M.IsSetFunction I G ∧ M.IsDomainOf I T G ∧
    (∀ s, M.mem s T → ∃ E A U, successors T s E ∧ M.PairMember I s A B ∧
      M.PairMember I s U G ∧ YesMetaZFC.SetTheory.FilterZF.Rel_ultra_d E A U)) →
  (∀ r, M.mem r P ↔ ∃ a E, YesMetaZFC.SetTheory.KPair_d M r a E ∧ condition a E) →
  (∀ r s, YesMetaZFC.Model.Forcing.Internal.Entry_d M r s R ↔
    M.mem r P ∧ M.mem s P ∧ stronger r s) →
  YesMetaZFC.SetTheory.KPair_d M p c C → YesMetaZFC.SetTheory.KPair_d M q c D →
  condition c C → condition c D →
  ∃ r E, M.mem r P ∧ YesMetaZFC.SetTheory.KPair_d M r c E ∧ condition c E ∧
    YesMetaZFC.Model.Forcing.Internal.Entry_d M r p R ∧
    YesMetaZFC.Model.Forcing.Internal.Entry_d M r q R ∧
    (∀ t, M.mem t E ↔ M.mem t C ∧ M.mem t D) := by
  intro M Z ω F T B G P R p q c C D I successors condition stronger pair members order cp cq hC hD
  rcases pair with ⟨tree, algebras, algebraDomain, measures, measureDomain, row⟩
  exact YesMetaZFC.SetTheory.LargeCardinal.prikry_same_stem_refine_l Z
    ⟨tree, algebras, algebraDomain, measures, measureDomain, row⟩ members order cp cq hC hD
