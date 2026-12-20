import YesMetaZFC.Model.Forcing.Truth.Definability
import YesMetaZFC.SetTheory.Descriptive.Tree.TreeTail
import YesMetaZFC.SetTheory.Filter.Relative
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import Conjectures.YesMetaSetTheory.NeemanPrikryBranchRefinement.PrikryMeasure
import Conjectures.YesMetaSetTheory.NeemanPrikryBranchRefinement.PrikryCondition
import Conjectures.YesMetaSetTheory.NeemanPrikryBranchRefinement.PrikryForcing

theorem Conjectures.YesMetaSetTheory.NeemanPrikryBranchRefinement :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {ω X F T B G P R p q c C d D : M.Domain},
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z);
  let Condition := fun c C : M.Domain =>
    (YesMetaZFC.SetTheory.Descriptive.Tree_d F C ∧ M.MemberSubset C T ∧ M.mem c C ∧
      ∀ s, M.mem s C → M.MemberSubset c s ∨ M.MemberSubset s c) ∧
    ∀ s, M.mem s C → M.MemberSubset c s → ∃ U A,
      M.PairMember I s U G ∧
      (∀ x, M.mem x A ↔ ∃ t, M.mem t C ∧ YesMetaZFC.SetTheory.Fseq_end_d I ω t s x) ∧ M.mem A U;
  let Strengthens := fun r s : M.Domain =>
    ∃ a E b J : M.Domain,
      YesMetaZFC.SetTheory.KPair_d M r a E ∧
      YesMetaZFC.SetTheory.KPair_d M s b J ∧ M.MemberSubset b a ∧ M.MemberSubset E J;
  let Entry := YesMetaZFC.Model.Forcing.Internal.Entry_d M;
  M.IsOmega ω → YesMetaZFC.SetTheory.Fseq_space_d I ω X F →
  YesMetaZFC.SetTheory.Descriptive.Tree_d F T →
  M.IsSetFunction I B → M.IsDomainOf I T B →
  M.IsSetFunction I G → M.IsDomainOf I T G →
  (∀ s, M.mem s T → ∃ D A U : M.Domain,
    (∀ x, M.mem x D ↔ ∃ t, M.mem t T ∧ YesMetaZFC.SetTheory.Fseq_end_d I ω t s x) ∧
    M.PairMember I s A B ∧ M.PairMember I s U G ∧
    YesMetaZFC.SetTheory.FilterZF.Rel_ultra_d D A U) →
  (∀ r, M.mem r P ↔ ∃ a E, YesMetaZFC.SetTheory.KPair_d M r a E ∧ Condition a E) →
  (∀ r s, Entry r s R ↔ M.mem r P ∧ M.mem s P ∧ Strengthens r s) →
  YesMetaZFC.SetTheory.KPair_d M p c C → YesMetaZFC.SetTheory.KPair_d M q d D →
  Condition c C → Condition d D →
  ∀ (path : M.Domain → Prop),
    (∀ s t, path s → path t → M.MemberSubset s t ∨ M.MemberSubset t s) →
    path c → path d →
    (∀ t, path t → M.mem t C) → (∀ t, path t → M.mem t D) →
    ∃ r s E, M.mem r P ∧ YesMetaZFC.SetTheory.KPair_d M r s E ∧ Condition s E ∧
      path s ∧ (∀ t, path t → M.mem t E) ∧ Entry r p R ∧ Entry r q R := by
  intro M Z ω X F T B G P R p q c C d D I Condition Strengthens Entry hw space
  intro tree algebras algebraDomain measures measureDomain row members order cp dq hC hD
  intro path linear hc hd traceC traceD
  exact YesMetaZFC.SetTheory.LargeCardinal.prikry_branch_refine_l Z hw space
    ⟨tree, algebras, algebraDomain, measures, measureDomain, row⟩ members order cp dq hC hD
    path linear hc hd traceC traceD
