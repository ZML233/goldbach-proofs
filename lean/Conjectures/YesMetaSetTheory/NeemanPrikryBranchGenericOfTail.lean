import YesMetaZFC.SetTheory.Descriptive.Tree.TreeTail
import YesMetaZFC.SetTheory.Filter.Relative
import YesMetaZFC.Model.Forcing.Truth.Definability
import Conjectures.YesMetaSetTheory.NeemanPrikryBranchGenericOfTail.PrikryBranchFilter
import Conjectures.YesMetaSetTheory.NeemanPrikryBranchGenericOfTail.PrikryBranchDense

theorem Conjectures.YesMetaSetTheory.NeemanPrikryBranchGenericOfTail :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {ω X F T B G P R : M.Domain},
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z);
  let Pair := YesMetaZFC.SetTheory.KPair_d M;
  let Entry := YesMetaZFC.Model.Forcing.Internal.Entry_d M;
  let Below := YesMetaZFC.Model.Forcing.Internal.Below_d M P R P;
  let Succ := fun (H s A : M.Domain) =>
    ∀ x, M.mem x A ↔ ∃ t, M.mem t H ∧ YesMetaZFC.SetTheory.Fseq_end_d I ω t s x;
  let Condition := fun (c C : M.Domain) =>
    (YesMetaZFC.SetTheory.Descriptive.Tree_d F C ∧ M.MemberSubset C T ∧ M.mem c C ∧
      ∀ s, M.mem s C → M.MemberSubset c s ∨ M.MemberSubset s c) ∧
    ∀ s, M.mem s C → M.MemberSubset c s → ∃ U A,
      M.PairMember I s U G ∧ Succ C s A ∧ M.mem A U;
  let Strengthens := fun (p q : M.Domain) =>
    ∃ c C d D : M.Domain, Pair p c C ∧ Pair q d D ∧ M.MemberSubset d c ∧ M.MemberSubset C D;
  M.IsOmega ω → YesMetaZFC.SetTheory.Fseq_space_d I ω X F →
  YesMetaZFC.SetTheory.Descriptive.Tree_d F T →
  M.IsSetFunction I B → M.IsDomainOf I T B → M.IsSetFunction I G → M.IsDomainOf I T G →
  (∀ s, M.mem s T → ∃ A E U : M.Domain,
    Succ T s A ∧ M.PairMember I s E B ∧ M.PairMember I s U G ∧
    YesMetaZFC.SetTheory.FilterZF.Rel_ultra_d A E U) →
  YesMetaZFC.Model.Forcing.Internal.Cond_order_d M P R P →
  (∀ p, M.mem p P ↔ ∃ c C, Pair p c C ∧ Condition c C) →
  (∀ p q, Entry p q R ↔ M.mem p P ∧ M.mem q P ∧ Strengthens p q) →
  ∀ (path : M.Domain → Prop) (prefixAt value : Nat → M.Domain),
  (∃ s, path s) →
  (∀ s, path s → M.mem s T) →
  (∀ s t, path s → path t → M.MemberSubset s t ∨ M.MemberSubset t s) →
  (∀ s t, path s → M.mem t F → M.MemberSubset t s → path t) →
  (∀ s, path s ↔ ∃ n, prefixAt n = s) →
  (∀ n, M.mem (prefixAt n) F) →
  (∀ n, YesMetaZFC.SetTheory.Fseq_end_d I ω (prefixAt (n + 1)) (prefixAt n) (value n)) →
  (∀ D, (∀ q, M.mem q P → ∃ r, Below r q ∧ M.mem r D) →
    ∃ p : M.Domain, ∃ start : Nat, ∃ C : M.Domain,
      M.mem p D ∧ Pair p (prefixAt start) C ∧ Condition (prefixAt start) C ∧
      ∀ n, start ≤ n → ∀ U A, M.PairMember I (prefixAt n) U G → Succ C (prefixAt n) A →
        M.mem A U → M.mem (value n) A) →
  let Filter := fun (p : M.Domain) => M.mem p P ∧ ∃ c C,
    Pair p c C ∧ path c ∧ ∀ t, path t → M.mem t C;
  YesMetaZFC.Model.Forcing.Internal.Generic_d M P R P Filter ∧
  ∀ c, (∃ p C, Filter p ∧ Pair p c C) ↔ path c := by
  intro M Z ω X F T B G P R I Pair Entry Below Succ Condition Strengthens
  intro hw space tree algebras algebraDomain measures measureDomain row O members order
  intro path prefixAt value inhabited nodes linear initial read finite step hit Filter
  have pair : YesMetaZFC.SetTheory.LargeCardinal.PrikryPair_d I ω F T B G :=
    ⟨tree, algebras, algebraDomain, measures, measureDomain, row⟩
  have branch : YesMetaZFC.SetTheory.LargeCardinal.PrikryPath_d F T path :=
    ⟨inhabited, nodes, linear, initial⟩
  refine ⟨YesMetaZFC.SetTheory.LargeCardinal.prikry_branch_generic_of_dense_l
    Z hw space pair branch O members order ?_, ?_⟩
  · intro D dense
    obtain ⟨p, start, C, inD, code, condition, tail⟩ := hit D dense
    exact ⟨p, YesMetaZFC.SetTheory.LargeCardinal.prikry_branch_condition_of_tail_l
      Z prefixAt value start members read finite
      step code condition tail, inD⟩
  · intro c
    exact YesMetaZFC.SetTheory.LargeCardinal.prikry_branch_stems_l Z hw space pair branch members
