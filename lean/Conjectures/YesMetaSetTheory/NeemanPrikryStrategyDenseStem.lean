import YesMetaZFC.SetTheory.Descriptive.Tree.TreeTail
import YesMetaZFC.SetTheory.Filter.Relative
import YesMetaZFC.Model.Forcing.Truth.Definability
import Conjectures.YesMetaSetTheory.NeemanPrikryStrategyDenseStem.PrikryStrategyCondition

theorem Conjectures.YesMetaSetTheory.NeemanPrikryStrategyDenseStem :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {ω X F T B G c J P R D : M.Domain},
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z);
  let Pair := YesMetaZFC.SetTheory.KPair_d M;
  let Entry := YesMetaZFC.Model.Forcing.Internal.Entry_d M;
  let Succ := fun (H s A : M.Domain) =>
    ∀ x, M.mem x A ↔ ∃ t, M.mem t H ∧ YesMetaZFC.SetTheory.Fseq_end_d I ω t s x;
  let Condition := fun (d C : M.Domain) =>
    (YesMetaZFC.SetTheory.Descriptive.Tree_d F C ∧ M.MemberSubset C T ∧ M.mem d C ∧
      ∀ s, M.mem s C → M.MemberSubset d s ∨ M.MemberSubset s d) ∧
    ∀ s, M.mem s C → M.MemberSubset d s → ∃ U A,
      M.PairMember I s U G ∧ Succ C s A ∧ M.mem A U;
  let Strengthens := fun (p q : M.Domain) =>
    ∃ a C d E : M.Domain, Pair p a C ∧ Pair q d E ∧ M.MemberSubset d a ∧ M.MemberSubset C E;
  M.IsOmega ω → YesMetaZFC.SetTheory.Fseq_space_d I ω X F →
  YesMetaZFC.SetTheory.Descriptive.Tree_d F T →
  M.IsSetFunction I B → M.IsDomainOf I T B → M.IsSetFunction I G → M.IsDomainOf I T G →
  (∀ s, M.mem s T → ∃ A E U : M.Domain,
    Succ T s A ∧ M.PairMember I s E B ∧ M.PairMember I s U G ∧
    YesMetaZFC.SetTheory.FilterZF.Rel_ultra_d A E U) →
  M.mem c T → M.IsSetFunction I J →
  (∀ s, M.mem s T → M.MemberSubset c s → ∃ U A,
    M.PairMember I s U G ∧ M.PairMember I s A J ∧ M.mem A U) →
  (∀ p, M.mem p P ↔ ∃ d C, Pair p d C ∧ Condition d C) →
  (∀ p q, Entry p q R ↔ M.mem p P ∧ M.mem q P ∧ Strengthens p q) →
  (∀ q, M.mem q P → ∃ r, YesMetaZFC.Model.Forcing.Internal.Below_d M P R P r q ∧ M.mem r D) →
  ∃ p t E : M.Domain,
    M.mem p P ∧ M.mem p D ∧ Pair p t E ∧ M.MemberSubset c t ∧
    (M.MemberSubset t c ∨ (M.MemberSubset c t ∧ ∀ r, M.mem r T → ∀ v, M.mem v T →
      M.MemberSubset c r → M.MemberSubset v t → ∀ x,
        YesMetaZFC.SetTheory.Fseq_end_d I ω v r x → ∃ A, M.PairMember I r A J ∧ M.mem x A)) := by
  intro M Z ω X F T B G c J P R D I Pair Entry Succ Condition Strengthens
  intro hw space tree algebras algebraDomain measures measureDomain row hc graph
  intro choose members order dense
  exact YesMetaZFC.SetTheory.LargeCardinal.prikry_strategy_dense_stem_l
    Z hw space ⟨tree, algebras, algebraDomain, measures, measureDomain, row⟩
    hc graph choose members order dense
