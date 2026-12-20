import Conjectures.YesMetaSetTheory.SteelRawLengthReadback.WeakRawLengthFailure

/-! # 原编号上的拟树序检查

树序行存放自反闭包。阶段载体取树长根的严格前驱，序数严格序
在同一数字载体上限制得到。树序检查只读取这些编号处的数字位。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate It_weak_raw_tree_core_d / it_weak_raw_tree_core_m (ω D L t) in M
    using I, (Extensional M) :=
  ⟪(∀ a ∈ D, It_weak_raw_tree_bit_d(ω,t,a,a)) ∧
    (∀ a ∈ D, ∀ b ∈ D, It_weak_raw_tree_bit_d(ω,t,a,b) →
      Formula.satisfies_extensionalEq_iff_eq(a,b) ∨ rd_entry0_sat_l(a,b,L)) ∧
    (∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D,
      It_weak_raw_tree_bit_d(ω,t,a,b) → It_weak_raw_tree_bit_d(ω,t,b,c) →
      It_weak_raw_tree_bit_d(ω,t,a,c)) ∧
    ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D,
      It_weak_raw_tree_bit_d(ω,t,a,c) → It_weak_raw_tree_bit_d(ω,t,b,c) →
      It_weak_raw_tree_bit_d(ω,t,a,b) ∨ It_weak_raw_tree_bit_d(ω,t,b,a)⟫

variable (I : kpair_convention_l.Interpretation M) in
/-- 每一类破坏均由至多三个原阶段号及相应的树序位见证。 -/
set_predicate It_weak_raw_tree_core_bad_d / it_weak_raw_tree_core_bad_m (ω D L t) in M
    using I, (Extensional M) :=
  ⟪(∃ a ∈ D, ¬ It_weak_raw_tree_bit_d(ω,t,a,a)) ∨
    (∃ a ∈ D, ∃ b ∈ D, ¬ Formula.satisfies_extensionalEq_iff_eq(a,b) ∧
      It_weak_raw_tree_bit_d(ω,t,a,b) ∧ ¬ rd_entry0_sat_l(a,b,L)) ∨
    (∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ D,
      It_weak_raw_tree_bit_d(ω,t,a,b) ∧ It_weak_raw_tree_bit_d(ω,t,b,c) ∧
      ¬ It_weak_raw_tree_bit_d(ω,t,a,c)) ∨
    ∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ D,
      It_weak_raw_tree_bit_d(ω,t,a,c) ∧ It_weak_raw_tree_bit_d(ω,t,b,c) ∧
      ¬ It_weak_raw_tree_bit_d(ω,t,a,b) ∧ ¬ It_weak_raw_tree_bit_d(ω,t,b,a)⟫

/-- 当 a,b 均为阶段号时，b 的严格序数前驱恰为 a 及 a 的严格前驱。 -/
set_predicate It_weak_raw_order_succ_d / it_weak_raw_order_succ_m (D L a b) in M
    using (Extensional M) :=
  ⟪∀ c ∈ D, rd_entry0_sat_l(c,b,L) ↔ rd_entry0_sat_l(c,a,L) ∨
    Formula.satisfies_extensionalEq_iff_eq(c,a)⟫

/-- 极限阶段有前驱，且每个严格前驱之上仍有严格前驱。 -/
set_predicate It_weak_raw_order_limit_d / it_weak_raw_order_limit_m (D L b) in M
    using (Extensional M) :=
  ⟪(∃ a ∈ D, rd_entry0_sat_l(a,b,L)) ∧
    ∀ a ∈ D, rd_entry0_sat_l(a,b,L) →
      ∃ c ∈ D, rd_entry0_sat_l(a,c,L) ∧ rd_entry0_sat_l(c,b,L)⟫

variable (I : kpair_convention_l.Interpretation M) in
/-- 在序数后继处检查树前驱，在非零极限处检查树前驱共尾。 -/
set_predicate It_weak_raw_tree_order_d / it_weak_raw_tree_order_m (ω D L t) in M
    using I, (Extensional M) :=
  ⟪It_weak_raw_tree_core_d(ω,D,L,t) ∧
    (∀ a ∈ D, ∀ b ∈ D, It_weak_raw_order_succ_d(D,L,a,b) →
      ∃ c ∈ D, rd_entry0_sat_l(c,b,L) ∧
        ∀ d ∈ D, It_weak_raw_tree_bit_d(ω,t,d,b) ↔
          Formula.satisfies_extensionalEq_iff_eq(d,b) ∨ It_weak_raw_tree_bit_d(ω,t,d,c)) ∧
    ∀ b ∈ D, It_weak_raw_order_limit_d(D,L,b) → ∀ a ∈ D, rd_entry0_sat_l(a,b,L) →
      ∃ c ∈ D, rd_entry0_sat_l(c,b,L) ∧ It_weak_raw_tree_bit_d(ω,t,c,b) ∧
        (Formula.satisfies_extensionalEq_iff_eq(a,c) ∨ rd_entry0_sat_l(a,c,L))⟫

theorem it_weak_raw_tree_core_bad_iff_l (I : kpair_convention_l.Interpretation M)
    {ω D L t : M.Domain} :
    It_weak_raw_tree_core_bad_d I ω D L t ↔ ¬ It_weak_raw_tree_core_d I ω D L t := by
  constructor
  · intro bad good
    obtain ⟨refl, forward, trans, chain⟩ := good
    rcases bad with ⟨a, ha, no⟩ | ⟨a, ha, b, hb, ne, edge, no⟩ |
      ⟨a, ha, b, hb, c, hc, ab, bc, no⟩ | ⟨a, ha, b, hb, c, hc, ac, bc, noAB, noBA⟩
    · exact no (refl a ha)
    · exact (forward a ha b hb edge).elim ne no
    · exact no (trans a ha b hb c hc ab bc)
    · exact (chain a ha b hb c hc ac bc).elim noAB noBA
  · intro failure
    apply Classical.byContradiction
    intro none
    apply failure
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha
      exact Classical.byContradiction fun no => none (Or.inl ⟨a, ha, no⟩)
    · intro a ha b hb edge
      apply Classical.byContradiction
      intro no
      exact none (Or.inr (Or.inl ⟨a, ha, b, hb, fun eq => no (Or.inl eq),
        edge, fun le => no (Or.inr le)⟩))
    · intro a ha b hb c hc ab bc
      apply Classical.byContradiction
      intro no
      exact none (Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, c, hc, ab, bc, no⟩)))
    · intro a ha b hb c hc ac bc
      apply Classical.byContradiction
      intro no
      exact none (Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, c, hc, ac, bc,
        fun ab => no (Or.inl ab), fun ba => no (Or.inr ba)⟩)))

variable (Z : M.Models ZF)

/-- 一条树序位由原自然数槽及在该槽读取的单个值决定。 -/
theorem it_weak_raw_tree_slot_l {ω t a b : M.Domain}
    (hω : M.IsOmega ω) (real : Fn0_d ω ω t) (ha : M.mem a ω) (hb : M.mem b ω) :
    ∃ k v, M.mem k ω ∧ M.mem v ω ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) a b k ∧ Rd_entry_d k v t ∧
      (It_weak_raw_tree_bit_d (kp_pair_l (ZF.modelsKP Z)) ω t a b ↔ M.SuccessorOf v k) := by
  obtain ⟨k, code⟩ := oc_pair_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (hω.members_areOrdinals (ZF.modelsKP Z) a ha) (hω.members_areOrdinals (ZF.modelsKP Z) b hb)
  have hk := oc_pair_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hω ha hb code
  obtain ⟨v, hv, value⟩ := real.2.1 k hk
  refine ⟨k, v, hk, hv, code, value, ?_⟩
  constructor
  · rintro ⟨k', _, v', _, code', step, entry⟩
    have sameKey := oc_pair_unique_l (kp_pair_l (ZF.modelsKP Z)) Z code code'
    subst k'
    have sameValue := (fn0_function_l (ZF.modelsKP Z) real).1.2 k v' v entry value
    exact sameValue ▸ step
  · intro step
    exact ⟨k, hk, v, hv, code, step, value⟩

/-- 在任何坍塌之前，从树长的数字关系分离实际阶段载体及其严格序。 -/
theorem it_weak_raw_stage_order_exists_l {ω J v k z A R : M.Domain}
    (raw : It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J v k A R) :
    ∃ D L, M.MemberSubset D ω ∧ M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) L D ∧
      (∀ a, M.mem a D ↔ Rd_entry_d a z R) ∧
      ∀ a b, Rd_entry_d a b L ↔ M.mem a D ∧ M.mem b D ∧ Rd_entry_d a b R := by
  obtainₛ D, dom := ⟪a ∈ A | rd_entry0_sat_l(a,z,R)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have domain a : M.mem a D ↔ Rd_entry_d a z R :=
    (dom a).trans ⟨And.right, fun az =>
      ⟨(raw.1 a).mpr ((raw.2.2 a z).mp az).1, az⟩⟩
  obtainₛ L, rel, edge := ⟪a, b ∈ D | rd_entry0_sat_l(a,b,R)⟫ using (kp_pair_l (ZF.modelsKP Z))
  exact ⟨D, L, fun a ha => raw.numbered_l (Z := Z) a ((dom a).mp ha).1, rel, domain, edge⟩

end YesMetaZFC.SetTheory.LargeCardinal
