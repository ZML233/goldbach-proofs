import YesMetaZFC.SetTheory.Descriptive.Coding.RealChoice
import YesMetaZFC.SetTheory.Descriptive.Coding.RelationCode
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakChallengeRows

/-! # Steel 弱迭代博弈的树长和前段良基性检验

零行给出树长的关系。阶段编号 i 的后继行给出该阶段的关系。
只有树长关系和仍有后续阶段的关系需要在 I 的走法中检验良基性。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Descriptive

universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate It_weak_raw_bit_d / it_weak_raw_bit_m (ω J w c x y) in M using I :=
  ⟪x ∈ ω ∧ y ∈ ω ∧ ∃ k ∈ ω, ∃ v ∈ ω, ∃ t ∈ ω,
    oc_pair_sat_l(x,y,k) ∧ KP.succ0_sat_l(v,k) ∧
    Np_d(J,c,k,t) ∧ rd_entry0_sat_l(t,v,w)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate It_weak_raw_edge_d / it_weak_raw_edge_m (ω J w c x y) in M using I, (Extensional M) :=
  ⟪It_weak_raw_bit_d(ω,J,w,c,x,x) ∧ It_weak_raw_bit_d(ω,J,w,c,y,y) ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(x,y) ∧ It_weak_raw_bit_d(ω,J,w,c,x,y)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate It_weak_raw_relation_d / it_weak_raw_relation_m (ω J w c D R) in M
    using I, (Extensional M) :=
  ⟪(∀ i, i ∈ D ↔ It_weak_raw_bit_d(ω,J,w,c,i,i)) ∧
    Formula.satisfies_isRelation_iff(R) ∧
    ∀ i j, rd_entry0_sat_l(i,j,R) ↔ It_weak_raw_edge_d(ω,J,w,c,i,j)⟫

variable (I : kpair_convention_l.Interpretation M) in
/-- 对阶段提出质疑时，树长关系中须有严格在该阶段之后的编号。 -/
set_predicate It_weak_raw_eligible_d / it_weak_raw_eligible_m (ω J z w c) in M
    using I, (Extensional M) :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(c,z) ∨ ∃ i ∈ ω, ∃ j ∈ ω,
    KP.succ0_sat_l(c,i) ∧ It_weak_raw_edge_d(ω,J,w,z,i,j)⟫

variable (I : kpair_convention_l.Interpretation M) in
/-- 一个下降实数的有效性由原走法和见证在自然数坐标处的值决定。 -/
set_predicate It_weak_raw_challenge_d / it_weak_raw_challenge_m (ω J z w c f) in M
    using I, (Extensional M) :=
  ⟪It_weak_raw_eligible_d(ω,J,z,w,c) ∧
    (∀ i ∈ ω, ∀ x ∈ ω, rd_entry0_sat_l(i,x,f) →
      It_weak_raw_bit_d(ω,J,w,c,x,x)) ∧
    ∀ i ∈ ω, ∀ j ∈ ω, ∀ x ∈ ω, ∀ y ∈ ω, KP.succ0_sat_l(j,i) →
      rd_entry0_sat_l(i,x,f) → rd_entry0_sat_l(j,y,f) → It_weak_raw_edge_d(ω,J,w,c,y,x)⟫

variable (Z : M.Models ZF)

theorem It_weak_raw_relation_d.numbered_l {ω J w c D R : M.Domain}
    (h : It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J w c D R) : M.MemberSubset D ω :=
  fun x hx => ((h.1 x).mp hx).1

include Z in
theorem It_weak_raw_relation_d.unique_l {ω J w c D R D' R' : M.Domain}
    (h : It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J w c D R)
    (g : It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J w c D' R') : D = D' ∧ R = R' :=
  ⟨Z.1.eq_of_same_members D D' (fun x => (h.1 x).trans (g.1 x).symm),
    h.2.1.eq_of_pairMember_iff Z.1 g.2.1 (fun i j => (h.2.2 i j).trans (g.2.2 i j).symm)⟩

/-- 直接读原走法和先取一行再解码，得到同一载体与关系。 -/
theorem it_weak_raw_row_relation_l {ω J w c b D R : M.Domain}
    (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (row : Row_d (kp_pair_l (ZF.modelsKP Z)) J c w b) (decoded : Wo_read_d (kp_pair_l (ZF.modelsKP Z)) ω b D R) :
    It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J w c D R := by
  obtain ⟨U, _, bits, field, rel, edges⟩ := decoded
  have bit (i j : M.Domain) : It_weak_raw_bit_d (kp_pair_l (ZF.modelsKP Z)) ω J w c i j ↔ Rd_entry_d i j U := by
    constructor
    · rintro ⟨hi, hj, k, hk, v, hv, t, _, pair, succ, coords, tv⟩
      exact (bits i j).mpr ⟨hi, hj, k, hk, v, hv, pair, succ, (row.2 k v).mpr ⟨t, coords, tv⟩⟩
    · intro ij
      obtain ⟨hi, hj, k, hk, v, hv, pair, succ, kv⟩ := (bits i j).mp ij
      obtain ⟨t, coords, tv⟩ := (row.2 k v).mp kv
      exact ⟨hi, hj, k, hk, v, hv, t, (np_type_l (kp_pair_l (ZF.modelsKP Z)) pairing coords).2.2, pair, succ, coords, tv⟩
  refine ⟨fun i => (field i).trans (bit i i).symm, rel, fun i j => (edges i j).trans ?_⟩
  exact and_congr ((field i).trans (bit i i).symm)
    (and_congr ((field j).trans (bit j j).symm) (and_congr_right fun _ => (bit i j).symm))

include Z in
theorem it_weak_raw_relation_exists_l {ω J w c : M.Domain}
    (hω : M.IsOmega ω) (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (hc : M.mem c ω) (wFn : Fn0_d ω ω w) :
    ∃ b D R, Row_d (kp_pair_l (ZF.modelsKP Z)) J c w b ∧ Wo_read_d (kp_pair_l (ZF.modelsKP Z)) ω b D R ∧ It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J w c D R := by
  obtain ⟨b, _, row⟩ := row_exists_l (kp_pair_l (ZF.modelsKP Z)) Z pairing hc (fn0_function_l (ZF.modelsKP Z) wFn)
  obtain ⟨D, R, rel⟩ := wo_decode_l Z hω b
  exact ⟨b, D, R, row, rel, it_weak_raw_row_relation_l Z pairing row rel⟩

/-- 数字关系中的阶段有后继，当且仅当它在树长的原编号顺序中不是末阶段。 -/
theorem it_weak_raw_eligible_iff_l {ω J z w c D R : M.Domain}
    (length : It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J w z D R) :
    It_weak_raw_eligible_d (kp_pair_l (ZF.modelsKP Z)) ω J z w c ↔ c = z ∨ ∃ i j, M.SuccessorOf c i ∧ Rd_entry_d i j R := by
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨i, _, j, _, succ, edge⟩
    exact ⟨i, j, succ, (length.2.2 i j).mpr edge⟩
  · rintro ⟨i, j, succ, ij⟩
    have edge := (length.2.2 i j).mp ij
    exact ⟨i, edge.1.1, j, edge.2.1.1, succ, edge⟩

/-- 原实码上的有效质疑，恰好是一条取值于同一载体的下降实数。 -/
theorem it_weak_raw_challenge_iff_l {ω J z w c f D R : M.Domain}
    (read : It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J w c D R) (fFn : Fn0_d ω ω f) :
    It_weak_raw_challenge_d (kp_pair_l (ZF.modelsKP Z)) ω J z w c f ↔
      It_weak_raw_eligible_d (kp_pair_l (ZF.modelsKP Z)) ω J z w c ∧ Fn0_d ω D f ∧ Wf_desc_d R f := by
  constructor
  · rintro ⟨eligible, field, edge⟩
    have typed : Fn0_d ω D f := fFn.retarget_l fun i x ix =>
      (read.1 x).mpr (field i (fFn.bound_l ix).1 x (fFn.bound_l ix).2 ix)
    refine ⟨eligible, typed, fun i j x y succ ix jy => ?_⟩
    obtain ⟨hi, hx⟩ := fFn.bound_l ix
    obtain ⟨hj, hy⟩ := fFn.bound_l jy
    exact (read.2.2 y x).mpr (edge i hi j hj x hx y hy succ ix jy)
  · rintro ⟨eligible, typed, desc⟩
    exact ⟨eligible, fun _ _ x _ ix => (read.1 x).mp (typed.bound_l ix).2,
      fun i _ j _ x _ y _ succ ix jy => (read.2.2 y x).mp (desc i j x y succ ix jy)⟩

/-- 从同一原实数的全部二值关系行构造实际关系表。每一个表项都与
    对角载体和严格边位的直接读法相同。 -/
theorem it_weak_raw_numbered_round_l {ω J z w : M.Domain}
    (hω : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x z)
    (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (wFn : Fn0_d ω ω w) :
    ∃ H D L, It_weak_numbered_round_d (kp_pair_l (ZF.modelsKP Z)) ω z H D L ∧
      ∀ c X R, It_weak_relation_row_d H c X R ↔
        M.mem c ω ∧ It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J w c X R := by
  obtainₛ V, _range, H, fn, read := ⟪c ∈ ω ↦ p |
    ∃ X R, kpair0_sat_l(p,X,R) ∧ It_weak_raw_relation_d(ω,J,w,c,X,R)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro c hc
    obtain ⟨_, X, R, _, _, row⟩ := it_weak_raw_relation_exists_l Z hω pairing hc wFn
    obtain ⟨p, pair⟩ := ((kp_pair_l (ZF.modelsKP Z))).total X R
    exact ⟨p, X, R, pair, row⟩
  case unique =>
    rintro c _ p q ⟨X, R, pair, row⟩ ⟨X', R', pair', row'⟩
    obtain ⟨rfl, rfl⟩ := row.unique_l Z row'
    exact kpair_unique_l M Z.1 pair pair'
  have rows c X R : It_weak_relation_row_d H c X R ↔
      M.mem c ω ∧ It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J w c X R := by
    constructor
    · rintro ⟨p, cp, pair⟩
      obtain ⟨hc, Y, S, pair', row⟩ := (read c p).mp cp
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair' pair
      exact ⟨hc, row⟩
    · rintro ⟨hc, row⟩
      obtain ⟨p, pair⟩ := ((kp_pair_l (ZF.modelsKP Z))).total X R
      exact ⟨p, (read c p).mpr ⟨hc, X, R, pair, row⟩, pair⟩
  obtain ⟨o, eo, oω⟩ := hω.1.1
  have zω : M.mem z ω := Z.1.eq_of_same_members o z (fun x => iff_of_false (eo x) (empty x)) ▸ oω
  obtain ⟨_, D, L, _, _, length⟩ := it_weak_raw_relation_exists_l Z hω pairing zω wFn
  refine ⟨H, D, L, ⟨fn.1, (rows z D L).mpr ⟨zω, length⟩, ⟨length.2.1, ?_⟩, ?_, ?_⟩, rows⟩
  · intro i j ij
    obtain ⟨iDiag, jDiag, _, _⟩ := (length.2.2 i j).mp ij
    exact ⟨(length.1 i).mpr iDiag, (length.1 j).mpr jDiag⟩
  · intro c hc _
    obtain ⟨_, X, R, _, _, row⟩ := it_weak_raw_relation_exists_l Z hω pairing hc wFn
    exact ⟨X, R, (rows c X R).mpr ⟨hc, row⟩⟩
  · intro c X R row
    exact ((rows c X R).mp row).2.numbered_l (Z := Z)

end YesMetaZFC.SetTheory.LargeCardinal
