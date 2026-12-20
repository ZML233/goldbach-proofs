import YesMetaZFC.SetTheory.Descriptive.Coding.RootedCollapse

/-! # 从同一根实码读取载体成员的编号

解码用实码的原对角位与严格隶属位。任意两个实际坍塌证书给出同一张图，
所以实码中的数字位置与传递根的成员一一对应。
-/
namespace YesMetaZFC.SetTheory.Descriptive

open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
private set_predicate Rc_position_edge_d / rc_position_edge_m (ω b i j) in M using I :=
  ⟪i ∈ ω ∧ j ∈ ω ∧ ∃ k ∈ ω, ∃ v ∈ ω,
    oc_pair_sat_l(i,j,k) ∧ KP.succ0_sat_l(v,k) ∧ rd_entry0_sat_l(k,v,b)⟫

variable (I : kpair_convention_l.Interpretation M) in
private set_predicate Rc_position_graph_d / rc_position_graph_m (ω b D R T f) in M
    using I, (Extensional M) :=
  ⟪bc_binary_sat_l(ω,b) ∧
    (∀ i, i ∈ D ↔ Rc_position_edge_d(ω,b,i,i)) ∧
    Formula.satisfies_isRelation_iff(R) ∧
    (∀ i j, rd_entry0_sat_l(i,j,R) ↔ i ∈ D ∧ j ∈ D ∧
      ¬ Formula.satisfies_extensionalEq_iff_eq(i,j) ∧ Rc_position_edge_d(ω,b,i,j)) ∧
    wc_iso_sat_l(D,R,T,f)⟫

variable (I : kpair_convention_l.Interpretation M) in
/-- 零号位置读出根 X，位置 t 读出这个根的实际成员 x。 -/
set_predicate Rc_numbered_member_d / rc_numbered_member_m (ω b X t x) in M using I, (Extensional M) :=
  ⟪t ∈ ω ∧ x ∈ X ∧ ∃ o D R T f, o ∈ ω ∧ Formula.satisfies_isEmpty_iff(o) ∧
    Rc_position_graph_d(ω,b,D,R,T,f) ∧ rd_entry0_sat_l(o,X,f) ∧ rd_entry0_sat_l(t,x,f)⟫

variable (Z : M.Models ZF)

/-- 原根实码的坍塌图覆盖根的每个成员，保留实码中已经使用的编号。 -/
theorem Rc_read_d.numbered_member_l {ω b X x : M.Domain}
    (rootCode : Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω b X) (hx : M.mem x X) :
    ∃ t, Rc_numbered_member_d (kp_pair_l (ZF.modelsKP Z)) ω b X t x := by
  obtain ⟨binary, o, D, R, T, f, oω, empty, coded, iso, root⟩ := rootCode
  obtain ⟨U, bounded, bits, domain, rel, edges⟩ := coded
  have hxT := iso.transitive X (iso.function.bound_l root).2 x hx
  obtain ⟨t, tD, tx⟩ := iso.onto x hxT
  have tω := (bounded.2 t t ((domain t).mp tD)).1
  have field (i : M.Domain) : M.mem i D ↔ Rc_position_edge_d (kp_pair_l (ZF.modelsKP Z)) ω b i i :=
    (domain i).trans (bits i i)
  have relation (i j : M.Domain) : Rd_entry_d i j R ↔
      M.mem i D ∧ M.mem j D ∧ i ≠ j ∧ Rc_position_edge_d (kp_pair_l (ZF.modelsKP Z)) ω b i j :=
    (edges i j).trans (and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => bits i j)
  exact ⟨t, tω, hx, o, D, R, T, f, oω, empty, ⟨binary, field, rel, relation, iso⟩, root, tx⟩

/-- 同一实码的两个证书使用同一张实际坍塌图。 -/
theorem Rc_numbered_member_d.coordinate_eq_l {ω b X Y t s x y : M.Domain}
    (left : Rc_numbered_member_d (kp_pair_l (ZF.modelsKP Z)) ω b X t x) (right : Rc_numbered_member_d (kp_pair_l (ZF.modelsKP Z)) ω b Y s y) :
    t = s ↔ x = y := by
  obtain ⟨_, _, _, D, R, T, f, _, _, diagram, _, tx⟩ := left
  obtain ⟨_, _, _, D', R', T', f', _, _, diagram', _, sy⟩ := right
  obtain ⟨_, field, relation, edges, iso⟩ := diagram
  obtain ⟨_, field', relation', edges', iso'⟩ := diagram'
  have sameD := Z.1.eq_of_same_members D D' (fun i => (field i).trans (field' i).symm)
  subst D'
  have sameR := relation.eq_of_pairMember_iff Z.1 relation' (fun i j =>
    (edges i j).trans (edges' i j).symm)
  subst R'
  have sameF := iso.graph_unique_l Z iso'
  subst f'
  constructor
  · intro eq
    subst s
    exact (fn0_function_l (ZF.modelsKP Z) iso.function).1.2 t x y tx sy
  · intro eq
    subst y
    exact (iso.bijection_l (ZF.modelsKP Z)).1.2 t s x tx sy

end YesMetaZFC.SetTheory.Descriptive
