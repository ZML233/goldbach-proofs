import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakRawChallenge
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakRawMoveRows
import YesMetaZFC.Model.SetTheory.DirectedSystem.Predicate

/-! # 拟树阶段的原数字隶属关系

阶段行的零号根读出结构码。用同一个外层坍塌图给结构载体的元素编号，
再把结构的严格关系拉回数字载体。内部结构自身的良基性由质疑规则判定。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}}

section

variable (I : kpair_convention_l.Interpretation M)

private set_predicate It_weak_stage_outer_d / it_weak_stage_outer_m (ω J q a c F) in M
    using I, (Extensional M) :=
  ⟪∃ A P U z, num0_sat_l[0] (z) ∧ It_weak_raw_relation_d(ω,J,q,a,A,P) ∧
    wc_iso_sat_l(A,P,U,F) ∧ rd_entry0_sat_l(z,c,F)⟫

/-- 数字载体由同一行坍塌图取得。删除对角标记后，边逐项读回阶段的纯隶属关系。 -/
set_predicate It_weak_raw_stage_relation_d / it_weak_raw_stage_relation_m (ω J q a c D R) in M
    using I, (Extensional M) :=
  ⟪∃ X S F, It_weak_stage_outer_d(ω,J,q,a,c,F) ∧ Smdl_d(c,X,S) ∧
    (∀ u, u ∈ D ↔ ∃ x ∈ X, rd_entry0_sat_l(u,x,F)) ∧ Formula.satisfies_isRelation_iff(R) ∧
    ∀ u v, rd_entry0_sat_l(u,v,R) ↔ u ∈ D ∧ v ∈ D ∧
      ¬ Formula.satisfies_extensionalEq_iff_eq(u,v) ∧
      ∃ x y, rd_entry0_sat_l(u,x,F) ∧ rd_entry0_sat_l(v,y,F) ∧ rd_entry0_sat_l(x,y,S)⟫

end

variable (Z : M.Models ZF)

private theorem weak_stage_outer_unique_l {ω J q a c d F G : M.Domain}
    (left : It_weak_stage_outer_d (kp_pair_l (ZF.modelsKP Z)) ω J q a c F)
    (right : It_weak_stage_outer_d (kp_pair_l (ZF.modelsKP Z)) ω J q a d G) : c = d ∧ F = G := by
  obtain ⟨A, P, _, z, zero, raw, iso, root⟩ := left
  obtain ⟨A', P', _, z', zero', raw', iso', root'⟩ := right
  obtain ⟨rfl, rfl⟩ := raw.unique_l Z raw'
  have ez := num_unique_l Z.1 zero zero'
  have ef := iso.graph_unique_l Z iso'
  subst z' G
  exact ⟨(fn0_function_l (ZF.modelsKP Z) iso.function).1.2 z c d root root', rfl⟩

/-- 同一阶段行只产生一个结构码、一张数字载体及一张严格关系。 -/
theorem It_weak_raw_stage_relation_d.unique_l {ω J q a c d D E R S : M.Domain}
    (left : It_weak_raw_stage_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J q a c D R)
    (right : It_weak_raw_stage_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J q a d E S) : c = d ∧ D = E ∧ R = S := by
  obtain ⟨X, U, F, outer, model, field, rel, edge⟩ := left
  obtain ⟨Y, V, G, outer', model', field', rel', edge'⟩ := right
  obtain ⟨rfl, rfl⟩ := weak_stage_outer_unique_l Z outer outer'
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) model model'
  have eq := Z.1.eq_of_same_members D E (fun u => (field u).trans (field' u).symm)
  subst E
  exact ⟨rfl, rfl, rel.eq_of_pairMember_iff Z.1 rel' (fun u v => (edge u v).trans (edge' u v).symm)⟩

/-- 第 a 行的原坍塌只用来还原结构码和元素坐标。关系的构造也适用于不良基阶段。 -/
theorem it_weak_raw_stage_relation_l {ω J q a s c X S : M.Domain}
    (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (row : Row_d (kp_pair_l (ZF.modelsKP Z)) J a q s)
    (code : Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω s c) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X S) :
    ∃ D R, It_weak_raw_stage_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J q a c D R := by
  obtain ⟨_, z, A, P, U, F, _, zero, decoded, iso, root⟩ := code
  obtainₛ D, field := ⟪u ∈ A | ∃ x ∈ X, rd_entry0_sat_l(u,x,F)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have read u : M.mem u D ↔ ∃ x, M.mem x X ∧ Rd_entry_d u x F :=
    (field u).trans ⟨And.right, fun ⟨x, hx, ux⟩ => ⟨(iso.function.bound_l ux).1, x, hx, ux⟩⟩
  obtainₛ R, rel, edge := ⟪u, v ∈ D | u ≠ v ∧ ∃ x y, rd_entry0_sat_l(u,x,F) ∧
    rd_entry0_sat_l(v,y,F) ∧ rd_entry0_sat_l(x,y,S)⟫ using (kp_pair_l (ZF.modelsKP Z))
  exact ⟨D, R, X, S, F, ⟨A, P, U, z, zero,
    it_weak_raw_row_relation_l Z pairing row decoded, iso, root⟩, model, read, rel.1, edge⟩

/-- 数字载体由原阶段外层的数字载体分离而来。 -/
theorem It_weak_raw_stage_relation_d.numbered_l {ω J q a c D R : M.Domain}
    (stage : It_weak_raw_stage_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J q a c D R) : M.MemberSubset D ω := by
  obtain ⟨_, _, F, outer, _, field, _, _⟩ := stage
  obtain ⟨A, _, U, _, _, raw, iso, _⟩ := outer
  intro u hu
  obtain ⟨x, _, ux⟩ := (field u).mp hu
  exact raw.numbered_l (Z := Z) u (iso.function.bound_l ux).1

/-- 在结构原数字坐标上，数字关系和阶段的纯隶属关系有相同的良基性。 -/
theorem It_weak_raw_stage_relation_d.collapse_l {ω J q a c D R X S E : M.Domain}
    (numbering : It_weak_raw_stage_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J q a c D R)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X S) (pure : Di_mem_d X S E) :
    M.MemberSubset D ω ∧ ∃ e, M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D X ∧
      (∀ u v x y, Rd_entry_d u x e → Rd_entry_d v y e →
        (Rd_entry_d u v R ↔ Rd_entry_d x y E)) ∧ (Wf_rel_d D R ↔ Wf_rel_d X E) := by
  obtain ⟨X', S', F, outer, model', field, _, edges⟩ := numbering
  obtain ⟨carrier, relation⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) model' model
  subst X' S'
  obtain ⟨A, P, U, z, _, raw, iso, root⟩ := outer
  have sub : M.MemberSubset D A := fun u hu => by
    obtain ⟨x, _, ux⟩ := (field u).mp hu
    exact (iso.function.bound_l ux).1
  have xInside : M.mem X U := by
    obtain ⟨p, pc, xp⟩ := (kpair_union_l M model.1 X).mpr (Or.inl rfl)
    have pU := iso.transitive c (iso.function.bound_l root).2 p pc
    exact iso.transitive p pU X xp
  obtainₛ e, cut := ⟪F ↾ D⟫ using (kp_pair_l (ZF.modelsKP Z))
  have full := fn0_function_l (ZF.modelsKP Z) iso.function
  have restricted := cut.isSetFunctionFromTo full sub
  have typed : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) e D X := by
    refine ⟨restricted.1, restricted.2.1, ?_⟩
    intro u hu
    obtain ⟨x, hx, ux⟩ := (field u).mp hu
    exact ⟨x, hx, (cut.2 u x).mpr ⟨hu, ux⟩⟩
  have bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D X := by
    refine ⟨⟨typed, ?_⟩, ?_⟩
    · intro u v x ux vx
      exact (iso.bijection_l (ZF.modelsKP Z)).1.2 u v x ((cut.2 u x).mp ux).2 ((cut.2 v x).mp vx).2
    · intro x hx
      obtain ⟨u, _, ux⟩ := iso.onto x (iso.transitive X xInside x hx)
      have hu := (field u).mpr ⟨x, hx, ux⟩
      exact ⟨u, hu, (cut.2 u x).mpr ⟨hu, ux⟩⟩
  have read u v x y (ux : Rd_entry_d u x e) (vy : Rd_entry_d v y e) :
      Rd_entry_d u v R ↔ Rd_entry_d x y E := by
    obtain ⟨hu, uf⟩ := (cut.2 u x).mp ux
    obtain ⟨hv, vf⟩ := (cut.2 v y).mp vy
    have hx := typed.output_mem_of_pairMember ux
    have hy := typed.output_mem_of_pairMember vy
    constructor
    · intro uv
      obtain ⟨_, _, different, a, b, af, bf, ab⟩ := (edges u v).mp uv
      have eqx := full.1.2 u a x af uf
      have eqy := full.1.2 v b y bf vf
      exact (pure.2 x y).mpr ⟨hx, hy, eqx ▸ eqy ▸ ab,
        fun eq => different (bij.1.2 u v y (eq ▸ ux) vy)⟩
    · intro xy
      obtain ⟨_, _, edge, different⟩ := (pure.2 x y).mp xy
      exact (edges u v).mpr ⟨hu, hv, fun eq => different (typed.1.2 v x y (eq ▸ ux) vy),
        x, y, uf, vf, edge⟩
  refine ⟨fun u hu => raw.numbered_l (Z := Z) u (sub u hu), e, bij, read, ?_⟩
  exact (wf_quotient_l Z (fn0_of_function_l (ZF.modelsKP Z) typed)
    (fun x hx => (bij.2 x hx).imp fun u hu => hu.2)
    (fun u v x y ux vy => (read u v x y ux vy).symm)).symm

end YesMetaZFC.SetTheory.LargeCardinal
