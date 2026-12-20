import YesMetaZFC.SetTheory.Collapse.RelationSequence
import YesMetaZFC.SetTheory.KP.Natural

/-! # 拟迭代树中必须良基的编号关系

编号零记录树长的顺序，阶段 i 的后继编号记录该阶段的模型关系。
原树长顺序中有严格后续阶段时，才检查该阶段的良基性。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel

universe u
variable {M : Structure.{u}}

set_predicate It_weak_relation_row_d / it_weak_relation_row_m (H c X R) in M :=
  ⟪∃ p, rd_entry0_sat_l(c,p,H) ∧ kpair0_sat_l(p,X,R)⟫

variable (ext : Extensional M) in
set_predicate It_weak_check_stage_d / it_weak_check_stage_m (L z c) in M using ext :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(c,z) ∨
    ∃ i j, KP.succ0_sat_l(c,i) ∧ rd_entry0_sat_l(i,j,L)⟫

variable (ext : Extensional M) in
set_predicate It_weak_bad_check_d / it_weak_bad_check_m (H L z c) in M using ext :=
  ⟪It_weak_check_stage_d(L,z,c) ∧
    ∃ X R, It_weak_relation_row_d(H,c,X,R) ∧ ¬ Wf_rel_d(X,R)⟫

/-- 拟树关系表给出树长行，并在每个必查编号处给出一个自然数关系。 -/
structure It_weak_numbered_round_d
    (I : kpair_convention_l.Interpretation M) (ω z H D L : M.Domain) : Prop where
  function : M.IsSetFunction I H
  length_row : It_weak_relation_row_d H z D L
  length_edges : M.IsSetRelationOn I L D
  row_exists : ∀ c, M.mem c ω → It_weak_check_stage_d L z c →
    ∃ X R, It_weak_relation_row_d H c X R
  numbered : ∀ c X R, It_weak_relation_row_d H c X R → M.MemberSubset X ω

variable (ext : Extensional M) in
/-- 原关系表的树长行及每个非末阶段行均良基。 -/
set_predicate It_weak_rows_wf_d / it_weak_rows_wf_m (ω z H L) in M using ext :=
  ⟪∀ c ∈ ω, It_weak_check_stage_d(L,z,c) →
    ∀ X R, It_weak_relation_row_d(H,c,X,R) → Wf_rel_d(X,R)⟫

variable (Z : M.Models ZF)

theorem It_weak_relation_row_d.unique_l {H c X R X' R' : M.Domain}
    (table : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) H)
    (h : It_weak_relation_row_d H c X R)
    (g : It_weak_relation_row_d H c X' R') : X = X' ∧ R = R' := by
  obtain ⟨p, cp, pair⟩ := h
  obtain ⟨p', cp', pair'⟩ := g
  have same := table.2 c p p' cp cp'
  subst p'
  exact kpair_injective_l M pair pair'

/-- 树长行及每个允许质疑的阶段行都编号在内部自然数中。 -/
theorem It_weak_numbered_round_d.check_mem_l {ω z H D L c : M.Domain}
    (table : It_weak_numbered_round_d (kp_pair_l (ZF.modelsKP Z)) ω z H D L)
    (hω : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x z)
    (check : It_weak_check_stage_d L z c) : M.mem c ω := by
  rcases check with eq | ⟨i, j, succ, ij⟩
  · obtain ⟨o, eo, ow⟩ := hω.1.1
    have oz : o = z := Z.1.eq_of_same_members o z (fun x => iff_of_false (eo x) (empty x))
    exact (oz.trans eq.symm) ▸ ow
  · have iω := table.numbered z D L table.length_row i (table.length_edges.2 i j ij).1
    obtain ⟨d, ds, dw⟩ := hω.1.2 i iω
    exact ds.eq Z.1 succ ▸ dw

/-- 沿实际树长的编号，把原数字边上的必查阶段识别为序数意义的非末阶段。 -/
theorem It_weak_numbered_round_d.check_ordinal_iff_l {ω z H D L α e c : M.Domain}
    (table : It_weak_numbered_round_d (kp_pair_l (ZF.modelsKP Z)) ω z H D L)
    (enum : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D α)
    (order : ∀ i j a b, Rd_entry_d i a e → Rd_entry_d j b e →
      (Rd_entry_d i j L ↔ M.mem a b)) :
    It_weak_check_stage_d L z c ↔ c = z ∨
      ∃ i a b, M.SuccessorOf c i ∧ Rd_entry_d i a e ∧ M.mem b α ∧ M.mem a b := by
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨i, j, succ, ij⟩
    obtain ⟨iD, jD⟩ := table.length_edges.2 i j ij
    obtain ⟨a, _, ia⟩ := enum.1.1.2.2 i iD
    obtain ⟨b, hb, jb⟩ := enum.1.1.2.2 j jD
    exact ⟨i, a, b, succ, ia, hb, (order i j a b ia jb).mp ij⟩
  · rintro ⟨i, a, b, succ, ia, hb, ab⟩
    obtain ⟨j, _, jb⟩ := enum.2 b hb
    exact ⟨i, j, succ, (order i j a b ia jb).mpr ab⟩

/-- 合法编号准确覆盖树长及原树长顺序中的全部非末阶段。 -/
theorem It_weak_numbered_round_d.wf_iff_l {ω z H D L : M.Domain}
    (table : It_weak_numbered_round_d (kp_pair_l (ZF.modelsKP Z)) ω z H D L)
    (hω : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x z) :
    It_weak_rows_wf_d ω z H L ↔ Wf_rel_d D L ∧
      ∀ i j c X R, M.SuccessorOf c i → Rd_entry_d i j L →
        It_weak_relation_row_d H c X R → Wf_rel_d X R := by
  constructor
  · intro wf
    have length : It_weak_check_stage_d L z z := Or.inl rfl
    refine ⟨wf z (table.check_mem_l Z hω empty length) length D L table.length_row, ?_⟩
    intro i j c X R succ ij row
    have eligible : It_weak_check_stage_d L z c := Or.inr ⟨i, j, succ, ij⟩
    exact wf c (table.check_mem_l Z hω empty eligible) eligible X R row
  · rintro ⟨length, stage⟩ c _ (rfl | ⟨i, j, succ, ij⟩) X R row
    · obtain ⟨rfl, rfl⟩ := row.unique_l Z table.function table.length_row
      exact length
    · exact stage i j c X R succ ij row

end YesMetaZFC.SetTheory.LargeCardinal
