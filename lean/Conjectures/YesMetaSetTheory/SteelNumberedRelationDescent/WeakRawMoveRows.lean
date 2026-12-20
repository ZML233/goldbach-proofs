import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.RootedPosition
import YesMetaZFC.SetTheory.Descriptive.Coding.RealChoice

/-! # 弱迭代实数走法中的阶段编号与边编号

用树长根实码的坍塌图编号阶段。树序行的正位给出树边，阶段数据按阶段号取行，
过渡图按两个阶段号的内部配对取行。阶段数据的根是结构码，过渡数据的根是函数图。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}}

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate It_weak_raw_tree_bit_d / it_weak_raw_tree_bit_m (ω t a b) in M using I, (Extensional M) :=
  ⟪∃ k ∈ ω, ∃ v ∈ ω, oc_pair_sat_l(a,b,k) ∧ KP.succ0_sat_l(v,k) ∧
    rd_entry0_sat_l(k,v,t)⟫

set_predicate It_weak_raw_tree_edge_d / it_weak_raw_tree_edge_m (ω l α t i j) in M
    using I, (Extensional M) :=
  ⟪∃ a b, Rc_numbered_member_d(ω,l,α,a,i) ∧ Rc_numbered_member_d(ω,l,α,b,j) ∧
    It_weak_raw_tree_bit_d(ω,t,a,b)⟫

set_predicate It_weak_raw_stage_d / it_weak_raw_stage_m (ω J l α q i c) in M
    using I, (Extensional M) :=
  ⟪∃ a s, Rc_numbered_member_d(ω,l,α,a,i) ∧ Row_d(J,a,q,s) ∧ Rc_read_d(ω,s,c)⟫

/-- 边行的零号值为一时声明箭头存在。该行的一号子行给出箭头的根实码。 -/
set_predicate It_weak_raw_edge_row_d / it_weak_raw_edge_row_m (ω J l α g i j s) in M
    using I, (Extensional M) :=
  ⟪∃ a b k z o, Rc_numbered_member_d(ω,l,α,a,i) ∧ Rc_numbered_member_d(ω,l,α,b,j) ∧
    Np_d(J,a,b,k) ∧ Row_d(J,k,g,s) ∧ num0_sat_l[0] (z) ∧ num0_sat_l[1] (o) ∧
    rd_entry0_sat_l(z,o,s)⟫

set_predicate It_weak_raw_edge_map_d / it_weak_raw_edge_map_m (ω J l α g i j f) in M
    using I, (Extensional M) :=
  ⟪∃ s o r, It_weak_raw_edge_row_d(ω,J,l,α,g,i,j,s) ∧ num0_sat_l[1] (o) ∧
    Row_d(J,o,s,r) ∧ Rc_read_d(ω,r,f)⟫

/-- 应答行的零号值是应答标签，一号子行保存末节点或分支的根实码。 -/
set_predicate It_weak_raw_answer_d / it_weak_raw_answer_m (ω J a e b) in M
    using I, (Extensional M) :=
  ⟪Formula.satisfies_isFunction_iff(a) ∧
    ∃ z o r, num0_sat_l[0] (z) ∧ num0_sat_l[1] (o) ∧ rd_entry0_sat_l(z,e,a) ∧
      Row_d(J,o,a,r) ∧ Rc_read_d(ω,r,b)⟫

/-- 六行依次保存起点实码、树长、树序、阶段码表、过渡图表及应答标签与参数。 -/
set_predicate It_weak_raw_round_rows_d / it_weak_raw_round_rows_m (J v w l t q g a) in M
    using I, (Extensional M) :=
  ⟪(∃ i, num0_sat_l[0] (i) ∧ Row_d(J,i,v,w)) ∧
    (∃ i, num0_sat_l[1] (i) ∧ Row_d(J,i,v,l)) ∧
    (∃ i, num0_sat_l[2] (i) ∧ Row_d(J,i,v,t)) ∧
    (∃ i, num0_sat_l[3] (i) ∧ Row_d(J,i,v,q)) ∧
    (∃ i, num0_sat_l[4] (i) ∧ Row_d(J,i,v,g)) ∧
    (∃ i, num0_sat_l[5] (i) ∧ Row_d(J,i,v,a))⟫

end

variable (Z : M.Models ZF)

/-- 阶段行的自然数坐标和该行的实际坍塌均唯一。 -/
theorem It_weak_raw_stage_d.unique_l {ω J l α q i c d : M.Domain}
    (left : It_weak_raw_stage_d (kp_pair_l (ZF.modelsKP Z)) ω J l α q i c)
    (right : It_weak_raw_stage_d (kp_pair_l (ZF.modelsKP Z)) ω J l α q i d) : c = d := by
  obtain ⟨a, s, ai, row, read⟩ := left
  obtain ⟨b, t, bi, row', read'⟩ := right
  have ab := (ai.coordinate_eq_l Z bi).mpr rfl
  subst b
  have st := row_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 row row'
  subst t
  exact read.unique_l Z read'

/-- 两个阶段的原编号唯一确定宣称存在的边行。 -/
theorem It_weak_raw_edge_row_d.unique_l {ω J l α g i j s t : M.Domain}
    (pair : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (left : It_weak_raw_edge_row_d (kp_pair_l (ZF.modelsKP Z)) ω J l α g i j s)
    (right : It_weak_raw_edge_row_d (kp_pair_l (ZF.modelsKP Z)) ω J l α g i j t) : s = t := by
  obtain ⟨a, b, k, _, _, ai, bj, key, row, _⟩ := left
  obtain ⟨a', b', k', _, _, ai', bj', key', row', _⟩ := right
  have ea := (ai.coordinate_eq_l Z ai').mpr rfl
  have eb := (bj.coordinate_eq_l Z bj').mpr rfl
  subst a' b'
  have ek := np_unique_l (kp_pair_l (ZF.modelsKP Z)) pair key key'
  subst k'
  exact row_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 row row'

/-- 一旦固定树长的编号，实际树边的正位判据只读取给定的两个自然数。 -/
theorem it_weak_raw_tree_edge_iff_l {ω l α t a b i j : M.Domain}
    (ai : Rc_numbered_member_d (kp_pair_l (ZF.modelsKP Z)) ω l α a i) (bj : Rc_numbered_member_d (kp_pair_l (ZF.modelsKP Z)) ω l α b j) :
    It_weak_raw_tree_edge_d (kp_pair_l (ZF.modelsKP Z)) ω l α t i j ↔ It_weak_raw_tree_bit_d (kp_pair_l (ZF.modelsKP Z)) ω t a b := by
  constructor
  · rintro ⟨a', b', ai', bj', bit⟩
    have ea := (ai.coordinate_eq_l Z ai').mpr rfl
    have eb := (bj.coordinate_eq_l Z bj').mpr rfl
    subst a' b'
    exact bit
  · exact fun bit => ⟨a, b, ai, bj, bit⟩

/-- 边行的同一个图码唯一确定实际过渡图。 -/
theorem It_weak_raw_edge_map_d.unique_l {ω J l α g i j f h : M.Domain}
    (pair : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (left : It_weak_raw_edge_map_d (kp_pair_l (ZF.modelsKP Z)) ω J l α g i j f)
    (right : It_weak_raw_edge_map_d (kp_pair_l (ZF.modelsKP Z)) ω J l α g i j h) : f = h := by
  obtain ⟨s, o, r, e, one, row, read⟩ := left
  obtain ⟨t, o', r', e', one', row', read'⟩ := right
  have sameRow := e.unique_l Z pair e'
  have sameIndex := num_unique_l Z.1 one one'
  subst t o'
  have sameCode := row_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 row row'
  subst r'
  exact read.unique_l Z read'

/-- 标签与参数均由同一实数行唯一确定。 -/
theorem It_weak_raw_answer_d.unique_l {ω J a e b e' b' : M.Domain}
    (left : It_weak_raw_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J a e b)
    (right : It_weak_raw_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J a e' b') : e = e' ∧ b = b' := by
  obtain ⟨fn, z, o, r, zero, one, label, row, read⟩ := left
  obtain ⟨_, z', o', r', zero', one', label', row', read'⟩ := right
  have sameZero := num_unique_l Z.1 zero zero'
  have sameOne := num_unique_l Z.1 one one'
  subst z' o'
  have sameCode := row_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 row row'
  subst r'
  exact ⟨fn.2 z e e' label label', read.unique_l Z read'⟩

/-- 从一个内部 Baire 实数取出六行，每一行仍是实际 Baire 实数。 -/
theorem it_weak_raw_round_rows_l {ω J v : M.Domain}
    (hω : M.IsOmega ω) (pair : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (real : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) v ω ω) :
    ∃ w l t q g a, It_weak_raw_round_rows_d (kp_pair_l (ZF.modelsKP Z)) J v w l t q g a := by
  have read (n : Nat) : ∃ x i, Num_d n i ∧ Row_d (kp_pair_l (ZF.modelsKP Z)) J i v x := by
    obtain ⟨i, hi⟩ := num_exists_l (ZF.modelsKP Z) n
    obtain ⟨x, _, row⟩ := row_exists_l (kp_pair_l (ZF.modelsKP Z)) Z pair (num_mem_l Z.1 hω hi) real
    exact ⟨x, i, hi, row⟩
  obtain ⟨w, hw⟩ := read 0
  obtain ⟨l, hl⟩ := read 1
  obtain ⟨t, ht⟩ := read 2
  obtain ⟨q, hq⟩ := read 3
  obtain ⟨g, hg⟩ := read 4
  obtain ⟨a, ha⟩ := read 5
  exact ⟨w, l, t, q, g, a, hw, hl, ht, hq, hg, ha⟩

theorem It_weak_raw_round_rows_d.unique_l
    {J v w l t q g a w' l' t' q' g' a' : M.Domain}
    (left : It_weak_raw_round_rows_d (kp_pair_l (ZF.modelsKP Z)) J v w l t q g a)
    (right : It_weak_raw_round_rows_d (kp_pair_l (ZF.modelsKP Z)) J v w' l' t' q' g' a') :
    w = w' ∧ l = l' ∧ t = t' ∧ q = q' ∧ g = g' ∧ a = a' := by
  have same {n : Nat} {x y : M.Domain}
      (p : ∃ i, Num_d n i ∧ Row_d (kp_pair_l (ZF.modelsKP Z)) J i v x)
      (r : ∃ j, Num_d n j ∧ Row_d (kp_pair_l (ZF.modelsKP Z)) J j v y) : x = y := by
    obtain ⟨i, hi, ix⟩ := p
    obtain ⟨j, hj, jy⟩ := r
    have eq := num_unique_l Z.1 hi hj
    subst j
    exact row_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 ix jy
  obtain ⟨w₀, l₀, t₀, q₀, g₀, a₀⟩ := left
  obtain ⟨w₁, l₁, t₁, q₁, g₁, a₁⟩ := right
  exact ⟨same w₀ w₁, same l₀ l₁, same t₀ t₁, same q₀ q₁, same g₀ g₁, same a₀ a₁⟩

end YesMetaZFC.SetTheory.LargeCardinal
