import Conjectures.YesMetaSetTheory.SteelRawDigitChecksRequest.WeakRawMovePayload

/-! # 箭头标签的原坐标与载荷读回 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}}

section
variable (I : kpair_convention_l.Interpretation M)

/-- 配对坐标 J(J(a,b),z) 处直接读取第 (a,b) 行的标签。 -/
set_predicate It_weak_raw_arrow_mark_d / it_weak_raw_arrow_mark_m (ω J z g a b h) in M
    using I, (Extensional M) :=
  ⟪∃ k ∈ ω, ∃ p ∈ ω, Np_d(J,a,b,k) ∧ Np_d(J,k,z,p) ∧ rd_entry0_sat_l(p,h,g)⟫

set_predicate It_weak_raw_arrow_tags_d / it_weak_raw_arrow_tags_m (ω J z o D t g) in M
    using I, (Extensional M) :=
  ⟪∀ a ∈ D, ∀ b ∈ D, It_weak_raw_tree_bit_d(ω,t,a,b) →
    ∀ h ∈ ω, It_weak_raw_arrow_mark_d(ω,J,z,g,a,b,h) →
      Formula.satisfies_extensionalEq_iff_eq(h,z) ∨ Formula.satisfies_extensionalEq_iff_eq(h,o)⟫

/-- 两个阶段号和一个标签值即可见证一条树边使用了未知标签。 -/
set_predicate It_weak_raw_arrow_tag_bad_d / it_weak_raw_arrow_tag_bad_m (ω J z o D t g) in M
    using I, (Extensional M) :=
  ⟪∃ a ∈ D, ∃ b ∈ D, ∃ h ∈ ω, It_weak_raw_tree_bit_d(ω,t,a,b) ∧
    It_weak_raw_arrow_mark_d(ω,J,z,g,a,b,h) ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(h,z) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(h,o)⟫

/-- 只要求声明带图的树边通过载荷检查。标签零保留了允许省略的箭头。 -/
set_predicate It_weak_raw_arrow_payloads_d / it_weak_raw_arrow_payloads_m (ω J z o D t g) in M
    using I, (Extensional M) :=
  ⟪∀ a ∈ D, ∀ b ∈ D, It_weak_raw_tree_bit_d(ω,t,a,b) →
    It_weak_raw_arrow_mark_d(ω,J,z,g,a,b,o) →
    ∃ k ∈ ω, ∃ s, Np_d(J,a,b,k) ∧ Row_d(J,k,g,s) ∧
      It_weak_raw_payload_checked_d(ω,J,z,s,o)⟫

end

theorem it_weak_raw_arrow_tag_bad_iff_l (I : kpair_convention_l.Interpretation M)
    {ω J z o D t g : M.Domain} :
    It_weak_raw_arrow_tag_bad_d I ω J z o D t g ↔ ¬ It_weak_raw_arrow_tags_d I ω J z o D t g := by
  constructor
  · rintro ⟨a, ha, b, hb, h, hh, bit, mark, neZero, neOne⟩ tags
    exact (tags a ha b hb bit h hh mark).elim neZero neOne
  · intro failed
    apply Classical.byContradiction
    intro noBad
    apply failed
    intro a ha b hb bit h hh mark
    apply Classical.byContradiction
    intro no
    exact noBad ⟨a, ha, b, hb, h, hh, bit, mark, fun eq => no (Or.inl eq), fun eq => no (Or.inr eq)⟩

variable (Z : M.Models ZF)

theorem it_weak_raw_arrow_mark_iff_l {ω J z g a b k s h : M.Domain}
    (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (key : Np_d (kp_pair_l (ZF.modelsKP Z)) J a b k) (row : Row_d (kp_pair_l (ZF.modelsKP Z)) J k g s) :
    It_weak_raw_arrow_mark_d (kp_pair_l (ZF.modelsKP Z)) ω J z g a b h ↔ Rd_entry_d z h s := by
  constructor
  · rintro ⟨k', _, p, _, key', pos, value⟩
    have eq := np_unique_l (kp_pair_l (ZF.modelsKP Z)) pairing key' key
    subst k'
    exact (row.2 z h).mpr ⟨p, pos, value⟩
  · intro value
    obtain ⟨p, pos, entry⟩ := (row.2 z h).mp value
    exact ⟨k, (np_type_l (kp_pair_l (ZF.modelsKP Z)) pairing key).2.2, p, (np_type_l (kp_pair_l (ZF.modelsKP Z)) pairing pos).2.2, key, pos, entry⟩

/-- 坏标签给出原实数的确切值及其坐标，可在任何坍塌之前验证。 -/
theorem It_weak_raw_arrow_tag_bad_d.coordinate_l {ω J z o D t g : M.Domain}
    (bad : It_weak_raw_arrow_tag_bad_d (kp_pair_l (ZF.modelsKP Z)) ω J z o D t g) :
    ∃ a b h k p, M.mem a D ∧ M.mem b D ∧ M.mem h ω ∧
      It_weak_raw_tree_bit_d (kp_pair_l (ZF.modelsKP Z)) ω t a b ∧ Np_d (kp_pair_l (ZF.modelsKP Z)) J a b k ∧ Np_d (kp_pair_l (ZF.modelsKP Z)) J k z p ∧
      Rd_entry_d p h g ∧ h ≠ z ∧ h ≠ o := by
  obtain ⟨a, ha, b, hb, h, hh, bit, ⟨k, _, p, _, key, pos, value⟩, neZero, neOne⟩ := bad
  exact ⟨a, b, h, k, p, ha, hb, hh, bit, key, pos, value, neZero, neOne⟩

/-- 把树边上通过检查的一号子行读为实际箭头图。 -/
theorem it_weak_raw_edge_of_payload_l {ω J z o D l α t g i j s : M.Domain}
    (hω : M.IsOmega ω) (zero : Num_d 0 z) (one : Num_d 1 o) (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J)
    (inside : ∀ a x, Rc_numbered_member_d (kp_pair_l (ZF.modelsKP Z)) ω l α a x → M.mem a D)
    (checked : It_weak_raw_arrow_payloads_d (kp_pair_l (ZF.modelsKP Z)) ω J z o D t g)
    (edge : It_weak_raw_tree_edge_d (kp_pair_l (ZF.modelsKP Z)) ω l α t i j)
    (declared : It_weak_raw_edge_row_d (kp_pair_l (ZF.modelsKP Z)) ω J l α g i j s) :
    ∃ f, It_weak_raw_edge_map_d (kp_pair_l (ZF.modelsKP Z)) ω J l α g i j f := by
  obtain ⟨a, b, k, z', o', ai, bj, key, row, zero', one', value⟩ := declared
  have ez := num_unique_l Z.1 zero zero'
  have eo := num_unique_l Z.1 one one'
  subst z' o'
  have ab := (it_weak_raw_tree_edge_iff_l Z ai bj).mp edge
  have tag := (it_weak_raw_arrow_mark_iff_l Z pairing key row).mpr value
  obtain ⟨k', _, s', key', row', payload⟩ := checked a (inside a i ai) b (inside b j bj) ab tag
  have sameKey := np_unique_l (kp_pair_l (ZF.modelsKP Z)) pairing key key'
  subst k'
  have sameRow := row_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 row row'
  subst s'
  obtain ⟨r, f, subrow, root⟩ := (it_weak_raw_payload_checked_iff_l Z hω zero pairing).mp payload
  exact ⟨f, s, o, r, ⟨a, b, k, z, o, ai, bj, key, row, zero, one, value⟩, one, subrow, root⟩

end YesMetaZFC.SetTheory.LargeCardinal
