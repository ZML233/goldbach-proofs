import Conjectures.YesMetaSetTheory.SupportedCollapseCommonCut
import YesMetaZFC.SetTheory.Collapse.NumericReference

/-! # 共同切片的逆坍缩与支撑图输运

Neeman 4.5.3 的逆坍缩一致性用于 Diagram 16 的交换图。共同切片上的
逆图是两个完整逆图的同一限制。迭代映射限制到支撑壳后沿坍缩图输运，
并把原图在共同迹上的固定点送到共同坍缩切片。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

/-- 两个逆坍缩共享定义在共同传递像上的同一实际限制图。 -/
theoremₛ Mc_iso_d.common_inverse_l (K : M.Models KPi) {H H' B B' F F' T : M.Domain}
    (left : Mc_iso_d H B F) (right : Mc_iso_d H' B' F')
    (hB : M.TransitiveSet B) (hB' : M.TransitiveSet B') (hT : M.TransitiveSet T)
    (agree : ∀ x, M.mem x T → (M.mem x H ↔ M.mem x H')) :
    let I := kp_pair_l (KPi.models_iff_l.mp K).1
    ∃ A C P P' U, (∀ x, M.mem x A ↔ M.mem x H ∧ M.mem x T) ∧
      M.TransitiveSet C ∧ M.MemberSubset C B ∧ M.MemberSubset C B' ∧
      Fn0_d B H P ∧ Fn0_d B' H' P' ∧ Fn0_d C A U ∧
      (∀ y x, Rd_entry_d y x P ↔ Rd_entry_d x y F) ∧
      (∀ y x, Rd_entry_d y x P' ↔ Rd_entry_d x y F') ∧
      M.IsRestrictionOf I U P C ∧ M.IsRestrictionOf I U P' C := by
  let k := (KPi.models_iff_l.mp K).1
  obtain ⟨A, C, G, trace, trans, cut, sub, sub', read_left, read_right⟩ :=
    left.common_cut_l K right hB hB' hT agree
  obtain ⟨P, fnP, readP⟩ := fn0_inverse_l k left.function left.injective left.onto
  obtain ⟨P', fnP', readP'⟩ := fn0_inverse_l k right.function right.injective right.onto
  obtain ⟨U, fnU, readU⟩ := fn0_inverse_l k cut.function cut.injective cut.onto
  have restrict_inverse {X Y J V : M.Domain} (iso : Mc_iso_d X Y J)
      (readJ : ∀ x y, Rd_entry_d x y G ↔ M.mem x T ∧ Rd_entry_d x y J)
      (invJ : ∀ y x, Rd_entry_d y x V ↔ Rd_entry_d x y J) :
      M.IsRestrictionOf (kp_pair_l k) U V C := by
    refine ⟨(fn0_function_l k fnU).1.1, fun y x => ?_⟩
    change Rd_entry_d y x U ↔ M.mem y C ∧ Rd_entry_d y x V
    constructor
    · intro h
      exact ⟨(fnU.bound_l h).1, (invJ y x).mpr ((readJ x y).mp ((readU y x).mp h)).2⟩
    · rintro ⟨hy, hx⟩
      obtain ⟨z, hz⟩ := cut.onto y hy
      have zx := iso.injective z x y ((readJ z y).mp hz).2 ((invJ y x).mp hx)
      exact (readU y x).mpr (zx ▸ hz)
  exact ⟨A, C, P, P', U, trace, trans, sub, sub', fnP, fnP', fnU, readP, readP',
    restrict_inverse left read_left readP, restrict_inverse right read_right readP'⟩

/-- 限制迭代图到源壳并沿两边的坍缩图输运。逐点方程给出交换性。
迭代图固定共同迹时，输运所得单射固定共同传递像的全部成员。 -/
theoremₛ Mc_iso_d.transport_common_cut_l (K : M.Models KPi)
    {H H' B B' F F' T X Y j : M.Domain}
    (left : Mc_iso_d H B F) (right : Mc_iso_d H' B' F')
    (hB : M.TransitiveSet B) (hB' : M.TransitiveSet B') (hT : M.TransitiveSet T)
    (agree : ∀ x, M.mem x T → (M.mem x H ↔ M.mem x H'))
    (iter : M.IsSetInjectionFromTo (kp_pair_l (KPi.models_iff_l.mp K).1) j X Y)
    (hHX : M.MemberSubset H X)
    (closed : ∀ a b, M.mem a H → Rd_entry_d a b j → M.mem b H') :
    let I := kp_pair_l (KPi.models_iff_l.mp K).1
    ∃ C q, M.TransitiveSet C ∧ M.MemberSubset C B ∧ M.MemberSubset C B' ∧
      M.IsSetInjectionFromTo I q B B' ∧
      (∀ x z, Rd_entry_d x z q ↔
        ∃ a b, Rd_entry_d a x F ∧ Rd_entry_d a b j ∧ Rd_entry_d b z F') ∧
      ((∀ a, M.mem a H → M.mem a T → Rd_entry_d a a j) →
        ∀ x, M.mem x C → Rd_entry_d x x q) := by
  let k := (KPi.models_iff_l.mp K).1
  obtain ⟨A, C, P, P', U, trace, trans, sub, sub', fnP, _, fnU, readP, readP', restP, restP'⟩ :=
    left.common_inverse_l K right hB hB' hT agree
  obtain ⟨g, res⟩ := res0_exists_l k j H Y
  have rest := res0_restriction_l k (fn0_of_function_l k iter.1) res
  have fng := (fn0_of_function_l k (rest.isSetFunctionFromTo iter.1 hHX)).retarget_l
    (fun a b ab => closed a b ((rest.2 a b).mp ab).1 ((rest.2 a b).mp ab).2)
  obtain ⟨p, compP⟩ := cp0_exists_l k fnP fng
  obtain ⟨q, compQ⟩ := cp0_exists_l k compP.1 right.function
  have route x z : Rd_entry_d x z q ↔
      ∃ a b, Rd_entry_d a x F ∧ Rd_entry_d a b j ∧ Rd_entry_d b z F' := by
    refine (compQ.entry_l compP.1 right.function).trans ⟨?_, ?_⟩
    · rintro ⟨b, xb, bz⟩
      obtain ⟨a, xa, ab⟩ := (compP.entry_l fnP fng).mp xb
      exact ⟨a, b, (readP x a).mp xa, ((rest.2 a b).mp ab).2, bz⟩
    · rintro ⟨a, b, ax, ab, bz⟩
      have ab' := (rest.2 a b).mpr ⟨(left.function.bound_l ax).1, ab⟩
      exact ⟨b, (compP.entry_l fnP fng).mpr ⟨a, (readP x a).mpr ax, ab'⟩, bz⟩
  refine ⟨C, q, trans, sub, sub', ⟨fn0_function_l k compQ.1, ?_⟩, route, ?_⟩
  · intro x x' z xz x'z
    obtain ⟨a, b, ax, ab, bz⟩ := (route x z).mp xz
    obtain ⟨a', b', ax', ab', bz'⟩ := (route x' z).mp x'z
    have hb := right.injective b b' z bz bz'
    have ha := iter.2 a a' b' (hb ▸ ab) ab'
    exact (fn0_function_l k left.function).1.2 a' x x' (ha ▸ ax) ax'
  · intro fix x hx
    obtain ⟨a, ha, xa⟩ := fnU.2.1 x hx
    have ax := (readP x a).mp ((restP.2 x a).mp xa).2
    have ax' := (readP' x a).mp ((restP'.2 x a).mp xa).2
    obtain ⟨aH, aT⟩ := (trace a).mp ha
    exact (route x x).mpr ⟨a, a, ax, fix a aH aT, ax'⟩

end YesMetaZFC.SetTheory
