import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateModel
import YesMetaZFC.SetTheory.InnerModel.Relative.SeedAbsoluteness

/-! # 集合谓词与传递种子的构造类

传递种子取原参数单点集的传递闭包。原参数属于带谓词的并类时，
在该类内部构造种子和相对 Jensen 历史，向外搬运后得到同一个层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

private theorem la_contains_parameter_l (K : M.Models KPi) {A S : M.Domain}
    (tc : Tc_d A S) : Relative.La_d S A :=
  Relative.la_transitive_l S K tc.1 (Relative.la_seed_l S K) tc.2.1

private theorem ja_member_in_transitive_seed_l (Z : M.Models ZF)
    {A S x : M.Domain} (tc : Tc_d A S) (hx : Ja_member_d A x) : Relative.La_d S x := by
  let K := ZF.models_kpi_l Z
  obtain ⟨a, Y, oa, level, xy⟩ := hx
  have hY := Relative.la_predicate_value_l Z tc.1 (la_contains_parameter_l K tc)
    (Relative.la_ordinal_l S K tc.1 oa) level
  exact Relative.la_transitive_l S K tc.1 hY xy

private theorem tc_in_full_image_l {N : Structure.{u}}
    (hE : Extensional M) (K : M.Models KPi) (KN : N.Models KPi)
    (e : N.Domain → M.Domain) (inj : Function.Injective e)
    (full : ∀ t y, M.mem y (e t) ↔ ∃ s, N.mem s t ∧ e s = y)
    {p : N.Domain} {S : M.Domain} (tc : Tc_d (M := M) (e p) S) :
    ∃ T : N.Domain, e T = S := by
  obtain ⟨T, tcT⟩ := KPi.tc_exists_l (M := N) KN p
  have image : Tc_d (M := M) (e p) (e T) :=
    Tc_d.image_l (M := N) (N := M) KN K e inj full tcT
  exact ⟨T, tc_unique_l hE image tc⟩

private theorem relative_layer_in_full_image_l {N : Structure.{u}}
    (K : M.Models KPi) (KN : N.Models KPi)
    (e : N.Domain → M.Domain) (inj : Function.Injective e)
    (full : ∀ t y, M.mem y (e t) ↔ ∃ s, N.mem s t ∧ e s = y)
    {seed index : N.Domain} {Y : M.Domain}
    (level : Relative.Ja_value_d (M := M) (e seed) (e index) Y) :
    ∃ U : N.Domain, e U = Y := by
  obtain ⟨U, hU⟩ := Relative.ja_value_exists_l (M := N) seed KN index
  have image : Relative.Ja_value_d (M := M) (e seed) (e index) (e U) :=
    Relative.ja_value_image_l (M := N) (N := M) (S := seed) (α := index)
      (Y := U) e inj full hU
  exact ⟨U, Relative.ja_value_unique_l (M := M) (e seed) K image level⟩

private theorem la_member_in_predicate_class_l (Z : M.Models ZF)
    {A S x : M.Domain} (tc : Tc_d A S) (parameter : Ja_member_d A A)
    (hx : Relative.La_d S x) : Ja_member_d A x := by
  let K : M.Models KPi := ZF.models_kpi_l Z
  let N : Structure.{u} := ja_model_l Z A
  have KN : N.Models KPi := ZF.models_kpi_l (ja_model_zf_l Z A)
  let e : N.Domain → M.Domain := Subtype.val
  have inj : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have full : ∀ t y, M.mem y (e t) ↔ ∃ s, N.mem s t ∧ e s = y :=
    ja_full_l (M := M) Z A
  let p : N.Domain := ⟨A, parameter⟩
  have tcP : Tc_d (M := M) (e p) S := tc
  obtain ⟨T, sameSeed⟩ :=
    tc_in_full_image_l (M := M) (N := N) Z.1 K KN e inj full (p := p) tcP
  obtain ⟨a, Y, ⟨oa, level⟩, xy⟩ := hx
  let index : N.Domain := ⟨a, ja_member_ordinal_l (M := M) Z A oa⟩
  have levelAtIndex : Relative.Ja_value_d (M := M) S (e index) Y := level
  have levelAtSeed : Relative.Ja_value_d (M := M) (e T) (e index) Y :=
    Eq.mpr (congrArg (fun seed => Relative.Ja_value_d (M := M) seed (e index) Y) sameSeed)
      levelAtIndex
  obtain ⟨U, sameLevel⟩ :=
    relative_layer_in_full_image_l (M := M) (N := N) K KN e inj full
      (seed := T) (index := index) levelAtSeed
  have memberU : Ja_member_d (M := M) A (e U) := U.property
  have memberY : Ja_member_d (M := M) A Y :=
    Eq.mp (congrArg (Ja_member_d (M := M) A) sameLevel) memberU
  exact memberY.transitive_l Z xy

/-- 两种并类相同的充要条件是原参数属于集合谓词生成的并类。 -/
theorem la_eq_ja_iff_contains_parameter_l (Z : M.Models ZF) {A S : M.Domain}
    (tc : Tc_d A S) :
    (∀ x, Relative.La_d S x ↔ Ja_member_d A x) ↔ Ja_member_d A A := by
  constructor
  · intro same
    exact (same A).mp (la_contains_parameter_l (ZF.models_kpi_l Z) tc)
  · intro parameter x
    exact ⟨la_member_in_predicate_class_l Z tc parameter,
      ja_member_in_transitive_seed_l Z tc⟩

private theorem ja_ordinal_bounded_parameter_l (Z : M.Models ZF) {A a : M.Domain}
    (oa : M.IsOrdinal a) (subset : M.MemberSubset A a) : Ja_member_d A A := by
  have ordinalMember : Ja_member_d (M := M) A a := ja_member_ordinal_l (M := M) Z A oa
  obtain ⟨b, Y, ob, level, aY⟩ := ordinalMember
  have cut : Ra_cut_d (M := M) A a A :=
    ⟨fun y ay => ⟨subset y ay, ay⟩, fun _ _ ay => ay⟩
  have closed : Ra_closed_d (M := M) A Y :=
    ja_value_closed_l (M := M) (ZF.models_kpi_l Z) ob level
  have aCutInY : M.mem A Y := closed.2 a aY A cut
  exact ⟨b, Y, ob, level, aCutInY⟩

/-- 序数子集是谓词在该序数上的迹，因而可同时作谓词和种子参数。 -/
theorem la_iff_ja_of_ordinal_bound_l (Z : M.Models ZF) {A S a : M.Domain}
    (tc : Tc_d A S) (oa : M.IsOrdinal a) (subset : M.MemberSubset A a) (x : M.Domain) :
    Relative.La_d S x ↔ Ja_member_d A x := by
  have parameter : Ja_member_d (M := M) A A :=
    ja_ordinal_bounded_parameter_l (M := M) Z oa subset
  have same : ∀ y, Relative.La_d S y ↔ Ja_member_d A y :=
    (la_eq_ja_iff_contains_parameter_l (M := M) Z tc).mpr parameter
  exact same x

end YesMetaZFC.SetTheory.InnerModel
