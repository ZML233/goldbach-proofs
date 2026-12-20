import Conjectures.YesMetaSetTheory.TransitiveSeedDefJensenHierarchy.SeedDefKP
import Conjectures.YesMetaSetTheory.TransitiveSeedDefJensenHierarchy.SeedDefImage

/-! # 传递种子的 Def 并类与相对 Jensen 并类一致 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {ω S : M.Domain} (hw : M.IsOmega ω) (hS : M.TransitiveSet S)

private theorem jrdef_jensen_image_eq_l {D : Structure.{u}}
    (kD : D.Models KPi) (e : D.Domain → M.Domain) (inj : Function.Injective e)
    (full : ∀ x y, M.mem y (e x) ↔ ∃ z, D.mem z x ∧ e z = y)
    {t a : D.Domain} (kM : M.Models KPi) {Y : M.Domain}
    (hY : Ja_value_d (M := M) (e t) (e a) Y) : ∃ U : D.Domain, e U = Y := by
  obtain ⟨U, hU⟩ := ja_value_exists_l (M := D) t kD a
  have image : Ja_value_d (M := M) (e t) (e a) (e U) :=
    ja_value_image_l (M := D) (N := M) (S := t) (α := a) (Y := U) e inj full hU
  exact ⟨U, ja_value_unique_l (M := M) (e t) kM image hY⟩

include hw hS in
/-- 由并类的 KPi 在其中构造同一种子的实际 Jensen 层，并将原历史搬回背景。 -/
theorem jrdef_contains_jensen_layer_l {a Y : M.Domain}
    (oa : M.IsOrdinal a) (hY : Ja_value_d S a Y) :
    Jrdef_member_d ((kp_pair_l (ZF.modelsKP Z))) ω S Y := by
  let D : Structure.{u} := jrdef_model_l Z hw hS
  have kD : D.Models KPi := jrdef_model_kpi_l Z hw hS
  let t : D.Domain := ⟨S, jrdef_member_seed_l Z hw hS⟩
  let b : D.Domain := ⟨a, jrdef_member_ordinal_l Z hw hS oa⟩
  let e : D.Domain → M.Domain := Subtype.val
  have inj : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have full : ∀ x y, M.mem y (e x) ↔ ∃ z, D.mem z x ∧ e z = y :=
    jrdef_model_full_l Z hw hS
  have target : Ja_value_d (M := M) (e t) (e b) Y := hY
  obtain ⟨U, same⟩ := jrdef_jensen_image_eq_l (M := M) (D := D) kD e inj full
    (t := t) (a := b) (ZF.models_kpi_l Z) target
  have inDef : Jrdef_member_d ((kp_pair_l (ZF.modelsKP Z))) ω S (e U) := U.property
  exact Eq.mp (congrArg (Jrdef_member_d ((kp_pair_l (ZF.modelsKP Z))) ω S) same) inDef

include hw hS in
/-- 任意 ZF 背景中，同一传递种子的实际 Def 并类和 Jensen 并类逐元素一致。 -/
theorem jrdef_member_iff_la_l (x : M.Domain) :
    Jrdef_member_d ((kp_pair_l (ZF.modelsKP Z))) ω S x ↔ La_d S x := by
  constructor
  · rintro ⟨a, U, oa, hU, hx⟩
    exact la_transitive_l S (ZF.models_kpi_l Z) hS (jrdef_value_in_la_l Z hw hS oa hU).1 hx
  · rintro ⟨a, U, ⟨oa, hU⟩, hx⟩
    exact jrdef_member_trans_l Z hw hS (jrdef_contains_jensen_layer_l Z hw hS oa hU) hx

private theorem rc_relative_model_l {P : M.Domain → Prop}
    (eq : P = La_d S) (ord : ∀ a, M.IsOrdinal a → P a) :
    rc_model_l Z P ord = la_model_l S (ZF.models_kpi_l Z) := by
  subst P
  rfl

theorem jrdef_model_eq_la_l : ((jrdef_model_l Z hw hS)) = la_model_l S (ZF.models_kpi_l Z) := by
  unfold jrdef_model_l
  exact rc_relative_model_l Z (funext fun x => propext (jrdef_member_iff_la_l Z hw hS x)) _

theorem jrdef_model_zf_l : ((jrdef_model_l Z hw hS)).Models ZF :=
  (jrdef_model_eq_la_l Z hw hS).symm ▸ la_model_zf_l S Z hS

end YesMetaZFC.SetTheory.InnerModel.Relative
