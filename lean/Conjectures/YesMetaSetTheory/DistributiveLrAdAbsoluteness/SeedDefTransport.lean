import Conjectures.YesMetaSetTheory.TransitiveSeedDefJensenHierarchy.SeedDefComparison
import YesMetaZFC.Model.Forcing.Ground.Collapse

/-! # 相对 Def 层和并类沿满成员嵌入的绝对性 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Model.Forcing.Internal

universe u v

variable {M : Structure.{u}} {N : Structure.{v}}
variable (Z : M.Models ZF) (W : N.Models ZF)
variable (e : M.Domain → N.Domain) (inj : Function.Injective e)
variable (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)

include inj full

private theorem jrdef_value_image_l {ω S a U : M.Domain} (hw : M.IsOmega ω)
    (h : Jrdef_value_d (kp_pair_l (ZF.modelsKP Z)) ω S a U) : Jrdef_value_d (kp_pair_l (ZF.modelsKP W)) (e ω) (e S) (e a) (e U) := by
  obtain ⟨F, run, last⟩ := h
  obtain ⟨run', last'⟩ := jrdef_certificate_image_zf_l Z W e inj full hw run last
  exact ⟨e F, run', last'⟩

/-- 给定真实源序数，源 Def 层的值恰好映到目标在像序数处的值。 -/
theorem jrdef_value_image_iff_l {ω S a U : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) :
    Jrdef_value_d (kp_pair_l (ZF.modelsKP Z)) ω S a U ↔ Jrdef_value_d (kp_pair_l (ZF.modelsKP W)) (e ω) (e S) (e a) (e U) := by
  refine ⟨jrdef_value_image_l Z W e inj full hw, ?_⟩
  intro h
  obtain ⟨V, hV⟩ := jrdef_value_exists_l Z ω S oa
  have eq : e V = e U :=
    jrdef_value_unique_l W (jrdef_value_image_l Z W e inj full hw hV) h
  have same : V = U := inj eq
  exact same ▸ hV

/-- 目标序数都有原像时，每个目标 Def 对象都来自原种子的 Def 层。 -/
theorem jrdef_member_image_l {ω S : M.Domain} (hw : M.IsOmega ω)
    (ordinals : ∀ b, N.IsOrdinal b → ∃ a, M.IsOrdinal a ∧ e a = b)
    (y : N.Domain) :
    Jrdef_member_d (kp_pair_l (ZF.modelsKP W)) (e ω) (e S) y ↔ ∃ x, Jrdef_member_d (kp_pair_l (ZF.modelsKP Z)) ω S x ∧ e x = y := by
  have ord {a : M.Domain} : M.IsOrdinal a ↔ N.IsOrdinal (e a) :=
    image_ordinal_kp_iff_l e inj full (ZF.modelsKP Z) (ZF.modelsKP W)
  constructor
  · rintro ⟨b, V, ob, hV, hy⟩
    obtain ⟨a, oa, rfl⟩ := ordinals b ob
    obtain ⟨U, hU⟩ := jrdef_value_exists_l Z ω S oa
    have eq : e U = V :=
      jrdef_value_unique_l W ((jrdef_value_image_iff_l Z W e inj full hw oa).mp hU) hV
    obtain ⟨x, hx, ex⟩ := (full U y).mp (eq.symm ▸ hy)
    exact ⟨x, ⟨a, U, oa, hU, hx⟩, ex⟩
  · rintro ⟨x, ⟨a, U, oa, hU, hx⟩, rfl⟩
    exact ⟨e a, e U, ord.mp oa, (jrdef_value_image_iff_l Z W e inj full hw oa).mp hU,
      (full U (e x)).mpr ⟨x, hx, rfl⟩⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
