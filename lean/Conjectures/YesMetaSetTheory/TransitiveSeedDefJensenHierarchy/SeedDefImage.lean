import Conjectures.YesMetaSetTheory.TransitiveSeedDefJensenHierarchy.SeedDefHierarchy
import Conjectures.YesMetaSetTheory.TransitiveSeedDefJensenHierarchy.DefStepImage
import YesMetaZFC.Model.SetTheory.TransitiveImage

/-! # 从传递种子起步的 Def 历史在相对 Jensen 模型中 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

section Image
variable (Z : M.Models ZF) (W : N.Models ZF)
variable (e : M.Domain → N.Domain) (inj : Function.Injective e)
variable (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
include inj full

private theorem jrdef_history_image_l {ω S H U : M.Domain}
    (hw : M.IsOmega ω) (rel : M.IsSetRelation ((kp_pair_l (ZF.modelsKP Z))) H)
    (hU : Jrdef_history_d ((kp_pair_l (ZF.modelsKP Z))) ω S H U) : Jrdef_history_d ((kp_pair_l (ZF.modelsKP W))) (e ω) (e S) (e H) (e U) := by
  have mem {x y : M.Domain} : N.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := (full U y).mp hy
    rcases (hU x).mp hx with xs | ⟨b, V, D, row, hD, xd⟩
    · exact .inl (mem.mpr xs)
    · have moved := (image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) W.1 b V H).mp row
      exact .inr ⟨e b, e V, e D, moved, jdef_step_full_image_zf_l Z W e inj full hw hD, mem.mpr xd⟩
  · rintro (ys | ⟨b, V, D, row, hD, yd⟩)
    · obtain ⟨x, xs, rfl⟩ := (full S y).mp ys
      exact mem.mpr ((hU x).mpr (.inl xs))
    · obtain ⟨a, T, at', rfl, rfl⟩ := (image_entries_l e full rel b V).mp row
      obtain ⟨E, hE⟩ := jdef_exists_l Z ω T
      have moved := jdef_step_full_image_zf_l Z W e inj full hw hE
      have eq := jdef_unique_l W moved hD
      obtain ⟨x, xe, rfl⟩ := (full E y).mp (eq.symm ▸ yd)
      exact mem.mpr ((hU x).mpr (.inr ⟨a, T, E, at', hE, xe⟩))

/-- 整份内部历史随满成员嵌入搬运，种子、序数和层取值逐一保持。 -/
theorem jrdef_certificate_image_zf_l {ω S a U F : M.Domain} (hw : M.IsOmega ω)
    (run : M.IsRecursiveSequence ((kp_pair_l (ZF.modelsKP Z))) (Jrdef_history_d ((kp_pair_l (ZF.modelsKP Z))) ω S) F a)
    (last : Jrdef_history_d ((kp_pair_l (ZF.modelsKP Z))) ω S F U) :
    N.IsRecursiveSequence ((kp_pair_l (ZF.modelsKP W))) (Jrdef_history_d ((kp_pair_l (ZF.modelsKP W))) (e ω) (e S)) (e F) (e a) ∧
      Jrdef_history_d ((kp_pair_l (ZF.modelsKP W))) (e ω) (e S) (e F) (e U) := by
  refine ⟨⟨image_sequence_l Z W e inj full run.1, ?_⟩,
    jrdef_history_image_l Z W e inj full hw run.1.2.1.1 last⟩
  intro i ia Y row
  obtain ⟨b, ba, rfl⟩ := (full a i).mp ia
  obtain ⟨c, X, cx, eq, rfl⟩ := (image_entries_l e full run.1.2.1.1 (e b) Y).mp row
  have cb := inj eq
  subst c
  obtain ⟨H, cut, step⟩ := run.2 b ba X cx
  exact ⟨e H, image_restriction_l Z W e inj full run.1.2.1.1 cut,
    jrdef_history_image_l Z W e inj full hw cut.1 step⟩

end Image

/-- 在同一种子的相对 Jensen 并类内取得该 Def 层及一份完整的内部递归证书。 -/
theorem jrdef_value_in_la_l (Z : M.Models ZF) {ω S a U : M.Domain}
    (hw : M.IsOmega ω) (hS : M.TransitiveSet S) (oa : M.IsOrdinal a)
    (hU : Jrdef_value_d (kp_pair_l (ZF.modelsKP Z)) ω S a U) :
    La_d S U ∧ ∃ F, La_d S F ∧
      M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP Z))
        (Jrdef_history_d (kp_pair_l (ZF.modelsKP Z)) ω S) F a ∧
      Jrdef_history_d (kp_pair_l (ZF.modelsKP Z)) ω S F U := by
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l (ZF.modelsKP Z)
  let N := la_model_l S K
  let W : N.Models ZF := la_model_zf_l S Z hS
  let e : N.Domain → M.Domain := Subtype.val
  have inj : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have full : ∀ a y, M.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y := la_full_l S K hS
  let T : N.Domain := ⟨S, la_seed_l S K⟩
  let b : N.Domain := ⟨a, la_ordinal_l S K hS oa⟩
  have ob : N.IsOrdinal b := (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) e inj full).mpr oa
  obtain ⟨ν, hv⟩ := ZF.exists_omega W
  have sameω := KP.kp_omega_image_eq_l (ZF.modelsKP W) (ZF.modelsKP Z) e inj full hv hw
  obtain ⟨V, hV⟩ := jrdef_value_exists_l W ν T ob
  obtain ⟨F, run, last⟩ := hV
  have cert : M.IsRecursiveSequence I (Jrdef_history_d I ω S) (e F) a ∧
      Jrdef_history_d I ω S (e F) (e V) :=
    sameω ▸ jrdef_certificate_image_zf_l W Z e inj full hv run last
  have moved : Jrdef_value_d I ω S a (e V) := ⟨e F, cert.1, cert.2⟩
  have eq := jrdef_value_unique_l Z moved hU
  exact ⟨eq ▸ V.property, e F, F.property, cert.1, eq ▸ cert.2⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
