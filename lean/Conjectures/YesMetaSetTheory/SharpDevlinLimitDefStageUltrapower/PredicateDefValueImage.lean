import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefHierarchyLaws
import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefImage
import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefInternalImage

/-! # 带谓词 Def 层沿满成员嵌入的绝对性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (Z : M.Models ZF) (W : N.Models ZF)
variable (e : M.Domain → N.Domain) (inj : Function.Injective e)
variable (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
variable {n m : Nat} (P : UnarySchema n) (ρ : Env M n) (Q : UnarySchema m) (σ : Env N m)
variable (marks : ∀ x, P.denote ρ x ↔ Q.denote σ (e x))
include inj full marks

private theoremₛ jpdef_next_image_zf_l {ω U D : M.Domain} (hw : M.IsOmega ω)
    (hD : Jpdef_next_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω U D) : Jpdef_next_d ((kp_pair_l (ZF.modelsKP W))) Q σ (e ω) (e U) (e D) := by
  obtain_dep ⟨T, trace, step⟩ := hD
  have mark : M.MemberSubset T U := fun x hx => ((trace x).mp hx).1
  refine ⟨e T, ?_, jpdef_step_full_image_zf_l Z W e inj full hw mark step⟩
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := (full T y).mp hy
    obtain ⟨xu, xp⟩ := (trace x).mp hx
    exact ⟨(image_member_l e inj full).mpr xu, (marks x).mp xp⟩
  · rintro ⟨yu, yq⟩
    obtain ⟨x, xu, rfl⟩ := (full U y).mp yu
    exact (image_member_l e inj full).mpr ((trace x).mpr ⟨xu, (marks x).mpr yq⟩)

include W in
private theoremₛ jpdef_history_image_zf_l {ω H Y : M.Domain} (hw : M.IsOmega ω)
    (rel : M.IsSetRelation ((kp_pair_l (ZF.modelsKP Z))) H)
    (hY : (jpdef_history_s (𝒞 := kpair_convention_l) P).denote (ρ.push ω) H Y) :
    (jpdef_history_s (𝒞 := kpair_convention_l) Q).denote (σ.push (e ω)) (e H) (e Y) := by
  have read := (jpdef_history_schema_l ((kp_pair_l (ZF.modelsKP Z))) P Z.1 ρ ω H Y).mp hY
  apply (jpdef_history_schema_l ((kp_pair_l (ZF.modelsKP W))) Q W.1 σ (e ω) (e H) (e Y)).mpr
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := (full Y y).mp hy
    obtain ⟨i, U, D, row, next, xD⟩ := (read x).mp hx
    exact ⟨e i, e U, e D, (image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) W.1 i U H).mp row,
      jpdef_next_image_zf_l Z W e inj full P ρ Q σ marks hw next, (image_member_l e inj full).mpr xD⟩
  · rintro ⟨i, U, D, row, next, yD⟩
    obtain ⟨b, V, r, rfl, rfl⟩ := (image_entries_l e full rel i U).mp row
    obtain ⟨E, hE⟩ := jpdef_next_exists_l Z P ρ ω V
    have moved := jpdef_next_image_zf_l Z W e inj full P ρ Q σ marks hw hE
    have eq := jpdef_next_unique_l W Q σ moved next
    obtain ⟨x, xE, rfl⟩ := (full E y).mp (eq.symm ▸ yD)
    exact (image_member_l e inj full).mpr ((read x).mpr ⟨b, V, E, r, hE, xE⟩)

/-- 整份 Def 递归证书沿同一满成员嵌入搬运。 -/
theoremₛ jpdef_value_image_zf_l {ω a U : M.Domain} (hw : M.IsOmega ω)
    (hU : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a U) : Jpdef_value_d ((kp_pair_l (ZF.modelsKP W))) Q σ (e ω) (e a) (e U) := by
  obtain ⟨F, run, last⟩ := hU
  refine ⟨e F, ⟨image_sequence_l Z W e inj full run.1, ?_⟩,
    jpdef_history_image_zf_l Z W e inj full P ρ Q σ marks hw run.1.2.1.1 last⟩
  intro i ia Y iy
  obtain ⟨b, ba, rfl⟩ := (full a i).mp ia
  obtain ⟨c, X, cx, eq, rfl⟩ := (image_entries_l e full run.1.2.1.1 (e b) Y).mp iy
  have cb := inj eq
  subst c
  obtain ⟨H, cut, value⟩ := run.2 b ba X cx
  exact ⟨e H, image_restriction_l Z W e inj full run.1.2.1.1 cut,
    jpdef_history_image_zf_l Z W e inj full P ρ Q σ marks hw cut.1 value⟩

theoremₛ jpdef_value_image_eq_l (_wf : WellFounded M.mem) (_wt : WellFounded N.mem)
    {ω a U : M.Domain} {V : N.Domain} (hw : M.IsOmega ω) (_oa : M.IsOrdinal a)
    (hU : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a U) (hV : Jpdef_value_d ((kp_pair_l (ZF.modelsKP W))) Q σ (e ω) (e a) V) :
    e U = V :=
  jpdef_value_unique_l W Q σ (jpdef_value_image_zf_l Z W e inj full P ρ Q σ marks hw hU) hV

end YesMetaZFC.SetTheory.InnerModel
