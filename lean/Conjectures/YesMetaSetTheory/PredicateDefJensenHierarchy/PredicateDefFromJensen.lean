import Conjectures.YesMetaSetTheory.PredicateDefJensenHierarchy.PredicateDefKPi
import Conjectures.YesMetaSetTheory.PredicateDefJensenHierarchy.PredicateDefInJensen
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight

/-! # Jensen 层与实际带谓词 Def 并类的识别 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {n : Nat} (P : UnarySchema n) (ρ : Env M n)

section Reduct
variable {ω : M.Domain} (hw : M.IsOmega ω)

include hw in
private theoremₛ jpdef_jensen_image_l {a T : M.Domain}
    (oa : M.IsOrdinal a) (hT : Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω T) :
    ∃ Y, Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω Y ∧ Ja_value_d T a Y := by
  let S := jpdef_reduct_l Z P ρ hw
  have K : S.Models KPi := jpdef_reduct_kpi_l Z P ρ hw
  let i : S.Domain := ⟨a, jpdef_member_ordinal_zf_l Z P ρ hw oa⟩
  let A : S.Domain := ⟨T, hT⟩
  let e : S.Domain → M.Domain := Subtype.val
  have inj : Function.Injective e := fun _ _ h => Subtype.ext h
  have full : ∀ t y, M.mem y (e t) ↔ ∃ x, S.mem x t ∧ e x = y :=
    jpdef_reduct_full_l Z P ρ hw
  obtain ⟨Y, hY⟩ := ja_value_exists_l (M := S) K A i
  have image : Ja_value_d (M := M) (e A) (e i) (e Y) :=
    Ja_value_d.image_l (M := S) (N := M) e inj full hY
  exact ⟨e Y, Y.property, image⟩

include hw in
private theoremₛ jpdef_jensen_trace_l {a : M.Domain} (oa : M.IsOrdinal a) :
    ∃ T, Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω T ∧
      ∀ Y, Ja_value_d T a Y → Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω Y → Jp_value_d P ρ a Y := by
  let k := ZF.modelsKP Z
  obtain ⟨δ, prod, _⟩ := ZF.ordinalMultiplication_existsUnique Z ((kp_pair_l (ZF.modelsKP Z))) ω oa
  have od := ZF.ordinalMultiplication_isOrdinal Z ((kp_pair_l (ZF.modelsKP Z))) (hw.isOrdinal k) oa prod
  obtain ⟨B, hB⟩ := ZF.v_exists_l ((kp_pair_l (ZF.modelsKP Z))) Z od
  obtain_dep ⟨r, V, U, rank, lim, bv, _, hU, cut, _⟩ :=
    jpdef_rank_cut_zf_l Z P ρ hw [] B (Fin.elim0 : Fin 0 → M.Domain)
  obtain ⟨T, hT, trace⟩ := jpdef_layer_trace_zf_l Z P ρ hw lim.1 hU
  refine ⟨T, hT, fun Y level member => ⟨T, level, ?_⟩⟩
  have sub : M.MemberSubset Y B :=
    (ja_rank_bound_l Z (ω := ω) (A := T) (a := a) (δ := δ) (X := Y) (V := B)
      hw oa prod level hB).1
  intro x hx
  have xv : M.mem x V := v_transitive_l ((kp_pair_l (ZF.modelsKP Z))) rank B bv x (sub x hx)
  have xm : Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω x := jpdef_member_trans_zf_l Z P ρ hw member hx
  have xu : M.mem x U := (cut x).mpr ⟨xv, xm⟩
  exact (trace x).trans (and_iff_right xu)

include hw in
/-- 在足够高的 Def 秩切片内取谓词迹，再在 Def 并类中构造 Jensen 历史。
    满成员嵌入把该历史搬回背景，秩界使所得 Jensen 层读到同一谓词。 -/
theoremₛ jpdef_contains_jensen_layer_zf_l {a X : M.Domain}
    (oa : M.IsOrdinal a) (level : Jp_value_d P ρ a X) :
    Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω X := by
  obtain ⟨T, hT, read⟩ := jpdef_jensen_trace_l Z P ρ hw oa
  obtain ⟨Y, hY, bySet⟩ := jpdef_jensen_image_l Z P ρ hw oa hT
  have same : Y = X := jp_value_unique_l (ZF.models_kpi_l Z) oa (read Y bySet hY) level
  exact Eq.mp (congrArg (Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω) same) hY

end Reduct

theoremₛ jpdef_contains_jensen_layer_l (_wf : WellFounded M.mem) {ω : M.Domain} (hw : M.IsOmega ω)
    {a X : M.Domain} (oa : M.IsOrdinal a) (level : Jp_value_d P ρ a X) : Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω X :=
  jpdef_contains_jensen_layer_zf_l Z P ρ hw oa level

section Reduct
variable {ω : M.Domain} (hw : M.IsOmega ω)

include hw in
/-- 对任意 ZF 背景，Def 并类与同一谓词的 Jensen 并类逐元素一致。 -/
theoremₛ jpdef_member_iff_lp_zf_l (x : M.Domain) :
    Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω x ↔ Lp_d P ρ x := by
  constructor
  · rintro ⟨a, U, oa, hU, xu⟩
    exact jpdef_member_in_lp_zf_l Z P ρ hw oa hU xu
  · rintro ⟨a, U, oa, hU, xu⟩
    exact jpdef_member_trans_zf_l Z P ρ hw (jpdef_contains_jensen_layer_zf_l Z P ρ hw oa hU) xu

include hw in
/-- 以集合隶属作为谓词时，Def 并类等于相对 Jensen 并类。 -/
theoremₛ jpdef_member_iff_ja_zf_l (A x : M.Domain) :
    Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) lp_set_membership_schema (lp_set_membership_env_l A) ω x ↔ Ja_member_d A x :=
  (jpdef_member_iff_lp_zf_l Z lp_set_membership_schema (lp_set_membership_env_l A) hw x).trans
    (lp_set_membership_iff_l (ZF.models_kpi_l Z) A x)

private theorem jpdef_rc_congr_l {F G : M.Domain → Prop} (eq : F = G)
    (ordF : ∀ a, M.IsOrdinal a → F a) (ordG : ∀ a, M.IsOrdinal a → G a) :
    rc_model_l Z F ordF = rc_model_l Z G ordG := by
  subst G
  rfl

/-- 两种呈现给出同一纯隶属结构。 -/
theoremₛ jpdef_reduct_eq_lp_l : jpdef_reduct_l Z P ρ hw = lp_model_l Z P ρ := by
  unfold jpdef_reduct_l lp_model_l
  exact jpdef_rc_congr_l Z (funext fun x => propext (jpdef_member_iff_lp_zf_l Z P ρ hw x)) _ _

/-- 实际带谓词 Def 并类满足纯隶属 ZF。 -/
theoremₛ jpdef_reduct_zf_l : (jpdef_reduct_l Z P ρ hw).Models ZF :=
  (jpdef_reduct_eq_lp_l Z P ρ hw).symm ▸ lp_model_zf_l Z (φ := P) (ρ := ρ)

end Reduct

theoremₛ jpdef_member_iff_lp_l (_wf : WellFounded M.mem) {ω : M.Domain}
    (hw : M.IsOmega ω) (x : M.Domain) :
    Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω x ↔ Lp_d P ρ x :=
  jpdef_member_iff_lp_zf_l Z P ρ hw x

theoremₛ jpdef_member_iff_ja_l (_wf : WellFounded M.mem) {ω : M.Domain}
    (hw : M.IsOmega ω) (A x : M.Domain) :
    Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) lp_set_membership_schema (lp_set_membership_env_l A) ω x ↔ Ja_member_d A x :=
  jpdef_member_iff_ja_zf_l Z hw A x

variable (wf : WellFounded M.mem) {ω : M.Domain} (hw : M.IsOmega ω)

theoremₛ jpdef_model_eq_lp_l : ((jpdef_model_l Z P ρ wf hw)) = lp_model_l Z P ρ :=
  jpdef_reduct_eq_lp_l Z P ρ hw

theoremₛ jpdef_model_zf_l : ((jpdef_model_l Z P ρ wf hw)).Models ZF :=
  jpdef_reduct_zf_l Z P ρ hw

end YesMetaZFC.SetTheory.InnerModel
