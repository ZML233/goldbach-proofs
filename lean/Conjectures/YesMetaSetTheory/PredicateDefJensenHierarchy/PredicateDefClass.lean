import Conjectures.YesMetaSetTheory.PredicateDefJensenHierarchy.PredicateDefOrdinals
import YesMetaZFC.Model.SetTheory.ProjectBounded

/-! # 带谓词 Def 并类的传递结构及其谓词迹 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {n : Nat} (P : UnarySchema n) (ρ : Env M n)

theoremₛ jpdef_member_trans_zf_l {ω a b : M.Domain}
    (hw : M.IsOmega ω) (ha : Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a) (hb : M.mem b a) :
    Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω b := by
  obtain_dep ⟨c, U, oc, hU, au⟩ := ha
  exact ⟨c, U, oc, hU, jpdef_value_trans_induction_l Z P ρ hw hU a au b hb⟩

theoremₛ jpdef_member_trans_l (_wf : WellFounded M.mem) {ω a b : M.Domain}
    (hw : M.IsOmega ω) (ha : Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a) (hb : M.mem b a) :
    Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω b :=
  jpdef_member_trans_zf_l Z P ρ hw ha hb

private theoremₛ jpdef_layer_carrier_and_trace_l {ω a U : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (hU : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a U) :
    Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω U ∧ ∃ T, Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω T ∧
      ∀ x, M.mem x T ↔ M.mem x U ∧ P.denote ρ x := by
  obtain_dep ⟨b, ob, succ⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oa
  obtain ⟨V, hV⟩ := jpdef_value_exists_l Z P ρ ω ob
  obtain_dep ⟨uV, T, tV, trace⟩ := jpdef_successor_trace_zf_l Z P ρ hw succ hU hV
  exact ⟨⟨b, V, ob, hV, uV⟩, T, ⟨b, V, ob, hV, tV⟩, trace⟩

/-- 载体本身在紧邻的 Def 后继中出现。 -/
theoremₛ jpdef_layer_member_zf_l {ω a U : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (hU : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a U) :
    Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω U :=
  (jpdef_layer_carrier_and_trace_l Z P ρ hw oa hU).1

theoremₛ jpdef_layer_member_l (_wf : WellFounded M.mem) {ω a U : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (hU : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a U) :
    Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω U :=
  jpdef_layer_member_zf_l Z P ρ hw oa hU

/-- 实际 Def 层的完整谓词迹属于同一 Def 并类。 -/
theoremₛ jpdef_layer_trace_zf_l {ω a U : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (hU : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a U) :
    ∃ T, Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω T ∧
      ∀ x, M.mem x T ↔ M.mem x U ∧ P.denote ρ x :=
  (jpdef_layer_carrier_and_trace_l Z P ρ hw oa hU).2

theoremₛ jpdef_layer_trace_l (_wf : WellFounded M.mem) {ω a U : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (hU : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a U) :
    ∃ T, Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω T ∧
      ∀ x, M.mem x T ↔ M.mem x U ∧ P.denote ρ x :=
  jpdef_layer_trace_zf_l Z P ρ hw oa hU

/-- 带谓词 Def 并类以背景隶属的限制为其隶属。 -/
def jpdef_reduct_l {ω : M.Domain} (hw : M.IsOmega ω) : Structure.{u} :=
  rc_model_l Z (Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω) (fun _ => jpdef_member_ordinal_zf_l Z P ρ hw)

def jpdef_model_l (_wf : WellFounded M.mem) {ω : M.Domain} (hw : M.IsOmega ω) : Structure.{u} :=
  jpdef_reduct_l Z P ρ hw

section Reduct
variable {ω : M.Domain} (hw : M.IsOmega ω)

theoremₛ jpdef_reduct_full_l (x : ((jpdef_reduct_l Z P ρ hw)).Domain) (y : M.Domain) :
    M.mem y x.val ↔ ∃ t : ((jpdef_reduct_l Z P ρ hw)).Domain, ((jpdef_reduct_l Z P ρ hw)).mem t x ∧ t.val = y :=
  ⟨fun hx => ⟨⟨y, jpdef_member_trans_zf_l Z P ρ hw x.property hx⟩, hx, rfl⟩,
    fun ⟨_, hx, eq⟩ => eq ▸ hx⟩

theoremₛ jpdef_reduct_ext_l : Extensional ((jpdef_reduct_l Z P ρ hw)) := by
  refine ⟨fun a b same => Subtype.ext (Z.1.eq_of_same_members a.val b.val fun x => ?_)⟩
  constructor
  · intro xa
    let p : ((jpdef_reduct_l Z P ρ hw)).Domain := ⟨x, jpdef_member_trans_zf_l Z P ρ hw a.property xa⟩
    exact (same p).mp xa
  · intro xb
    let p : ((jpdef_reduct_l Z P ρ hw)).Domain := ⟨x, jpdef_member_trans_zf_l Z P ρ hw b.property xb⟩
    exact (same p).mpr xb

theoremₛ jpdef_reduct_delta_l {d} {f : Formula 1 d} (df : f.IsDelta0) (η : Env ((jpdef_reduct_l Z P ρ hw)) d) :
    Formula.satisfies η f ↔ Formula.satisfies (image_env_l (N := M) Subtype.val η) f :=
  delta0_image_l (M := (jpdef_reduct_l Z P ρ hw)) (N := M) Subtype.val (fun _ _ h => Subtype.ext h)
    (jpdef_reduct_full_l Z P ρ hw) df η

end Reduct

section Model
variable (wf : WellFounded M.mem) {ω : M.Domain} (hw : M.IsOmega ω)

theoremₛ jpdef_model_full_l (x : ((jpdef_model_l Z P ρ wf hw)).Domain) (y : M.Domain) :
    M.mem y x.val ↔ ∃ t : ((jpdef_model_l Z P ρ wf hw)).Domain, ((jpdef_model_l Z P ρ wf hw)).mem t x ∧ t.val = y :=
  jpdef_reduct_full_l Z P ρ hw x y

theoremₛ jpdef_model_ext_l : Extensional ((jpdef_model_l Z P ρ wf hw)) :=
  jpdef_reduct_ext_l Z P ρ hw

theoremₛ jpdef_model_delta_l {d} {f : Formula 1 d} (df : f.IsDelta0) (η : Env ((jpdef_model_l Z P ρ wf hw)) d) :
    Formula.satisfies η f ↔ Formula.satisfies (image_env_l (N := M) Subtype.val η) f :=
  jpdef_reduct_delta_l Z P ρ hw df η

end Model
end YesMetaZFC.SetTheory.InnerModel
