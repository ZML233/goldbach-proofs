import Conjectures.YesMetaSetTheory.PredicateHullSharedFirstMasterCode.PredicateDefSuccessor
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUnion

/-! # 集合谓词 Jensen 并类中的 Def 后继 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

def lp_set_membership_schema : UnarySchema 1 where
  code := .mem 0 1

def lp_set_membership_env_l (A : M.Domain) : Env M 1 :=
  ⟨fun _ => A, fun _ => A⟩

theoremₛ lp_set_membership_sat_l (A x : M.Domain) :
    lp_set_membership_schema.denote (lp_set_membership_env_l A) x ↔ M.mem x A := by
  simp only [lp_set_membership_schema, lp_set_membership_env_l, schema_eval,
    Formula.satisfies_mem_iff, Definitional.Term.eval_newest,
    Term.eval_bound_one_push, Term.eval_bound_zero_push] <;> rfl

/-- 用集合隶属定义类谓词得到同一序数处的 Jensen 层。 -/
theoremₛ jp_set_membership_value_l (K : M.Models KPi) (A : M.Domain)
    {a X : M.Domain} (oa : M.IsOrdinal a) :
    Jp_value_d lp_set_membership_schema (lp_set_membership_env_l A) a X ↔
      Ja_value_d A a X := by
  constructor
  · rintro ⟨T, level, trace⟩
    exact ja_value_congr_l K oa level
      (fun t ht => (trace t ht).trans (lp_set_membership_sat_l A t))
  · intro level
    exact ⟨A, level, fun t _ => (lp_set_membership_sat_l A t).symm⟩

theoremₛ lp_set_membership_iff_l (K : M.Models KPi) (A x : M.Domain) :
    Lp_d lp_set_membership_schema (lp_set_membership_env_l A) x ↔ Ja_member_d A x := by
  constructor
  · rintro ⟨a, X, oa, level, hx⟩
    exact ⟨a, X, oa, (jp_set_membership_value_l K A oa).mp level, hx⟩
  · rintro ⟨a, X, oa, level, hx⟩
    exact ⟨a, X, oa, (jp_set_membership_value_l K A oa).mpr level, hx⟩

variable (Z : M.Models ZF) (A : M.Domain)

/-- 从集合谓词并类中的载体出发构造内部 Def 后继，并读回背景中的谓词迹和层号。 -/
theoremₛ ja_predicate_def_successor_l (U : M.Domain) (hU : Ja_member_d A U) :
    ∃ (V T ω D : ((lp_model_l Z lp_set_membership_schema (lp_set_membership_env_l A))).Domain) (a X : M.Domain), V.val = U ∧
      (∀ x : M.Domain, M.mem x T.val ↔ M.mem x U ∧ M.mem x A) ∧
      ((lp_model_l Z lp_set_membership_schema (lp_set_membership_env_l A))).IsOmega ω ∧ Jpdef_step_d ((kp_pair_l (ZF.modelsKP (lp_model_zf_l Z (φ := lp_set_membership_schema) (ρ := lp_set_membership_env_l A))))) ω V T D ∧
      M.IsOrdinal a ∧ Ja_value_d A a X ∧ M.mem D.val X := by
  let K := ZF.models_kpi_l Z
  let V : ((lp_model_l Z lp_set_membership_schema (lp_set_membership_env_l A))).Domain := ⟨U, (lp_set_membership_iff_l K A U).mpr hU⟩
  obtain_dep ⟨T, ω, D, a, X, cut, hw, hd, oa, level, hD⟩ :=
    lp_predicate_def_successor_l Z lp_set_membership_schema (lp_set_membership_env_l A) V
  refine ⟨V, T, ω, D, a, X, rfl, ?_, hw, hd, oa,
    (jp_set_membership_value_l K A oa).mp level, hD⟩
  intro x
  constructor
  · intro hx
    let t : ((lp_model_l Z lp_set_membership_schema (lp_set_membership_env_l A))).Domain := ⟨x, lp_transitive_l K T.property hx⟩
    obtain ⟨hu, ha⟩ := (cut t).mp hx
    exact ⟨hu, (lp_set_membership_sat_l A x).mp ha⟩
  · rintro ⟨hu, ha⟩
    let t : ((lp_model_l Z lp_set_membership_schema (lp_set_membership_env_l A))).Domain := ⟨x, lp_transitive_l K V.property hu⟩
    exact (cut t).mpr ⟨hu, (lp_set_membership_sat_l A x).mpr ha⟩

end YesMetaZFC.SetTheory.InnerModel
