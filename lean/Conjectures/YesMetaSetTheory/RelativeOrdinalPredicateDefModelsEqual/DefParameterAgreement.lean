import Conjectures.YesMetaSetTheory.RelativeOrdinalPredicateDefModelsEqual.EmptyParameters
import Conjectures.YesMetaSetTheory.RelativeOrdinalPredicateDefModelsEqual.PredicateSeedAgreement
import Conjectures.YesMetaSetTheory.TransitiveSeedDefJensenHierarchy.SeedDefComparison
import Conjectures.YesMetaSetTheory.PredicateDefJensenHierarchy.PredicateDefFromJensen

/-! # Def 呈示中的同一纯隶属结构 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

private theorem rc_models_eq_of_membership_l (Z : M.Models ZF)
    {P Q : M.Domain → Prop} (same : ∀ x, P x ↔ Q x)
    (ordP : ∀ a, M.IsOrdinal a → P a) (ordQ : ∀ a, M.IsOrdinal a → Q a) :
    rc_model_l Z P ordP = rc_model_l Z Q ordQ := by
  have eq : P = Q := funext fun x => propext (same x)
  subst Q
  rfl

private theorem rc_model_eq_l_of_membership_l (Z : M.Models ZF)
    {P : M.Domain → Prop} (same : ∀ x, P x ↔ L_d x)
    (ordP : ∀ a, M.IsOrdinal a → P a) :
    rc_model_l Z P ordP = l_model_l (ZF.models_kpi_l Z) := by
  have eq : P = L_d := funext fun x => propext (same x)
  subst P
  rfl

/-- 以序数子集作参数时，传递种子的 Def 结构与纯隶属约化相同。
    这包括在内部自然数上解释二值实数码的情形。 -/
theorem ordinal_predicate_def_models_eq_l (Z : M.Models ZF) {ω A S a : M.Domain}
    (hw : M.IsOmega ω) (tc : Tc_d A S) (oa : M.IsOrdinal a) (subset : M.MemberSubset A a) :
    Relative.jrdef_model_l Z hw tc.1 =
      jpdef_reduct_l Z lp_set_membership_schema (lp_set_membership_env_l A) hw := by
  unfold Relative.jrdef_model_l jpdef_reduct_l
  apply rc_models_eq_of_membership_l
  intro x
  exact ((Relative.jrdef_member_iff_la_l Z hw tc.1 x).trans
    (la_iff_ja_of_ordinal_bound_l Z tc oa subset x)).trans
    (jpdef_member_iff_ja_zf_l Z hw A x).symm

/-- 两种空参数 Def 呈示均得到既有的 L 结构，可搬运原语言的任意公式。 -/
theorem empty_def_parameter_models_eq_l (Z : M.Models ZF) {ω E : M.Domain}
    (hw : M.IsOmega ω) (transitive : M.TransitiveSet E) (empty : ∀ x, ¬ M.mem x E) :
    Relative.jrdef_model_l Z hw transitive = l_model_l (ZF.models_kpi_l Z) ∧
      jpdef_reduct_l Z lp_set_membership_schema (lp_set_membership_env_l E) hw =
        l_model_l (ZF.models_kpi_l Z) := by
  constructor
  · unfold Relative.jrdef_model_l
    apply rc_model_eq_l_of_membership_l
    intro x
    exact (Relative.jrdef_member_iff_la_l Z hw transitive x).trans
      (empty_parameter_membership_l (ZF.models_kpi_l Z) (x := x) empty).1
  · unfold jpdef_reduct_l
    apply rc_model_eq_l_of_membership_l
    intro x
    exact (jpdef_member_iff_ja_zf_l Z hw E x).trans
      (empty_parameter_membership_l (ZF.models_kpi_l Z) (x := x) empty).2

end YesMetaZFC.SetTheory.InnerModel
