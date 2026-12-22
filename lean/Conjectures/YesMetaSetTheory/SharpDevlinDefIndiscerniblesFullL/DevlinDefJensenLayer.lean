import Conjectures.YesMetaSetTheory.SharpDevlinDefIndiscerniblesFullL.DefLevelCardinality
import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.DevlinDefStageWellFounded
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! # 原 Def 层与 Jensen 层在不可数基数处的识别 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 在背景不可数基数处，原空谓词 Def 层本身就是同索引的 Jensen 层。
    每个原 Def 成员在某个较早的传递 Def 层中出现。以该层为小壳种子，
    实际凝聚固定原成员，且坍塌的 Jensen 索引仍在原基数以下。 -/
theoremₛ sharp_devlin_def_jensen_layer_l {ω α A e : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (card : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω α) (empty : ∀ x, ¬ M.mem x e)
    (source : Jpdef_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) lp_set_membership_schema (lp_set_membership_env_l e) ω α A) :
    Jh_value_d α A := by
  let P := lp_set_membership_schema
  let ρ := lp_set_membership_env_l e
  have oa := card.1.1
  have infα : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω α :=
    ⟨card.1, ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (oa.transitive ω card.2)⟩
  have lim := ZF.infiniteCardinal_isLimitOrdinal (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hw (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw) infα
  obtain_dep ⟨C, level⟩ := jh_value_exists_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) α
  have trC := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) level
  have same : A = C := by
    apply (ZFC.models_zf_l ZC).1.eq_of_same_members A C
    intro x
    constructor
    · intro xA
      obtain_dep ⟨i, iα, U, hU, xU⟩ := (jpdef_value_limit_l (ZFC.models_zf_l ZC) P ρ lim source x).mp xA
      have oi := oa.mem iα
      obtain_dep ⟨ν, να, inf, iν, _⟩ := ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) oa card.2 iα iα
      have small := jpdef_cardinal_bound_l ZC P ρ hw wf inf oi iν hU
      have trU := jpdef_value_trans_induction_l (ZFC.models_zf_l ZC) P ρ hw hU
      have constructible := jpdef_value_in_lp_zf_l (ZFC.models_zf_l ZC) P ρ hw oi hU
      obtain_dep ⟨j, V, oj, hV, uV⟩ := (lp_set_membership_iff_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) e U).mp constructible
      have stage : J_d j V := ⟨oj, ja_empty_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) empty hV⟩
      have sub := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage.2 U uV
      have thin := ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) card.1 να
      obtain_dep ⟨Y, b, B, F, _, _, _, _, _, seed, bα, hB, iso, _, _, _, _, fixed⟩ :=
        sharp_devlin_small_condensation_l ZC hw inf oa thin stage ⟨U, uV⟩ sub small
      have xx := fixed U trU seed x (seed x xU) (trU x xU)
      exact trC B (jh_value_mem_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) bα hB.2 level) x (iso.function.bound_l xx).2
    · intro xC
      obtain_dep ⟨i, iα, U, hU, xU⟩ := (jh_limit_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) lim level x).mp xC
      obtain_dep ⟨ν, να, inf, iν, _⟩ := ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) oa card.2 iα iα
      exact sharp_devlin_def_small_jensen_subset_l ZC hw inf lim
        (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) card.1 να) empty source ⟨oa.mem iα, hU⟩ iν x xU
  subst A
  exact level

end YesMetaZFC.SetTheory.InnerModel
