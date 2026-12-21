import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.DerivedConstructibleFilter
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.MeasuredJensenFullL

/-! # 全 L 后继移位的实际派生测度

内部幂集属于一个实际 Jensen 阶段。该阶段的传递性把幂集的全部成员
放入同一原图的定义域，故背景分离使用现有的原移位图。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project FilterZF Internal
universe u
variable {M : Structure.{u}} {ZC : M.Models ZFC} {ω κ : M.Domain}
variable {source : Sharp_measurable_source_m ZC ω κ}

theoremₛ Sharp_measurable_l_shift_m.derived_constructible_measure_l
    (shift : Sharp_measurable_l_shift_m ZC source) :
    Nonempty (SharpDerivedLMeasure_m (ZFC.models_zf_l ZC) shift.map shift.critical) := by
  obtain ⟨P, power⟩ := l_model_power_l (ZFC.models_zf_l ZC) shift.critical
  obtain ⟨a, cover⟩ := sharp_measured_stage_finite_cover_l shift.stages (fun _ : Fin 1 => P)
  let stage := shift.stages a
  have tr := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage.layer
  apply sharp_l_derived_measure_l (ZFC.models_zf_l ZC) shift.elementary shift.critical_ordinal
    shift.critical_move shift.critical_fixed power (G := stage.graph)
  intro A hA y
  let a₀ : stage.model.Domain := ⟨A.val, tr P.val (cover 0) A.val hA⟩
  have eq : (shift.stages a).into_l a₀ = A := Subtype.ext rfl
  exact (shift.graph_read a a₀ y).trans
    (Iff.of_eq (congrArg (fun B : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain => y = (shift.map B).val) eq))

/-- 原测度蓝图的全 (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) 移位给出临界点上的非主相对超滤。 -/
theoremₛ Sharp_measurable_l_shift_m.derived_constructible_ultrafilter_l
    (shift : Sharp_measurable_l_shift_m ZC source) :
    ∃ d : SharpDerivedLMeasure_m (ZFC.models_zf_l ZC) shift.map shift.critical,
      Rel_ultra_d shift.critical.val d.power.val d.measure ∧
        ∀ A x, M.mem x shift.critical.val → M.IsSingletonOf A x → ¬ M.mem A d.measure := by
  obtain ⟨d⟩ := shift.derived_constructible_measure_l
  exact ⟨d, d.ultra_l, fun _ _ hx s => d.singleton_not_mem_l hx s⟩

end YesMetaZFC.SetTheory.InnerModel
