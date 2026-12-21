import Conjectures.YesMetaSetTheory.SharpDerivedUltrapowerFactorTruth.MeasuredJensenDerivedMeasure
import Conjectures.YesMetaSetTheory.SharpDerivedUltrapowerFactorTruth.DerivedConstructibleUltrapower

/-! # 原测度蓝图的同一派生测度及其相对超幂

全 L 后继移位给出同一个背景相对超滤。其内部短交有实际共同成员，
内部退缩函数有实际大纤维，构造函数的商由原图的种子求值嵌入原 L。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project FilterZF
universe u
variable {M : Structure.{u}} {ZC : M.Models ZFC} {ω κ : M.Domain}
variable {source : Sharp_measurable_source_m ZC ω κ}

/-- 原全 (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) 移位同时提供相对超滤、内部完备性、内部正规性和外部良基商。 -/
theoremₛ Sharp_measurable_l_shift_m.derived_constructible_ultrapower_l
    (shift : Sharp_measurable_l_shift_m ZC source) (wf : WellFounded M.mem) :
    ∃ d : SharpDerivedLMeasure_m (ZFC.models_zf_l ZC) shift.map shift.critical,
      Rel_ultra_d shift.critical.val d.power.val d.measure ∧
      (∀ A x, M.mem x shift.critical.val → M.IsSingletonOf A x → ¬ M.mem A d.measure) ∧
      (∀ a F : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain, (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).mem a shift.critical → Fn0_d a d.power F →
        (∀ i B : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain, Rd_entry_d i B F → M.mem B.val d.measure) →
        ∃ x : M.Domain, M.mem x shift.critical.val ∧
          ∀ i B : M.Domain, Rd_entry_d i B F.val → M.mem x B) ∧
      (∀ A F : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain, M.mem A.val d.measure → Fn0_d A shift.critical F →
        (∀ i y : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain, Rd_entry_d i y F → (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).mem y i) →
        ∃ y : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain, (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).mem y shift.critical ∧ ∃ B : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain, M.mem B.val d.measure ∧
          ∀ x : M.Domain, M.mem x B.val ↔ M.mem x A.val ∧ Rd_entry_d x y.val F.val) ∧
      ∀ X : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain,
        Function.Injective (d.seedFactor (X := X)) ∧
        WellFounded (d.ultrapowerMem (X := X)) ∧
        ∀ a : Quotient (d.ultrapowerSetoid X), (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).mem (d.seedFactor a) (shift.map X) := by
  obtain ⟨d, ultra, single⟩ := shift.derived_constructible_ultrafilter_l
  refine ⟨d, ultra, single, ?_, ?_, ?_⟩
  · exact fun _ _ low fn large => d.meet_internal_l low fn large
  · exact fun _ _ large fn regressive => d.normal_background_l large fn regressive
  · exact fun X => ⟨d.seed_factor_injective_l X, d.ultrapower_wf_l X wf,
      fun a => d.seed_factor_bound_l a⟩

end YesMetaZFC.SetTheory.InnerModel
