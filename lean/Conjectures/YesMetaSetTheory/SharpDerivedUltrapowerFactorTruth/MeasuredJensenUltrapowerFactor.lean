import Conjectures.YesMetaSetTheory.SharpDerivedUltrapowerFactorTruth.MeasuredJensenDerivedUltrapower

/-! # 常值超幂类读回原 Jensen 移位图与实数真值 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project FilterZF
universe u
variable {M : Structure.{u}} {ZC : M.Models ZFC} {ω κ : M.Domain}
variable {source : Sharp_measurable_source_m ZC ω κ}

/-- 同一个相对超滤给出外部良基的构造函数商。种子因子在常值类上的读法
    识别原阶段图，并把原实数的每个闭纯公式读到全 (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) 的像元组。 -/
theoremₛ Sharp_measurable_l_shift_m.derived_ultrapower_factor_l
    (shift : Sharp_measurable_l_shift_m ZC source) (wf : WellFounded M.mem) :
    ∃ d : SharpDerivedLMeasure_m (ZFC.models_zf_l ZC) shift.map shift.critical,
      Rel_ultra_d shift.critical.val d.power.val d.measure ∧
      (∀ X : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain, WellFounded (d.ultrapowerMem (X := X))) ∧
      (∀ (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (x : (shift.stages a).model.Domain) (X : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain)
        (inside : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).mem ((shift.stages a).into_l x) X) (y : M.Domain),
        Rd_entry_d x.val y (shift.stages a).graph ↔
          y = (d.seedFactor (d.constantClass (X := X) ((shift.stages a).into_l x) inside)).val) ∧
      ∀ {n : Nat} (φ : Formula 0 n), φ.FreeClosed → ∀ a : Fin n → ({a : M.Domain // M.IsOrdinal a}),
        (∀ i j, i < j → M.mem (a i).val (a j).val) →
        ∃ X : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain, ∃ inside : ∀ i, (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).mem (shift.generator (a i)) X,
          ∀ z : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain, Sharp_formula_truth_d (ZFC.models_zf_l ZC) ω source.real φ ↔ (Definitional.Semantics.satisfies Semantics.interpretation)
            (⟨fun i => d.seedFactor (d.constantClass (X := X) (shift.generator (a i)) (inside i)),
              fun _ => z⟩ : Env (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) n) φ := by
  obtain ⟨d, ultra, _, _, _, quotient⟩ := shift.derived_constructible_ultrapower_l wf
  refine ⟨d, ultra, fun X => (quotient X).2.1, ?_, ?_⟩
  · intro a x X inside y
    have factor := d.seed_factor_constant_l (X := X) ((shift.stages a).into_l x) inside
    exact (shift.graph_read a x y).trans
      (Iff.of_eq (congrArg (fun v : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain => y = v.val) factor.symm))
  · intro n φ closed a increasing
    obtain ⟨b, cover⟩ := sharp_measured_stage_finite_cover_l shift.stages (fun i => shift.generator (a i))
    let stage := shift.stages b
    let X : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain := ⟨stage.U, l_layer_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) ⟨stage.cardinal.1.1, stage.layer⟩⟩
    have inside (i : Fin n) : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).mem (shift.generator (a i)) X := cover i
    refine ⟨X, inside, fun z => ?_⟩
    let ρ : Env (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) n := ⟨fun i => shift.generator (a i), fun _ => z⟩
    let η : Env (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) n :=
      ⟨fun i => d.seedFactor (d.constantClass (X := X) (shift.generator (a i)) (inside i)), fun _ => z⟩
    have truth := d.constant_factor_truth_l (X := X) (pure_raise_m φ)
      (pure_raise_closed_l φ closed) ρ inside z
    exact (shift.truth φ closed a increasing z).trans
      ((pure_raise_sat_l φ ρ).symm.trans (truth.trans (pure_raise_sat_l φ η)))

end YesMetaZFC.SetTheory.InnerModel
