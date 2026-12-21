import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.GeneratorCodeTransport
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.MeasuredJensenGenerators
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.MeasuredJensenTermHull

/-! # Devlin V.2.11 的全 L 生成元壳 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ZC : M.Models ZFC} {ω κ : M.Domain}
variable {source : Sharp_measurable_source_m ZC ω κ}

namespace Sharp_measurable_l_shift_m

/-- 同一阶段的有限项、内部生成元图和唯一取值公式同时读出原对象。
    该公式经实际 Jensen 包含提升到全 (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))，仍用同一个生成元类的坐标。 -/
theoremₛ generator_hull_at_l (shift : (Sharp_measurable_l_shift_m ZC source)) (wf : WellFounded M.mem) (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a}))
    (x : (shift.stages a).model.Domain) :
    ∃ (b : List ((fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val)) (t : Wt_term_m (Fin b.length) (St_label_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.T))
      (φ : Formula 0 (b.length + 1)),
      b.Pairwise (fun i j => M.mem i.val j.val) ∧
      (shift.stages a).generator_term_value b.get t = x ∧
      (∀ i : Fin b.length, Rd_entry_d (b.get i).val (shift.generator ((fun (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val) => (⟨i.val, a.property.1.1.mem i.property⟩ : {x : M.Domain // M.IsOrdinal x})) a (b.get i))).val
        (shift.stages a).generator_graph) ∧ φ.FreeClosed ∧
      St_unique_d φ (fun _ => x) (fun i => (shift.stages a).generator (b.get i)) x ∧
      St_unique_d φ (fun _ => (shift.stages a).into_l x)
        (fun i => shift.generator ((fun (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val) => (⟨i.val, a.property.1.1.mem i.property⟩ : {x : M.Domain // M.IsOrdinal x})) a (b.get i))) ((shift.stages a).into_l x) := by
  let stage := shift.stages a
  obtain_dep ⟨b, t, ordered, termValue⟩ := stage.generator_term_exists_l x
  obtain ⟨φ, closed, localValue⟩ := stage.generator_term_unique_formula_l b.get t
  rw [termValue] at localValue
  have row (i : Fin b.length) := (shift.generator_graph_read_l a (b.get i).val
    (shift.generator ((fun (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val) => (⟨i.val, a.property.1.1.mem i.property⟩ : {x : M.Domain // M.IsOrdinal x})) a (b.get i))).val).mpr
      ⟨(b.get i).property, ((fun (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val) => (⟨i.val, a.property.1.1.mem i.property⟩ : {x : M.Domain // M.IsOrdinal x})) a (b.get i)).property, rfl⟩
  refine ⟨b, t, φ, ordered, termValue, row, closed, localValue, ?_⟩
  let ρ : Env stage.model (b.length + 1) := St_env_m (fun _ => x) (stage.generator ∘ b.get) x
  let args (i : Fin b.length) : Term (b.length + 1) := .bound i.castSucc
  let out : Term (b.length + 1) := .bound (Fin.last b.length)
  let ψ := st_unique_m φ args out
  have uniqueClosed : ψ.FreeClosed := st_unique_closed_l φ closed args (fun _ => rfl) out rfl
  have localExt := rt_model_ext_l (ZFC.models_zf_l ZC).1 (jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage.layer) stage.nonempty
  have inStage : (Definitional.Semantics.satisfies Semantics.interpretation) ρ ψ := by
    apply (st_unique_sat_l localExt ρ φ args out).mpr
    simpa only [ρ, args, out, St_env_m, Term.eval_bound, Fin.lastCases_castSucc,
      Fin.lastCases_last, Function.comp_apply] using localValue
  let η := image_env_l stage.into_l ρ
  have inL : (Definitional.Semantics.satisfies Semantics.interpretation) η ψ := (pure_raise_sat_l ψ η).mp
    ((sharp_measured_jensen_union_elementary_l wf shift.stages (pure_raise_m ψ)
      (pure_raise_closed_l ψ uniqueClosed) a ρ).mp ((pure_raise_sat_l ψ ρ).mpr inStage))
  have argsRead : (fun i => (args i).eval η) = fun i => shift.generator ((fun (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val) => (⟨i.val, a.property.1.1.mem i.property⟩ : {x : M.Domain // M.IsOrdinal x})) a (b.get i)) := by
    funext i
    change stage.into_l ((args i).eval ρ) = shift.generator ((fun (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val) => (⟨i.val, a.property.1.1.mem i.property⟩ : {x : M.Domain // M.IsOrdinal x})) a (b.get i))
    simpa only [ρ, args, St_env_m, Term.eval_bound, Fin.lastCases_castSucc, Function.comp_apply]
      using (shift.generator_read a (b.get i)).symm
  have outRead : out.eval η = stage.into_l x := by
    change stage.into_l (out.eval ρ) = stage.into_l x
    simp only [ρ, out, St_env_m, Term.eval_bound, Fin.lastCases_last]
  have unique := (st_unique_sat_l (l_model_ext_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) η φ args out).mp inL
  rw [argsRead, outRead] at unique
  exact unique

/-- 在原阶段的实际有限项壳上读取原纯公式实数。输入图是原阶段枚举本身。 -/
private theoremₛ generator_window_real_l (shift : (Sharp_measurable_l_shift_m ZC source)) (wf : WellFounded M.mem)
    (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) :
    ∃ c R, Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c (shift.stages a).U R ∧ M.mem source.B (shift.stages a).U ∧
      Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c (shift.stages a).U source.B source.B (shift.stages a).generator_range ∧
      Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω (shift.stages a).U R (shift.stages a).generator_range source.real := by
  let stage := shift.stages a
  have seq := stage.generator_graph_normal.1.1.1
  have fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) stage.generator_graph a.val stage.generator_range := by
    refine ⟨seq.2.1, seq.2.2, ?_⟩
    intro i hi
    let y := (stage.generator ⟨i, hi⟩).val
    have row : Rd_entry_d i y stage.generator_graph := (stage.generator_graph_read i y).mpr ⟨hi, rfl⟩
    exact ⟨y, (stage.generator_graph_range y).mpr ⟨i, row⟩, row⟩
  have sub : M.MemberSubset stage.generator_range stage.U := by
    intro y hy
    obtain ⟨i, row⟩ := (stage.generator_graph_range y).mp hy
    obtain ⟨hi, eq⟩ := (stage.generator_graph_read i y).mp row
    exact eq ▸ (stage.generator ⟨i, hi⟩).property
  exact Sharp_measurable_source_m.generator_internal_code_l ZC source stage.quotient stage.collapse
    wf a.property.1.1 (a.property.1.1.transitive ω a.property.2)
    (jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage.layer) stage.onto stage.member fn stage.generator_graph_normal.1
    stage.generator_graph_range sub stage.generator_graph_read

/-- 任意构造对象在任意给定序数之上的实际 Jensen 窗中都有有限序数项。
    窗的纯码仍为原测度实数，参数值域恰是同一个全类生成元在该窗的截面。 -/
theoremₛ generator_hull_above_l (shift : (Sharp_measurable_l_shift_m ZC source)) (wf : WellFounded M.mem)
    (x : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain) {γ : M.Domain} (ord : M.IsOrdinal γ) :
    ∃ (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (y : (shift.stages a).model.Domain) (b : List ((fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val))
      (t : Wt_term_m (Fin b.length) (St_label_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.T)) (φ : Formula 0 (b.length + 1)),
      M.mem γ a.val ∧ (shift.stages a).into_l y = x ∧ b.Pairwise (fun i j => M.mem i.val j.val) ∧
      (shift.stages a).generator_term_value b.get t = y ∧
      (∀ i : Fin b.length, Rd_entry_d (b.get i).val (shift.generator ((fun (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val) => (⟨i.val, a.property.1.1.mem i.property⟩ : {x : M.Domain // M.IsOrdinal x})) a (b.get i))).val
        (shift.stages a).generator_graph) ∧
      (∀ z, M.mem z (shift.stages a).generator_range ↔ M.mem z a.val ∧ ∃ i, shift.generator_relation i z) ∧
      φ.FreeClosed ∧ St_unique_d φ (fun _ => y) (fun i => (shift.stages a).generator (b.get i)) y ∧
      St_unique_d φ (fun _ => x) (fun i => shift.generator ((fun (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val) => (⟨i.val, a.property.1.1.mem i.property⟩ : {x : M.Domain // M.IsOrdinal x})) a (b.get i))) x ∧
      ∃ c R, Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c (shift.stages a).U R ∧ M.mem source.B (shift.stages a).U ∧
        Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c (shift.stages a).U source.B source.B (shift.stages a).generator_range ∧
        Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω (shift.stages a).U R (shift.stages a).generator_range source.real := by
  let γ' : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain := ⟨γ, l_ordinal_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) ord⟩
  let points : Fin 2 → (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain := Fin.cases x (fun _ => γ')
  obtain_dep ⟨a, inside⟩ := sharp_measured_stage_finite_cover_l shift.stages points
  let stage := shift.stages a
  have above : M.mem γ a.val :=
    (jh_uncountable_cardinal_height_l ZC source.omega a.property.1 a.property.2 stage.layer γ).mpr
      ⟨inside 1, ord⟩
  let y : stage.model.Domain := ⟨x.val, inside 0⟩
  have same : stage.into_l y = x := Subtype.ext rfl
  obtain_dep ⟨b, t, φ, sorted, value, rows, closed, localUnique, fullUnique⟩ :=
    shift.generator_hull_at_l wf a y
  rw [same] at fullUnique
  exact ⟨a, y, b, t, φ, above, same, sorted, value, rows, shift.generator_stage_range_l a,
    closed, localUnique, fullUnique, shift.generator_window_real_l wf a⟩

end Sharp_measurable_l_shift_m
end YesMetaZFC.SetTheory.InnerModel
