import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.CriticalPoint
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.IndiscernibleShift
import Conjectures.YesMetaSetTheory.SharpMeasuredSameSourceFullLTwoSuccessors.MeasuredJensenUnion

/-! # 原测度蓝图在全 L 上的后继移位 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

variable {ω κ : M.Domain}

/-- 全 (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) 的同一个移位及其来自原蓝图的实现。实际阶段的内部图读取全类图的限制，
    原实数读取全类上的递增不可分辨元元组。 -/
structure Sharp_measurable_l_shift_m (source : Sharp_measurable_source_m ZC ω κ) where
  stages : (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) → Sharp_measurable_jensen_stage_m ZC source a.val
  map : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain → (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain
  elementary : Pe_d map
  graph_read : ∀ (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (x : (stages a).model.Domain) (y : M.Domain),
    Rd_entry_d x.val y (stages a).graph ↔ y = (map ((stages a).into_l x)).val
  generator : ({a : M.Domain // M.IsOrdinal a}) → (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain
  generator_read : ∀ (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (i : {x : M.Domain // M.mem x a.val}),
    generator ⟨i.val, a.property.1.1.mem i.property⟩ = (stages a).into_l ((stages a).generator i)
  generator_ordinal : ∀ i, M.IsOrdinal (generator i).val
  generator_increasing : ∀ i j, M.mem i.val j.val → M.mem (generator i).val (generator j).val
  generator_cofinal : ∀ x : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain, M.IsOrdinal x.val → ∃ i, M.mem x.val (generator i).val
  successor : ∀ i j, M.SuccessorOf j.val i.val → map (generator i) = generator j
  critical : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain
  critical_ordinal : M.IsOrdinal critical.val
  critical_move : M.mem critical.val (map critical).val
  critical_fixed : ∀ x : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain, M.mem x.val critical.val → map x = x
  truth : ∀ {n : Nat} (φ : Formula 0 n), φ.FreeClosed → ∀ a : Fin n → ({a : M.Domain // M.IsOrdinal a}),
    (∀ i j, i < j → M.mem (a i).val (a j).val) → ∀ z : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain,
    Sharp_formula_truth_d (ZFC.models_zf_l ZC) ω source.real φ ↔
      (Definitional.Semantics.satisfies Semantics.interpretation) (⟨fun i => generator (a i), fun _ => z⟩ : Env (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) n) φ

/-- 同一实数的两个真值读法给出全 (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) 中任意等长递增生成元组的不可分辨性。 -/
theoremₛ Sharp_measurable_l_shift_m.indiscernible_l {source : Sharp_measurable_source_m ZC ω κ}
    (shift : Sharp_measurable_l_shift_m ZC source) : SharpOrderIndiscernible_d shift.generator := by
  intro n a b ha hb φ closed z
  let ρ : Env (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) n := ⟨fun i => shift.generator (a i), fun _ => z⟩
  let η : Env (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) n := ⟨fun i => shift.generator (b i), fun _ => z⟩
  let ψ := source_core_l φ
  have hψ := source_core_closed_l φ closed
  have first := (shift.truth ψ hψ a ha z).trans (source_core_sat_l φ ρ)
  have second := (shift.truth ψ hψ b hb z).trans (source_core_sat_l φ η)
  exact first.symm.trans second

include ZC in
private theoremₛ sharp_measured_index_subset_l (a b : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) :
    M.MemberSubset a.val b.val ∨ M.MemberSubset b.val a.val := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) a.property.1.1 b.property.1.1 with eq | lt | gt
  · exact Or.inl (eq ▸ fun _ h => h)
  · exact Or.inl (b.property.1.1.transitive a.val lt)
  · exact Or.inr (a.property.1.1.transitive b.val gt)

/-- 从固定的精确高度测度源产生全 (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) 上的初等嵌入、临界点及原实数的真值解释。 -/
theoremₛ Sharp_measurable_source_m.full_l_successor_l
    (source : Sharp_measurable_source_m ZC ω κ) (wf : WellFounded M.mem)
    (height : ∀ x, M.mem x κ ↔ M.mem x source.X ∧ M.IsOrdinal x) :
    Nonempty (Sharp_measurable_l_shift_m ZC source) := by
  let stage (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) := Classical.choice (Sharp_measurable_source_m.jensen_successor_stage_l ZC
    source wf height a.property)
  have stageTruth (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) : Pe_d (stage a).into_l :=
    fun φ cl ρ => sharp_measured_jensen_union_elementary_l wf stage φ cl a ρ
  have cover (x : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain) : ∃ a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a}), M.mem x.val (stage a).U := by
    obtain_dep ⟨a, found⟩ := sharp_measured_stage_finite_cover_l stage (fun _ : Fin 1 => x)
    exact ⟨a, found 0⟩
  let selected (x : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain) := Classical.choose (cover x)
  let map (x : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain) :=
    (stage (selected x)).into_l ((stage (selected x)).move ⟨x.val, Classical.choose_spec (cover x)⟩)
  have atBoth (a b : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (x : (stage a).model.Domain) (y : (stage b).model.Domain)
      (same : x.val = y.val) :
      (stage a).into_l ((stage a).move x) = (stage b).into_l ((stage b).move y) := by
    rcases sharp_measured_index_subset_l ZC a b with sub | sub
    · have eq : (stage a).inclusion (stage b) sub x = y := Subtype.ext same
      have commute := (Sharp_measurable_jensen_stage_m.compare_l wf (stage a) (stage b) sub).2.1 x
      rw [eq] at commute
      exact congrArg (stage b).into_l commute.symm
    · have eq : (stage b).inclusion (stage a) sub y = x := Subtype.ext same.symm
      have commute := (Sharp_measurable_jensen_stage_m.compare_l wf (stage b) (stage a) sub).2.1 y
      rw [eq] at commute
      exact congrArg (stage a).into_l commute
  have mapAt (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (x : (stage a).model.Domain) :
      map ((stage a).into_l x) = (stage a).into_l ((stage a).move x) :=
    atBoth (selected ((stage a).into_l x)) a ⟨x.val, Classical.choose_spec (cover ((stage a).into_l x))⟩ x rfl
  have graphAt (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (x : (stage a).model.Domain) (y : M.Domain) :
      Rd_entry_d x.val y (stage a).graph ↔ y = (map ((stage a).into_l x)).val := by
    rw [mapAt a x]
    exact (stage a).graph_move_l x y
  have elementary : Pe_d map := by
    intro n φ closed ρ
    obtain_dep ⟨a, inside⟩ := sharp_measured_stage_finite_cover_l stage ρ.bound
    obtain ⟨z⟩ := (stage a).nonempty
    let η : Env (stage a).model n := ⟨fun i => ⟨(ρ.bound i).val, inside i⟩, fun _ => z⟩
    have left := (stageTruth a φ closed η).trans
      (Formula.closed_env_l φ closed (ρ := image_env_l (stage a).into_l η) (η := ρ) rfl)
    have same : (image_env_l (stage a).into_l (image_env_l (stage a).move η)).bound =
        (image_env_l map ρ).bound := funext fun i => (mapAt a (η.bound i)).symm
    exact left.symm.trans (((stage a).move_elementary_l φ closed η).trans
      ((stageTruth a φ closed (image_env_l (stage a).move η)).trans
        (Formula.closed_env_l φ closed same)))
  have above (i : ({a : M.Domain // M.IsOrdinal a})) : ∃ a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a}), M.mem i.val a.val :=
    sharp_measured_stage_cardinal_above_l source i.property
  let nameStage (i : ({a : M.Domain // M.IsOrdinal a})) := Classical.choose (above i)
  let generator (i : ({a : M.Domain // M.IsOrdinal a})) :=
    (stage (nameStage i)).into_l ((stage (nameStage i)).generator ⟨i.val, Classical.choose_spec (above i)⟩)
  have generatorAt (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (i : ({a : M.Domain // M.IsOrdinal a})) (ia : M.mem i.val a.val) :
      generator i = (stage a).into_l ((stage a).generator ⟨i.val, ia⟩) := by
    let b := nameStage i
    have ib : M.mem i.val b.val := Classical.choose_spec (above i)
    change (stage b).into_l ((stage b).generator ⟨i.val, ib⟩) = _
    rcases sharp_measured_index_subset_l ZC a b with sub | sub
    · have same := (Sharp_measurable_jensen_stage_m.compare_l wf (stage a) (stage b) sub).2.2 ⟨i.val, ia⟩
      exact congrArg (stage b).into_l same
    · have same := (Sharp_measurable_jensen_stage_m.compare_l wf (stage b) (stage a) sub).2.2 ⟨i.val, ib⟩
      exact congrArg (stage a).into_l same.symm
  have ordinal (i : ({a : M.Domain // M.IsOrdinal a})) : M.IsOrdinal (generator i).val :=
    (stage (nameStage i)).generator_ord ⟨i.val, Classical.choose_spec (above i)⟩
  have increasing (i j : ({a : M.Domain // M.IsOrdinal a})) (ij : M.mem i.val j.val) : M.mem (generator i).val (generator j).val := by
    obtain_dep ⟨a, ja⟩ := above j
    have ia := a.property.1.1.transitive j.val ja i.val ij
    rw [generatorAt a i ia, generatorAt a j ja]
    exact (stage a).generator_inc ⟨i.val, ia⟩ ⟨j.val, ja⟩ ij
  have cofinal (x : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain) (ox : M.IsOrdinal x.val) : ∃ i : ({a : M.Domain // M.IsOrdinal a}), M.mem x.val (generator i).val := by
    obtain_dep ⟨a, h⟩ := cover x
    obtain_dep ⟨i, _, ix⟩ := (stage a).generator_cofinal x.val h ox
    let p : ({a : M.Domain // M.IsOrdinal a}) := ⟨i.val, a.property.1.1.mem i.property⟩
    exact ⟨p, (congrArg Subtype.val (generatorAt a p i.property)).symm ▸ ix⟩
  have next (i j : ({a : M.Domain // M.IsOrdinal a})) (ij : M.SuccessorOf j.val i.val) : map (generator i) = generator j := by
    obtain_dep ⟨a, ja⟩ := above j
    have ia := a.property.1.1.transitive j.val ja i.val ij.predecessor_mem
    let p : {x : M.Domain // M.mem x a.val} := ⟨i.val, ia⟩
    let q : {x : M.Domain // M.mem x a.val} := ⟨j.val, ja⟩
    have step : (stage a).next p = q := Subtype.ext (Structure.SuccessorOf.eq (ZFC.models_zf_l ZC).1 ((stage a).next_spec p) ij)
    rw [generatorAt a i ia, generatorAt a j ja, mapAt]
    exact congrArg (stage a).into_l (((stage a).generator_successor_l p).trans (congrArg (stage a).generator step))
  obtain_dep ⟨j, oj, nextJ⟩ := KP.ordinal_successor_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (source.omega.isOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC)))
  let i : ({a : M.Domain // M.IsOrdinal a}) := ⟨ω, source.omega.isOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC))⟩
  let j' : ({a : M.Domain // M.IsOrdinal a}) := ⟨j, oj⟩
  have moved : ∃ x, map x ≠ x := by
    refine ⟨generator i, fun eq => ?_⟩
    have grows := increasing i j' nextJ.predecessor_mem
    rw [← next i j' nextJ, eq] at grows
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) _ grows
  obtain_dep ⟨critical, criticalOrdinal, criticalMove, fixed, _⟩ := sharp4L_critical_point_l (ZFC.models_zf_l ZC) wf elementary moved
  refine ⟨{
    stages := stage
    map := map
    elementary := elementary
    graph_read := graphAt
    generator := generator
    generator_read := fun a i => generatorAt a ⟨i.val, a.property.1.1.mem i.property⟩ i.property
    generator_ordinal := ordinal
    generator_increasing := increasing
    generator_cofinal := cofinal
    successor := next
    critical := critical
    critical_ordinal := criticalOrdinal
    critical_move := criticalMove
    critical_fixed := fixed
    truth := ?_
  }⟩
  intro n φ closed a inOrder z
  let ordinals (i : Fin n) : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain := ⟨(a i).val, l_ordinal_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) (a i).property⟩
  obtain_dep ⟨b, inside⟩ := sharp_measured_stage_finite_cover_l stage ordinals
  have cut := jh_uncountable_cardinal_height_l ZC source.omega b.property.1 b.property.2 (stage b).layer
  have low (i : Fin n) : M.mem (a i).val b.val := (cut (a i).val).mpr ⟨inside i, (a i).property⟩
  let query : Sharp_formula_instance_m (M := M) b.val := ⟨n, φ, closed, fun i => ⟨(a i).val, low i⟩, inOrder⟩
  obtain ⟨t⟩ := (stage b).nonempty
  let η : Env (stage b).model n := ⟨fun i => (stage b).generator (query.names i), fun _ => t⟩
  let ρ : Env (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) n := ⟨fun i => generator (a i), fun _ => z⟩
  have bind : (image_env_l (stage b).into_l η).bound = ρ.bound :=
    funext fun i => (generatorAt b (a i) (low i)).symm
  have full := stageTruth b (pure_raise_m φ) (pure_raise_closed_l φ closed) η
  exact ((stage b).truth query t).trans ((pure_raise_sat_l φ η).symm.trans
    (full.trans ((Formula.closed_env_l (pure_raise_m φ) (pure_raise_closed_l φ closed) bind).trans
      (pure_raise_sat_l φ ρ))))

/-- 正规测度产生的原纯公式实数及全 (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) 后继移位，共用精确高度上的同一个源。 -/
theoremₛ sharp_measurable_full_l_successor_exists_l (hw : M.IsOmega ω) (meas : Measurable_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ)
    (wf : WellFounded M.mem) :
    ∃ source : Sharp_measurable_source_m ZC ω κ, source.a = κ ∧
      Nonempty (Sharp_measurable_l_shift_m ZC source) := by
  obtain_dep ⟨source, index, height, _⟩ := sharp_measurable_source_at_cardinal_l ZC hw meas
  exact ⟨source, index, Sharp_measurable_source_m.full_l_successor_l ZC source wf height⟩

end YesMetaZFC.SetTheory.InnerModel
