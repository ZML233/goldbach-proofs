import YesMetaZFC.SetTheory.Ideal.ClubNormal
import Conjectures.YesMetaSetTheory.SharpMeasuredSameSourceFullLTwoSuccessors.MeasuredJensenFullL

/-! # 同一测度生成元在全 L 上的正规枚举与闭无界值域 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ZC : M.Models ZFC} {ω κ : M.Domain}
variable {source : Sharp_measurable_source_m ZC ω κ}

namespace Sharp_measurable_l_shift_m

/-- 全 (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) 的原生成元函数在背景结构中的逐行表示。 -/
noncomputable def generator_relation (shift : (Sharp_measurable_l_shift_m ZC source)) (i x : M.Domain) : Prop :=
  ∃ oi : M.IsOrdinal i, (shift.generator ⟨i, oi⟩).val = x

/-- 任何实际阶段的原图逐行读取全 (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) 的同一个生成元。 -/
theoremₛ generator_graph_read_l (shift : (Sharp_measurable_l_shift_m ZC source)) (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (i x : M.Domain) :
    Rd_entry_d i x (shift.stages a).generator_graph ↔
      M.mem i a.val ∧ shift.generator_relation i x := by
  have readAt (hi : M.mem i a.val) (oi : M.IsOrdinal i) :
      (shift.generator ⟨i, oi⟩).val = ((shift.stages a).generator ⟨i, hi⟩).val :=
    congrArg Subtype.val (shift.generator_read a ⟨i, hi⟩)
  constructor
  · intro row
    obtain ⟨hi, eq⟩ := ((shift.stages a).generator_graph_read i x).mp row
    let oi := a.property.1.1.mem hi
    exact ⟨hi, oi, (readAt hi oi).trans eq⟩
  · rintro ⟨hi, oi, eq⟩
    exact ((shift.stages a).generator_graph_read i x).mpr ⟨hi, (readAt hi oi).symm.trans eq⟩

private theoremₛ generator_restriction_read_l (shift : (Sharp_measurable_l_shift_m ZC source)) (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a}))
    {δ f : M.Domain} (hδ : M.mem δ a.val)
    (cut : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) f (shift.stages a).generator_graph δ) (i x : M.Domain) :
    Rd_entry_d i x f ↔ M.mem i δ ∧ shift.generator_relation i x := by
  constructor
  · intro row
    obtain ⟨hi, full⟩ := (cut.2 i x).mp row
    exact ⟨hi, ((shift.generator_graph_read_l a i x).mp full).2⟩
  · rintro ⟨hi, value⟩
    have ha := a.property.1.1.transitive δ hδ i hi
    exact (cut.2 i x).mpr ⟨hi, (shift.generator_graph_read_l a i x).mpr ⟨ha, value⟩⟩

/-- 每个序数长的初段都有实际集合图，由更大阶段的原图取得。 -/
theoremₛ generator_initial_graph_l (shift : (Sharp_measurable_l_shift_m ZC source)) {δ : M.Domain} (oδ : M.IsOrdinal δ) :
    ∃ (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (f : M.Domain), M.mem δ a.val ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) f (shift.stages a).generator_graph δ ∧
      M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) f δ ∧
      ∀ i x, Rd_entry_d i x f ↔ M.mem i δ ∧ shift.generator_relation i x := by
  obtain_dep ⟨a, ha⟩ := sharp_measured_stage_cardinal_above_l source oδ
  obtain ⟨f, cut⟩ := ZF.exists_restriction (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (shift.stages a).generator_graph δ
  have seq := (shift.stages a).generator_graph_normal.1.1.1
  exact ⟨a, f, ha, cut, seq.restriction ha cut, shift.generator_restriction_read_l a ha cut⟩

/-- 极限位置的序数是同一阶段的初段集合图值域的并。 -/
theoremₛ generator_limit_graph_l (shift : (Sharp_measurable_l_shift_m ZC source)) {δ x : M.Domain}
    (lim : M.IsLimitOrdinal δ) (value : shift.generator_relation δ x) :
    ∃ (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (f H : M.Domain), M.mem δ a.val ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) f (shift.stages a).generator_graph δ ∧
      M.IsRangeOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) H f ∧ M.IsUnionOf x H ∧
      ∀ i y, Rd_entry_d i y f ↔ M.mem i δ ∧ shift.generator_relation i y := by
  obtain_dep ⟨a, f, ha, cut, _, rows⟩ := shift.generator_initial_graph_l lim.1
  have row := (shift.generator_graph_read_l a δ x).mpr ⟨ha, value⟩
  obtain ⟨g, H, atLimit, range, union⟩ :=
    (shift.stages a).generator_graph_normal.2.2 δ ha x ⟨lim, row⟩
  have same : g = f := atLimit.eq (ZFC.models_zf_l ZC).1 cut
  exact ⟨a, f, H, ha, cut, same ▸ range, union, rows⟩

/-- 全类在每个非零极限指标处连续，值域的并由内部集合见证。 -/
theoremₛ generator_continuous_l (shift : (Sharp_measurable_l_shift_m ZC source)) :
    M.IsContinuousOnOrdinals shift.generator_relation := by
  intro δ x hx
  obtain_dep ⟨_, f, H, _, _, range, union, rows⟩ := shift.generator_limit_graph_l hx.1 hx.2
  exact ⟨H, fun y => (range y).trans (exists_congr fun i => rows i y), union⟩

theoremₛ generator_normal_l (shift : (Sharp_measurable_l_shift_m ZC source)) : M.IsNormalOrdinalFunction shift.generator_relation := by
  refine ⟨⟨?_, ?_⟩, ?_, shift.generator_continuous_l⟩
  · intro i oi
    refine ⟨(shift.generator ⟨i, oi⟩).val, ⟨oi, rfl⟩, ?_⟩
    rintro x ⟨_, eq⟩
    exact eq.symm
  · rintro i x _ ⟨oi, eq⟩
    exact eq ▸ shift.generator_ordinal ⟨i, oi⟩
  · rintro i j _ _ ij x y ⟨oi, hx⟩ ⟨oj, hy⟩
    exact hx ▸ hy ▸ shift.generator_increasing ⟨i, oi⟩ ⟨j, oj⟩ ij

/-- 阶段原枚举的值域并为 a，因此 a 本身是全类枚举在 a 处的值。 -/
theoremₛ generator_cardinal_fixed_l (shift : (Sharp_measurable_l_shift_m ZC source)) (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) :
    (shift.generator ⟨a.val, a.property.1.1⟩).val = a.val := by
  let stage := shift.stages a
  obtain ⟨H, range, union⟩ := shift.generator_normal_l.2.2 a.val
    (shift.generator ⟨a.val, a.property.1.1⟩).val ⟨stage.limit, a.property.1.1, rfl⟩
  have same : H = stage.generator_range := (ZFC.models_zf_l ZC).1.eq_of_same_members H stage.generator_range fun x =>
    (range x).trans ((exists_congr fun i => shift.generator_graph_read_l a i x).symm.trans
      (stage.generator_graph_range x).symm)
  rw [same] at union
  exact (ZFC.models_zf_l ZC).1.eq_of_same_members _ _ fun x => (union x).trans (stage.generator_range_cofinal.2.2 x).symm

private theoremₛ generator_lt_iff_l (shift : (Sharp_measurable_l_shift_m ZC source)) (i j : ({a : M.Domain // M.IsOrdinal a})) :
    M.mem (shift.generator i).val (shift.generator j).val ↔ M.mem i.val j.val := by
  refine ⟨?_, shift.generator_increasing i j⟩
  intro lt
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) i.property j.property with same | ij | ji
  · have eq : i = j := Subtype.ext same
    rw [eq] at lt
    exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) _ lt).elim
  · exact ij
  · have back := shift.generator_increasing j i ji
    exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) _ ((shift.generator_ordinal i).transitive _ back _ lt)).elim

/-- 原阶段的值域恰为同一全 (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) 生成元类在该基数以下的截面。 -/
theoremₛ generator_stage_range_l (shift : (Sharp_measurable_l_shift_m ZC source)) (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (x : M.Domain) :
    M.mem x (shift.stages a).generator_range ↔
      M.mem x a.val ∧ ∃ i, shift.generator_relation i x := by
  let stage := shift.stages a
  constructor
  · intro hx
    obtain ⟨i, row⟩ := (stage.generator_graph_range x).mp hx
    exact ⟨stage.generator_range_cofinal.2.1 x hx, i, ((shift.generator_graph_read_l a i x).mp row).2⟩
  · rintro ⟨hx, i, oi, eq⟩
    have upper : M.mem (shift.generator ⟨i, oi⟩).val
        (shift.generator ⟨a.val, a.property.1.1⟩).val := by
      rw [eq, shift.generator_cardinal_fixed_l a]
      exact hx
    have hi := (shift.generator_lt_iff_l ⟨i, oi⟩ ⟨a.val, a.property.1.1⟩).mp upper
    exact (stage.generator_graph_range x).mpr
      ⟨i, (shift.generator_graph_read_l a i x).mpr ⟨hi, oi, eq⟩⟩

/-- 同一原枚举的值域在每个实际阶段的基数内闭且无界。 -/
theoremₛ generator_stage_club_l (shift : (Sharp_measurable_l_shift_m ZC source)) (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) :
    Ideal.Oc_club_d a.val (shift.stages a).generator_range := by
  let stage := shift.stages a
  have normal := stage.generator_graph_normal
  have cofinal : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) stage.generator_graph a.val a.val := by
    refine ⟨stage.limit, normal.1, ⟨a.property.1.1, normal.1.1, stage.generator_range,
      stage.generator_graph_range, stage.generator_range_cofinal.2.2⟩, ?_⟩
    intro i _ x row
    exact stage.generator_range_cofinal.2.1 x ((stage.generator_graph_range x).mpr ⟨i, row⟩)
  exact Ideal.oc_normal_range_club_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) cofinal normal.2 stage.generator_graph_range

/-- 原生成元的值域包含任意极限积聚点。 -/
theoremₛ generator_range_closed_l (shift : (Sharp_measurable_l_shift_m ZC source)) {δ : M.Domain} (lim : M.IsLimitOrdinal δ)
    (cofinal : ∀ x, M.mem x δ →
      ∃ y, M.mem y δ ∧ M.mem x y ∧ ∃ i, shift.generator_relation i y) :
    ∃ i, shift.generator_relation i δ := by
  obtain_dep ⟨a, ha⟩ := sharp_measured_stage_cardinal_above_l source lim.1
  have hδ := Ideal.Oc_club_d.mem_of_limit_subset_l (shift.generator_stage_club_l a) lim ha (by
    intro x hx
    obtain ⟨y, hy, xy, witness⟩ := cofinal x hx
    have ya := a.property.1.1.transitive δ ha y hy
    exact ⟨y, hy, xy, (shift.generator_stage_range_l a y).mpr ⟨ya, witness⟩⟩)
  exact ((shift.generator_stage_range_l a δ).mp hδ).2

/-- 全 (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) 的原不可分辨元类在背景序数中闭且无界。 -/
theoremₛ generator_range_club_l (shift : (Sharp_measurable_l_shift_m ZC source)) :
    (∀ x, M.IsOrdinal x → ∃ y, M.mem x y ∧ ∃ i, shift.generator_relation i y) ∧
    (∀ δ, M.IsLimitOrdinal δ →
      (∀ x, M.mem x δ → ∃ y, M.mem y δ ∧ M.mem x y ∧ ∃ i, shift.generator_relation i y) →
      ∃ i, shift.generator_relation i δ) := by
  refine ⟨?_, fun _ => shift.generator_range_closed_l⟩
  intro x ox
  let xl : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain := ⟨x, l_ordinal_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) ox⟩
  obtain ⟨i, h⟩ := shift.generator_cofinal xl ox
  exact ⟨(shift.generator i).val, h, i.val, i.property, rfl⟩

end Sharp_measurable_l_shift_m
end YesMetaZFC.SetTheory.InnerModel
