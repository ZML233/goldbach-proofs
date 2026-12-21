import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.RemarkableJensenFullL

/-! # Actual ordinal prefixes of the full L remarkable generators -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ZC : M.Models ZFC} {ω κ : M.Domain}
variable {source : Sharp_remarkable_source_m ZC ω κ}

namespace Sharp_remarkable_l_shift_m

/-- The class graph of the same ordinal generators. -/
noncomputable def generator_relation (shift : (Sharp_remarkable_l_shift_m ZC source)) (i x : M.Domain) : Prop :=
  ∃ oi : M.IsOrdinal i, (shift.generator ⟨i, oi⟩).val = x

/-- The original stage graph is the restriction of the class graph. -/
theoremₛ generator_graph_read_l (shift : (Sharp_remarkable_l_shift_m ZC source)) (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (i x : M.Domain) :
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

private theoremₛ generator_restriction_read_l (shift : (Sharp_remarkable_l_shift_m ZC source)) (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a}))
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

/-- Every ordinal initial segment has a set graph obtained by restriction. -/
theoremₛ generator_initial_graph_l (shift : (Sharp_remarkable_l_shift_m ZC source)) {δ : M.Domain} (oδ : M.IsOrdinal δ) :
    ∃ (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (f : M.Domain), M.mem δ a.val ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) f (shift.stages a).generator_graph δ ∧
      M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) f δ ∧
      ∀ i x, Rd_entry_d i x f ↔ M.mem i δ ∧ shift.generator_relation i x := by
  obtain_dep ⟨a, ha⟩ := sharp_remarkable_stage_cardinal_above_l source oδ
  obtain ⟨f, cut⟩ := ZF.exists_restriction (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (shift.stages a).generator_graph δ
  have seq := (shift.stages a).generator_graph_normal.1.1.1
  exact ⟨a, f, ha, cut, seq.restriction ha cut, shift.generator_restriction_read_l a ha cut⟩

/-- At a limit coordinate the value is the union of the actual initial-segment range. -/
theoremₛ generator_limit_graph_l (shift : (Sharp_remarkable_l_shift_m ZC source)) {δ x : M.Domain}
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

/-- The class generator graph is continuous at nonzero limits. -/
theoremₛ generator_continuous_l (shift : (Sharp_remarkable_l_shift_m ZC source)) :
    M.IsContinuousOnOrdinals shift.generator_relation := by
  intro δ x hx
  obtain_dep ⟨_, f, H, _, _, range, union, rows⟩ := shift.generator_limit_graph_l hx.1 hx.2
  exact ⟨H, fun y => (range y).trans (exists_congr fun i => rows i y), union⟩

theoremₛ generator_normal_l (shift : (Sharp_remarkable_l_shift_m ZC source)) : M.IsNormalOrdinalFunction shift.generator_relation := by
  refine ⟨⟨?_, ?_⟩, ?_, shift.generator_continuous_l⟩
  · intro i oi
    refine ⟨(shift.generator ⟨i, oi⟩).val, ⟨oi, rfl⟩, ?_⟩
    rintro x ⟨_, eq⟩
    exact eq.symm
  · rintro i x _ ⟨oi, eq⟩
    exact eq ▸ shift.generator_ordinal ⟨i, oi⟩
  · rintro i j _ _ ij x y ⟨oi, hx⟩ ⟨oj, hy⟩
    exact hx ▸ hy ▸ shift.generator_increasing ⟨i, oi⟩ ⟨j, oj⟩ ij

/-- The generator at an uncountable cardinal equals that cardinal. -/
theoremₛ generator_cardinal_fixed_l (shift : (Sharp_remarkable_l_shift_m ZC source)) (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) :
    (shift.generator ⟨a.val, a.property.1.1⟩).val = a.val := by
  let stage := shift.stages a
  obtain ⟨H, range, union⟩ := shift.generator_normal_l.2.2 a.val
    (shift.generator ⟨a.val, a.property.1.1⟩).val ⟨stage.limit, a.property.1.1, rfl⟩
  have same : H = stage.generator_range := (ZFC.models_zf_l ZC).1.eq_of_same_members H stage.generator_range fun x =>
    (range x).trans ((exists_congr fun i => shift.generator_graph_read_l a i x).symm.trans
      (stage.generator_graph_range x).symm)
  rw [same] at union
  exact (ZFC.models_zf_l ZC).1.eq_of_same_members _ _ fun x => (union x).trans (stage.generator_range_cofinal.2.2 x).symm

private theoremₛ generator_lt_iff_l (shift : (Sharp_remarkable_l_shift_m ZC source)) (i j : ({a : M.Domain // M.IsOrdinal a})) :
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

/-- The stage range is the corresponding ordinal initial segment of the class range. -/
theoremₛ generator_stage_range_l (shift : (Sharp_remarkable_l_shift_m ZC source)) (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (x : M.Domain) :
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

end Sharp_remarkable_l_shift_m
end YesMetaZFC.SetTheory.InnerModel
