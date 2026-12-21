import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCommonReflection.FiniteRelativeMeasuredNamedReflection
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.MeasuredNamedCofinalInclusion
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.MeasuredNamedSupportClass

/-! # 实历史后继的共尾初等像与全类原码读回 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} {Z : M.Models ZF}

private theorem sharp_measured_class_bit_of_elementary_l {κ U a X H D bit : M.Domain}
    {measure : Nm_measure_d κ U}
    {shift : (ja_model_l Z a).Domain → (ja_model_l Z a).Domain}
    (normal : Sharp_measured_normal_map_d Z measure a shift)
    (layer : Ja_member_d a X) (transitive : M.TransitiveSet X) (name : M.mem a X)
    (elementary : Pe_d (sharp_named_layer_class_map_l Z layer (nx := ⟨⟨a, name⟩⟩)))
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed)
    (read : Sharp_named_window_bit_d (nx := ⟨⟨a, name⟩⟩) H a D bit name p) :
    Sharp_measured_class_bit_d Z layer name shift H D bit p := by
  intro g inH increasing k
  induction k with
  | zero =>
    exact (read g inH increasing).trans
      (sharp_named_elementary_layer_class_l Z layer transitive name elementary p closed _)
  | succ k ih => exact ih.trans (normal.expanded p closed _)

/-- The four actual windows read a single bit in the full class and along the original shift. -/
def Sharp_measured_successor_class_reads_d {ω κ U zero a D : M.Domain} {measure : Nm_measure_d κ U}
    (edge : Sharp_measured_successor_readback_m Z ω κ U zero a D measure)
    (bit : M.Domain) {n : Nat} (p : LpExpandedFormula n) : Prop :=
  Sharp_measured_class_bit_d Z (edge.agreement.short_source.in_class_l Z) edge.agreement.short_source.name_mem
    edge.short_window.shift edge.agreement.short_source.H D bit p ∧
  Sharp_measured_class_bit_d Z (edge.agreement.long_source.in_class_l Z) edge.agreement.long_source.name_mem
    edge.short_window.shift edge.agreement.long_source.H D bit p ∧
  Sharp_measured_class_bit_d Z edge.short_window.target_in_class_l edge.short_window.name_mem
    edge.short_window.shift (edge.short_window.image edge.agreement.short_source.H) D bit p ∧
  Sharp_measured_class_bit_d Z edge.long_window.target_in_class_l edge.long_window.name_mem
    edge.short_window.shift (edge.long_window.image edge.agreement.long_source.H) D bit p

variable (C : M.Models ZFC)

/-- The two original layers and their measured images are elementary in the same full named class. -/
theoremₛ Sharp_measured_successor_readback_m.cofinal_window_elementary_l
    {ω κ U zero a D : M.Domain} {measure : Nm_measure_d κ U}
    (edge : Sharp_measured_successor_readback_m (ZFC.models_zf_l C) ω κ U zero a D measure) (above : M.mem ω κ) :
    let A := edge.agreement.short_source
    let B := edge.agreement.long_source
    Pe_d (sharp_named_layer_class_map_l (ZFC.models_zf_l C) (A.in_class_l (ZFC.models_zf_l C)) (nx := ⟨⟨a, A.name_mem⟩⟩)) ∧
    Pe_d (sharp_named_layer_class_map_l (ZFC.models_zf_l C) (B.in_class_l (ZFC.models_zf_l C)) (nx := ⟨⟨a, B.name_mem⟩⟩)) ∧
    Pe_d (sharp_named_layer_class_map_l (ZFC.models_zf_l C) edge.short_window.target_in_class_l
      (nx := ⟨⟨a, edge.short_window.name_mem⟩⟩)) ∧
    Pe_d (sharp_named_layer_class_map_l (ZFC.models_zf_l C) edge.long_window.target_in_class_l
      (nx := ⟨⟨a, edge.long_window.name_mem⟩⟩)) := by
  let A := edge.agreement.short_source
  let B := edge.agreement.long_source
  let L := ja_model_l (ZFC.models_zf_l C) a
  have unbounded := A.cofinal_self_maps_l C above
  have longImages (β : M.Domain) (ord : M.IsOrdinal β) :
      ∃ e : L.Domain → L.Domain,
        Pe_d e ∧ (∀ x : L.Domain, M.mem x.val B.X → e x = x) ∧
        M.mem β (e ⟨κ, ja_member_ordinal_l (ZFC.models_zf_l C) a B.limit.1⟩).val := by
    obtain ⟨e, elementary, fixed, moved⟩ := unbounded β ord
    exact ⟨e, elementary, fun x hx => fixed x (edge.agreement.layer.2.1.symm ▸ hx), moved⟩
  have shortElem : Pe_d (sharp_named_layer_class_map_l (ZFC.models_zf_l C) (A.in_class_l (ZFC.models_zf_l C)) (nx := ⟨⟨a, A.name_mem⟩⟩)) :=
    A.elementary_of_cofinal_images_l (ZFC.models_zf_l C) (nx := ⟨⟨a, A.name_mem⟩⟩) unbounded
  have longElem : Pe_d (sharp_named_layer_class_map_l (ZFC.models_zf_l C) (B.in_class_l (ZFC.models_zf_l C)) (nx := ⟨⟨a, B.name_mem⟩⟩)) :=
    B.elementary_of_cofinal_images_l (ZFC.models_zf_l C) (nx := ⟨⟨a, B.name_mem⟩⟩) longImages
  refine ⟨shortElem, longElem, ?_, ?_⟩
  · exact edge.short_window.target_elementary_of_source_l
      (nx := ⟨⟨a, A.name_mem⟩⟩) (ny := ⟨⟨a, edge.short_window.name_mem⟩⟩) shortElem
  · exact edge.long_window.target_elementary_of_source_l
      (nx := ⟨⟨a, B.name_mem⟩⟩) (ny := ⟨⟨a, edge.long_window.name_mem⟩⟩) longElem

/-- 同一原层的共尾初等像给出两原层、两实际目标层及其全类轨道的无界原位读法。 -/
theoremₛ Sharp_measured_successor_readback_m.read_cofinal_class_l
    {ω κ U zero a D : M.Domain} {measure : Nm_measure_d κ U}
    (edge : Sharp_measured_successor_readback_m (ZFC.models_zf_l C) ω κ U zero a D measure) (above : M.mem ω κ)
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed) :
    ∃ len q l F r num bit, Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω q l F r ∧
      Sc_num_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω q num ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) num len bit ∧ M.mem bit ω ∧
      Sharp_measured_successor_class_reads_d edge bit p := by
  let A := edge.agreement.short_source
  let B := edge.agreement.long_source
  obtain ⟨shortElem, longElem, shortTargetElem, longTargetElem⟩ := edge.cofinal_window_elementary_l C above
  obtain ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat, short, long, targetShort, targetLong⟩ :=
    edge.read p closed
  refine ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat, ?_, ?_, ?_, ?_⟩
  · exact sharp_measured_class_bit_of_elementary_l edge.normal (A.in_class_l (ZFC.models_zf_l C))
      (ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l C)) A.layer) A.name_mem shortElem p closed
      (fun g hg inc => (short g hg inc).1)
  · exact sharp_measured_class_bit_of_elementary_l edge.normal (B.in_class_l (ZFC.models_zf_l C))
      (ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l C)) B.layer) B.name_mem longElem p closed
      (fun g hg inc => (long g hg inc).1)
  · exact sharp_measured_class_bit_of_elementary_l edge.normal edge.short_window.target_in_class_l
      (ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l C)) edge.short_window.layer) edge.short_window.name_mem
      shortTargetElem p closed (fun g hg inc => (targetShort g hg inc).1)
  · exact sharp_measured_class_bit_of_elementary_l edge.normal edge.long_window.target_in_class_l
      (ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l C)) edge.long_window.layer) edge.long_window.name_mem
      longTargetElem p closed (fun g hg inc => (targetLong g hg inc).1)

/-- A reflected query carries the original code position, all class readings and both reflector readings. -/
def Sharp_measured_successor_reflected_query_d {ω κ U zero a D : M.Domain} {measure : Nm_measure_d κ U}
    {edge : Sharp_measured_successor_readback_m Z ω κ U zero a D measure} {queries : List Lr_formula}
    (both : Sharp_measured_successor_reflection_m Z edge queries) {n : Nat} (p : LpExpandedFormula n) : Prop :=
    let S := rt_model_l (edge.short_window.image edge.agreement.short_source.X) ⟨⟨a, edge.short_window.name_mem⟩⟩
    let T := rt_model_l (edge.long_window.image edge.agreement.long_source.X) ⟨⟨a, edge.long_window.name_mem⟩⟩
    let W := rt_model_l both.reflection.carrier.val ⟨⟨a, both.reflection.name_mem⟩⟩
    ∃ len q l F r num bit, Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l F r ∧
      Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q num ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) num len bit ∧ M.mem bit ω ∧
      Sharp_measured_successor_class_reads_d edge bit p ∧
      (∀ g : Fin n → S.Domain, (∀ i, M.mem (g i).val (edge.short_window.image edge.agreement.short_source.H)) →
        (∀ i j, i < j → M.mem (g i).val (g j).val) →
        (M.mem bit D ↔ lp_expanded_satisfies_l (fun x : W.Domain => M.mem x.val a)
          (image_env_l (both.reflection.layer_map_l both.short_inside)
            ⟨g, fun _ => ⟨a, edge.short_window.name_mem⟩⟩) p)) ∧
      (∀ g : Fin n → T.Domain, (∀ i, M.mem (g i).val (edge.long_window.image edge.agreement.long_source.H)) →
        (∀ i j, i < j → M.mem (g i).val (g j).val) →
        (M.mem bit D ↔ lp_expanded_satisfies_l (fun x : W.Domain => M.mem x.val a)
          (image_env_l (both.reflection.layer_map_l both.long_inside)
            ⟨g, fun _ => ⟨a, edge.long_window.name_mem⟩⟩) p))

/-- 反射层直接消费同一后继的全类原位。两个目标都沿实际包含进入共同的反射层。 -/
theoremₛ Sharp_measured_successor_reflection_m.read_cofinal_bit_l
    {ω κ U zero a D : M.Domain} {measure : Nm_measure_d κ U}
    {edge : Sharp_measured_successor_readback_m (ZFC.models_zf_l C) ω κ U zero a D measure} {queries : List Lr_formula}
    (both : Sharp_measured_successor_reflection_m (ZFC.models_zf_l C) edge queries) (above : M.mem ω κ)
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed)
    (query : sharp_named_reflection_query_l p closed ∈ queries) :
    Sharp_measured_successor_reflected_query_d both p := by
  obtain ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat, reads⟩ :=
    edge.read_cofinal_class_l C above p closed
  let nw : Nonempty {x // M.mem x both.reflection.carrier.val} := ⟨⟨a, both.reflection.name_mem⟩⟩
  refine ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat, reads, ?_, ?_⟩
  · intro g inH increasing
    exact (reads.2.2.1 g inH increasing 0).trans (edge.short_window.reflection_truth_l
      both.reflection both.short_inside (ny := nw) p closed query ⟨g, fun _ => ⟨a, edge.short_window.name_mem⟩⟩).symm
  · intro g inH increasing
    exact (reads.2.2.2 g inH increasing 0).trans (edge.long_window.reflection_truth_l
      both.reflection both.long_inside (ny := nw) p closed query ⟨g, fun _ => ⟨a, edge.long_window.name_mem⟩⟩).symm

/-- Every positive successor below the shorter length has a reflector for the specified queries. -/
theoremₛ Sharp_pure_real_d.measured_cofinal_named_prefix_l
    {ω κ U zero X R H A₀ n m : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω X R H A₀)
    (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) (above : M.mem ω κ)
    (measure : Nm_measure_d κ U) (empty : ∀ x, ¬ M.mem x zero)
    (nω : M.mem n ω) (mω : M.mem m ω) (zeroIn : M.mem zero n) (proper : M.mem n m) :
    ∃ F G, SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ U zero A₀ n F ∧
      SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ U zero A₀ m G ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F G n ∧
      ∀ {s t : M.Domain}, M.SuccessorOf t s → M.mem t n →
        ∃ a D, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) s a F ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) t D F ∧
          M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) s a G ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) t D G ∧
          ∃ edge : Sharp_measured_successor_readback_m (ZFC.models_zf_l C) ω κ U zero a D measure,
            Sharp_measured_successor_named_code_d (ZFC.models_zf_l C) edge ∧
            ∀ queries, ∃ both : Sharp_measured_successor_reflection_m (ZFC.models_zf_l C) edge queries,
              ∀ {arity : Nat} (p : LpExpandedFormula arity) (closed : p.FreeClosed),
                sharp_named_reflection_query_l p closed ∈ queries →
                Sharp_measured_successor_reflected_query_d both p := by
  obtain ⟨F, G, short, long, cut, edges⟩ :=
    code.measured_reflected_named_prefix_l C hw card above measure empty nω mω zeroIn proper
  refine ⟨F, G, short, long, cut, ?_⟩
  intro s t next inside
  obtain ⟨a, D, prevF, rowF, prevG, rowG, edge, named, reflect⟩ := edges next inside
  refine ⟨a, D, prevF, rowF, prevG, rowG, edge, named, ?_⟩
  intro queries
  obtain ⟨both⟩ := reflect queries
  exact ⟨both, fun p closed query => both.read_cofinal_bit_l C above p closed query⟩

end YesMetaZFC.SetTheory.InnerModel
