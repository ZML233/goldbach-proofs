import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCommonReflection.FiniteRelativeMeasuredNamedReflection
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.MeasuredNamedInitialInclusion

/-! # 有限历史的实际初等包含与原尾元查询 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原尾元组使用实际包含进入目标层，查询仍使用同一个命名参数和原码位。 -/
def Sharp_measured_named_initial_read_d {ω κ U a : M.Domain}
    {source : Sharp_relative_measured_source_m Z ω κ U a}
    (window : Sharp_relative_measured_window_m Z source) (D bit : M.Domain)
    {n : Nat} (p : LpExpandedFormula n) : Prop :=
  let S := rt_model_l source.X ⟨⟨a, source.name_mem⟩⟩
  let T := rt_model_l (window.image source.X) ⟨⟨a, window.name_mem⟩⟩
  ∀ g : Fin n → S.Domain, (∀ i, M.mem (g i).val source.H) →
    (∀ i j, i < j → M.mem (g i).val (g j).val) →
    (M.mem bit D ↔ lp_expanded_satisfies_l (fun x : T.Domain => M.mem x.val a)
      (image_env_l window.source_inclusion_l ⟨g, fun _ => ⟨a, source.name_mem⟩⟩) p)

/-- 同一数码和配对位同时读取原尾坐标经包含的像，以及两个目标尾列的任意递增坐标。 -/
def Sharp_measured_successor_initial_query_d {ω κ U zero a D : M.Domain}
    {measure : Nm_measure_d κ U}
    (edge : Sharp_measured_successor_readback_m Z ω κ U zero a D measure)
    {n : Nat} (p : LpExpandedFormula n) : Prop :=
  ∃ len q l F r num bit, Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l F r ∧ Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q num ∧
    Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) num len bit ∧ M.mem bit ω ∧
    Sharp_measured_named_initial_read_d Z edge.short_window D bit p ∧
    Sharp_measured_named_initial_read_d Z edge.long_window D bit p ∧
    Sharp_measured_named_target_read_d Z edge.short_window edge.short_window.shift D bit p ∧
    Sharp_measured_named_target_read_d Z edge.long_window edge.short_window.shift D bit p

variable (C : M.Models ZFC)

private theorem sharp_measured_initial_read_l
    {ω κ U a D bit : M.Domain} {source : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U a}
    (window : Sharp_relative_measured_window_m (ZFC.models_zf_l C) source) (above : M.mem ω κ)
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed)
    (read : Sharp_named_window_bit_d (nx := ⟨⟨a, source.name_mem⟩⟩)
      source.H a D bit source.name_mem p) :
    Sharp_measured_named_initial_read_d (ZFC.models_zf_l C) window D bit p := by
  let ny : Nonempty {x // M.mem x (window.image source.X)} := ⟨⟨a, window.name_mem⟩⟩
  intro g inH increasing
  exact (read g inH increasing).trans
    (window.source_inclusion_truth_l C above (ny := ny) p closed
      ⟨g, fun _ => ⟨a, source.name_mem⟩⟩)

/-- 任意命名公式在实际源的原尾坐标上沿两条初等包含读回，沿用同一个内部位。 -/
theoremₛ Sharp_measured_successor_readback_m.read_initial_inclusions_l
    {ω κ U zero a D : M.Domain} {measure : Nm_measure_d κ U}
    (edge : Sharp_measured_successor_readback_m (ZFC.models_zf_l C) ω κ U zero a D measure)
    (above : M.mem ω κ) {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed) :
    Sharp_measured_successor_initial_query_d (ZFC.models_zf_l C) edge p := by
  obtain ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat, short, long, shortTarget, longTarget⟩ :=
    edge.read p closed
  exact ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat,
    sharp_measured_initial_read_l C edge.short_window above p closed (fun g hg inc => (short g hg inc).1),
    sharp_measured_initial_read_l C edge.long_window above p closed (fun g hg inc => (long g hg inc).1),
    shortTarget, longTarget⟩

/-- 长、短历史中的每条实际正后继都给出原坐标的无界读法，并保留同一个反射窗接口。 -/
theoremₛ Sharp_pure_real_d.measured_initial_named_prefix_l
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
            (∀ queries, Nonempty (Sharp_measured_successor_reflection_m (ZFC.models_zf_l C) edge queries)) ∧
            ∀ {arity : Nat} (p : LpExpandedFormula arity), p.FreeClosed →
              Sharp_measured_successor_initial_query_d (ZFC.models_zf_l C) edge p := by
  obtain ⟨F, G, short, long, cut, edges⟩ :=
    code.measured_reflected_named_prefix_l C hw card above measure empty nω mω zeroIn proper
  refine ⟨F, G, short, long, cut, ?_⟩
  intro s t next inside
  obtain ⟨a, D, prevF, rowF, prevG, rowG, edge, named, reflect⟩ := edges next inside
  exact ⟨a, D, prevF, rowF, prevG, rowG, edge, named, reflect,
    fun p closed => edge.read_initial_inclusions_l C above p closed⟩

end YesMetaZFC.SetTheory.InnerModel
