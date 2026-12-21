import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorReadback.FiniteRelativeMeasuredSuccessorReadback
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCommonReflection.MeasuredNamedCodeImage

/-! # 实际内部有限前缀的相对锐锋码比较 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 一个实际目标窗用原实数和原命名集合解释其完整内部语言。 -/
def Sharp_measured_target_code_d {ω κ U a : M.Domain}
    {source : Sharp_relative_measured_source_m Z ω κ U a}
    (window : Sharp_relative_measured_window_m Z source) (zero D : M.Domain) : Prop :=
  let c := window.image source.c
  let X := window.image source.X
  let H := window.image source.H
  Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero a H ∧ Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero a H zero D

/-- 两次实际目标构造用相同的关系编码解释同一层。 -/
structure Sharp_measured_successor_named_code_d {ω κ U zero a D : M.Domain}
    {measure : Nm_measure_d κ U}
    (edge : Sharp_measured_successor_readback_m Z ω κ U zero a D measure) : Prop where
  short_code : Sharp_measured_target_code_d Z edge.short_window zero D
  long_code : Sharp_measured_target_code_d Z edge.long_window zero D
  same_structure :
    edge.short_window.image edge.agreement.short_source.c = edge.long_window.image edge.agreement.long_source.c ∧
    edge.short_window.image edge.agreement.short_source.R = edge.long_window.image edge.agreement.long_source.R

variable (C : M.Models ZFC)

/-- 由两个真实目标窗的同一正规对角搬运完整原码，再识别两份实际关系图。 -/
theoremₛ Sharp_measured_successor_readback_m.named_code_l
    {ω κ U zero a D : M.Domain} {measure : Nm_measure_d κ U}
    (edge : Sharp_measured_successor_readback_m (ZFC.models_zf_l C) ω κ U zero a D measure) (above : M.mem ω κ) :
    Sharp_measured_successor_named_code_d (ZFC.models_zf_l C) edge := by
  obtain ⟨left, leftInd, leftCode⟩ := edge.short_window.code_image_l C above
  obtain ⟨right, rightInd, rightCode⟩ := edge.long_window.code_image_l C above
  have right' : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (edge.long_window.image edge.agreement.long_source.c)
      (edge.short_window.image edge.agreement.short_source.X) (edge.long_window.image edge.agreement.long_source.R) :=
    edge.same_layer.symm ▸ right
  refine ⟨?_, ?_, smem_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C).1 left right'⟩
  · simpa only [Sharp_measured_target_code_d, edge.agreement.empty_names.1, edge.agreement.codes.1] using
      And.intro leftInd leftCode
  · simpa only [Sharp_measured_target_code_d, edge.agreement.empty_names.2, edge.agreement.codes.2] using
      And.intro rightInd rightCode

variable {Z}

/-- 任意内部编号、元数和四个真实元组都通过同一原位读取原程序。 -/
theoremₛ Sharp_measured_successor_named_code_d.read_tuples_l
    {ω κ U zero a D : M.Domain} {measure : Nm_measure_d κ U}
    {edge : Sharp_measured_successor_readback_m Z ω κ U zero a D measure}
    (codes : Sharp_measured_successor_named_code_d Z edge)
    {n q l F r d v s t u w : M.Domain}
    (hn : M.mem n ω) (φ : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l F r) (number : Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q d)
    (bit : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) d n v)
    (left : Fn0_d n edge.agreement.short_source.H s) (hleft : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s n)
    (right : Fn0_d n edge.agreement.long_source.H t) (hright : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) t n)
    (left' : Fn0_d n (edge.short_window.image edge.agreement.short_source.H) u)
    (hleft' : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) u n)
    (right' : Fn0_d n (edge.long_window.image edge.agreement.long_source.H) w)
    (hright' : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) w n) :
    (M.mem v D ↔ Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω edge.agreement.short_source.c edge.agreement.short_source.X zero a n q zero s) ∧
    (M.mem v D ↔ Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω edge.agreement.long_source.c edge.agreement.long_source.X zero a n q zero t) ∧
    (M.mem v D ↔ Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω (edge.short_window.image edge.agreement.short_source.c)
      (edge.short_window.image edge.agreement.short_source.X) zero a n q zero u) ∧
    (M.mem v D ↔ Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω (edge.short_window.image edge.agreement.short_source.c)
      (edge.short_window.image edge.agreement.short_source.X) zero a n q zero w) := by
  let L := edge.agreement.short_source
  let R := edge.agreement.long_source
  have hw := L.omega
  have empty : ∀ x, ¬ M.mem x zero := edge.agreement.empty_names.1 ▸ L.empty
  have indL : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω L.c L.X zero a L.H :=
    edge.agreement.empty_names.1 ▸ L.indiscernible
  have indR : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω R.c R.X zero a R.H :=
    edge.agreement.empty_names.2 ▸ R.indiscernible
  have normalizeCode (source : Sharp_relative_measured_source_m Z ω κ U a)
      (base : source.B = zero) (real : source.D = D) :
      Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω source.c source.X zero a source.H zero D := by
    have normalizedBase := congrArg
      (fun B => Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω source.c source.X B a source.H B source.D) base
    have normalizedReal := congrArg (Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω source.c source.X zero a source.H zero) real
    exact Eq.mp (normalizedBase.trans normalizedReal) source.code
  have codeL := normalizeCode L edge.agreement.empty_names.1 edge.agreement.codes.1
  have codeR := normalizeCode R edge.agreement.empty_names.2 edge.agreement.codes.2
  have result := codes.long_code.2.read_tuple_l Z hw codes.long_code.1 φ hn number bit empty right' hright'
  rw [← codes.same_structure.1, ← edge.same_layer] at result
  exact ⟨codeL.read_tuple_l Z hw indL φ hn number bit empty left hleft,
    codeR.read_tuple_l Z hw indR φ hn number bit empty right hright,
    codes.short_code.2.read_tuple_l Z hw codes.short_code.1 φ hn number bit empty left' hleft', result⟩

/-- 共同测度窗的一个真实内部初段同时参加四次原位查询。 -/
theoremₛ Sharp_measured_successor_named_code_d.read_common_tuple_l
    {ω κ U zero a D : M.Domain} {measure : Nm_measure_d κ U}
    {edge : Sharp_measured_successor_readback_m Z ω κ U zero a D measure}
    (codes : Sharp_measured_successor_named_code_d Z edge)
    {n q l F r d v : M.Domain}
    (hn : M.mem n ω) (φ : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l F r) (number : Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q d)
    (bit : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) d n v) :
    ∃ S s, M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) s n S ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s n ∧
      M.MemberSubset S edge.agreement.short_source.H ∧ M.MemberSubset S edge.agreement.long_source.H ∧
      M.MemberSubset S (edge.short_window.image edge.agreement.short_source.H) ∧
      M.MemberSubset S (edge.long_window.image edge.agreement.long_source.H) ∧
      (M.mem v D ↔ Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω edge.agreement.short_source.c edge.agreement.short_source.X zero a n q zero s) ∧
      (M.mem v D ↔ Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω edge.agreement.long_source.c edge.agreement.long_source.X zero a n q zero s) ∧
      (M.mem v D ↔ Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω (edge.short_window.image edge.agreement.short_source.c)
        (edge.short_window.image edge.agreement.short_source.X) zero a n q zero s) ∧
      (M.mem v D ↔ Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω (edge.long_window.image edge.agreement.long_source.c)
        (edge.long_window.image edge.agreement.long_source.X) zero a n q zero s) := by
  obtain ⟨W, E, intoLeft, intoRight, enumerates, inc, _⟩ := edge.agreement.window
  have hw := edge.agreement.short_source.omega
  obtain ⟨S, s, _, sub, _, tuple, increasing⟩ := bp_initial_exists_l (kp_pair_l (ZF.modelsKP Z)) Z
    (hw.members_areOrdinals (ZF.modelsKP Z) n hn) (hw.transitive (ZF.modelsKP Z) n hn) enumerates.1.1 inc
  have left : M.MemberSubset S edge.agreement.short_source.H := fun x hx => intoLeft x (sub x hx)
  have right : M.MemberSubset S edge.agreement.long_source.H := fun x hx => intoRight x (sub x hx)
  have image {source : Sharp_relative_measured_source_m Z ω κ U a}
      (window : Sharp_relative_measured_window_m Z source) (sub : M.MemberSubset S source.H) :
      M.MemberSubset S (window.image source.H) := by
    intro x hx
    have inH := sub x hx
    have below := (source.cofinal_l Z).2.1 x inH
    have moved := (window.member_image_l x source.H).mp inH
    rwa [window.fixed_below x below] at moved
  have left' := image edge.short_window left
  have right' := image edge.long_window right
  have fn := fn0_of_function_l (ZF.modelsKP Z) tuple.1.1
  have read := codes.read_tuples_l hn φ number bit (fn.mono_target_l left) increasing
    (fn.mono_target_l right) increasing (fn.mono_target_l left') increasing
    (fn.mono_target_l right') increasing
  have longImage := read.2.2.2
  rw [codes.same_structure.1, edge.same_layer] at longImage
  exact ⟨S, s, tuple, increasing, left, right, left', right', read.1, read.2.1, read.2.2.1, longImage⟩

/-- 一个任意内部有限的真前缀与长历史共用每条正后继边及四个实数码解释。 -/
theoremₛ Sharp_pure_real_d.measured_named_code_prefix_l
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
            Sharp_measured_successor_named_code_d (ZFC.models_zf_l C) edge := by
  have lengths := (hw.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l C)) m mω).transitive n proper
  obtain ⟨F, G, short, long, cut⟩ :=
    code.measured_history_restriction_l (ZFC.models_zf_l C) hw card above measure empty nω mω zeroIn lengths
  refine ⟨F, G, short, long, cut, ?_⟩
  intro s t next inShort
  obtain ⟨a, D, priorF, rowF, priorG, rowG, ⟨edge⟩⟩ :=
    short.successor_readback_l C long cut hw card above measure empty next inShort
  exact ⟨a, D, priorF, rowF, priorG, rowG, edge, edge.named_code_l C above⟩

end YesMetaZFC.SetTheory.InnerModel
