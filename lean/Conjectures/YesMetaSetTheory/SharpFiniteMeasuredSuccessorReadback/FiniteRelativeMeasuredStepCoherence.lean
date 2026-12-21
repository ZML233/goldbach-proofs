import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorReadback.FiniteRelativeMeasuredCoherence
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorReadback.NormalMeasureEmbedding

/-! # 同一内部后继的相对码和全类正规对角 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}}

/-- 保留实际映射的测度坍塌读回，以及整个命名类上的扩充语言真值。 -/
structure Sharp_measured_normal_map_d (Z : M.Models ZF) {κ U : M.Domain}
    (measure : Nm_measure_d κ U) (a : M.Domain)
    (e : (ja_model_l Z a).Domain → (ja_model_l Z a).Domain) : Prop where
  diagonal : ∀ x : (ja_model_l Z a).Domain, Nu_diagonal_value_d Z measure.ultra x.val (e x).val
  elementary : Pe_d (M := ja_model_l Z a) (N := ja_model_l Z a) e
  critical : ∃ b : (ja_model_l Z a).Domain, b.val = κ ∧ M.mem κ (e b).val
  fixed_below : ∀ x : (ja_model_l Z a).Domain, M.mem x.val κ → e x = x
  fixed_name : ∃ b : (ja_model_l Z a).Domain, b.val = a ∧ e b = b
  expanded : ∀ {n} (p : LpExpandedFormula n), p.FreeClosed → ∀ ρ : Env (ja_model_l Z a) n,
    lp_expanded_satisfies_l (fun x : (ja_model_l Z a).Domain => M.mem x.val a) ρ p ↔
      lp_expanded_satisfies_l (fun x : (ja_model_l Z a).Domain => M.mem x.val a) (image_env_l e ρ) p

/-- 同一正规测度对角的任意两份实际映射逐点相等。 -/
theoremₛ Sharp_measured_normal_map_d.unique_l {Z : M.Models ZF}
    {κ U a : M.Domain} {measure : Nm_measure_d κ U}
    {e f : (ja_model_l Z a).Domain → (ja_model_l Z a).Domain}
    (left : Sharp_measured_normal_map_d Z measure a e)
    (right : Sharp_measured_normal_map_d Z measure a f) : e = f :=
  funext fun x => Subtype.ext (Nu_diagonal_value_d.unique_l (left.diagonal x) (right.diagonal x))

variable (C : M.Models ZFC)

/-- 用该源自己的正规测度和名称构造带逐点读回的全类映射。 -/
theoremₛ Sharp_relative_measured_source_m.normal_map_l {ω κ U a : M.Domain}
    (source : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U a) (above : M.mem ω κ) :
    ∃ e, Sharp_measured_normal_map_d (ZFC.models_zf_l C) source.measure a e := by
  let L := ja_model_l (ZFC.models_zf_l C) a
  let critical : L.Domain := ⟨κ, ja_member_ordinal_l (ZFC.models_zf_l C) a source.limit.1⟩
  let name : L.Domain := ⟨a, sharp_relative_em_real_in_l (ZFC.models_zf_l C) source.omega source.real⟩
  obtain ⟨e, elem, moved, fixed, named, read, expanded⟩ :=
    sharp_ja_real_normal_measure_read_l C source.omega above source.limit.1 source.measure source.real
  exact ⟨e, read, elem, ⟨critical, rfl, moved⟩, fixed, ⟨name, rfl, named⟩, @expanded⟩

/-- 两份相邻行资料的命名层、测度窗口、实数码与全类对角。 -/
structure Sharp_measured_step_agreement_m (Z : M.Models ZF) (ω κ U zero a D : M.Domain)
    (measure : Nm_measure_d κ U) where
  short_source : Sharp_relative_measured_source_m Z ω κ U a
  long_source : Sharp_relative_measured_source_m Z ω κ U a
  empty_names : short_source.B = zero ∧ long_source.B = zero
  codes : short_source.D = D ∧ long_source.D = D
  layer : short_source.α = long_source.α ∧ short_source.X = long_source.X ∧
    short_source.c = long_source.c ∧ short_source.R = long_source.R
  window : ∃ W h, M.MemberSubset W short_source.H ∧ M.MemberSubset W long_source.H ∧
    M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) h ω W ∧
    M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) h ω ∧
    Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω short_source.c short_source.X zero a W zero D
  short_map : (ja_model_l Z a).Domain → (ja_model_l Z a).Domain
  long_map : (ja_model_l Z a).Domain → (ja_model_l Z a).Domain
  short_normal : Sharp_measured_normal_map_d Z measure a short_map
  long_normal : Sharp_measured_normal_map_d Z measure a long_map
  same_map : short_map = long_map

/-- 每条实际相邻边可在两张历史图中分别读回，并在共同窗口及全命名类中比较。 -/
theoremₛ SharpMeasuredCodeHistory_d.step_agree_l
    {ω κ U zero A₀ n m F G s t a D : M.Domain}
    (short : SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ U zero A₀ n F)
    (long : SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ U zero A₀ m G)
    (cut : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F G n)
    (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) (above : M.mem ω κ) (measure : Nm_measure_d κ U)
    (empty : ∀ x, ¬ M.mem x zero) (next : M.SuccessorOf t s)
    (prior : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) s a F) (row : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) t D F) :
    M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) s a G ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) t D G ∧
      Nonempty (Sharp_measured_step_agreement_m (ZFC.models_zf_l C) ω κ U zero a D measure) := by
  have priorG := ((cut.2 s a).mp prior).2
  have rowG := ((cut.2 t D).mp row).2
  obtain ⟨left, baseL, codeL⟩ := short.measured_step_l (ZFC.models_zf_l C) hw card above measure empty next prior row
  obtain ⟨right, baseR, codeR⟩ := long.measured_step_l (ZFC.models_zf_l C) hw card above measure empty next priorG rowG
  obtain ⟨index, carrier, codes, relation, _, _⟩ := sharp_relative_measured_code_eq_l (ZFC.models_zf_l C) hw card.1 above measure
    left.index_ordinal right.index_ordinal left.layer right.layer left.height right.height left.src right.src
    left.empty right.empty left.large right.large left.indiscernible right.indiscernible left.code right.code
  have indL : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω left.c left.X zero a left.H := by
    simpa only [baseL] using left.indiscernible
  have indR : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω left.c left.X zero a right.H := by
    simpa only [codes, carrier, baseR] using right.indiscernible
  have realL : Sharp_relative_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω left.c left.X zero a left.H zero D := by
    simpa only [baseL, codeL] using left.code
  have realR : Sharp_relative_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω left.c left.X zero a right.H zero D := by
    simpa only [codes, carrier, baseR, codeR] using right.code
  obtain ⟨W, h, subL, subR, enum, inc, code, _, _⟩ :=
    sharp_relative_real_common_measure_l (ZFC.models_zf_l C) hw card.1 above measure left.large right.large empty indL indR realL realR
  obtain ⟨e, normalL⟩ := left.normal_map_l C above
  obtain ⟨f, normalR⟩ := right.normal_map_l C above
  exact ⟨priorG, rowG, ⟨{
    short_source := left
    long_source := right
    empty_names := ⟨baseL, baseR⟩
    codes := ⟨codeL, codeR⟩
    layer := ⟨index, carrier, codes, relation⟩
    window := ⟨W, h, subL, subR, enum, inc, code⟩
    short_map := e
    long_map := f
    short_normal := normalL
    long_normal := normalR
    same_map := normalL.unique_l normalR
  }⟩⟩

end YesMetaZFC.SetTheory.InnerModel
