import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorReadback.FiniteRelativeMeasuredStepCoherence
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorReadback.MeasuredNamedTruth

/-! # 有限历史在两个实际命名窗口的共同读回 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 目标层元组的命名真值及全类中该层查询的每次有限移位。 -/
def Sharp_measured_named_tuple_read_d {ω κ U a : M.Domain}
    {source : Sharp_relative_measured_source_m Z ω κ U a}
    (window : Sharp_relative_measured_window_m Z source)
    (shift : (ja_model_l Z a).Domain → (ja_model_l Z a).Domain)
    (D bit : M.Domain) {n : Nat} (p : LpExpandedFormula n)
    (g : Fin n → {x // M.mem x (window.image source.X)}) : Prop :=
  let T := rt_model_l (window.image source.X) ⟨⟨a, window.name_mem⟩⟩
  let ρ : Env T n := ⟨g, fun _ => ⟨a, window.name_mem⟩⟩
  let η := sharp_named_layer_env_l Z window.target_in_class_l window.name_mem ρ
  (M.mem bit D ↔ lp_expanded_satisfies_l (fun x : T.Domain => M.mem x.val a) ρ p) ∧
  ∀ k : Nat, M.mem bit D ↔ Formula.satisfies
    (Nat.rec η (fun _ τ => image_env_l shift τ) k) (sharp_named_layer_query_m p)

/-- 同一个码位适用于目标窗口中的每个递增元组。 -/
def Sharp_measured_named_target_read_d {ω κ U a : M.Domain}
    {source : Sharp_relative_measured_source_m Z ω κ U a}
    (window : Sharp_relative_measured_window_m Z source)
    (shift : (ja_model_l Z a).Domain → (ja_model_l Z a).Domain)
    (D bit : M.Domain) {n : Nat} (p : LpExpandedFormula n) : Prop :=
  let T := rt_model_l (window.image source.X) ⟨⟨a, window.name_mem⟩⟩
  ∀ (g : Fin n → T.Domain), (∀ i, M.mem (g i).val (window.image source.H)) →
    (∀ i j, i < j → M.mem (g i).val (g j).val) →
    Sharp_measured_named_tuple_read_d Z window shift D bit p g

/-- 从原层开始读位，并用该窗的局部图识别第一次移位的层与实参。 -/
def Sharp_measured_named_source_read_d {ω κ U a : M.Domain}
    {source : Sharp_relative_measured_source_m Z ω κ U a}
    (window : Sharp_relative_measured_window_m Z source)
    (shift : (ja_model_l Z a).Domain → (ja_model_l Z a).Domain)
    (D bit : M.Domain) {n : Nat} (p : LpExpandedFormula n) : Prop :=
  let nx : Nonempty {x // M.mem x source.X} := ⟨⟨a, source.name_mem⟩⟩
  let nt : Nonempty {x // M.mem x (window.image source.X)} := ⟨⟨a, window.name_mem⟩⟩
  let S := rt_model_l source.X nx
  ∀ (g : Fin n → S.Domain), (∀ i, M.mem (g i).val source.H) →
    (∀ i j, i < j → M.mem (g i).val (g j).val) →
    let ρ : Env S n := ⟨g, fun _ => ⟨a, source.name_mem⟩⟩
    let η := sharp_named_layer_env_l Z (source.in_class_l Z) source.name_mem ρ
    (M.mem bit D ↔ lp_expanded_satisfies_l (fun x : S.Domain => M.mem x.val a) ρ p) ∧
    (∀ k : Nat, M.mem bit D ↔ Formula.satisfies
      (Nat.rec η (fun _ τ => image_env_l shift τ) k) (sharp_named_layer_query_m p)) ∧
    (M.mem bit D ↔ Formula.satisfies
      (sharp_named_layer_env_l Z window.target_in_class_l window.name_mem
        (image_env_l (window.local_map_l (ny := nt)) ρ)) (sharp_named_layer_query_m p))

private theorem sharp_measured_layer_orbit_l {Z : M.Models ZF} {a D bit : M.Domain}
    {shift : (ja_model_l Z a).Domain → (ja_model_l Z a).Domain}
    (elementary : Pe_d (M := ja_model_l Z a) (N := ja_model_l Z a) shift)
    {n : Nat} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (η : Env (ja_model_l Z a) n) (start : M.mem bit D ↔ Formula.satisfies η φ) :
    ∀ k : Nat, M.mem bit D ↔ Formula.satisfies
      (Nat.rec η (fun _ τ => image_env_l shift τ) k) φ := by
  intro k
  induction k with
  | zero => exact start
  | succ k ih => exact ih.trans (elementary φ closed _)

private theorem sharp_measured_source_read_l {Z} {ω κ U a D bit : M.Domain}
    {source : Sharp_relative_measured_source_m Z ω κ U a}
    (window : Sharp_relative_measured_window_m Z source) {n : Nat}
    (p : LpExpandedFormula n) (closed : p.FreeClosed)
    (read : Sharp_named_window_bit_d (nx := ⟨⟨a, source.name_mem⟩⟩)
      source.H a D bit source.name_mem p) :
    Sharp_measured_named_source_read_d Z window window.shift D bit p := by
  let nx : Nonempty {x // M.mem x source.X} := ⟨⟨a, source.name_mem⟩⟩
  let nt : Nonempty {x // M.mem x (window.image source.X)} := ⟨⟨a, window.name_mem⟩⟩
  let S := rt_model_l source.X nx
  intro g inH ordered
  let ρ : Env S n := ⟨g, fun _ => ⟨a, source.name_mem⟩⟩
  let η := sharp_named_layer_env_l Z (source.in_class_l Z) source.name_mem ρ
  let φ := sharp_named_layer_query_m p
  have named := read g inH ordered
  have transitive := ja_value_trans_l (ZF.models_kpi_l Z) source.layer
  have start : M.mem bit D ↔ Formula.satisfies η φ :=
    named.trans (sharp_named_layer_query_sat_l Z (source.in_class_l Z) transitive
      source.name_mem p closed ρ).symm
  have orbit := sharp_measured_layer_orbit_l (Z := Z) (a := a) (shift := window.shift) window.elementary φ
    (sharp_named_layer_query_closed_l p closed) η start
  refine ⟨named, orbit, ?_⟩
  have successor : M.mem bit D ↔ Formula.satisfies (image_env_l window.shift η) φ := orbit 1
  change M.mem bit D ↔ Formula.satisfies (sharp_named_layer_env_l Z window.target_in_class_l
    window.name_mem (image_env_l (window.local_map_l (ny := nt)) ρ)) φ
  rw [← window.layer_env_shift_l (ny := nt) ρ]
  exact successor

private theorem sharp_measured_target_read_l {Z} {ω κ U a D bit : M.Domain}
    {source : Sharp_relative_measured_source_m Z ω κ U a}
    (window : Sharp_relative_measured_window_m Z source) {n : Nat}
    (p : LpExpandedFormula n) (closed : p.FreeClosed)
    (read : Sharp_named_window_bit_d (nx := ⟨⟨a, window.name_mem⟩⟩)
      (window.image source.H) a D bit window.name_mem p) :
    Sharp_measured_named_target_read_d Z window window.shift D bit p := by
  let nt : Nonempty {x // M.mem x (window.image source.X)} := ⟨⟨a, window.name_mem⟩⟩
  let T := rt_model_l (window.image source.X) nt
  intro g inH ordered
  let ρ : Env T n := ⟨g, fun _ => ⟨a, window.name_mem⟩⟩
  let η := sharp_named_layer_env_l Z window.target_in_class_l window.name_mem ρ
  let φ := sharp_named_layer_query_m p
  have named := read g inH ordered
  have transitive := ja_value_trans_l (ZF.models_kpi_l Z) window.layer
  have start : M.mem bit D ↔ Formula.satisfies η φ :=
    named.trans (sharp_named_layer_query_sat_l Z window.target_in_class_l transitive
      window.name_mem p closed ρ).symm
  exact ⟨named, sharp_measured_layer_orbit_l (Z := Z) (a := a) (shift := window.shift) window.elementary φ
    (sharp_named_layer_query_closed_l p closed) η start⟩

/-- 每个标准元数从共同窗口的实际枚举中取一个递增元组，两份读码在这个元组相遇。 -/
private theorem sharp_named_common_bit_l {ω X Y H G W h a D E v w : M.Domain}
    {nx : Nonempty {x // M.mem x X}} {ny : Nonempty {x // M.mem x Y}}
    {ha : M.mem a X} {hb : M.mem a Y} {n : Nat} {p : LpExpandedFormula n}
    (hw : M.IsOmega ω) (sameLayer : X = Y)
    (intoX : M.MemberSubset W X) (intoH : M.MemberSubset W H) (intoG : M.MemberSubset W G)
    (enum : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) h ω W) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) h ω)
    (left : Sharp_named_window_bit_d (nx := nx) H a D v ha p)
    (right : Sharp_named_window_bit_d (nx := ny) G a E w hb p) :
    M.mem v D ↔ M.mem w E := by
  subst Y
  have numerals (i : Fin n) : ∃ j : M.Domain, Num_d i.val j := num_exists_l (ZF.modelsKP Z) i.val
  obtain ⟨index, indexed⟩ := Classical.axiomOfChoice numerals
  have inOmega (i : Fin n) : M.mem (index i) ω := num_mem_l Z.1 hw (indexed i)
  have rows (i : Fin n) : ∃ x, M.mem x W ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) (index i) x h :=
    enum.1.1.2.2 (index i) (inOmega i)
  obtain ⟨coords, points⟩ := Classical.axiomOfChoice rows
  let g (i : Fin n) : (rt_model_l X nx).Domain := ⟨coords i, intoX _ (points i).1⟩
  have ordered (i j : Fin n) (lt : i < j) : M.mem (g i).val (g j).val :=
    inc.2 (index i) (inOmega i) (index j) (inOmega j)
      (num_lt_l Z.1 (indexed i) (indexed j) lt) _ _ (points i).2 (points j).2
  exact (left g (fun i => intoH _ (points i).1) ordered).trans
    (right g (fun i => intoG _ (points i).1) ordered).symm

private theorem sharp_measured_window_shift_eq_l {Z} {ω κ U a : M.Domain}
    {source : Sharp_relative_measured_source_m Z ω κ U a}
    (window : Sharp_relative_measured_window_m Z source)
    {measure : Nm_measure_d κ U} {e : (ja_model_l Z a).Domain → (ja_model_l Z a).Domain}
    (map : Sharp_measured_normal_map_d Z measure a e) : window.shift = e :=
  funext fun x => Subtype.ext ((window.action x).trans
    (Nu_diagonal_value_d.unique_l (window.diagonal x.val) (map.diagonal x)))

/-- 两张历史图的同一边共用正规对角。原公式的一个码位同时读取两次目标窗。 -/
structure Sharp_measured_successor_readback_m (ω κ U zero a D : M.Domain)
    (measure : Nm_measure_d κ U) where
  agreement : Sharp_measured_step_agreement_m Z ω κ U zero a D measure
  short_window : Sharp_relative_measured_window_m Z agreement.short_source
  long_window : Sharp_relative_measured_window_m Z agreement.long_source
  normal : Sharp_measured_normal_map_d Z measure a short_window.shift
  same_shift : short_window.shift = long_window.shift
  same_layer : short_window.image agreement.short_source.X =
    long_window.image agreement.long_source.X
  critical_rows : Rd_entry_d κ κ (short_window.image agreement.short_source.E) ∧
    Rd_entry_d κ κ (long_window.image agreement.long_source.E)
  read : ∀ {n : Nat} (p : LpExpandedFormula n), p.FreeClosed →
    ∃ len q l P r num bit,
      Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l P r ∧ Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q num ∧
      Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) num len bit ∧ M.mem bit ω ∧
      Sharp_measured_named_source_read_d Z short_window short_window.shift D bit p ∧
      Sharp_measured_named_source_read_d Z long_window short_window.shift D bit p ∧
      Sharp_measured_named_target_read_d Z short_window short_window.shift D bit p ∧
      Sharp_measured_named_target_read_d Z long_window short_window.shift D bit p

variable (C : M.Models ZFC)

/-- 两次独立窗口构造后，使用共同源元组让同一个编译见证读取两边的目标层与轨道。 -/
theoremₛ Sharp_measured_step_agreement_m.successor_readback_l
    {ω κ U zero a D : M.Domain} {measure : Nm_measure_d κ U}
    (agreement : Sharp_measured_step_agreement_m (ZFC.models_zf_l C) ω κ U zero a D measure)
    (above : M.mem ω κ) :
    Nonempty (Sharp_measured_successor_readback_m (ZFC.models_zf_l C) ω κ U zero a D measure) := by
  obtain ⟨left⟩ := agreement.short_source.normal_window_l C above
  obtain ⟨right⟩ := agreement.long_source.normal_window_l C above
  have leftMap := sharp_measured_window_shift_eq_l left agreement.short_normal
  have rightMap := sharp_measured_window_shift_eq_l right agreement.long_normal
  have sameShift := leftMap.trans (agreement.same_map.trans rightMap.symm)
  have sameImage : left.image = right.image :=
    funext fun x => Nu_diagonal_value_d.unique_l (left.diagonal x) (right.diagonal x)
  have sameLayer : left.image agreement.short_source.X = right.image agreement.long_source.X :=
    (congrFun sameImage agreement.short_source.X).trans (congrArg right.image agreement.layer.2.1)
  refine ⟨{
    agreement := agreement
    short_window := left
    long_window := right
    normal := leftMap.symm ▸ agreement.short_normal
    same_shift := sameShift
    same_layer := sameLayer
    critical_rows := ⟨left.critical_at_index_l, right.critical_at_index_l⟩
    read := ?_
  }⟩
  intro n p closed
  let nx : Nonempty {x // M.mem x agreement.short_source.X} :=
    ⟨⟨a, agreement.short_source.name_mem⟩⟩
  let ny : Nonempty {x // M.mem x agreement.long_source.X} :=
    ⟨⟨a, agreement.long_source.name_mem⟩⟩
  let nt : Nonempty {x // M.mem x (left.image agreement.short_source.X)} :=
    ⟨⟨a, left.name_mem⟩⟩
  let ns : Nonempty {x // M.mem x (right.image agreement.long_source.X)} :=
    ⟨⟨a, right.name_mem⟩⟩
  obtain ⟨len, q, l, P, r, num, bit, arity, form, number, pair, bitω, leftRead, leftTarget⟩ :=
    left.read_expanded_l (nx := nx) (ny := nt) p closed
  obtain ⟨_, _, _, _, _, _, otherBit, _, _, _, _, _, rightRead, rightTarget⟩ :=
    right.read_expanded_l (nx := ny) (ny := ns) p closed
  obtain ⟨W, h, intoH, intoG, enum, inc, _⟩ := agreement.window
  have cap := (agreement.short_source.cofinal_l (ZFC.models_zf_l C)).2.1
  have intoX : M.MemberSubset W agreement.short_source.X :=
    fun x hx => ((agreement.short_source.height x).mp (cap x (intoH x hx))).1
  have compare := sharp_named_common_bit_l (ZFC.models_zf_l C) agreement.short_source.omega agreement.layer.2.1
    intoX intoH intoG enum inc leftRead rightRead
  have fromLeft := sharp_measured_source_read_l left p closed leftRead
  have fromRight : Sharp_measured_named_source_read_d (ZFC.models_zf_l C) right right.shift agreement.short_source.D bit p := by
    apply sharp_measured_source_read_l right p closed
    intro g inH ordered
    exact compare.trans (rightRead g inH ordered)
  have onLeft := sharp_measured_target_read_l left p closed leftTarget
  have onRight : Sharp_measured_named_target_read_d (ZFC.models_zf_l C) right right.shift agreement.short_source.D bit p := by
    apply sharp_measured_target_read_l right p closed
    intro g inH ordered
    exact compare.trans (rightTarget g inH ordered)
  refine ⟨len, q, l, P, r, num, bit, arity, form, number, pair, bitω, ?_, ?_, ?_, ?_⟩
  · simpa only [agreement.codes.1] using fromLeft
  · rw [sameShift]
    simpa only [agreement.codes.1] using fromRight
  · simpa only [agreement.codes.1] using onLeft
  · rw [sameShift]
    simpa only [agreement.codes.1] using onRight

end YesMetaZFC.SetTheory.InnerModel
