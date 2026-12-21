import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCommonReflection.FiniteRelativeMeasuredClassTruth
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.RelativeNamedFiniteReflection

/-! # 同一个实历史后继的命名反射与正规轨道 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 对任意有限的命名公式，两份真实目标窗中的同位实参进入同一个反射层。 -/
structure Sharp_measured_successor_reflection_m {ω κ U zero a D : M.Domain}
    {measure : Nm_measure_d κ U} (edge : Sharp_measured_successor_readback_m Z ω κ U zero a D measure)
    (queries : List Lr_formula) where
  reflection : Sharp_named_reflection_window_m Z a queries
  short_inside : M.mem (edge.short_window.image edge.agreement.short_source.X) reflection.carrier.val
  long_inside : M.mem (edge.long_window.image edge.agreement.long_source.X) reflection.carrier.val

variable {Z}

theoremₛ Sharp_measured_successor_readback_m.shared_reflection_l
    {ω κ U zero a D : M.Domain} {measure : Nm_measure_d κ U}
    (edge : Sharp_measured_successor_readback_m Z ω κ U zero a D measure) (queries : List Lr_formula) :
    Nonempty (Sharp_measured_successor_reflection_m Z edge queries) := by
  obtain ⟨reflection, short⟩ := edge.short_window.finite_named_reflection_l queries
  exact ⟨⟨reflection, short, edge.same_layer ▸ short⟩⟩

private theorem sharp_measured_named_env_congr_l {a : M.Domain}
    {n : Nat} {ρ η : Env (ja_model_l Z a) n} (same : ρ.bound = η.bound)
    (name : (ja_model_l Z a).Domain) (named : name.val = a)
    (p : LpExpandedFormula n) (closed : p.FreeClosed) :
    lp_expanded_satisfies_l (fun x : (ja_model_l Z a).Domain => M.mem x.val a) ρ p ↔
    lp_expanded_satisfies_l (fun x : (ja_model_l Z a).Domain => M.mem x.val a) η p := by
  let q := sharp_named_formula_m p (.newest : Term (n + 1)) (fun i => .bound i.succ)
  have cq := sharp_named_formula_closed_l p closed (.newest : Term (n + 1)) (fun i => .bound i.succ)
    rfl (fun _ => rfl)
  have same' : (ρ.push name).bound = (η.push name).bound :=
    funext (Fin.cases rfl (fun i => congrFun same i))
  have ext := (ja_model_zf_l Z a).1
  have left := sharp_named_formula_sat_l ext p closed name .newest (fun i => .bound i.succ)
    (ρ.push name) ρ rfl (fun _ => rfl)
  have right := sharp_named_formula_sat_l ext p closed name .newest (fun i => .bound i.succ)
    (η.push name) η rfl (fun _ => rfl)
  have read : lp_expanded_satisfies_l (fun x : (ja_model_l Z a).Domain => M.mem x.val name.val) ρ p ↔
      lp_expanded_satisfies_l (fun x : (ja_model_l Z a).Domain => M.mem x.val name.val) η p :=
    left.symm.trans ((Formula.closed_env_l q cq same').trans right)
  simpa only [named] using read

/-- 真假均由同一全类解释，位置保持到每一次实际正规移位。 -/
theoremₛ Sharp_measured_successor_reflection_m.read_same_positions_l
    {ω κ U zero a D : M.Domain} {measure : Nm_measure_d κ U}
    {edge : Sharp_measured_successor_readback_m Z ω κ U zero a D measure} {queries : List Lr_formula}
    (both : Sharp_measured_successor_reflection_m Z edge queries)
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed)
    (query : sharp_named_reflection_query_l p closed ∈ queries) :
    let L := ja_model_l Z a
    let X := edge.short_window.image edge.agreement.short_source.X
    let Y := edge.long_window.image edge.agreement.long_source.X
    let S := rt_model_l X ⟨⟨a, edge.short_window.name_mem⟩⟩
    let T := rt_model_l Y ⟨⟨a, edge.long_window.name_mem⟩⟩
    let W := rt_model_l both.reflection.carrier.val ⟨⟨a, both.reflection.name_mem⟩⟩
    ∀ (ρ : Env S n) (η : Env T n), (∀ i, (ρ.bound i).val = (η.bound i).val) →
      ∀ k : Nat,
        (lp_expanded_satisfies_l (fun x : W.Domain => M.mem x.val a)
          (image_env_l (both.reflection.layer_map_l both.short_inside) ρ) p ↔
          lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val a)
            (Nat.rec (image_env_l (sharp_named_layer_class_map_l Z edge.long_window.target_in_class_l) η)
              (fun _ ξ => image_env_l edge.short_window.shift ξ) k) p) ∧
        (lp_expanded_satisfies_l (fun x : W.Domain => M.mem x.val a)
          (image_env_l (both.reflection.layer_map_l both.long_inside) η) p ↔
          lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val a)
            (Nat.rec (image_env_l (sharp_named_layer_class_map_l Z edge.short_window.target_in_class_l) ρ)
              (fun _ ξ => image_env_l edge.short_window.shift ξ) k) p) := by
  dsimp only
  intro ρ η aligned k
  let L := ja_model_l Z a
  let U := both.reflection.carrier.val
  let nu : Nonempty {x // M.mem x U} := ⟨⟨a, both.reflection.name_mem⟩⟩
  let ρL : Env L n := image_env_l (sharp_named_layer_class_map_l Z edge.short_window.target_in_class_l) ρ
  let ηL : Env L n := image_env_l (sharp_named_layer_class_map_l Z edge.long_window.target_in_class_l) η
  let name : L.Domain := ⟨a, sharp_relative_em_real_in_l Z edge.agreement.short_source.omega
    edge.agreement.short_source.real⟩
  have same : ρL.bound = ηL.bound := funext (fun i => Subtype.ext (aligned i))
  have agree := sharp_measured_named_env_congr_l same name rfl p closed
  have orbit (ξ : Env L n) (k : Nat) :
      lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val a) ξ p ↔
        lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val a)
          (Nat.rec ξ (fun _ τ => image_env_l edge.short_window.shift τ) k) p := by
    induction k with
    | zero => exact Iff.rfl
    | succ k ih => exact ih.trans (edge.normal.expanded p closed _)
  have left := edge.short_window.reflection_truth_l both.reflection both.short_inside (ny := nu) p closed query ρ
  have right := edge.long_window.reflection_truth_l both.reflection both.long_inside (ny := nu) p closed query η
  exact ⟨left.trans (agree.trans (orbit ηL k)), right.trans (agree.symm.trans (orbit ρL k))⟩

/-- 有界命名查询从同一个原实数位读取共用反射层的两个实际元组。 -/
theoremₛ Sharp_measured_successor_reflection_m.read_bounded_bit_l
    {ω κ U zero a D : M.Domain} {measure : Nm_measure_d κ U}
    {edge : Sharp_measured_successor_readback_m Z ω κ U zero a D measure} {queries : List Lr_formula}
    (both : Sharp_measured_successor_reflection_m Z edge queries)
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed)
    (query : sharp_named_reflection_query_l p closed ∈ queries)
    (bounded : (sharp_named_formula_m p (.newest : Term (n + 1)) (fun i => .bound i.succ)).IsDelta0) :
    let S := rt_model_l (edge.short_window.image edge.agreement.short_source.X) ⟨⟨a, edge.short_window.name_mem⟩⟩
    let T := rt_model_l (edge.long_window.image edge.agreement.long_source.X) ⟨⟨a, edge.long_window.name_mem⟩⟩
    let W := rt_model_l both.reflection.carrier.val ⟨⟨a, both.reflection.name_mem⟩⟩
    ∃ len q l F r num bit, Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l F r ∧
      Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q num ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) num len bit ∧ M.mem bit ω ∧
      (∀ g : Fin n → S.Domain, (∀ i, M.mem (g i).val (edge.short_window.image edge.agreement.short_source.H)) →
        (∀ i j, i < j → M.mem (g i).val (g j).val) →
        (M.mem bit D ↔ lp_expanded_satisfies_l (fun x : W.Domain => M.mem x.val a)
          (image_env_l (both.reflection.layer_map_l both.short_inside)
            ⟨g, fun _ => ⟨a, edge.short_window.name_mem⟩⟩) p)) ∧
      (∀ g : Fin n → T.Domain, (∀ i, M.mem (g i).val (edge.long_window.image edge.agreement.long_source.H)) →
        (∀ i j, i < j → M.mem (g i).val (g j).val) →
        (M.mem bit D ↔ lp_expanded_satisfies_l (fun x : W.Domain => M.mem x.val a)
          (image_env_l (both.reflection.layer_map_l both.long_inside)
            ⟨g, fun _ => ⟨a, edge.long_window.name_mem⟩⟩) p)) := by
  obtain ⟨len, q, l, F, r, num, bit, arity, formula, number, pair, nat, _, _, short, long⟩ :=
    edge.read_bounded_class_l p closed bounded
  let nw : Nonempty {x // M.mem x both.reflection.carrier.val} := ⟨⟨a, both.reflection.name_mem⟩⟩
  refine ⟨len, q, l, F, r, num, bit, arity, formula, number, pair, nat, ?_, ?_⟩
  · intro g inH inc
    exact (short g inH inc 0).trans (edge.short_window.reflection_truth_l both.reflection both.short_inside
      (ny := nw) p closed query ⟨g, fun _ => ⟨a, edge.short_window.name_mem⟩⟩).symm
  · intro g inH inc
    exact (long g inH inc 0).trans (edge.long_window.reflection_truth_l both.reflection both.long_inside
      (ny := nw) p closed query ⟨g, fun _ => ⟨a, edge.long_window.name_mem⟩⟩).symm

/-- 在正规轨道上，任意有限赋值中低于原临界点的实参逐位固定。 -/
theoremₛ Sharp_measured_successor_readback_m.fixed_parameters_l
    {ω κ U zero a D : M.Domain} {measure : Nm_measure_d κ U}
    (edge : Sharp_measured_successor_readback_m Z ω κ U zero a D measure)
    {n : Nat} (ρ : Env (ja_model_l Z a) n) (i : Fin n) (low : M.mem (ρ.bound i).val κ) :
    ∀ k : Nat,
      (Nat.rec (motive := fun _ => Env (ja_model_l Z a) n) ρ
        (fun _ τ => image_env_l edge.short_window.shift τ) k).bound i = ρ.bound i := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (congrArg edge.short_window.shift ih).trans (edge.normal.fixed_below (ρ.bound i) low)

variable (C : M.Models ZFC)

/-- 同一内部有限真前缀的每条正后继，同时具有完整原码和原实参的实际反射层。 -/
theoremₛ Sharp_pure_real_d.measured_reflected_named_prefix_l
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
            ∀ queries, Nonempty (Sharp_measured_successor_reflection_m (ZFC.models_zf_l C) edge queries) := by
  obtain ⟨F, G, short, long, cut, edges⟩ :=
    code.measured_named_code_prefix_l C hw card above measure empty nω mω zeroIn proper
  refine ⟨F, G, short, long, cut, ?_⟩
  intro s t next inside
  obtain ⟨a, D, prevF, rowF, prevG, rowG, edge, codes⟩ := edges next inside
  exact ⟨a, D, prevF, rowF, prevG, rowG, edge, codes, edge.shared_reflection_l⟩

/-- 同一个三行真前缀的两个具名后继分别保留自己的实数、窗口和反射真值接口。 -/
theoremₛ Sharp_pure_real_d.measured_two_reflected_named_successors_l
    {ω κ U X R H A₀ : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω X R H A₀)
    (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) (above : M.mem ω κ)
    (measure : Nm_measure_d κ U) (queries : List Lr_formula) :
    ∃ zero one two n m F G A₁ A₂,
      M.SuccessorOf one zero ∧ M.SuccessorOf two one ∧ M.SuccessorOf n two ∧ M.SuccessorOf m n ∧
      SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ U zero A₀ n F ∧
      SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ U zero A₀ m G ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F G n ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) one A₁ F ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) two A₂ F ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) one A₁ G ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) two A₂ G ∧
      ∃ (first : Sharp_measured_successor_readback_m (ZFC.models_zf_l C) ω κ U zero A₀ A₁ measure)
        (second : Sharp_measured_successor_readback_m (ZFC.models_zf_l C) ω κ U zero A₁ A₂ measure),
        Sharp_measured_successor_named_code_d (ZFC.models_zf_l C) first ∧ Sharp_measured_successor_named_code_d (ZFC.models_zf_l C) second ∧
        Nonempty (Sharp_measured_successor_reflection_m (ZFC.models_zf_l C) first queries) ∧
        Nonempty (Sharp_measured_successor_reflection_m (ZFC.models_zf_l C) second queries) := by
  obtain ⟨zero, one, two, n, m, F, G, A₁, A₂, _, nextOne, nextTwo, nextN, nextM,
    short, long, cut, oneF, twoF, oneG, twoG, first, second, _, _⟩ :=
    code.measured_two_successors_readback_l C hw card above measure
  exact ⟨zero, one, two, n, m, F, G, A₁, A₂, nextOne, nextTwo, nextN, nextM,
    short, long, cut, oneF, twoF, oneG, twoG, first, second,
    first.named_code_l C above, second.named_code_l C above, first.shared_reflection_l queries,
    second.shared_reflection_l queries⟩

end YesMetaZFC.SetTheory.InnerModel
