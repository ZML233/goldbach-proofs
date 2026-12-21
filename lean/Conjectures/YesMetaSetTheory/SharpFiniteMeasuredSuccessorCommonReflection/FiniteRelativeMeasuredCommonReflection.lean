import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCommonReflection.FiniteRelativeMeasuredInitialTuple
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCommonReflection.FiniteRelativeMeasuredCofinalTruth

/-! # The same actual tail coordinates in both elementary inclusions and the common reflector -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} {Z : M.Models ZF}

/-- Both tuples come from one internal graph and reach the reflector by their own original inclusion. -/
def Sharp_measured_common_reflected_query_d {ω κ U zero a D : M.Domain} {measure : Nm_measure_d κ U}
    {edge : Sharp_measured_successor_readback_m Z ω κ U zero a D measure} {queries : List Lr_formula}
    (both : Sharp_measured_successor_reflection_m Z edge queries) {n : Nat} (p : LpExpandedFormula n) : Prop :=
  let A := edge.agreement.short_source
  let B := edge.agreement.long_source
  let nx : Nonempty {x // M.mem x A.X} := ⟨⟨a, A.name_mem⟩⟩
  let ny : Nonempty {x // M.mem x B.X} := ⟨⟨a, B.name_mem⟩⟩
  let ns : Nonempty {x // M.mem x (edge.short_window.image A.X)} := ⟨⟨a, edge.short_window.name_mem⟩⟩
  let nl : Nonempty {x // M.mem x (edge.long_window.image B.X)} := ⟨⟨a, edge.long_window.name_mem⟩⟩
  let nw : Nonempty {x // M.mem x both.reflection.carrier.val} := ⟨⟨a, both.reflection.name_mem⟩⟩
  let X := rt_model_l A.X nx
  let Y := rt_model_l B.X ny
  let S₀ := rt_model_l (edge.short_window.image A.X) ns
  let T₀ := rt_model_l (edge.long_window.image B.X) nl
  let W := rt_model_l both.reflection.carrier.val nw
  ∃ len q l F r num bit S s,
    Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l F r ∧ Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q num ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) num len bit ∧ M.mem bit ω ∧
    M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) s len S ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s len ∧
    M.MemberSubset S A.H ∧ M.MemberSubset S B.H ∧
    ∃ (g : Fin n → X.Domain) (h : Fin n → Y.Domain),
      (∀ i, (g i).val = (h i).val ∧ ∃ j, Num_d i.val j ∧ Rd_entry_d j (g i).val s) ∧
      (M.mem bit D ↔ lp_expanded_satisfies_l (fun x : W.Domain => M.mem x.val a)
        (image_env_l (M := S₀) (N := W) (both.reflection.layer_map_l both.short_inside (nx := ns) (ny := nw))
          (image_env_l (M := X) (N := S₀) (edge.short_window.source_inclusion_l (nx := nx) (ny := ns))
            (⟨g, fun _ => ⟨a, A.name_mem⟩⟩ : Env X n))) p) ∧
      (M.mem bit D ↔ lp_expanded_satisfies_l (fun x : W.Domain => M.mem x.val a)
        (image_env_l (M := T₀) (N := W) (both.reflection.layer_map_l both.long_inside (nx := nl) (ny := nw))
          (image_env_l (M := Y) (N := T₀) (edge.long_window.source_inclusion_l (nx := ny) (ny := nl))
            (⟨h, fun _ => ⟨a, B.name_mem⟩⟩ : Env Y n))) p)

private theorem sharp_reflect_initial_env_l {ω κ U a : M.Domain}
    {source : Sharp_relative_measured_source_m Z ω κ U a}
    (window : Sharp_relative_measured_window_m Z source) {queries : List Lr_formula}
    (reflection : Sharp_named_reflection_window_m Z a queries)
    (included : M.mem (window.image source.X) reflection.carrier.val)
    {ny : Nonempty {x // M.mem x (window.image source.X)}}
    {nw : Nonempty {x // M.mem x reflection.carrier.val}}
    (elementary : Pe_d (sharp_named_layer_class_map_l Z window.target_in_class_l (nx := ny)))
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed)
    (query : sharp_named_reflection_query_l p closed ∈ queries)
    (ρ : Env (rt_model_l (window.image source.X) ny) n) :
    lp_expanded_satisfies_l (fun x : (rt_model_l (window.image source.X) ny).Domain => M.mem x.val a) ρ p ↔
      lp_expanded_satisfies_l (fun x : (rt_model_l reflection.carrier.val nw).Domain => M.mem x.val a)
        (image_env_l (reflection.layer_map_l included (nx := ny) (ny := nw)) ρ) p :=
  (sharp_named_elementary_layer_class_l Z window.target_in_class_l
    (ja_value_trans_l (ZF.models_kpi_l Z) window.layer) window.name_mem elementary p closed ρ).trans
    (window.reflection_truth_l reflection included (nx := ny) (ny := nw) p closed query ρ).symm

variable (C : M.Models ZFC)

/-- A single internal tail graph gives both actual arguments for the unrestricted reflected query. -/
theoremₛ Sharp_measured_successor_reflection_m.read_common_initial_tuple_l
    {ω κ U zero a D : M.Domain} {measure : Nm_measure_d κ U}
    {edge : Sharp_measured_successor_readback_m (ZFC.models_zf_l C) ω κ U zero a D measure} {queries : List Lr_formula}
    (both : Sharp_measured_successor_reflection_m (ZFC.models_zf_l C) edge queries) (above : M.mem ω κ)
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed)
    (query : sharp_named_reflection_query_l p closed ∈ queries) :
    Sharp_measured_common_reflected_query_d both p := by
  obtain ⟨len, q, l, F, r, num, bit, S, s, arity, form, number, pair, nat,
    tuple, increasing, sA, sB, g, h, rows, short, long⟩ := edge.read_common_initial_tuple_l C above p closed
  obtain ⟨_, _, shortElem, longElem⟩ := edge.cofinal_window_elementary_l C above
  let A := edge.agreement.short_source
  let B := edge.agreement.long_source
  let ns : Nonempty {x // M.mem x (edge.short_window.image A.X)} := ⟨⟨a, edge.short_window.name_mem⟩⟩
  let nl : Nonempty {x // M.mem x (edge.long_window.image B.X)} := ⟨⟨a, edge.long_window.name_mem⟩⟩
  let nw : Nonempty {x // M.mem x both.reflection.carrier.val} := ⟨⟨a, both.reflection.name_mem⟩⟩
  let shortEnv : Env (rt_model_l (edge.short_window.image A.X) ns) n :=
    image_env_l (edge.short_window.source_inclusion_l (nx := ⟨⟨a, A.name_mem⟩⟩) (ny := ns))
      ⟨g, fun _ => ⟨a, A.name_mem⟩⟩
  let longEnv : Env (rt_model_l (edge.long_window.image B.X) nl) n :=
    image_env_l (edge.long_window.source_inclusion_l (nx := ⟨⟨a, B.name_mem⟩⟩) (ny := nl))
      ⟨h, fun _ => ⟨a, B.name_mem⟩⟩
  exact ⟨len, q, l, F, r, num, bit, S, s, arity, form, number, pair, nat,
    tuple, increasing, sA, sB, g, h, rows,
    short.trans (sharp_reflect_initial_env_l edge.short_window both.reflection both.short_inside
      (ny := ns) (nw := nw) shortElem p closed query shortEnv),
    long.trans (sharp_reflect_initial_env_l edge.long_window both.reflection both.long_inside
      (ny := nl) (nw := nw) longElem p closed query longEnv)⟩

/-- Every positive successor below the shorter length supplies a joint tail for each listed query. -/
theoremₛ Sharp_pure_real_d.measured_common_reflected_named_prefix_l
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
                Sharp_measured_common_reflected_query_d both p := by
  obtain ⟨F, G, short, long, cut, edges⟩ :=
    code.measured_reflected_named_prefix_l C hw card above measure empty nω mω zeroIn proper
  refine ⟨F, G, short, long, cut, ?_⟩
  intro s t next inside
  obtain ⟨a, D, prevF, rowF, prevG, rowG, edge, named, reflect⟩ := edges next inside
  refine ⟨a, D, prevF, rowF, prevG, rowG, edge, named, ?_⟩
  intro queries
  obtain ⟨both⟩ := reflect queries
  exact ⟨both, fun p closed query => both.read_common_initial_tuple_l C above p closed query⟩

end YesMetaZFC.SetTheory.InnerModel
