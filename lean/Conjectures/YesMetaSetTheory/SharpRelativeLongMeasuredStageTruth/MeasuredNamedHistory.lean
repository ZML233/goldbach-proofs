import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorReadback.MeasuredNamedTruth

/-! # 正规种子的原位查询与内部有限历史 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}}

/-- 在原测度的 κ 行直接读取同一个位。该点在原尾列之外，仍参加全类的真值轨道。 -/
theoremₛ Sharp_relative_measured_window_m.critical_query_l
    {Z : M.Models ZF} {ω κ U a : M.Domain}
    {source : Sharp_relative_measured_source_m Z ω κ U a}
    (window : Sharp_relative_measured_window_m Z source)
    {ny : Nonempty {x // M.mem x (window.image source.X)}}
    (p : LpExpandedFormula 1) (closed : p.FreeClosed) :
    let T := rt_model_l (window.image source.X) ny
    ∃ (critical : T.Domain) (len q l F r num bit : M.Domain),
      critical.val = κ ∧ Rd_entry_d κ critical.val (window.image source.E) ∧
      Num_d 1 len ∧ Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l F r ∧
      Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q num ∧
      Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) num len bit ∧ M.mem bit ω ∧
      let ρ : Env T 1 := ⟨fun _ => critical, fun _ => ⟨a, window.name_mem⟩⟩
      let η := sharp_named_layer_env_l Z window.target_in_class_l window.name_mem ρ
      (M.mem bit source.D ↔ lp_expanded_satisfies_l (fun x : T.Domain => M.mem x.val a) ρ p) ∧
      ∀ k : Nat, M.mem bit source.D ↔ Formula.satisfies
        (Nat.rec η (fun _ τ => image_env_l window.shift τ) k) (sharp_named_layer_query_m p) := by
  let nx : Nonempty {x // M.mem x source.X} := ⟨⟨a, source.name_mem⟩⟩
  let T := rt_model_l (window.image source.X) ny
  let critical : T.Domain := ⟨κ, window.inside κ window.critical_in_window⟩
  obtain ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat, _, read⟩ :=
    window.read_expanded_l (nx := nx) (ny := ny) p closed
  let ρ : Env T 1 := ⟨fun _ => critical, fun _ => ⟨a, window.name_mem⟩⟩
  let η := sharp_named_layer_env_l Z window.target_in_class_l window.name_mem ρ
  let φ := sharp_named_layer_query_m p
  have cφ := sharp_named_layer_query_closed_l p closed
  have namedRead : M.mem bit source.D ↔
      lp_expanded_satisfies_l (fun x : T.Domain => M.mem x.val a) ρ p :=
    read (fun _ => critical) (fun _ => window.critical_in_window) (fun i j lt => (by omega : False).elim)
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) window.layer
  have start : M.mem bit source.D ↔ Formula.satisfies η φ :=
    namedRead.trans (sharp_named_layer_query_sat_l Z window.target_in_class_l tr
      window.name_mem p closed ρ).symm
  refine ⟨critical, len, q, l, F, r, num, bit, rfl, window.critical_at_index_l, arity,
    form, number, pair, nat, namedRead, ?_⟩
  intro k
  change M.mem bit source.D ↔ Formula.satisfies
    (Nat.rec η (fun _ τ => image_env_l window.shift τ) k) φ
  induction k with
  | zero => exact start
  | succ k ih => exact ih.trans (window.elementary φ cφ _)

variable (C : M.Models ZFC)

/-- 从实际历史的相邻两行取出相对目标层和全类移位，原位查询沿历史中的后继实数读取。 -/
theoremₛ SharpMeasuredCodeHistory_d.normal_window_step_l
    {ω κ U zero A₀ length F s t a D : M.Domain}
    (history : SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ U zero A₀ length F)
    (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) (above : M.mem ω κ)
    (measure : Nm_measure_d κ U) (empty : ∀ x, ¬ M.mem x zero) (next : M.SuccessorOf t s)
    (prior : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) s a F) (row : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) t D F) :
    ∃ (source : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U a)
      (window : Sharp_relative_measured_window_m (ZFC.models_zf_l C) source),
      source.B = zero ∧ source.D = D ∧ Sharp_measured_real_embedding_d (ZFC.models_zf_l C) κ a ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) source.E (window.image source.E) κ ∧
      ∀ (p : LpExpandedFormula 1), p.FreeClosed →
        let nt : Nonempty {x // M.mem x (window.image source.X)} := ⟨⟨a, window.name_mem⟩⟩
        let T := rt_model_l (window.image source.X) nt
        ∃ (critical : T.Domain) (len q l P r num bit : M.Domain), critical.val = κ ∧
          Rd_entry_d κ critical.val (window.image source.E) ∧
          Num_d 1 len ∧ Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω q l P r ∧ Sc_num_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω q num ∧
          Oc_pair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) num len bit ∧ M.mem bit ω ∧
          let ρ : Env T 1 := ⟨fun _ => critical, fun _ => ⟨a, window.name_mem⟩⟩
          let η := sharp_named_layer_env_l (ZFC.models_zf_l C) window.target_in_class_l window.name_mem ρ
          (M.mem bit D ↔ lp_expanded_satisfies_l (fun x : T.Domain => M.mem x.val a) ρ p) ∧
          ∀ k : Nat, M.mem bit D ↔ Formula.satisfies
            (Nat.rec η (fun _ τ => image_env_l window.shift τ) k) (sharp_named_layer_query_m p) := by
  obtain ⟨source, emptyEq, codeEq⟩ := history.measured_step_l (ZFC.models_zf_l C) hw card above measure empty next prior row
  obtain ⟨window⟩ := source.normal_window_l C above
  refine ⟨source, window, emptyEq, codeEq, window.embedding_l, window.enumeration_prefix_l, ?_⟩
  intro p closed
  let nt : Nonempty {x // M.mem x (window.image source.X)} := ⟨⟨a, window.name_mem⟩⟩
  simpa only [codeEq] using window.critical_query_l (ny := nt) p closed

end YesMetaZFC.SetTheory.InnerModel
