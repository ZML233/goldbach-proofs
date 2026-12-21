import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCommonReflection.FiniteRelativeMeasuredNamedCode
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.MeasuredNamedDelta0ClassTruth

/-! # 有限历史的同一原位在全命名类中的有界读回 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 全类的同位元组查询使用原名称，并沿同一个正规移位反复读取原位。 -/
def Sharp_measured_class_bit_d {a X : M.Domain}
    (layer : Ja_member_d a X) (name : M.mem a X)
    (shift : (ja_model_l Z a).Domain → (ja_model_l Z a).Domain)
    (H D bit : M.Domain) {n : Nat} (p : LpExpandedFormula n) : Prop :=
  let nx : Nonempty {x // M.mem x X} := ⟨⟨a, name⟩⟩
  let L := ja_model_l Z a
  ∀ g : Fin n → (rt_model_l X nx).Domain, (∀ i, M.mem (g i).val H) →
    (∀ i j, i < j → M.mem (g i).val (g j).val) →
    ∀ k : Nat, M.mem bit D ↔ lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val a)
      (Nat.rec (image_env_l (sharp_named_layer_class_map_l Z layer) ⟨g, fun _ => ⟨a, name⟩⟩)
        (fun _ ρ => image_env_l shift ρ) k) p

private theorem sharp_measured_class_bit_of_bounded_l {κ U a X H D bit : M.Domain}
    {measure : Nm_measure_d κ U}
    {shift : (ja_model_l Z a).Domain → (ja_model_l Z a).Domain}
    (normal : Sharp_measured_normal_map_d Z measure a shift)
    (layer : Ja_member_d a X) (transitive : M.TransitiveSet X) (name : M.mem a X)
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed)
    (bounded : (sharp_named_formula_m p (.newest : Term (n + 1)) (fun i => .bound i.succ)).IsDelta0)
    (read : Sharp_named_window_bit_d (nx := ⟨⟨a, name⟩⟩) H a D bit name p) :
    Sharp_measured_class_bit_d Z layer name shift H D bit p := by
  intro g inH increasing k
  induction k with
  | zero =>
    exact (read g inH increasing).trans
      (sharp_named_delta0_layer_class_l Z layer transitive name p closed bounded _)
  | succ k ih => exact ih.trans (normal.expanded p closed _)

variable {Z}

/-- 每个元数的有界命名编译在原两层、两目标层和它们的全类轨道共用一个码位。 -/
theoremₛ Sharp_measured_successor_readback_m.read_bounded_class_l
    {ω κ U zero a D : M.Domain} {measure : Nm_measure_d κ U}
    (edge : Sharp_measured_successor_readback_m Z ω κ U zero a D measure)
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed)
    (bounded : (sharp_named_formula_m p (.newest : Term (n + 1)) (fun i => .bound i.succ)).IsDelta0) :
    ∃ len q l F r num bit, Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l F r ∧
      Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q num ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) num len bit ∧ M.mem bit ω ∧
      Sharp_measured_class_bit_d Z (edge.agreement.short_source.in_class_l Z) edge.agreement.short_source.name_mem
        edge.short_window.shift edge.agreement.short_source.H D bit p ∧
      Sharp_measured_class_bit_d Z (edge.agreement.long_source.in_class_l Z) edge.agreement.long_source.name_mem
        edge.short_window.shift edge.agreement.long_source.H D bit p ∧
      Sharp_measured_class_bit_d Z edge.short_window.target_in_class_l edge.short_window.name_mem
        edge.short_window.shift (edge.short_window.image edge.agreement.short_source.H) D bit p ∧
      Sharp_measured_class_bit_d Z edge.long_window.target_in_class_l edge.long_window.name_mem
        edge.short_window.shift (edge.long_window.image edge.agreement.long_source.H) D bit p := by
  obtain ⟨len, q, l, F, r, num, bit, arity, formula, number, pair, nat, short, long, targetShort, targetLong⟩ :=
    edge.read p closed
  refine ⟨len, q, l, F, r, num, bit, arity, formula, number, pair, nat, ?_, ?_, ?_, ?_⟩
  · exact sharp_measured_class_bit_of_bounded_l Z edge.normal (edge.agreement.short_source.in_class_l Z)
      (ja_value_trans_l (ZF.models_kpi_l Z) edge.agreement.short_source.layer)
      edge.agreement.short_source.name_mem p closed bounded (fun g hg inc => (short g hg inc).1)
  · exact sharp_measured_class_bit_of_bounded_l Z edge.normal (edge.agreement.long_source.in_class_l Z)
      (ja_value_trans_l (ZF.models_kpi_l Z) edge.agreement.long_source.layer)
      edge.agreement.long_source.name_mem p closed bounded (fun g hg inc => (long g hg inc).1)
  · exact sharp_measured_class_bit_of_bounded_l Z edge.normal edge.short_window.target_in_class_l
      (ja_value_trans_l (ZF.models_kpi_l Z) edge.short_window.layer)
      edge.short_window.name_mem p closed bounded (fun g hg inc => (targetShort g hg inc).1)
  · exact sharp_measured_class_bit_of_bounded_l Z edge.normal edge.long_window.target_in_class_l
      (ja_value_trans_l (ZF.models_kpi_l Z) edge.long_window.layer)
      edge.long_window.name_mem p closed bounded (fun g hg inc => (targetLong g hg inc).1)

/-- 两个目标 κ 行在全 L[a] 中仍以同一个一元原位读取有界查询。 -/
theoremₛ Sharp_measured_successor_readback_m.read_bounded_critical_l
    {ω κ U zero a D : M.Domain} {measure : Nm_measure_d κ U}
    (edge : Sharp_measured_successor_readback_m Z ω κ U zero a D measure)
    (p : LpExpandedFormula 1) (closed : p.FreeClosed)
    (bounded : (sharp_named_formula_m p (.newest : Term 2) (fun i => .bound i.succ)).IsDelta0) :
    ∃ bit, M.mem bit ω ∧
      Rd_entry_d κ κ (edge.short_window.image edge.agreement.short_source.E) ∧
      Rd_entry_d κ κ (edge.long_window.image edge.agreement.long_source.E) ∧
      ∀ k : Nat, M.mem bit D ↔ lp_expanded_satisfies_l
        (fun x : (ja_model_l Z a).Domain => M.mem x.val a)
        (Nat.rec (⟨fun _ => ⟨κ, ja_member_ordinal_l Z a edge.agreement.short_source.limit.1⟩,
          fun _ => ⟨a, sharp_relative_em_real_in_l Z edge.agreement.short_source.omega
            edge.agreement.short_source.real⟩⟩ : Env (ja_model_l Z a) 1)
          (fun _ ρ => image_env_l edge.short_window.shift ρ) k) p := by
  obtain ⟨_, _, _, _, _, _, bit, _, _, _, _, nat, _, _, read, _⟩ :=
    edge.read_bounded_class_l p closed bounded
  let g (_ : Fin 1) : {x // M.mem x (edge.short_window.image edge.agreement.short_source.X)} :=
    ⟨κ, edge.short_window.inside κ edge.short_window.critical_in_window⟩
  exact ⟨bit, nat, edge.critical_rows.1, edge.critical_rows.2,
    read g (fun _ => edge.short_window.critical_in_window) (fun i j lt => (by omega : False).elim)⟩

end YesMetaZFC.SetTheory.InnerModel
