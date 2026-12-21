import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.NormalSupportClassRead
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.MeasuredNamedCofinalInclusion
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.MeasuredNamedSupportClass
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.MeasuredNamedSupportLayer

/-! # 给定长支撑目标层的全类像和原公式位 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 同一支撑长度给出一个全类初等图，适用于任意实际长支撑目标。 -/
theoremₛ Sharp_relative_measured_source_m.support_class_shift_l {ω κ U a ℓ : M.Domain}
    (source : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U a) (above : M.mem ω κ)
    (lim : M.IsLimitOrdinal ℓ) :
    ∃ e : (ja_model_l (ZFC.models_zf_l C) a).Domain → (ja_model_l (ZFC.models_zf_l C) a).Domain,
      Pe_d e ∧ (∀ x : (ja_model_l (ZFC.models_zf_l C) a).Domain, M.mem x.val source.X → e x = x) ∧
      M.MemberSubset ℓ (e ⟨κ, ja_member_ordinal_l (ZFC.models_zf_l C) a source.limit.1⟩).val ∧
      ∀ (target : Sharp_relative_measured_long_layer_m C source ℓ)
        (x : (ja_model_l (ZFC.models_zf_l C) a).Domain) {y : M.Domain},
        Rd_entry_d x.val y target.graph → (e x).val = y := by
  obtain_dep ⟨e, elementary, fixed, cover, read⟩ := source.support_self_map_l C above lim
  refine ⟨e, elementary, fixed, cover, ?_⟩
  intro target x y row
  have xLive := target.elementary.1.1.input_mem_of_pairMember row
  obtain_dep ⟨S,G,D,q,f,space,funs,stage,diag,ground⟩ := target.support
  have card := ed_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) source.limit.1 source.measure.ultra
    source.measure.nonprincipal source.measure.complete
  exact nm_class_image_ground_agrees_l C source.omega card above lim source.measure
    space funs target.source_transitive target.target_transitive target.target_model
    diag stage ground xLive (read x) row

namespace Sharp_relative_measured_long_layer_m

variable {C} {ω κ U a ℓ : M.Domain} {source : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U a}
  (target : Sharp_relative_measured_long_layer_m C source ℓ)

/-- 透过下一相对 Jensen 层，将给定目标作为一个集合放入其全类。 -/
theoremₛ target_in_class_l : Ja_member_d a target.carrier := by
  obtain_dep ⟨i, oi, next⟩ := KP.ordinal_successor_l (ZF.modelsKP (ZFC.models_zf_l C)) target.index_ordinal
  obtain_dep ⟨Y, stage⟩ := ja_value_exists_l (ZF.models_kpi_l (ZFC.models_zf_l C)) a i
  exact ⟨i, Y, oi, stage, ja_value_mem_l (ZF.models_kpi_l (ZFC.models_zf_l C)) next.predecessor_mem target.layer stage⟩

/-- 给定长支撑目标在同一个完整命名类中初等，涵盖目标层的所有实参。 -/
theoremₛ target_class_elementary_l (above : M.mem ω κ) (lim : M.IsLimitOrdinal ℓ)
    {ny : Nonempty {x // M.mem x target.carrier}} :
    Pe_d (sharp_named_layer_class_map_l (ZFC.models_zf_l C) target.target_in_class_l (nx := ny)) := by
  intro arity φ closed ρ
  obtain_dep ⟨e, elementary, _, _, read⟩ := source.support_class_shift_l C above lim
  let nx : Nonempty {x // M.mem x source.X} := ⟨⟨a, source.name_mem⟩⟩
  have sourceElementary : Pe_d (sharp_named_layer_class_map_l (ZFC.models_zf_l C) (source.in_class_l (ZFC.models_zf_l C)) (nx := nx)) :=
    source.elementary_of_cofinal_images_l (ZFC.models_zf_l C) (nx := nx) (source.cofinal_self_maps_l C above)
  exact sharp_named_elementary_target_l (ZFC.models_zf_l C) (source.in_class_l (ZFC.models_zf_l C)) target.target_in_class_l
    (ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l C)) target.layer) source.name_mem (nx := nx) (ny := ny) e elementary
    (read target ⟨source.X, source.in_class_l (ZFC.models_zf_l C)⟩ target.layer_row) sourceElementary
    (n := arity) φ closed ρ

/-- 实际长支撑目标中沿原图给出的任意尾元组，在全类中读取原编号和原码位。 -/
theoremₛ read_ground_class_l (above : M.mem ω κ) (lim : M.IsLimitOrdinal ℓ)
    {nx : Nonempty {x // M.mem x source.X}} {ny : Nonempty {x // M.mem x target.carrier}}
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed) :
    ∃ len q l F r num bit, Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω q l F r ∧ Sc_num_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω q num ∧
      Oc_pair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) num len bit ∧ M.mem bit ω ∧
      ∀ (g : Fin n → (rt_model_l source.X nx).Domain)
        (h : Fin n → (rt_model_l target.carrier ny).Domain),
        (∀ i, M.mem (g i).val source.H) → (∀ i j, i < j → M.mem (g i).val (g j).val) →
        (∀ i, Rd_entry_d (g i).val (h i).val target.graph) →
        (M.mem bit source.D ↔ lp_expanded_satisfies_l
          (fun x : (ja_model_l (ZFC.models_zf_l C) a).Domain => M.mem x.val a)
          (image_env_l (sharp_named_layer_class_map_l (ZFC.models_zf_l C) target.target_in_class_l (nx := ny))
            ⟨h, fun _ => ⟨a, target.name_mem⟩⟩) p) := by
  obtain_dep ⟨len,q,l,F,r,num,bit,arity,form,number,pair,nat,read⟩ :=
    target.read_ground_l (nx := nx) (ny := ny) p closed
  have elementary : Pe_d (sharp_named_layer_class_map_l (ZFC.models_zf_l C) target.target_in_class_l (nx := ny)) := by
    intro arity φ cφ ρ
    exact target.target_class_elementary_l above lim (ny := ny) (n := arity) φ cφ ρ
  exact ⟨len,q,l,F,r,num,bit,arity,form,number,pair,nat,fun g h inside ordered rows =>
    (read g h inside ordered rows).trans (sharp_named_elementary_layer_class_l (ZFC.models_zf_l C) target.target_in_class_l
      (ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l C)) target.layer) target.name_mem elementary p closed ⟨h, fun _ => ⟨a, target.name_mem⟩⟩)⟩

end Sharp_relative_measured_long_layer_m

end YesMetaZFC.SetTheory.InnerModel
