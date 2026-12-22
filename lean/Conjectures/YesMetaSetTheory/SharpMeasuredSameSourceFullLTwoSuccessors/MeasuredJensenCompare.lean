import Conjectures.YesMetaSetTheory.SharpMeasuredSameSourceFullLTwoSuccessors.JensenCutCoherence
import Conjectures.YesMetaSetTheory.SharpMeasuredSameSourceFullLTwoSuccessors.MeasuredJensenStage

/-! # 同一测度的实际 Jensen 阶段之间的初等包含 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ZC : M.Models ZFC} {ω κ α β : M.Domain}
variable {source : Sharp_measurable_source_m ZC ω κ}

namespace Sharp_measurable_jensen_stage_m

noncomputable abbrev model (stage : (Sharp_measurable_jensen_stage_m ZC source) α) : Structure.{u} := rt_model_l stage.U stage.nonempty

noncomputable def generator (stage : (Sharp_measurable_jensen_stage_m ZC source) α) (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) : stage.model.Domain :=
  stage.collapse (stage.quotient.term (.gen (.inr i)))

private noncomputable def back (stage : (Sharp_measurable_jensen_stage_m ZC source) α) (x : stage.model.Domain) : stage.quotient.model.Domain :=
  Classical.choose (stage.onto x)

private theorem collapse_back_l (stage : (Sharp_measurable_jensen_stage_m ZC source) α) (x : stage.model.Domain) :
    stage.collapse (stage.back x) = x := Classical.choose_spec (stage.onto x)

noncomputable def move (stage : (Sharp_measurable_jensen_stage_m ZC source) α) (x : stage.model.Domain) : stage.model.Domain :=
  stage.collapse (stage.shift (stage.back x))

theorem move_collapse_l (stage : (Sharp_measurable_jensen_stage_m ZC source) α) (q : stage.quotient.model.Domain) :
    stage.move (stage.collapse q) = stage.collapse (stage.shift q) :=
  congrArg (stage.collapse ∘ stage.shift) (stage.injective (stage.collapse_back_l (stage.collapse q)))

theorem graph_move_l (stage : (Sharp_measurable_jensen_stage_m ZC source) α) (x : stage.model.Domain) (y : M.Domain) :
    Rd_entry_d x.val y stage.graph ↔ y = (stage.move x).val := by
  have edge := stage.graph_read (stage.back x)
  rw [stage.collapse_back_l x] at edge
  exact ⟨fun h => stage.graph_fn.1.2 _ _ _ h edge, fun eq => eq.symm ▸ edge⟩

theorem generator_successor_l (stage : (Sharp_measurable_jensen_stage_m ZC source) α) (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) :
    stage.move (stage.generator i) = stage.generator (stage.next i) :=
  (stage.move_collapse_l _).trans (congrArg stage.collapse (stage.shift_action (.gen (.inr i))))

noncomputable def inclusion (left : (Sharp_measurable_jensen_stage_m ZC source) α) (right : (Sharp_measurable_jensen_stage_m ZC source) β) (sub : M.MemberSubset α β)
    (x : left.model.Domain) : right.model.Domain :=
  ⟨x.val, jh_value_mono_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) sub left.layer right.layer x.val x.property⟩

private theorem transport_elementary_l (left : (Sharp_measurable_jensen_stage_m ZC source) α) (right : (Sharp_measurable_jensen_stage_m ZC source) β)
    (f : left.quotient.model.Domain → right.quotient.model.Domain) (fe : Pe_d f)
    (e : left.model.Domain → right.model.Domain)
    (map : ∀ x, right.collapse (f x) = e (left.collapse x)) : Pe_d e := by
  intro n φ closed ρ
  let η := image_env_l left.back ρ
  have readLeft := (formula_image_l left.collapse left.onto left.member φ η).trans
    (Formula.closed_env_l φ closed (ρ := image_env_l left.collapse η) (η := ρ)
      (funext fun i => left.collapse_back_l (ρ.bound i)))
  have readRight := (formula_image_l right.collapse right.onto right.member φ (image_env_l f η)).trans
    (Formula.closed_env_l φ closed (ρ := image_env_l right.collapse (image_env_l f η))
      (η := image_env_l e ρ) (funext fun i =>
        (map (left.back (ρ.bound i))).trans (congrArg e (left.collapse_back_l (ρ.bound i)))))
  exact readLeft.symm.trans ((fe φ closed η).trans readRight)

theorem move_elementary_l (stage : (Sharp_measurable_jensen_stage_m ZC source) α) : Pe_d stage.move :=
  (stage.transport_elementary_l stage stage.shift stage.shift_elementary stage.move)
    (fun x => (stage.move_collapse_l x).symm)

/-- 同一源中的真实坍塌包含是初等的。它逐点保持原生成元，
    与实际 Jensen 后继图的读取交换。 -/
theoremₛ compare_l (wf : WellFounded M.mem) (left : (Sharp_measurable_jensen_stage_m ZC source) α) (right : (Sharp_measurable_jensen_stage_m ZC source) β)
    (sub : M.MemberSubset α β) :
    Pe_d (left.inclusion right sub) ∧
    (∀ x, right.move (left.inclusion right sub x) = left.inclusion right sub (left.move x)) ∧
    ∀ i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α, right.generator ⟨i.val, sub i.val i.property⟩ = left.inclusion right sub (left.generator i) := by
  let oa := left.cardinal.1.1
  let ob := right.cardinal.1.1
  obtain_dep ⟨_, _, _, _, weak⟩ := source.weak
  obtain_dep ⟨_, _, _, _, _, _, _, family⟩ := source.family
  have cap : M.MemberSubset source.H κ := source.measure.ultra.1.1 source.H source.large
  have HX : M.MemberSubset source.H source.X := fun x hx => source.ordinals x (cap x hx)
  have BX : M.MemberSubset source.B source.X := fun x hx => (source.empty x hx).elim
  have cover : M.MemberSubset ω κ := source.cardinal.1.transitive ω source.above
  have trX := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) source.layer.2
  have witness : Bl_witness_d (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (R := source.R) source.src.1.2.1) :=
    jh_smem_bl_witness_l (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) source.layer.1 source.layer.2 source.src
  obtain_dep ⟨a, ha⟩ := left.limit.2.1
  have ha' := sub a ha
  let fName (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) : (fun a : M.Domain => {x : M.Domain // M.mem x a}) β := ⟨i.val, sub i.val i.property⟩
  obtain_dep ⟨f, _, fe, rename⟩ := bl_stretch_elementary_l (ZFC.models_zf_l ZC) source.src trX weak BX
    source.omega oa ob source.cardinal.1 source.ordinals HX cap source.indiscernible family
    source.blueprint cover source.enumeration.1.1 source.increasing witness
    (.gen (.inr ⟨a, ha⟩)) (.gen (.inr ⟨a, ha'⟩)) left.quotient right.quotient fName (fun _ _ h => h)
  have fixed := sharp_em_jensen_prefix_inclusion_l (ZFC.models_zf_l ZC) left.quotient right.quotient left.collapse
    right.collapse sub wf oa ⟨oa, left.layer⟩ ⟨ob, right.layer⟩ left.injective left.onto
    right.onto left.member right.member f fe rename left.generator_cofinal right.generator_ord right.shorten
  have agreement := sharp_em_jensen_successor_agreement_l (ZFC.models_zf_l ZC) left.quotient right.quotient left.collapse
    right.collapse sub left.next right.next left.next_spec right.next_spec f left.shift right.shift rename
    left.shift_action right.shift_action fixed
  have agrees (x : left.quotient.model.Domain) :
      right.collapse (f x) = left.inclusion right sub (left.collapse x) := Subtype.ext (fixed x)
  refine ⟨left.transport_elementary_l right f fe _ agrees, ?_, ?_⟩
  · intro x
    have input : right.collapse (f (left.back x)) = left.inclusion right sub x :=
      (agrees (left.back x)).trans (congrArg (left.inclusion right sub) (left.collapse_back_l x))
    apply Subtype.ext
    calc
      (right.move (left.inclusion right sub x)).val =
          (right.collapse (right.shift (f (left.back x)))).val :=
        congrArg Subtype.val ((congrArg right.move input.symm).trans (right.move_collapse_l _))
      _ = (left.inclusion right sub (left.move x)).val := agreement (left.back x)
  · intro i
    have named : f (left.quotient.term (.gen (.inr i))) = right.quotient.term (.gen (.inr (fName i))) :=
      rename (.gen (.inr i))
    exact (congrArg right.collapse named.symm).trans (agrees _)

end Sharp_measurable_jensen_stage_m
end YesMetaZFC.SetTheory.InnerModel
