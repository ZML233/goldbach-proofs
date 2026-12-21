import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.RemarkableJensenCompare
import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.JensenTermFormula

/-! # Finite ordinal terms in actual remarkable Jensen stages -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ZC : M.Models ZFC} {ω κ α : M.Domain}

namespace Sharp_remarkable_jensen_stage_m

variable {source : Sharp_remarkable_source_m ZC ω κ}

/-- Evaluate the original term with its local ordinal names. -/
noncomputable def generator_term_value (stage : (Sharp_remarkable_jensen_stage_m ZC source α)) {n : Nat} (names : Fin n → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α)
    (t : Wt_term_m (Fin n) (St_label_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.T)) : stage.model.Domain :=
  stage.collapse (stage.quotient.term (t.subst (fun i => .gen (.inr (names i)))))

/-- Sort and deduplicate the ordinal support of a representative of the object. -/
theoremₛ generator_term_exists_l (stage : (Sharp_remarkable_jensen_stage_m ZC source α)) (x : stage.model.Domain) :
    ∃ (b : List ((fun a : M.Domain => {x : M.Domain // M.mem x a}) α)) (t : Wt_term_m (Fin b.length) (St_label_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.T)),
      b.Pairwise (fun i j => M.mem i.val j.val) ∧ stage.generator_term_value b.get t = x := by
  obtain ⟨q, hq⟩ := stage.onto x
  obtain ⟨s, rfl⟩ := stage.quotient.onto q
  obtain_dep ⟨b, sorted, support⟩ := wt_ordinal_sort_l (ZFC.models_zf_l ZC).1 stage.cardinal.1.1 s.ord_support
  let r : List ((fun a : M.Domain => {x : M.Domain // M.mem x a}) source.B) := []
  obtain ⟨t, ht⟩ := wt_parameters_reindex_l b r s
    (fun i hi => (support i).mpr hi) (fun i _ => (source.empty i.val i.property).elim)
  have positions : wt_parameter_gen_l b r = fun i : Fin b.length => Sum.inr (b.get i) := by
    funext i
    change Fin.addCases (fun j => Sum.inr (b.get j)) (fun j => Sum.inl (r.get j))
      (i.castAdd 0) = Sum.inr (b.get i)
    rw [Fin.addCases_left]
  change t.subst (fun i => .gen (wt_parameter_gen_l b r i)) = s at ht
  rw [positions] at ht
  exact ⟨b, t, sorted, (congrArg (stage.collapse ∘ stage.quotient.term) ht).trans hq⟩

/-- The exact term value in the stage is uniquely defined by its generator parameters. -/
theoremₛ generator_term_unique_formula_l (stage : (Sharp_remarkable_jensen_stage_m ZC source α)) {n : Nat} (names : Fin n → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α)
    (t : Wt_term_m (Fin n) (St_label_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.T)) :
    ∃ φ : Formula 0 (n + 1), φ.FreeClosed ∧
      St_unique_d φ (fun _ => stage.generator_term_value names t)
        (fun i => stage.generator (names i)) (stage.generator_term_value names t) := by
  obtain_dep ⟨_, _, _, _, _, _, _, family⟩ := source.family
  have ord := source.cofinal.1.1
  have cap := source.cofinal.2.1
  have BX : M.MemberSubset source.B source.X := fun x hx => (source.empty x hx).elim
  have tr := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) source.layer.2
  have witness : Bl_witness_d (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (R := source.R) source.src.1.2.1) :=
    jh_smem_bl_witness_l (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) source.layer.1 source.layer.2 source.src
  have member (x y : stage.quotient.model.Domain) :
      stage.quotient.model.mem x y ↔ stage.model.mem (stage.collapse x) (stage.collapse y) :=
    stage.member x y
  exact sharp_em_pure_term_unique_formula_l (U := stage.U) ZC source.src tr source.weak BX source.inside
    source.omega stage.cardinal.1.1 ord source.ordinals cap source.indiscernible family
    source.blueprint source.cover source.enumeration source.increasing witness stage.quotient
    (nu := stage.nonempty) stage.collapse stage.onto member source.empty
    (jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage.layer) (n := n) names t

end Sharp_remarkable_jensen_stage_m
end YesMetaZFC.SetTheory.InnerModel
