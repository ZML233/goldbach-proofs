import Conjectures.YesMetaSetTheory.SharpNondomesticActiveQuotientCounterexample.TopExtenderLimitPutative
import Conjectures.YesMetaSetTheory.SharpNondomesticLimitWfFromContinuation.CountableCore

/-! # 内部可数长度的原极限商拟树 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)

/-- 原长度和根载体内部可数时，指定商的拟树及其各载体均内部可数。
同一树的良基共尾枝给出指定商的良基和坍塌。 -/
theoremₛ Nd_top_predicate_history_d.limit_quotient_countable_tree_l
    {ω c₀ α T Q G E C d N W P ν J Λ F A X₀ R₀ J₂ O₂ V₂ D₂ p₂ T₂ R₂ q₂ b₂ B₂ S₂}
    (h : Nd_top_predicate_history_d (ZFC.models_zf_l CM) ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) d N W)
    (cof : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) C α ν) (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω ν J N W)
    (family : Em_source_d ω ν Λ N F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω ν Λ N F)
    (trace : Nd_top_predicate_d N F A) (sub : M.MemberSubset Λ N)
    (readA : ∀ z, M.mem z A ↔ M.mem z N ∧ Nd_top_limit_accept_d E P z)
    (rows : ∀ a U, Rd_entry_d a U F → Nd_top_limit_row_d N A a U) (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω ν Λ N W F J₂ O₂ V₂ D₂ p₂ T₂ R₂)
    (limit : Di_limit_d D₂ p₂ T₂ R₂ q₂ B₂ S₂) (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) b₂ B₂ S₂)
    (length : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) α ω) (root : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) c₀ X₀ R₀)
    (countRoot : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) X₀ ω) :
    ∃ β γ U Q' G' E' j p,
      M.SuccessorOf β α ∧ M.SuccessorOf γ β ∧ It_tree_core_d (ZFC.models_zf_l CM) ω c₀ γ U Q' G' E' ∧
      It_branch_d γ U γ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) γ ω ∧
      (∀ i c X R, Rd_entry_d i c Q' → KPair_d M c X R → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) X ω) ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) B₂ ω ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω d b₂ N B₂ j ∧ Ep_constants_d N q₂ j ∧
      It_payload_d p ν Λ F ∧ It_active_d (ZFC.models_zf_l CM) ω d d b₂ j p ∧
      Rd_entry_d α d Q' ∧ Rd_entry_d β b₂ Q' ∧ Rd_entry_d α p E' ∧ It_map_d G' α β j ∧
      (∀ i f, M.mem i α → (It_map_d G' i β f ↔ ∃ g, Rd_entry_d i g P ∧ It_comp_d g j f)) ∧
      (∀ i c X R, M.mem i β → Rd_entry_d i c Q' → KPair_d M c X R → Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) c X R) ∧
      ∀ B, It_wf_branch_d (ZFC.models_zf_l CM) ω γ U Q' G' B → Wf_rel_d B₂ S₂ ∧ Ep_collapse_d (ZFC.models_zf_l CM) ω N W q₂ b₂ B₂ S₂ := by
  obtain_dep ⟨β, γ, U, Q', G', E', j, p, sβ, sγ, tree, linear, map, constants, _, payload, active,
    atLimit, terminal, move, edge, _, _, _, arrows, _, members, branchWf⟩ :=
    h.limit_quotient_putative_tree_l (ZFC.models_zf_l CM) lim cone mn cof source sub family coherent trace readA rows fn
      system limit model
  have succCount {a b : M.Domain} (s : M.SuccessorOf b a) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) a ω) :
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) b ω :=
    ZF.countable_insert_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (ZFC.models_zf_l CM) tree.omega small (fun x => (s x).trans
      (or_congr Iff.rfl ⟨(ZFC.models_zf_l CM).1.eq_of_same_members x a, fun same => same ▸ fun _ => Iff.rfl⟩))
  have countLength := succCount sγ (succCount sβ length)
  have countModels := tree.countable_models_l CM countLength root countRoot
  refine ⟨β, γ, U, Q', G', E', j, p, sβ, sγ, tree, linear, countLength, countModels,
    countModels β b₂ B₂ S₂ terminal model.1, map, constants, payload, active,
    atLimit, terminal, move, edge, arrows, members, ?_⟩
  intro B branch
  have well := branchWf B branch
  have elementary := system.toEp_graph_d.elementary_l (ZFC.models_zf_l CM) source family coherent
  exact ⟨well, ep_collapse_l (ZFC.models_zf_l CM) source family system limit model elementary well⟩

end YesMetaZFC.SetTheory.LargeCardinal
