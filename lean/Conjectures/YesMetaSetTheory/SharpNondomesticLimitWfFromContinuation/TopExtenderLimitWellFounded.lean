import Conjectures.YesMetaSetTheory.SharpNondomesticLimitWfFromContinuation.TopExtenderLimitContinuation
import Conjectures.YesMetaSetTheory.SharpNondomesticActiveQuotientCounterexample.TopExtenderLimitPutative
import Conjectures.YesMetaSetTheory.SharpNondomesticLimitWfFromContinuation.TopExtenderLimitReplay

/-! # 同一原极限商的良基性与坍塌 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 由相容的实际线性顶迭代读回指定原商。最后因子同原锥的每一条入腿
交换，并使调用者指定的商及其投影获得良基性与坍塌证书。 -/
theoremₛ Nd_top_predicate_history_d.limit_quotient_wf_of_continuation_l
    {ω c₀ α T Q G E C d N W P ν J Λ F A β θ U Q' G' E' C'
      J₂ O₂ V₂ D₂ p₂ T₂ R₂ q₂ b₂ B₂ S₂}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W)
    (cof : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν) (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W)
    (family : Em_source_d ω ν Λ N F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N F)
    (trace : Nd_top_predicate_d N F A) (sub : M.MemberSubset Λ N)
    (readA : ∀ z, M.mem z A ↔ M.mem z N ∧ Nd_top_limit_accept_d E P z)
    (rows : ∀ a U, Rd_entry_d a U F → Nd_top_limit_row_d N A a U) (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N W F J₂ O₂ V₂ D₂ p₂ T₂ R₂)
    (limit : Di_limit_d D₂ p₂ T₂ R₂ q₂ B₂ S₂) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b₂ B₂ S₂)
    (later : Nd_top_predicate_history_d Z ω c₀ θ U Q' G' E' C') (lim' : M.IsLimitOrdinal θ)
    (succ : M.SuccessorOf β α) (hβ : M.mem β θ)
    (models : ∀ i c, M.mem i α → Rd_entry_d i c Q → Rd_entry_d i c Q')
    (maps : ∀ i k f, M.mem k α → It_map_d G i k f → It_map_d G' i k f)
    (moves : ∀ i p, M.mem i α → Rd_entry_d i p E → Rd_entry_d i p E')
    (criticals : ∀ i κ, M.mem i α → Rd_entry_d i κ C → Rd_entry_d i κ C') :
    ∃ γ T₃ Q₃ G₃ E₃ j b f Y V t,
      M.SuccessorOf γ β ∧ It_tree_core_d Z ω c₀ γ T₃ Q₃ G₃ E₃ ∧ It_branch_d γ T₃ γ ∧
      Rd_entry_d α d Q₃ ∧ Rd_entry_d β b₂ Q₃ ∧ It_map_d G₃ α β j ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d b₂ N B₂ j ∧ Ep_constants_d N q₂ j ∧
      Rd_entry_d β b Q' ∧ It_map_d G' α β f ∧ It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ F d b f ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) b Y V ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₂ b B₂ Y t ∧ It_comp_d j t f ∧
      (∀ i u, M.mem i α → (It_map_d G₃ i β u ↔ ∃ g, Rd_entry_d i g P ∧ It_comp_d g j u)) ∧
      (∀ i u v, M.mem i α → It_map_d G₃ i β u → It_map_d G' i β v → It_comp_d u t v) ∧
      Wf_rel_d B₂ S₂ ∧ Ep_collapse_d Z ω N W q₂ b₂ B₂ S₂ := by
  obtain_dep ⟨b, f, _, _, βb, _, _, _, αβ, actual, _, actualArrows⟩ :=
    h.limit_continuation_l Z lim cone mn cof source family trace sub readA rows fn later lim' succ hβ
      models maps moves criticals
  obtain_dep ⟨β', γ, T₃, Q₃, G₃, E₃, j, _, sβ', sγ, tree, linear, map, constants, _, _, _,
    atLimit, terminal, _, rawEdge, _, _, _, rawArrows, _⟩ :=
    h.limit_quotient_putative_tree_l Z lim cone mn cof source sub family coherent trace readA rows fn
      system limit model
  have same := Structure.SuccessorOf.eq Z.1 sβ' succ
  subst β'
  have locality := (h.limit_owned_measure_l Z lim cone mn source cof family trace sub readA rows fn).1
  obtain_dep ⟨Y, V, t, my, factor, square, well⟩ :=
    actual.replay_quotient_l Z source mn locality family coherent system limit model map constants
  have elementary := system.toEp_graph_d.elementary_l Z source family coherent
  refine ⟨γ, T₃, Q₃, G₃, E₃, j, b, f, Y, V, t, sγ, tree, linear, atLimit, terminal, rawEdge,
    map, constants, βb, αβ, actual, my, factor, square, rawArrows, ?_, well,
    ep_collapse_l Z source family system limit model elementary well⟩
  intro i u v hi iu iv
  obtain_dep ⟨g, hg, comp⟩ := (rawArrows i u hi).mp iu
  exact It_comp_d.assoc_l comp square (actualArrows i g v hg iv)

end YesMetaZFC.SetTheory.LargeCardinal
