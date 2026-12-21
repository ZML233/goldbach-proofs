import Conjectures.YesMetaSetTheory.SharpNondomesticClassCutSemantics.TopExtenderClassStages
import Conjectures.YesMetaSetTheory.SharpNondomesticLimitWfFromContinuation.TopExtenderLimitWellFounded

/-! # 从原前缀族读回指定顶商 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同一前缀族提供实际后段。两个前缀的已存模型、临界点、操作与箭头
逐项识别，得到给定极限投影上的良基和坍塌。 -/
theoremₛ Nd_top_prefix_family_d.limit_quotient_wf_l
    {ω c₀ α T Q G E C d N W P ν J Λ F A J₂ O₂ V₂ D₂ p₂ T₂ R₂ q₂ b₂ B₂ S₂}
    (history : Nd_top_prefix_family_d Z ω c₀)
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (stages : ∀ i : {i : M.Domain // M.IsOrdinal i}, M.mem i.val α → Rd_entry_d i.val (history.stage i).code Q ∧
      Rd_entry_d i.val (history.stage i).critical C ∧ Rd_entry_d i.val (history.stage i).move E)
    (edges : ∀ i k f, M.mem k α → (It_map_d G i k f ↔ history.edge i k f))
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W)
    (cof : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν) (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W)
    (family : Em_source_d ω ν Λ N F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N F)
    (trace : Nd_top_predicate_d N F A) (sub : M.MemberSubset Λ N)
    (readA : ∀ z, M.mem z A ↔ M.mem z N ∧ Nd_top_limit_accept_d E P z)
    (rows : ∀ a U, Rd_entry_d a U F → Nd_top_limit_row_d N A a U) (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N W F J₂ O₂ V₂ D₂ p₂ T₂ R₂)
    (limit : Di_limit_d D₂ p₂ T₂ R₂ q₂ B₂ S₂) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b₂ B₂ S₂) :
    Wf_rel_d B₂ S₂ ∧ Ep_collapse_d Z ω N W q₂ b₂ B₂ S₂ := by
  obtain_dep ⟨β, oβ, succ⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) lim.1
  let tip : {i : M.Domain // M.IsOrdinal i} := ⟨β, oβ⟩
  obtain_dep ⟨θ, U, Q', G', E', C', _, _, _, _, hβ, lim', later, _, _, _, stages', edges'⟩ :=
    history.boundedPrefix tip
  have inside i (hi : M.mem i α) : M.mem i θ :=
    lim'.1.transitive β hβ i ((succ i).mpr (Or.inl hi))
  have agree i (hi : M.mem i α) :
      ∃ a κ p, (Rd_entry_d i a Q ∧ Rd_entry_d i a Q') ∧
        (Rd_entry_d i κ C ∧ Rd_entry_d i κ C') ∧ (Rd_entry_d i p E ∧ Rd_entry_d i p E') := by
    let index : {i : M.Domain // M.IsOrdinal i} := ⟨i, lim.1.mem hi⟩
    let stage := history.stage index
    have old := stages index hi
    have new := stages' index (inside i hi)
    exact ⟨stage.code, stage.critical, stage.move, ⟨old.1, new.1⟩,
      ⟨old.2.1, new.2.1⟩, ⟨old.2.2, new.2.2⟩⟩
  have modelKeep i a (hi : M.mem i α) (row : Rd_entry_d i a Q) : Rd_entry_d i a Q' := by
    obtain_dep ⟨a₀, _, _, ⟨old, new⟩, _, _⟩ := agree i hi
    exact (h.tree.diagram.model_function.2 i a₀ a old row) ▸ new
  have moveKeep i p (hi : M.mem i α) (row : Rd_entry_d i p E) : Rd_entry_d i p E' := by
    obtain_dep ⟨_, _, p₀, _, _, ⟨old, new⟩⟩ := agree i hi
    exact (h.tree.move_function.2 i p₀ p old row) ▸ new
  have criticalKeep i κ (hi : M.mem i α) (row : Rd_entry_d i κ C) : Rd_entry_d i κ C' := by
    obtain_dep ⟨_, κ₀, _, _, ⟨old, new⟩, _⟩ := agree i hi
    exact (h.criticals.1.2.1.2 i κ₀ κ old row) ▸ new
  have edgeKeep i k f (hk : M.mem k α) (edge : It_map_d G i k f) : It_map_d G' i k f :=
    (edges' i k f (inside k hk)).mpr ((edges i k f hk).mp edge)
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, well, collapse⟩ :=
    h.limit_quotient_wf_of_continuation_l Z lim cone mn cof source family coherent trace sub readA rows fn
      system limit model later lim' succ hβ modelKeep edgeKeep moveKeep criticalKeep
  exact ⟨well, collapse⟩

end YesMetaZFC.SetTheory.LargeCardinal
