import Conjectures.YesMetaSetTheory.SharpNondomesticCountableTreeNoWfBranch.TopExtenderLimitCountableCertifiedTree

/-! # 指定商的同一可数反例中的实际树图条件 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)

/-- 同一个指定小商反例中的实际可数树保留旧步骤和极限覆盖。任何共尾枝都
    含有末节点，故从该树的指定末商读出的下降图会排除良基共尾枝。 -/
theoremₛ Nd_top_predicate_history_d.limit_quotient_countable_geometry_l
    {ω c₀ α T Q G E C d N W P ν J Λ F A J₂ O₂ V₂ D₂ p₂ T₂ R₂ q₂ b₂ B₂ S₂}
    (h : Nd_top_predicate_history_d (ZFC.models_zf_l CM) ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) d N W)
    (cof : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) C α ν) (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω ν J N W)
    (family : Em_source_d ω ν Λ N F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω ν Λ N F)
    (trace : Nd_top_predicate_d N F A) (sub : M.MemberSubset Λ N)
    (readA : ∀ z, M.mem z A ↔ M.mem z N ∧ Nd_top_limit_accept_d E P z)
    (rows : ∀ a U, Rd_entry_d a U F → Nd_top_limit_row_d N A a U) (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω ν Λ N W F J₂ O₂ V₂ D₂ p₂ T₂ R₂)
    (limit : Di_limit_d D₂ p₂ T₂ R₂ q₂ B₂ S₂) (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) b₂ B₂ S₂) (bad : ¬ Wf_rel_d B₂ S₂) :
    ∃ β γ T' Q' G' E' j p e X Aᵣ Rᵣ D π,
      M.SuccessorOf β α ∧ M.SuccessorOf γ β ∧ It_tree_core_d (ZFC.models_zf_l CM) ω c₀ γ T' Q' G' E' ∧
      It_map_d G' α β j ∧ Rd_entry_d α p E' ∧ Spred_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) e X Aᵣ Rᵣ ∧ Fn0_d ω B₂ D ∧ Wf_desc_d S₂ D ∧
    ∃ cₛ eₛ Aₛ Xₛ Rₛ Rₐ r₀ bₛ Bₛ Sₛ r₂ Dₛ αₛ βₛ γₛ Tₛ Qₛ Gₛ Eₛ dₛ jₛ pₛ qₛ D₂ₛ p₂ₛ T₂ₛ R₂ₛ Pₛ Nₛ Wₛ r₁,
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) cₛ Xₛ Rₛ ∧ Spred_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) eₛ Xₛ Aₛ Rₐ ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω eₛ e Xₛ X r₀ ∧
      It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω γₛ Tₛ Qₛ Gₛ ∧ It_branch_d γₛ Tₛ γₛ ∧
      It_tree_core_d (ZFC.models_zf_l CM) ω cₛ γₛ Tₛ Qₛ Gₛ Eₛ ∧
      (∀ B, It_wf_branch_d (ZFC.models_zf_l CM) ω γₛ Tₛ Qₛ Gₛ B → False) ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) γₛ ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) Xₛ ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) Bₛ ω ∧
      (∀ i c X R, Rd_entry_d i c Qₛ → KPair_d M c X R → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) X ω) ∧
      (∀ z, (∀ x, ¬ M.mem x z) → Rd_entry_d z cₛ Qₛ) ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) Eₛ ∧
      (∀ i, (∃ v, Rd_entry_d i v Eₛ) ↔ ∃ k, M.mem k γₛ ∧ M.SuccessorOf k i) ∧
      (∀ δ, M.mem δ γₛ → M.IsLimitOrdinal δ → It_limit_d Tₛ Qₛ Gₛ δ) ∧
      M.SuccessorOf βₛ αₛ ∧ M.SuccessorOf γₛ βₛ ∧
      Rd_entry_d αₛ dₛ Qₛ ∧ Rd_entry_d βₛ bₛ Qₛ ∧ Rd_entry_d αₛ pₛ Eₛ ∧ It_map_d Gₛ αₛ βₛ jₛ ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) dₛ Nₛ Wₛ ∧ Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) bₛ Bₛ Sₛ ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω dₛ bₛ Nₛ Bₛ jₛ ∧
      It_active_d (ZFC.models_zf_l CM) ω dₛ dₛ bₛ jₛ pₛ ∧ It_step_d (ZFC.models_zf_l CM) ω Tₛ Qₛ Gₛ Eₛ αₛ βₛ ∧
      Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω dₛ d Nₛ N r₁ ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω bₛ b₂ Bₛ B₂ r₂ ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) r₀ π Xₛ ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) r₁ π Nₛ ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) r₂ π Bₛ ∧
      (∀ x y x' y', Rd_entry_d x y jₛ → Rd_entry_d x x' r₁ → Rd_entry_d y y' r₂ → Rd_entry_d x' y' j) ∧
      Di_limit_d D₂ₛ p₂ₛ T₂ₛ R₂ₛ qₛ Bₛ Sₛ ∧
      Rd_entry_d qₛ q₂ π ∧ Rd_entry_d D₂ₛ D₂ π ∧ Rd_entry_d p₂ₛ p₂ π ∧ Rd_entry_d T₂ₛ T₂ π ∧ Rd_entry_d R₂ₛ R₂ π ∧
      Rd_entry_d Bₛ B₂ π ∧ Rd_entry_d Sₛ S₂ π ∧
      Rd_entry_d Tₛ T' π ∧ Rd_entry_d Qₛ Q' π ∧ Rd_entry_d Gₛ G' π ∧ Rd_entry_d Eₛ E' π ∧ Rd_entry_d Pₛ P π ∧
      Rd_entry_d αₛ α π ∧ Rd_entry_d βₛ β π ∧ Rd_entry_d jₛ j π ∧ Rd_entry_d pₛ p π ∧
      (∀ i i' f f', Rd_entry_d i i' π → Rd_entry_d f f' π → M.mem i αₛ →
        (It_map_d Gₛ i αₛ f ↔ Rd_entry_d i f Pₛ)) ∧
      Fn0_d ω Bₛ Dₛ ∧ Wf_desc_d Sₛ Dₛ ∧ ¬ Wf_rel_d Bₛ Sₛ ∧ Rd_entry_d Dₛ D π ∧
      (∀ n v, Rd_entry_d n v D ↔ ∃ w, Rd_entry_d n w Dₛ ∧ Rd_entry_d w v r₂) := by
  obtain_dep ⟨β, γ, T', Q', G', E', j, p, sβ, sγ, tree, _, _, _, _, _, move, edge, _, _,
    e, X, Aᵣ, Rᵣ, D, root, df, dd,
    _, _, _, _, _, _, _, _, _, _, π, _, _, _, _, _, _, _, _, _,
    cₛ, eₛ, Aₛ, Xₛ, Rₛ, Rₐ, r₀, bₛ, Bₛ, Sₛ, r₂, Dₛ, αₛ, βₛ, γₛ, Tₛ, Qₛ, Gₛ, Eₛ, dₛ, jₛ, pₛ,
    qₛ, D₂ₛ, p₂ₛ, T₂ₛ, R₂ₛ, Pₛ, Nₛ, Wₛ, r₁,
    rootMem, rootₛ, er₀, modelₛ, er₂, rr₀, rr₂, smallSucc, finalSucc, diagram, linearₛ,
    countTree, countRoot, countTarget, countNodes, _, limitₛ, terminalₛ, moveₛ, edgeₛ,
    atMem, mapₛ, er₁, rr₁, commute, exactLimit, πq, πD, πp₂, πT₂, πR₂, πB, πS, incoming, dfₛ, dsₛ,
    badₛ, dd', descend, _, _, _, _, πfirst, πlast, _, tt, qq, gg, ee', _, πedge, πmove, πP,
    _, _, _, _, _, _, _, _, _, _, terminalFields⟩ :=
    h.limit_quotient_countable_certified_tree_l CM lim cone mn cof source family coherent trace sub readA rows fn
      system limit model bad
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, activeₛ, finalStep, coreₛ⟩ :=
    terminalFields
  have noWellFoundedBranch : ∀ B, It_wf_branch_d (ZFC.models_zf_l CM) ω γₛ Tₛ Qₛ Gₛ B → False := by
    intro B wf
    obtain_dep ⟨i, hi, atOrAbove⟩ := wf.1.cofinal βₛ finalSucc.predecessor_mem
    have lastMem : M.mem βₛ B := by
      rcases atOrAbove with eq | lt
      · exact eq.symm ▸ hi
      · rcases (finalSucc i).mp (wf.1.subset i hi) with below | eq
        · have lastOrdinal := coreₛ.diagram.order.ordinal.mem finalSucc.predecessor_mem
          exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l CM)) βₛ
            (lastOrdinal.transitive i below βₛ lt)).elim
        · exact (ZFC.models_zf_l CM).1.eq_of_same_members i βₛ eq ▸ hi
    exact badₛ (wf.node_wf_l (ZFC.models_zf_l CM) coreₛ.omega coreₛ.diagram lastMem terminalₛ modelₛ)
  exact ⟨β, γ, T', Q', G', E', j, p, e, X, Aᵣ, Rᵣ, D, π, sβ, sγ, tree, edge, move, root, df, dd,
    cₛ, eₛ, Aₛ, Xₛ, Rₛ, Rₐ, r₀, bₛ, Bₛ, Sₛ, r₂, Dₛ, αₛ, βₛ, γₛ, Tₛ, Qₛ, Gₛ, Eₛ, dₛ, jₛ, pₛ,
    qₛ, D₂ₛ, p₂ₛ, T₂ₛ, R₂ₛ, Pₛ, Nₛ, Wₛ, r₁,
    rootMem, rootₛ, er₀, diagram, linearₛ, coreₛ, noWellFoundedBranch, countTree, countRoot, countTarget,
    countNodes, coreₛ.root, coreₛ.move_function, coreₛ.move_domain, coreₛ.limits,
    smallSucc, finalSucc, limitₛ, terminalₛ, moveₛ, edgeₛ,
    atMem, modelₛ, mapₛ, activeₛ, finalStep, er₁, er₂, rr₀, rr₁, rr₂, commute,
    exactLimit, πq, πD, πp₂, πT₂, πR₂, πB, πS, tt, qq, gg, ee', πP,
    πfirst, πlast, πedge, πmove, incoming, dfₛ, dsₛ, badₛ, dd', descend⟩

end YesMetaZFC.SetTheory.LargeCardinal
