import Conjectures.YesMetaSetTheory.SharpNondomesticActiveQuotientCounterexample.TopExtenderLimitPutative
import Conjectures.YesMetaSetTheory.SharpNondomesticActiveQuotientCounterexample.TopExtenderDescentRestriction
import Conjectures.YesMetaSetTheory.SharpNondomesticActiveQuotientCounterexample.TopExtenderLimitHullDiagram
import Conjectures.YesMetaSetTheory.SharpNondomesticActiveQuotientCounterexample.ReflectHullFinite
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.TreeSyntax
import YesMetaZFC.Model.SetTheory.DirectedSystem.Relative

/-! # 指定极限商的内部可数反例与主动根 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)

private theoremₛ Nd_top_predicate_history_d.limit_active_root_l
    {ω c₀ α T Q G E C} (h : Nd_top_predicate_history_d (ZFC.models_zf_l CM) ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α) :
    ∃ e X R A Rₐ, Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) c₀ X R ∧ Spred_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) e X A Rₐ := by
  obtain_dep ⟨o, empty, _⟩ := h.tree.omega.1.1
  obtain ⟨i, hi⟩ := lim.2.1
  have rootIn := (h.tree.diagram.order.bound o i (h.tree.diagram.order.root_l (ZFC.models_zf_l CM) empty i hi)).1
  obtain_dep ⟨κ, critical⟩ := (h.criticals.1.2.2 o).mp rootIn
  obtain_dep ⟨f, edge⟩ := h.tree.diagram.map_l (ZFC.models_zf_l CM) (h.tree.diagram.order.refl o rootIn)
  obtain_dep ⟨c, _, X, R, _, _, _, _, _, _, _, _, A, _, hc, _, model, _, _, _, _, _,
    _, _, _, _, _, _, _, _, map⟩ :=
    h.predicate_maps o o f κ κ edge critical critical
  have same := h.tree.diagram.model_function.2 o c c₀ hc (h.tree.root o empty)
  subst c
  obtain_dep ⟨e, Rₐ, _, _, active, _, _⟩ := map
  exact ⟨e, X, R, A, Rₐ, model, active⟩

/-- 由指定商不良基取得同一商的内部下降图。在一个可数反射壳中同时恢复
    原拟树的全初等图列、根的主动谓词及末端的下降图。末边和入腿各自对应
    原历史中的同一张图。共同核心公式在壳内成立。 -/
theoremₛ Nd_top_predicate_history_d.limit_quotient_countable_counterexample_l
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
    ∃ β γ T' Q' G' E' j p,
      M.SuccessorOf β α ∧ M.SuccessorOf γ β ∧ It_tree_core_d (ZFC.models_zf_l CM) ω c₀ γ T' Q' G' E' ∧
      It_branch_d γ T' γ ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω d b₂ N B₂ j ∧ Ep_constants_d N q₂ j ∧
      Rd_entry_d α d Q' ∧ Rd_entry_d β b₂ Q' ∧ Rd_entry_d α p E' ∧ It_map_d G' α β j ∧
      (∀ i f, M.mem i α → (It_map_d G' i α f ↔ Rd_entry_d i f P)) ∧
      (∀ i f, M.mem i α → (It_map_d G' i β f ↔ ∃ g, Rd_entry_d i g P ∧ It_comp_d g j f)) ∧
    ∃ e X Aᵣ Rᵣ D, Spred_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) e X Aᵣ Rᵣ ∧ Fn0_d ω B₂ D ∧ Wf_desc_d S₂ D ∧
    ∃ H Rₕ b Jₕ Y Rᵧ y Jᵧ L V π,
      Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω ω Jₕ H Rₕ ∧ Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω ω Jᵧ Y Rᵧ ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) b H Rₕ ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) y Y Rᵧ ∧
      Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω b y H Y π ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) H ω ∧ M.mem L H ∧ Fs_read_d ω L ∧ Rd_entry_d L V π ∧
    ∃ cₛ eₛ Aₛ Xₛ Rₛ Rₐ r₀ bₛ Bₛ Sₛ r₂ Dₛ αₛ βₛ γₛ Tₛ Qₛ Gₛ Eₛ dₛ jₛ pₛ qₛ D₂ₛ p₂ₛ T₂ₛ R₂ₛ Pₛ Nₛ Wₛ r₁,
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) cₛ Xₛ Rₛ ∧ Spred_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) eₛ Xₛ Aₛ Rₐ ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω eₛ e Xₛ X r₀ ∧
      Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) bₛ Bₛ Sₛ ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω bₛ b₂ Bₛ B₂ r₂ ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) r₀ π Xₛ ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) r₂ π Bₛ ∧
      M.SuccessorOf βₛ αₛ ∧ M.SuccessorOf γₛ βₛ ∧ It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω γₛ Tₛ Qₛ Gₛ ∧ It_branch_d γₛ Tₛ γₛ ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) γₛ ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) Xₛ ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) Bₛ ω ∧
      (∀ i c X R, Rd_entry_d i c Qₛ → KPair_d M c X R → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) X ω) ∧
      (∀ z, (∀ x, ¬ M.mem x z) → Rd_entry_d z cₛ Qₛ) ∧
      Rd_entry_d αₛ dₛ Qₛ ∧ Rd_entry_d βₛ bₛ Qₛ ∧ Rd_entry_d αₛ pₛ Eₛ ∧ It_map_d Gₛ αₛ βₛ jₛ ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) dₛ Nₛ Wₛ ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω dₛ bₛ Nₛ Bₛ jₛ ∧
      Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω dₛ d Nₛ N r₁ ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) r₁ π Nₛ ∧
      (∀ x y x' y', Rd_entry_d x y jₛ → Rd_entry_d x x' r₁ → Rd_entry_d y y' r₂ → Rd_entry_d x' y' j) ∧
      Di_limit_d D₂ₛ p₂ₛ T₂ₛ R₂ₛ qₛ Bₛ Sₛ ∧ Rd_entry_d qₛ q₂ π ∧ Rd_entry_d D₂ₛ D₂ π ∧
      Rd_entry_d p₂ₛ p₂ π ∧ Rd_entry_d T₂ₛ T₂ π ∧ Rd_entry_d R₂ₛ R₂ π ∧
      Rd_entry_d Bₛ B₂ π ∧ Rd_entry_d Sₛ S₂ π ∧
      (∀ i i' f f', Rd_entry_d i i' π → Rd_entry_d f f' π → M.mem i αₛ →
        (It_map_d Gₛ i αₛ f ↔ Rd_entry_d i f Pₛ)) ∧
      Fn0_d ω Bₛ Dₛ ∧ Wf_desc_d Sₛ Dₛ ∧ ¬ Wf_rel_d Bₛ Sₛ ∧ Rd_entry_d Dₛ D π ∧
      (∀ n v, Rd_entry_d n v D ↔ ∃ w, Rd_entry_d n w Dₛ ∧ Rd_entry_d w v r₂) ∧
      Rd_entry_d cₛ c₀ π ∧ Rd_entry_d eₛ e π ∧ Rd_entry_d Aₛ Aᵣ π ∧ Rd_entry_d bₛ b₂ π ∧
      Rd_entry_d αₛ α π ∧ Rd_entry_d βₛ β π ∧ Rd_entry_d γₛ γ π ∧ Rd_entry_d Tₛ T' π ∧
      Rd_entry_d Qₛ Q' π ∧ Rd_entry_d Gₛ G' π ∧ Rd_entry_d Eₛ E' π ∧
      Rd_entry_d dₛ d π ∧ Rd_entry_d jₛ j π ∧ Rd_entry_d pₛ p π ∧ Rd_entry_d Pₛ P π ∧
      ∃ (nl : Nonempty {x // M.mem x L}) (ρ : Env (rt_model_l L nl) 7),
        (ρ.bound 6).val = ω ∧ (ρ.bound 5).val = cₛ ∧ (ρ.bound 4).val = γₛ ∧
        (ρ.bound 3).val = Tₛ ∧ (ρ.bound 2).val = Qₛ ∧ (ρ.bound 1).val = Gₛ ∧ (ρ.bound 0).val = Eₛ ∧
        Formula.satisfies ρ (it_tree_core_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) := by
  have hw := h.tree.omega
  obtain_dep ⟨β, γ, T', Q', G', E', j, p, sβ, sγ, tree, linear, map, constants, _, _, _,
    atLimit, terminal, move, edge, _, _, legs, lastLegs, _, _, _⟩ :=
    h.limit_quotient_putative_tree_l (ZFC.models_zf_l CM) lim cone mn cof source sub family coherent trace readA rows fn system limit model
  obtain_dep ⟨e, X, R, Aᵣ, Rᵣ, passive, root⟩ := h.limit_active_root_l CM lim
  have existsDesc : ∃ D, Fn0_d ω B₂ D ∧ Wf_desc_d S₂ D := by
    apply Classical.byContradiction
    intro noDescent
    apply bad
    exact wf_of_no_desc_l (ZFC.models_zf_l CM) (ZFC.dc_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) CM hw) (fun D df dd => noDescent ⟨D, df, dd⟩)
  obtain_dep ⟨D, df, dd⟩ := existsDesc
  let v : Fin 24 → M.Domain := fun i =>
    [c₀, e, Aᵣ, b₂, D, α, β, γ, T', Q', G', E', d, j, p, q₂, D₂, P, ω, p₂, T₂, R₂, B₂, S₂].get i
  let φ : Formula 1 7 := it_tree_core_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  let ψ : Formula 1 7 := di_limit_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have closed : φ.FreeClosed := by simp -implicitDefEqProofs [φ]
  have closedLimit : ψ.FreeClosed := by simp -implicitDefEqProofs [ψ]
  let treeFormula : Lr_formula := ⟨7, φ, closed⟩
  let limitFormula : Lr_formula := ⟨7, ψ, closedLimit⟩
  obtain_dep ⟨H, Rₕ, b, Jₕ, Y, Rᵧ, y, Jᵧ, L, V, π, sh, sy, mh, my, outer, size, hL, read, vt, lv, reflect, params⟩ :=
    ep_reflect_hull_finite_l CM hw v [treeFormula, limitFormula]
  obtain_dep ⟨cₛ, hc, cc⟩ := params 0
  obtain_dep ⟨eₛ, _, ee⟩ := params 1
  obtain_dep ⟨Aₛ, _, aa⟩ := params 2
  obtain_dep ⟨bₛ, _, bb⟩ := params 3
  obtain_dep ⟨Dₛ, _, dd'⟩ := params 4
  obtain_dep ⟨αₛ, _, αα⟩ := params 5
  obtain_dep ⟨βₛ, _, ββ⟩ := params 6
  obtain_dep ⟨γₛ, hγ, γγ⟩ := params 7
  obtain_dep ⟨Tₛ, ht, tt⟩ := params 8
  obtain_dep ⟨Qₛ, hq, qq⟩ := params 9
  obtain_dep ⟨Gₛ, hg, gg⟩ := params 10
  obtain_dep ⟨Eₛ, he, ee'⟩ := params 11
  obtain_dep ⟨dₛ, _, dp⟩ := params 12
  obtain_dep ⟨jₛ, _, jj⟩ := params 13
  obtain_dep ⟨pₛ, _, pp⟩ := params 14
  obtain_dep ⟨qₛ, hqₛ, πq⟩ := params 15
  obtain_dep ⟨D₂ₛ, hD₂, πD⟩ := params 16
  obtain_dep ⟨Pₛ, _, πP⟩ := params 17
  obtain_dep ⟨w, hwL, wh⟩ := params 18
  obtain_dep ⟨p₂ₛ, hp₂, πp₂⟩ := params 19
  obtain_dep ⟨T₂ₛ, hT₂, πT₂⟩ := params 20
  obtain_dep ⟨R₂ₛ, hR₂, πR₂⟩ := params 21
  obtain_dep ⟨B₀, hB₀, πB₀⟩ := params 22
  obtain_dep ⟨S₀, hS₀, πS₀⟩ := params 23
  have fixed := outer.omega_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (ZFC.models_zf_l CM) hw sh.transitive sy.transitive mh my sh.omega_mem
  have nat := outer.natural_l (ZFC.models_zf_l CM) hw sh.transitive sy.transitive mh my sh.omega_mem
  have ew : w = ω := outer.1.2 w ω ω wh fixed
  subst w
  obtain_dep ⟨Xₛ, Rₐ, r₀, rootₛ, πX, _, rr₀, er₀⟩ := ep_predicate_restriction_l (ZFC.models_zf_l CM) sh sy mh my outer ee aa root
  obtain_dep ⟨X₀, Rₛ, passiveₛ, πX₀, πR⟩ := ep_set_model_pull_l (ZFC.models_zf_l CM) hw sh.transitive sy.transitive mh my outer cc passive.1
  have sameX := outer.1.2 X₀ Xₛ X πX₀ πX
  subst X₀
  have rootMem := ep_set_membership_pull_l (ZFC.models_zf_l CM) hw sh.transitive sy.transitive mh my outer passiveₛ passive πX₀ πR
  obtain_dep ⟨Bₛ, Sₛ, r₂, modelₛ, πB, πS, rr₂, er₂, dfₛ, dsₛ, descend⟩ :=
    ep_descending_restriction_l (ZFC.models_zf_l CM) sh sy mh my outer bb dd' model df dd
  have sameB := outer.1.2 B₀ Bₛ B₂ πB₀ πB
  have sameS := outer.1.2 S₀ Sₛ S₂ πS₀ πS
  subst B₀ S₀
  obtain_dep ⟨Nₛ, Wₛ, atₛ, πN, πW⟩ := ep_set_model_pull_l (ZFC.models_zf_l CM) hw sh.transitive sy.transitive mh my outer dp mn.1
  have atMem := ep_set_membership_pull_l (ZFC.models_zf_l CM) hw sh.transitive sy.transitive mh my outer atₛ mn πN πW
  obtain_dep ⟨r₁, rr₁, er₁⟩ := ep_set_restriction_l (ZFC.models_zf_l CM) sh sy mh my outer atₛ mn.1 πN πW
  obtain ⟨diagram, linearₛ⟩ := it_linear_diagram_pull_l (ZFC.models_zf_l CM) sh sy mh my outer hL read.transitive vt lv hq hg
    γγ tt qq gg tree.diagram linear
  have entry {x x' z z' f f' : M.Domain} (hx : Rd_entry_d x x' π)
      (hz : Rd_entry_d z z' π) (hf : Rd_entry_d f f' π) :=
    outer.entry_l (ZFC.models_zf_l CM) hw sh.transitive sy.transitive mh my hx hz hf
  have limitₛ := (entry αα dp qq).mpr atLimit
  have terminalₛ := (entry ββ bb qq).mpr terminal
  have moveₛ := (entry αα pp ee').mpr move
  have edgeₛ := (ep_iteration_map_pull_l (ZFC.models_zf_l CM) sh sy mh my outer gg αα ββ jj).mpr edge
  have mapₛ := diagram.elementary αₛ βₛ jₛ dₛ Nₛ Wₛ bₛ Bₛ Sₛ edgeₛ limitₛ terminalₛ atₛ modelₛ
  have succ {a a' b b' : M.Domain} (pa : Rd_entry_d a a' π) (pb : Rd_entry_d b b' π) :
      M.SuccessorOf b a ↔ M.SuccessorOf b' a' := by
    let σ : Env M 2 := ⟨fin_cases b (fun _ => a), fun _ => a⟩
    let τ : Env M 2 := ⟨fin_cases b' (fun _ => a'), fun _ => a'⟩
    have images : ∀ i : Fin 2, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (σ.bound i) (τ.bound i) π := by
      intro i
      refine fin_cases (n := 1) (p := fun j => M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (σ.bound j) (τ.bound j) π)
        ?_ (fun _ => ?_) i
      · change M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) b b' π
        exact pb
      · change M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) a a' π
        exact pa
    have moved := smap_delta_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (ZFC.models_zf_l CM) hw sh.transitive sy.transitive mh my outer (n := 2)
      (KP.succ0_m .newest (.bound 1)) (by simp -implicitDefEqProofs) (KP.succ0_delta_l ..) σ τ images
    simp only [KP.succ0_sat_l (ZFC.models_zf_l CM).1] at moved
    change (M.SuccessorOf b a ↔ M.SuccessorOf b' a') at moved
    exact moved
  have count {x : M.Domain} (hx : M.mem x H) : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) x ω := by
    obtain ⟨i, hi⟩ := ZF.exists_inclusionInjection (ZFC.models_zf_l CM) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (sh.transitive x hx)
    obtain ⟨f, hf⟩ := size
    exact ZF.exists_compositionInjection (ZFC.models_zf_l CM) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) hi hf
  have countNodes i c X R (ia : Rd_entry_d i c Qₛ) (code : KPair_d M c X R) :=
    count (code.mem_l M sh.transitive (rd_entry_transitive_l sh.transitive (outer.1.1.input_mem_of_pairMember qq) ia).2).1
  have atRoot z (hz : ∀ x, ¬ M.mem x z) : Rd_entry_d z cₛ Qₛ := by
    obtain_dep ⟨o, empty, ho⟩ := hw.1.1
    have oz := (ZFC.models_zf_l CM).1.eq_of_same_members o z fun x => iff_of_false (empty x) (hz x)
    exact (entry (nat z (oz ▸ ho)) cc qq).mpr (tree.root z hz)
  have commute x y x' y' (xy : Rd_entry_d x y jₛ) (xx : Rd_entry_d x x' r₁) (yy : Rd_entry_d y y' r₂) :=
    (entry ((rr₁.2 x x').mp xx).2 ((rr₂.2 y y').mp yy).2 jj).mp xy
  have incoming i i' f f' (ii : Rd_entry_d i i' π) (ff : Rd_entry_d f f' π) (hi : M.mem i αₛ) :=
    (ep_iteration_map_pull_l (ZFC.models_zf_l CM) sh sy mh my outer gg ii αα ff).trans
      ((legs i' f' ((outer.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (ZFC.models_zf_l CM) hw mh my ii αα).mp hi)).trans (entry ii ff πP).symm)
  let nl : Nonempty {x // M.mem x L} := ⟨⟨ω, hwL⟩⟩
  let ρ : Env (rt_model_l L nl) 7 :=
    ⟨Fin.cases ⟨Eₛ, he⟩ (Fin.cases ⟨Gₛ, hg⟩ (Fin.cases ⟨Qₛ, hq⟩ (Fin.cases ⟨Tₛ, ht⟩
      (Fin.cases ⟨γₛ, hγ⟩ (Fin.cases ⟨cₛ, hc⟩ (fun _ => ⟨ω, hwL⟩)))))), fun _ => ⟨ω, hwL⟩⟩
  let η : Env M 7 := ⟨Fin.cases E' (Fin.cases G' (Fin.cases Q' (Fin.cases T'
    (Fin.cases γ (Fin.cases c₀ (fun _ => ω)))))), fun _ => ω⟩
  have images : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i) π :=
    Fin.cases ee' (Fin.cases gg (Fin.cases qq (Fin.cases tt (Fin.cases γγ (Fin.cases cc (fun _ => fixed))))))
  let σ : Env (rt_model_l L nl) 7 :=
    ⟨Fin.cases ⟨Sₛ, hS₀⟩ (Fin.cases ⟨Bₛ, hB₀⟩ (Fin.cases ⟨qₛ, hqₛ⟩ (Fin.cases ⟨R₂ₛ, hR₂⟩
      (Fin.cases ⟨T₂ₛ, hT₂⟩ (Fin.cases ⟨p₂ₛ, hp₂⟩ (fun _ => ⟨D₂ₛ, hD₂⟩)))))), fun _ => ⟨D₂ₛ, hD₂⟩⟩
  let τ : Env M 7 := ⟨Fin.cases S₂ (Fin.cases B₂ (Fin.cases q₂ (Fin.cases R₂
    (Fin.cases T₂ (Fin.cases p₂ (fun _ => D₂)))))), fun _ => D₂⟩
  have quotientImages : ∀ i, Rd_entry_d (σ.bound i).val (τ.bound i) π :=
    Fin.cases πS (Fin.cases πB (Fin.cases πq (Fin.cases πR₂ (Fin.cases πT₂ (Fin.cases πp₂ (fun _ => πD))))))
  have treeTruth := (it_tree_core_sat_l (ZFC.models_zf_l CM) η (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).mpr tree
  have quotientTruth := (di_limit_sat_l (ZFC.models_zf_l CM).1 τ (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).mpr limit
  have treeReflect := reflect treeFormula (List.mem_cons_self ..)
  have limitReflect := reflect limitFormula (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have inside := (outer.reflected_l (ZFC.models_zf_l CM) hw sh.transitive sy.transitive mh my read.transitive nl lv
    φ closed treeReflect ρ η images).mpr treeTruth
  have quotientInside := (outer.reflected_l (ZFC.models_zf_l CM) hw sh.transitive sy.transitive mh my read.transitive nl lv
    ψ closedLimit limitReflect σ τ quotientImages).mpr quotientTruth
  have localLimit := (di_limit_sat_l (rt_model_ext_l (ZFC.models_zf_l CM).1 read.transitive nl) σ
    (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).mp quotientInside
  have exactLimit : Di_limit_d D₂ₛ p₂ₛ T₂ₛ R₂ₛ qₛ Bₛ Sₛ :=
    rt_di_limit_l (ZF.modelsKP (ZFC.models_zf_l CM)) read.transitive nl read.pair (σ.bound 6) (σ.bound 5) (σ.bound 4) (σ.bound 3)
      (σ.bound 2) (σ.bound 1) (σ.bound 0) localLimit
  exact ⟨β, γ, T', Q', G', E', j, p, sβ, sγ, tree, linear, map, constants, atLimit, terminal, move, edge, legs, lastLegs,
    e, X, Aᵣ, Rᵣ, D, root, df, dd,
    H, Rₕ, b, Jₕ, Y, Rᵧ, y, Jᵧ, L, V, π, sh, sy, mh, my, outer, size, hL, read, lv,
    cₛ, eₛ, Aₛ, Xₛ, Rₛ, Rₐ, r₀, bₛ, Bₛ, Sₛ, r₂, Dₛ, αₛ, βₛ, γₛ, Tₛ, Qₛ, Gₛ, Eₛ, dₛ, jₛ, pₛ, qₛ, D₂ₛ, p₂ₛ, T₂ₛ, R₂ₛ,
    Pₛ, Nₛ, Wₛ, r₁,
    rootMem, rootₛ, er₀, modelₛ, er₂, rr₀, rr₂, (succ αα ββ).mpr sβ, (succ ββ γγ).mpr sγ,
    diagram, linearₛ, count (outer.1.1.input_mem_of_pairMember γγ), count (outer.1.1.input_mem_of_pairMember πX),
    count (outer.1.1.input_mem_of_pairMember πB), countNodes, atRoot, limitₛ, terminalₛ, moveₛ, edgeₛ,
    atMem, mapₛ, er₁, rr₁, commute, exactLimit, πq, πD, πp₂, πT₂, πR₂, πB, πS, incoming, dfₛ, dsₛ,
    fun wf => wf_no_desc_l (ZFC.models_zf_l CM) hw wf dfₛ dsₛ, dd', descend, cc, ee, aa, bb, αα, ββ, γγ, tt, qq, gg, ee', dp, jj, pp, πP,
    nl, ρ, rfl, rfl, rfl, rfl, rfl, rfl, rfl, inside⟩

end YesMetaZFC.SetTheory.LargeCardinal
