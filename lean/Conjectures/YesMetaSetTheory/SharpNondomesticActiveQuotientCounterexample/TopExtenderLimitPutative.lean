import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderLimitOwnership
import Conjectures.YesMetaSetTheory.SharpNondomesticActiveQuotientCounterexample.FrameCoreExtension

/-! # 给定极限顶商的原关系后继

常值图使用给定的极限投影。把原锥附到线性树，再用该常值图和原测度
记录活动步。良基共尾枝可以直接回读最后节点的关系。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ nd_top_raw_self_active_l
    {ω ν J Λ N W F d J₂ O₂ V₂ D₂ p₂ T₂ R₂ q₂ b₂ B₂ S₂}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W)
    (loc : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω N W ν Λ F)
    (family : Em_source_d ω ν Λ N F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N W F J₂ O₂ V₂ D₂ p₂ T₂ R₂)
    (limit : Di_limit_d D₂ p₂ T₂ R₂ q₂ B₂ S₂) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b₂ B₂ S₂) :
    ∃ j p, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d b₂ N B₂ j ∧ Ep_constants_d N q₂ j ∧ Wc_ext_d B₂ S₂ ∧
      It_payload_d p ν Λ F ∧ It_active_d Z ω d d b₂ j p := by
  have elementary := system.toEp_graph_d.elementary_l Z source family coherent
  obtain_dep ⟨d₀, j, mn₀, map, constants, ext⟩ :=
    ep_constant_l Z source family system limit model elementary
  have sameCode := (smem_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 mn₀ mn).1
  subst d₀
  have owns := loc
  obtain_dep ⟨_, hν, hΛ, hF, _⟩ := owns
  have fs := source.read_source_l Z
  have agree : Ea_agree_d ω ν N N := fun _ _ _ _ _ _ => Iff.rfl
  obtain_dep ⟨z, Γ, k, numbers, agreement, zs, _, ks⟩ :=
    agree.raw_l Z fs (source.omega.transitive (ZF.modelsKP Z)) mn mn source.transitive hν hν
  have graph := system.toEp_graph_d.raw_l Z fs mn source.theory source mn hν hΛ hF
    numbers zs agreement (fun x y xy => ((ks x y).mp xy).2) family coherent
  obtain_dep ⟨s, hs⟩ := ((kp_pair_l (ZF.modelsKP Z))).total Λ F
  obtain_dep ⟨p, hp⟩ := ((kp_pair_l (ZF.modelsKP Z))).total ν s
  have payload : It_payload_d p ν Λ F := ⟨s, hp, hs⟩
  refine ⟨j, p, map, constants, ext, payload, ?_⟩
  refine_pack ⟨ν, Λ, F, N, W, N, W, payload, mn.1, mn.1,
    ω, z, Γ, k, Λ, J₂, O₂, V₂, D₂, p₂, T₂, R₂, q₂, B₂, S₂,
    loc, numbers, agreement, ?_, graph, system.diagram, limit, model, map, ?_⟩
  · intro x
    constructor
    · intro hx
      have hN := source.transitive Λ hΛ x hx
      exact ⟨hN, (mn.2 x Λ).mpr ⟨hN, hΛ, hx⟩⟩
    · intro hx
      exact ((mn.2 x Λ).mp hx.2).2.2
  · intro x B hxB
    obtain_dep ⟨u, a, H, f, D, _, ff, fc, hf, pair, huB⟩ := constants x B hxB
    exact_pack ⟨a, D, f, ff.function_l source.transitive, fc, u, H, pair, hf, huB⟩

/-- 把原锥和指定的未坍塌商接到同一历史，保留旧箭头、极限入腿及末端活动记录。 -/
theoremₛ Nd_top_predicate_history_d.limit_quotient_putative_tree_l
    {ω c₀ α T Q G E C d N W P ν J Λ F A
      J₂ O₂ V₂ D₂ p₂ T₂ R₂ q₂ b₂ B₂ S₂}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W)
    (cof : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W) (sub : M.MemberSubset Λ N)
    (family : Em_source_d ω ν Λ N F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N F)
    (trace : Nd_top_predicate_d N F A)
    (readA : ∀ z, M.mem z A ↔ M.mem z N ∧ Nd_top_limit_accept_d E P z)
    (rows : ∀ a U, Rd_entry_d a U F → Nd_top_limit_row_d N A a U)
    (function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N W F J₂ O₂ V₂ D₂ p₂ T₂ R₂)
    (limit : Di_limit_d D₂ p₂ T₂ R₂ q₂ B₂ S₂) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b₂ B₂ S₂) :
    ∃ β γ U Q' G' E' j p,
      M.SuccessorOf β α ∧ M.SuccessorOf γ β ∧ It_tree_core_d Z ω c₀ γ U Q' G' E' ∧
      It_branch_d γ U γ ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d b₂ N B₂ j ∧ Ep_constants_d N q₂ j ∧ Wc_ext_d B₂ S₂ ∧
      It_payload_d p ν Λ F ∧ It_active_d Z ω d d b₂ j p ∧
      Rd_entry_d α d Q' ∧ Rd_entry_d β b₂ Q' ∧ Rd_entry_d α p E' ∧ It_map_d G' α β j ∧
      (∀ i a, M.mem i α → (Rd_entry_d i a Q' ↔ Rd_entry_d i a Q)) ∧
      (∀ i k f, M.mem k α → (It_map_d G' i k f ↔ It_map_d G i k f)) ∧
      (∀ i f, M.mem i α → (It_map_d G' i α f ↔ Rd_entry_d i f P)) ∧
      (∀ i f, M.mem i α → (It_map_d G' i β f ↔ ∃ g, Rd_entry_d i g P ∧ It_comp_d g j f)) ∧
      (∀ i a, Rd_entry_d i a E' ↔ Rd_entry_d i a E ∨ i = α ∧ a = p) ∧
      (∀ i c X R, M.mem i β → Rd_entry_d i c Q' → KPair_d M c X R → Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) ∧
      ∀ B, It_wf_branch_d Z ω γ U Q' G' B → Wf_rel_d B₂ S₂ := by
  have locality := (h.limit_owned_measure_l Z lim cone mn source cof family trace sub readA rows function).1
  obtain_dep ⟨j, p, map, constants, ext, payload, active⟩ :=
    nd_top_raw_self_active_l Z source mn locality family coherent system limit model
  obtain_dep ⟨_, source₀⟩ := source.rebase_l source.omega_mem (fun _ hn => hn)
    (source.cardinal_small.mono_mem_l (kp_pair_l (ZF.modelsKP Z)) mn source.omega_mem source.below)
  have ready := it_source_mem_l Z mn source₀
  have old : It_tree_d Z ω c₀ α T Q G E := by
    refine ⟨h.tree, ?_⟩
    intro i c ic
    have hi := (h.tree.diagram.model_domain i).mpr ⟨c, ic⟩
    obtain_dep ⟨c', X, R, ic', mx⟩ := h.tree.diagram.model_l Z hi
    have eq := h.tree.diagram.model_function.2 i c' c ic' ic
    subst c'
    obtain_dep ⟨f, hf⟩ := (cone.domain i).mp hi
    exact ready.pull_l Z mx mn.1 (cone.elementary i f c X R hf ic mx)
  obtain_dep ⟨β, V, Q₁, G₁, sβ, middle, order₁, models₁, maps₁, legs⟩ :=
    it_tree_limit_l Z old lim h.linear cone ready
  have atLimit := (models₁ α d).mpr (Or.inr ⟨rfl, rfl⟩)
  obtain_dep ⟨γ, U, Q', G', E', sγ, tree, order₂, models₂, maps₂, moves, edge, composed⟩ :=
    it_tree_extend_core_l Z middle.toIt_tree_core_d sβ atLimit atLimit mn.1 model map (Or.inr active)
  have last i (hi : M.mem i γ) : Rd_entry_d i β U := by
    rcases (sγ i).mp hi with hiβ | eq
    · have prior : i = α ∨ M.mem i α :=
        ((sβ i).mp hiβ).elim Or.inr (fun e => Or.inl (Z.1.eq_of_same_members i α e))
      have below := (order₁ i α).mpr (Or.inr ⟨rfl, prior⟩)
      exact (order₂ i β).mpr (Or.inr ⟨rfl, Or.inr below⟩)
    · have same := Z.1.eq_of_same_members i β eq
      subst i
      exact tree.diagram.order.refl β hi
  have linear : It_branch_d γ U γ := ⟨fun _ hi => hi,
    fun i k hi hk => tree.diagram.order.chain i k β (last i hi) (last k hk),
    fun i k order _ => (tree.diagram.order.bound i k order).1,
    fun i hi => ⟨i, hi, Or.inl rfl⟩⟩
  have terminal := (models₂ β b₂).mpr (Or.inr ⟨rfl, rfl⟩)
  have middleModel i a (hi : M.mem i β) : Rd_entry_d i a Q' ↔ Rd_entry_d i a Q₁ :=
    (models₂ i a).trans ⟨fun hx => hx.elim id
      (fun hnew => (KP.mem_irrefl_d (ZF.modelsKP Z) β (hnew.1 ▸ hi)).elim), Or.inl⟩
  have before i a (hi : M.mem i α) : Rd_entry_d i a Q' ↔ Rd_entry_d i a Q :=
    (middleModel i a ((sβ i).mpr (Or.inl hi))).trans ((models₁ i a).trans
      ⟨fun hx => hx.elim id (fun hnew => (KP.mem_irrefl_d (ZF.modelsKP Z) α (hnew.1 ▸ hi)).elim), Or.inl⟩)
  refine ⟨β, γ, U, Q', G', E', j, p, sβ, sγ, tree, linear, map, constants, ext, payload, active,
    (models₂ α d).mpr (Or.inl atLimit), terminal, (moves α p).mpr (Or.inr ⟨rfl, rfl⟩),
    edge, before, ?_, ?_, ?_, moves, ?_, ?_⟩
  · intro i k f hk
    exact (maps₂ i k f ((sβ k).mpr (Or.inl hk))).trans (maps₁ i k f hk)
  · intro i f hi
    exact (maps₂ i α f sβ.predecessor_mem).trans (legs i f hi)
  · intro i f hi
    exact (composed i f ((sβ i).mpr (Or.inl hi))).trans (exists_congr fun g =>
      and_congr (legs i g hi) Iff.rfl)
  · intro i c X R hi hc pair
    rcases (sβ i).mp hi with hiα | eq
    · obtain_dep ⟨κ, ik⟩ := (h.criticals.1.2.2 i).mp hiα
      obtain_dep ⟨Y, S, owned, _, _⟩ := h.stages i κ c ik ((before i c hiα).mp hc)
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M owned.1.1 pair
      exact owned
    · have same := Z.1.eq_of_same_members i α eq
      subst i
      have cc := tree.diagram.model_function.2 α c d hc ((models₂ α d).mpr (Or.inl atLimit))
      subst c
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M mn.1.1 pair
      exact mn
  · intro B wf
    obtain_dep ⟨i, hi, atOrAbove⟩ := wf.1.cofinal β sγ.predecessor_mem
    have lastMem : M.mem β B := by
      rcases atOrAbove with eq | lt
      · exact eq.symm ▸ hi
      · rcases (sγ i).mp (wf.1.subset i hi) with hiβ | eq
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) β (middle.diagram.order.ordinal.transitive i hiβ β lt)).elim
        · exact Z.1.eq_of_same_members i β eq ▸ hi
    exact wf.node_wf_l Z tree.omega tree.diagram lastMem terminal model

end YesMetaZFC.SetTheory.LargeCardinal
