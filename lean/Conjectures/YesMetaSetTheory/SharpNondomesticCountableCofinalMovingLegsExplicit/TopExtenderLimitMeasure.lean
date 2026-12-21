import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderLimitArrows

/-! # 实际极限测度在原入腿上的查询

保留生成良基商时的谓词读回式。测试的支撑和集合沿同一条入腿进入极限，
读到的测度来自坍塌实际使用的那张图。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
private theoremₛ nd_top_limit_successor_mem_l {α i : M.Domain}
    (lim : M.IsLimitOrdinal α) (hi : M.mem i α) : ∃ k, M.mem k α ∧ M.SuccessorOf k i := by
  obtain_dep ⟨k, ok, succ⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (lim.1.mem hi)
  obtain_dep ⟨l, hl, il⟩ := lim.2.2 i hi
  have hk : M.mem k α := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ok (lim.1.mem hl) with eq | lt | gt
    · exact eq.symm ▸ hl
    · exact lim.1.transitive l hl k lt
    · rcases (succ l).mp gt with li | eq
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i ((lim.1.mem hi).transitive l li i il)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (Z.1.eq_of_same_members l i eq ▸ il)).elim
  exact ⟨k, hk, succ⟩

/-- 原操作记录的真实载荷由该阶段的实际所属判断解释。 -/
theoremₛ Nd_top_predicate_history_d.limit_payload_owned_l
    {ω c₀ α T Q G E C i c X R p κ L F}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (ic : Rd_entry_d i c Q) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tx : M.TransitiveSet X)
    (ip : Rd_entry_d i p E) (pay : It_payload_d p κ L F) : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω X R κ L F := by
  have hi := (h.tree.diagram.model_domain i).mpr ⟨c, ic⟩
  obtain_dep ⟨k, hk, succ⟩ := nd_top_limit_successor_mem_l Z lim hi
  obtain_dep ⟨_, c', d, b, f, p', _, ic', _, _, _, ip', real⟩ := h.tree.steps i k hk succ
  have dc := h.tree.diagram.model_function.2 i c' c ic' ic
  have dp := h.tree.move_function.2 i p' p ip' ip
  subst c' p'
  have active : It_active_d Z ω c d b f p := real.resolve_left (fun ⟨empty, _⟩ => by
    obtain_dep ⟨_, pair, _⟩ := pay
    obtain_dep ⟨a, _, _, _, read⟩ := pair
    exact empty a ((read a).mpr (Or.inl rfl)))
  exact active.local_mem_l Z h.tree.omega tx mx pay

/-- 每个极限前阶段的实际操作在所属源中解释同一顶扩张子。 -/
theoremₛ Nd_top_predicate_history_d.limit_stage_owned_l
    {ω c₀ α T Q G E C i κ}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (ik : Rd_entry_d i κ C) :
    ∃ c X R J L F A p, Rd_entry_d i c Q ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧
      Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J X R ∧ Em_source_d ω κ L X F ∧ Nd_top_predicate_d X F A ∧
      Rd_entry_d i p E ∧ It_payload_d p κ L F ∧ It_local_d (kp_pair_l (ZF.modelsKP Z)) ω X R κ L F := by
  have hi := (h.criticals.1.2.2 i).mpr ⟨κ, ik⟩
  obtain_dep ⟨k, hk, succ⟩ := nd_top_limit_successor_mem_l Z lim hi
  obtain_dep ⟨p, ip⟩ := (h.tree.move_domain i).mpr ⟨k, hk, succ⟩
  obtain_dep ⟨f, edge⟩ := h.tree.diagram.map_l Z (h.tree.diagram.order.refl i hi)
  obtain_dep ⟨c, _, X, R, _, _, J, _, L, _, F, _, A, _, ic, _, mx, _, source, _, family, _,
    _, _, _, _, trace, _, payload, _, _⟩ := h.predicate_maps i i f κ κ edge ik ik
  have code := payload p ip
  exact ⟨c, X, R, J, L, F, A, p, ic, mx, source, family, trace, ip, code,
    h.limit_payload_owned_l Z lim ic mx source.transitive ip code⟩

/-- 对同一有限支撑的测试，由原操作行、原入腿和极限谓词共同判定。 -/
theoremₛ Nd_top_predicate_history_d.limit_measure_query_l
    {ω c₀ α T Q G E C d N W P ν J Λ F A i f κ L F₀ p a₀ B₀ U₀ a B U}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W) (family : Em_source_d ω ν Λ N F)
    (trace : Nd_top_predicate_d N F A)
    (readA : ∀ y, M.mem y A ↔ M.mem y N ∧ Nd_top_limit_accept_d E P y)
    (hf : Rd_entry_d i f P) (ip : Rd_entry_d i p E) (pay : It_payload_d p κ L F₀)
    (aa : Rd_entry_d a₀ a f) (bb : Rd_entry_d B₀ B f)
    (row₀ : Rd_entry_d a₀ U₀ F₀) (row : Rd_entry_d a U F) :
    M.mem B₀ U₀ ↔ M.mem B U := by
  have hi := (cone.domain i).mpr ⟨f, hf⟩
  obtain_dep ⟨κ', ik⟩ := (h.criticals.1.2.2 i).mp hi
  obtain_dep ⟨c, X, R, J₀, L', F₁, A₀, p', ic, mx, earlier, oldRows, oldTrace, ip', payload, _⟩ :=
    h.limit_stage_owned_l Z lim ik
  have eq := h.tree.move_function.2 i p' p ip' ip
  subst p'
  obtain ⟨eκ, eL, eF⟩ := payload.unique_l pay
  subst κ' L' F₁
  have leg := cone.elementary i f c X R hf ic mx.1
  obtain_dep ⟨x, xX, tag⟩ := earlier.kpair_l Z (leg.1.1.input_mem_of_pairMember aa)
    (leg.1.1.input_mem_of_pairMember bb)
  obtain_dep ⟨y, yN, xy⟩ := leg.1.1.2.2 x xX
  have tag' := (leg.kpair_l Z h.tree.omega earlier.transitive source.transitive mx mn xy aa bb).mp tag
  obtain_dep ⟨A', _, _, _, readA', stable⟩ := h.limit_predicate_l Z lim cone mn
  have eqA := Z.1.eq_of_same_members A' A (fun y => (readA' y).trans (readA y).symm)
  subst A'
  have marked : Nd_top_stage_accept_d E i x ↔ M.mem B₀ U₀ := by
    constructor
    · intro accepted
      obtain_dep ⟨q, κ', L', G, s, D, V, iq, code, test, entry, yes⟩ := accepted
      have eq := h.tree.move_function.2 i q p iq ip
      subst q
      have eqF := (code.unique_l pay).2.2
      obtain ⟨ea, eb⟩ := kpair_injective_l M test tag
      subst s D
      exact oldRows.function a₀ V U₀ (eqF ▸ entry) row₀ ▸ yes
    · intro yes
      exact ⟨p, κ, L, F₀, a₀, B₀, U₀, ip, pay, tag, row₀, yes⟩
  exact marked.symm.trans ((stable i f x y hf xy).trans
    (nd_top_predicate_test_l family trace tag' yN row))

/-- 在同一个良基商入口同时保留极限谓词、支撑界和实际测度行的读回。 -/
theoremₛ Nd_top_predicate_history_d.well_founded_limit_ultrapower_with_rows_of_omega_bounded_l
    {ω c₀ α T Q G E C}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (wf : It_wf_branch_d Z ω α T Q G α) (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) ω) (bounded : Nd_stage_omega_bounded_d ω α) :
    ∃ d N W P ν J Λ A F K₀ O Z₀ D p H R q b B S d' j,
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W ∧
      M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν ∧ Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W ∧
      M.IsOrdinal Λ ∧ M.mem ν Λ ∧ M.MemberSubset Λ N ∧ Nd_top_predicate_d N F A ∧
      Em_source_d ω ν Λ N F ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N F ∧
      (∀ y, M.mem y A ↔ M.mem y N ∧ Nd_top_limit_accept_d E P y) ∧
      (∀ i f x y p κ L F₀, Rd_entry_d i f P → Rd_entry_d x y f → Rd_entry_d i p E →
        It_payload_d p κ L F₀ → (M.mem x L ↔ M.mem y Λ)) ∧
      (∀ a U, Rd_entry_d a U F → Nd_top_limit_row_d N A a U) ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F ∧
      Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N W F K₀ O Z₀ D p H R ∧ Di_limit_d D p H R q B S ∧
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) b B S ∧ Di_elementary_d (kp_pair_l (ZF.modelsKP Z)) ω O D p H R ∧ Wf_rel_d B S ∧
      It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ F d d' j ∧ It_source_d Z ω d' := by
  obtain_dep ⟨d, N, W, P, ν, J, Λ, A, _, _, F, cone, mn, cof, source, oΛ, νΛ, sub, _, readA,
    family, coherent, trace, length, _, rows, function⟩ :=
    h.well_founded_limit_long_family_with_function_l Z lim wf
  obtain_dep ⟨K₀, O, Z₀, D, p, H, R, q, b, B, S, system, limit, model, elementary⟩ :=
    ep_ultrapower_l Z source family coherent
  obtain_dep ⟨well, d', j, ultra, ready⟩ := h.collapse_limit_quotient_of_omega_bounded_l Z lim dc bounded
    cone mn cof source sub family readA length rows system limit model elementary
  exact ⟨d, N, W, P, ν, J, Λ, A, F, K₀, O, Z₀, D, p, H, R, q, b, B, S, d', j, cone, mn, cof,
    source, oΛ, νΛ, sub, trace, family, coherent, readA, length, rows, function, system, limit, model,
    elementary, well, ultra, ready⟩

/-- 实际后继箭头和有限测度测试一同读取保留了行证书的第 20 轮商。 -/
theoremₛ Nd_top_predicate_history_d.well_founded_limit_arrows_and_queries_of_omega_bounded_l
    {ω c₀ α T Q G E C}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (wf : It_wf_branch_d Z ω α T Q G α) (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) ω) (bounded : Nd_stage_omega_bounded_d ω α) :
    ∃ d N W P ν J Λ A F b j Y S β U Q₁ G₁ γ V Q₂ G₂,
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W ∧
      M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν ∧ Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W ∧
      M.IsOrdinal Λ ∧ M.mem ν Λ ∧ Nd_top_predicate_d N F A ∧
      Em_source_d ω ν Λ N F ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N F ∧
      It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ F d b j ∧ It_source_d Z ω b ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) b Y S ∧
      Nd_top_limit_arrows_d Z ω c₀ α T Q G E d P b j β U Q₁ G₁ γ V Q₂ G₂ ∧
      ∀ i f κ L F₀ p a₀ B₀ U₀ a B V₀, Rd_entry_d i f P → Rd_entry_d i p E →
        It_payload_d p κ L F₀ → Rd_entry_d a₀ a f → Rd_entry_d B₀ B f →
        Rd_entry_d a₀ U₀ F₀ → Rd_entry_d a V₀ F → (M.mem B₀ U₀ ↔ M.mem B V₀) := by
  obtain_dep ⟨d, N, W, P, ν, J, Λ, A, F, _, _, _, _, _, _, _, _, _, _, _, b, j, cone, mn, cof,
    source, oΛ, νΛ, _, trace, family, coherent, readA, _, _, _, _, _, _, _, _, ultra, ready⟩ :=
    h.well_founded_limit_ultrapower_with_rows_of_omega_bounded_l Z lim wf dc bounded
  obtain_dep ⟨β, U, Q₁, G₁, γ, V, Q₂, G₂, Y, S, my, arrows⟩ :=
    h.limit_successor_arrows_l Z lim cone mn source ultra
  exact ⟨d, N, W, P, ν, J, Λ, A, F, b, j, Y, S, β, U, Q₁, G₁, γ, V, Q₂, G₂, cone, mn,
    cof, source, oΛ, νΛ, trace, family, coherent, ultra, ready, my, arrows,
    fun _ _ _ _ _ _ _ _ _ _ _ _ hf ip pay aa bb row₀ row =>
      h.limit_measure_query_l Z lim cone mn source family trace readA hf ip pay aa bb row₀ row⟩

end YesMetaZFC.SetTheory.LargeCardinal
