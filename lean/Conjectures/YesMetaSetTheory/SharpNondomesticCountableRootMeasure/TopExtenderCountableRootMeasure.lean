import Conjectures.YesMetaSetTheory.SharpNondomesticCountableTreeNoWfBranch.TopExtenderLimitCountableCertifiedTree
import Conjectures.YesMetaSetTheory.SharpNondomesticCountableRootMeasure.TopExtenderLimitSupportOrder
import Conjectures.YesMetaSetTheory.SharpNondomesticCountableRootMeasure.TopExtenderPredicateElementary

/-! # 指定小树的根测度和同一个主动限制图 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ nd_root_leg_preimage_l
    {ω H R b Jₕ Y S y Jᵧ π Xₛ X fₛ f tₛ t x}
    (sh : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω Jₕ H R) (sy : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω Jᵧ Y S)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP Z)) b H R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) y Y S) (outer : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b y H Y π)
    (xx : Rd_entry_d Xₛ X π) (ff : Rd_entry_d fₛ f π) (tt : Rd_entry_d tₛ t π)
    (leg : Rd_entry_d x t f) (hx : M.mem x X) (injective : M.IsSetInjective (kp_pair_l (ZF.modelsKP Z)) f) :
    ∃ xₛ, M.mem xₛ Xₛ ∧ Rd_entry_d xₛ tₛ fₛ ∧ Rd_entry_d xₛ x π := by
  let φ : Formula 1 3 := Formula.existsMem (.bound 2) (rd_entry0_m .newest (.bound 2) (.bound 1))
  let env (X t f : M.Domain) : Env M 3 :=
    ⟨fin_cases f (fin_cases t (fun _ => X)), fun _ => X⟩
  have reflect := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z sh.omega sh.transitive sy.transitive mh my outer φ
    (by simp -implicitDefEqProofs [φ]) (.existsMem _ (rd_entry0_delta_l ..))
    (env Xₛ tₛ fₛ) (env X t f) (fin_cases ff (fin_cases tt (fun _ => xx)))
  simp only [schema_read, φ, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1] at reflect
  change (∃ a, M.mem a Xₛ ∧ Rd_entry_d a tₛ fₛ) ↔ (∃ a, M.mem a X ∧ Rd_entry_d a t f) at reflect
  obtain_dep ⟨a, ha, edge⟩ := reflect.mpr ⟨x, hx, leg⟩
  have aH := sh.transitive Xₛ (outer.1.1.input_mem_of_pairMember xx) a ha
  obtain_dep ⟨a', _, aa⟩ := outer.1.1.2.2 a aH
  have edge' := (outer.entry_l Z sh.omega sh.transitive sy.transitive mh my aa tt ff).mp edge
  exact ⟨a, ha, edge, injective a' x t edge' leg ▸ aa⟩

/-- 与给定大模型的原入腿对应的同一小箭头，读回根扩张子的临界点、支撑和
    全部测度图。根谓词由这些实际测度行定义，并沿原根限制图初等搬运。 -/
theoremₛ Nd_top_predicate_history_d.reflected_limit_root_measure_l
    {ω c₀ α T Q G E C d N W P ν J Λ F A H Rₕ b Jₕ Y Rᵧ y Jᵧ π
      Xₛ Rₛ cₛ X r₀ o fₛ f νₛ Λₛ Fₛ}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W)
    (cof : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν) (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W)
    (family : Em_source_d ω ν Λ N F) (trace : Nd_top_predicate_d N F A) (sub : M.MemberSubset Λ N)
    (readA : ∀ z, M.mem z A ↔ M.mem z N ∧ Nd_top_limit_accept_d E P z)
    (rows : ∀ a U, Rd_entry_d a U F → Nd_top_limit_row_d N A a U) (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F)
    (sh : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω Jₕ H Rₕ) (sy : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω Jᵧ Y Rᵧ)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP Z)) b H Rₕ) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) y Y Rᵧ) (outer : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b y H Y π)
    (smallRoot : Smem_d (kp_pair_l (ZF.modelsKP Z)) cₛ Xₛ Rₛ) (cc : Rd_entry_d cₛ c₀ π) (xx : Rd_entry_d Xₛ X π)
    (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) r₀ π Xₛ) (empty : ∀ x, ¬ M.mem x o)
    (hf : Rd_entry_d o f P) (ff : Rd_entry_d fₛ f π)
    (nn : Rd_entry_d νₛ ν π) (ll : Rd_entry_d Λₛ Λ π) (gg : Rd_entry_d Fₛ F π) :
    ∃ κ L₀ F₀ p₀ κₛ L₀ₛ F₀ₛ A₀ A₀ₛ,
      Rd_entry_d o κ C ∧ Rd_entry_d o p₀ E ∧ It_payload_d p₀ κ L₀ F₀ ∧
      Nd_top_predicate_d X F₀ A₀ ∧ Nd_top_predicate_d Xₛ F₀ₛ A₀ₛ ∧ It_local_d (kp_pair_l (ZF.modelsKP Z)) ω Xₛ Rₛ κₛ L₀ₛ F₀ₛ ∧
      Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω Xₛ A₀ₛ X A₀ r₀ ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) Xₛ fₛ κₛ νₛ ∧
      M.mem κₛ L₀ₛ ∧ M.mem L₀ₛ νₛ ∧
      Rd_entry_d L₀ₛ Λₛ fₛ ∧ Rd_entry_d F₀ₛ Fₛ fₛ ∧
      Rd_entry_d κₛ κ r₀ ∧ Rd_entry_d L₀ₛ L₀ r₀ ∧ Rd_entry_d F₀ₛ F₀ r₀ := by
  have hw := h.tree.omega
  have ho := (cone.domain o).mpr ⟨f, hf⟩
  obtain_dep ⟨κ, critical⟩ := (h.criticals.1.2.2 o).mp ho
  obtain_dep ⟨c, X₀, R₀, _, L₀, F₀, A₀, p₀, hc, passive, rootSource, _, rootTrace, ip, code, owned⟩ :=
    h.limit_stage_owned_l Z lim critical
  have eqCode := h.tree.diagram.model_function.2 o c c₀ hc (h.tree.root o empty)
  subst c
  obtain_dep ⟨_, rootω⟩ := rootSource.rebase_l rootSource.omega_mem (fun _ hn => hn)
    (rootSource.cardinal_small.mono_mem_l (kp_pair_l (ZF.modelsKP Z)) passive rootSource.omega_mem rootSource.below)
  obtain_dep ⟨X₁, R₁, _, r, root₁, smallSource, x₁, res, rootMap⟩ :=
    ep_set_source_pull_l Z sh sy mh my outer cc passive rootω
  obtain ⟨eqX, eqR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) root₁.1 smallRoot.1
  subst X₁ R₁
  have eqX := outer.1.1.1.2 Xₛ X₀ X x₁ xx
  subst X₀
  have eqRes : r = r₀ := Structure.IsSetRelation.eq_of_pairMember_iff Z.1 res.1 restriction.1
    (fun a v => (res.2 a v).trans (restriction.2 a v).symm)
  subst r
  have origLeg := cone.elementary o f c₀ X R₀ hf hc passive.1
  have coordinates := owned
  obtain_dep ⟨_, hκ, hL, hF, _⟩ := coordinates
  have crit := h.limit_critical_legs_l Z lim cone mn source.transitive cof o κ f c₀ X R₀
    critical hf hc passive rootSource.transitive hκ
  obtain ⟨_, Limage, Fimage⟩ :=
    h.limit_owned_measure_on_leg_l Z lim cone mn source cof family trace sub readA rows fn critical hf ip code
  obtain_dep ⟨κₛ, κX, κLeg, κπ⟩ :=
    nd_root_leg_preimage_l Z sh sy mh my outer xx ff nn crit.image hκ origLeg.1.2
  obtain_dep ⟨L₀ₛ, LX, LLeg, Lπ⟩ :=
    nd_root_leg_preimage_l Z sh sy mh my outer xx ff ll Limage hL origLeg.1.2
  obtain_dep ⟨F₀ₛ, FX, FLeg, Fπ⟩ :=
    nd_root_leg_preimage_l Z sh sy mh my outer xx ff gg Fimage hF origLeg.1.2
  have κr := (restriction.2 κₛ κ).mpr ⟨κX, κπ⟩
  have Lr := (restriction.2 L₀ₛ L₀).mpr ⟨LX, Lπ⟩
  have Fr := (restriction.2 F₀ₛ F₀).mpr ⟨FX, Fπ⟩
  have ωπ := outer.omega_l (kp_pair_l (ZF.modelsKP Z)) Z hw sh.transitive sy.transitive mh my sh.omega_mem
  have ωr := (restriction.2 ω ω).mpr ⟨smallSource.omega_mem, ωπ⟩
  have smallOwned := It_local_d.pull_l Z hw smallRoot.1 passive.1 rootMap ωr κr Lr Fr owned
  obtain_dep ⟨A₀ₛ, _, smallTrace⟩ :=
    nd_top_predicate_in_l Z sh (outer.1.1.input_mem_of_pairMember xx) (outer.1.1.input_mem_of_pairMember Fπ)
  have active := Smap_d.top_owned_predicate_l Z hw smallRoot passive smallSource.transitive
    rootSource.transitive rootMap Fr smallTrace rootTrace
  obtain ⟨_, _, κL, Lν, _⟩ := h.prior_support_l Z cof ip code
  have ordinal {a a'} (image : Rd_entry_d a a' π) (ord : M.IsOrdinal a') : M.IsOrdinal a := by
    let ρ : Env M 1 := ⟨fun _ => a, fun _ => a⟩
    let η : Env M 1 := ⟨fun _ => a', fun _ => a'⟩
    have transfer := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw sh.transitive sy.transitive mh my outer
      (KP.ord0_m .newest) (by simp -implicitDefEqProofs) (KP.ord0_delta_l ..) ρ η (fun _ => image)
    exact (KP.ord0_sat_l (ZF.modelsKP Z) ρ .newest).mp (transfer.mpr ((KP.ord0_sat_l (ZF.modelsKP Z) η .newest).mpr ord))
  have smallCrit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) Xₛ fₛ κₛ νₛ := by
    refine ⟨ordinal κπ crit.ordinal, κX, ordinal nn crit.ordinal_image, κLeg, ?_, ?_⟩
    · intro eq
      exact crit.moved (outer.1.1.1.2 νₛ κ ν (eq ▸ κπ) nn)
    · intro ξ hξ
      have ξH := sh.transitive κₛ (outer.1.1.input_mem_of_pairMember κπ) ξ hξ
      obtain_dep ⟨ξ', _, ξπ⟩ := outer.1.1.2.2 ξ ξH
      exact (outer.entry_l Z hw sh.transitive sy.transitive mh my ξπ ξπ ff).mpr
        (crit.fixed ξ' ((outer.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mh my ξπ κπ).mp hξ))
  exact ⟨κ, L₀, F₀, p₀, κₛ, L₀ₛ, F₀ₛ, A₀, A₀ₛ,
    critical, ip, code, rootTrace, smallTrace, smallOwned, active, smallCrit,
    (outer.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mh my κπ Lπ).mpr κL, (outer.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mh my Lπ nn).mpr Lν,
    LLeg, FLeg, κr, Lr, Fr⟩

variable (CM : M.Models ZFC)

/-- 在既有认证树见证的原根和小根之间，追加实际测度图、临界点及主动限制图的
    核验。根到极限的两条腿分别来自原入腿表与同一小树的箭头表。 -/
theoremₛ Nd_top_predicate_history_d.limit_quotient_countable_root_measure_l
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
    ∃ o X π r₀ f fₛ cₛ Xₛ Rₛ αₛ βₛ γₛ Tₛ Qₛ Gₛ Eₛ pₛ Pₛ Bₛ Sₛ νₛ Λₛ Fₛ dₛ Nₛ Wₛ r₁
      κ L₀ F₀ p₀ κₛ L₀ₛ F₀ₛ A₀ A₀ₛ : M.Domain,
      (∀ x, ¬ M.mem x o) ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) cₛ Xₛ Rₛ ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) r₀ π Xₛ ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) Xₛ ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) γₛ ω ∧
      It_tree_core_d (ZFC.models_zf_l CM) ω cₛ γₛ Tₛ Qₛ Gₛ Eₛ ∧ It_branch_d γₛ Tₛ γₛ ∧
      It_step_d (ZFC.models_zf_l CM) ω Tₛ Qₛ Gₛ Eₛ αₛ βₛ ∧
      (∀ B, It_wf_branch_d (ZFC.models_zf_l CM) ω γₛ Tₛ Qₛ Gₛ B → False) ∧ ¬ Wf_rel_d Bₛ Sₛ ∧
      Rd_entry_d o cₛ Qₛ ∧ Rd_entry_d o fₛ Pₛ ∧ It_map_d Gₛ o αₛ fₛ ∧ Rd_entry_d o f P ∧
      Rd_entry_d fₛ f π ∧ Rd_entry_d Xₛ X π ∧ Rd_entry_d Pₛ P π ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) dₛ Nₛ Wₛ ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω cₛ dₛ Xₛ Nₛ fₛ ∧
      Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω dₛ d Nₛ N r₁ ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) r₁ π Nₛ ∧
      (∀ x y x' y', Rd_entry_d x y fₛ → Rd_entry_d x x' r₀ → Rd_entry_d y y' r₁ → Rd_entry_d x' y' f) ∧
      Rd_entry_d νₛ ν π ∧ Rd_entry_d Λₛ Λ π ∧ Rd_entry_d Fₛ F π ∧
      Rd_entry_d αₛ pₛ Eₛ ∧ It_payload_d pₛ νₛ Λₛ Fₛ ∧
      Rd_entry_d o κ C ∧ Rd_entry_d o p₀ E ∧ It_payload_d p₀ κ L₀ F₀ ∧
      Nd_top_predicate_d X F₀ A₀ ∧ Nd_top_predicate_d Xₛ F₀ₛ A₀ₛ ∧
      It_local_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω Xₛ Rₛ κₛ L₀ₛ F₀ₛ ∧ Spred_emb_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω Xₛ A₀ₛ X A₀ r₀ ∧
      Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) Xₛ fₛ κₛ νₛ ∧ M.mem κₛ L₀ₛ ∧ M.mem L₀ₛ νₛ ∧
      Rd_entry_d L₀ₛ Λₛ fₛ ∧ Rd_entry_d F₀ₛ Fₛ fₛ ∧
      Rd_entry_d κₛ κ r₀ ∧ Rd_entry_d L₀ₛ L₀ r₀ ∧ Rd_entry_d F₀ₛ F₀ r₀ := by
  obtain_dep ⟨β, γ, T', Q', G', E', j, p, _, _, _, _, _, _, _, _, _, _, legs, _,
    e, X, Aᵣ, Rᵣ, D, root, _, _,
    H, Rₕ, b, Jₕ, Y, Rᵧ, y, Jᵧ, _, _, π, sh, sy, mh, my, outer, _, _, _, _,
    cₛ, eₛ, Aₛ, Xₛ, Rₛ, Rₐ, r₀, bₛ, Bₛ, Sₛ, r₂, Dₛ, αₛ, βₛ, γₛ, Tₛ, Qₛ, Gₛ, Eₛ, dₛ, jₛ, pₛ,
    qₛ, D₂ₛ, p₂ₛ, T₂ₛ, R₂ₛ, Pₛ, Nₛ, Wₛ, r₁,
    rootMem, rootₛ, _, modelₛ, _, restriction, _, smallSucc, finalSucc, diagram, linearₛ, countTree, countRoot,
    _, _, atRoot, atLimit, terminalₛ, moveₛ, _, atMem, _, limitMap, limitRestriction, _, _, _, _, _, _, _, _, _,
    incoming, _, _, badₛ, _, _,
    cc, ee, _, _, αα, _, _, _, _, Gimage, _, _, _, _, πP, _, _, _, _, _, _, _, _, _, _,
    terminalFields⟩ := h.limit_quotient_countable_certified_tree_l CM lim cone mn cof source family coherent
      trace sub readA rows fn system limit model bad
  obtain_dep ⟨νₛ, Λₛ, Fₛ, _, _, _, _, nn, ll, gg, _, _, _, _, payloadₛ, _, _, _, _, _, _, finalStep, coreₛ⟩ :=
    terminalFields
  have hw := h.tree.omega
  obtain_dep ⟨o, empty, ho⟩ := hw.1.1
  have oo := outer.natural_l (ZFC.models_zf_l CM) hw sh.transitive sy.transitive mh my sh.omega_mem o ho
  obtain ⟨i, hi⟩ := lim.2.1
  have oα := (h.tree.diagram.order.bound o i (h.tree.diagram.order.root_l (ZFC.models_zf_l CM) empty i hi)).1
  have oαₛ := (outer.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (ZFC.models_zf_l CM) hw mh my oo αα).mpr oα
  have αₛγ := diagram.order.ordinal.transitive βₛ finalSucc.predecessor_mem αₛ smallSucc.predecessor_mem
  have oγ := diagram.order.ordinal.transitive αₛ αₛγ o oαₛ
  obtain_dep ⟨fₛ, edge⟩ :=
    diagram.map_l (ZFC.models_zf_l CM) (linearₛ.forward_l diagram.order oγ αₛγ (Or.inr oαₛ))
  have fH : M.mem fₛ H := by
    obtain_dep ⟨key, _, a, tag, ha⟩ := edge
    exact (rd_entry_transitive_l sh.transitive (outer.1.1.input_mem_of_pairMember Gimage)
      (show Rd_entry_d key fₛ Gₛ from ⟨a, tag, ha⟩)).2
  obtain_dep ⟨f, _, ff⟩ := outer.1.1.2.2 fₛ fH
  have bigEdge := (ep_iteration_map_pull_l (ZFC.models_zf_l CM) sh sy mh my outer Gimage oo αα ff).mp edge
  have hf := (legs o f oα).mp bigEdge
  have hfₛ := (incoming o o fₛ f oo ff oαₛ).mp edge
  have rootLeg := diagram.elementary o αₛ fₛ cₛ Xₛ Rₛ dₛ Nₛ Wₛ edge (atRoot o empty) atLimit rootMem.1 atMem.1
  have commute x y x' y' (xy : Rd_entry_d x y fₛ) (xx : Rd_entry_d x x' r₀) (yy : Rd_entry_d y y' r₁) :=
    (outer.entry_l (ZFC.models_zf_l CM) hw sh.transitive sy.transitive mh my ((restriction.2 x x').mp xx).2
      ((limitRestriction.2 y y').mp yy).2 ff).mp xy
  obtain_dep ⟨X₁, _, smallAct, x₁, _⟩ :=
    ep_set_model_pull_l (ZFC.models_zf_l CM) hw sh.transitive sy.transitive mh my outer ee root.1
  have eqX := (smdl_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) smallAct rootₛ.1).1
  subst X₁
  obtain_dep ⟨κ, L₀, F₀, p₀, κₛ, L₀ₛ, F₀ₛ, A₀, A₀ₛ, rootCritical,
    rootOp, bigPayload, rootTrace, smallTrace, smallOwned, active, smallCritical, κL, Lν,
    LLeg, FLeg, κr, Lr, Fr⟩ :=
    h.reflected_limit_root_measure_l (ZFC.models_zf_l CM) lim cone mn cof source family trace sub readA rows fn
      sh sy mh my outer rootMem cc x₁ restriction empty hf ff nn ll gg
  have noBranch B (wf : It_wf_branch_d (ZFC.models_zf_l CM) ω γₛ Tₛ Qₛ Gₛ B) : False := by
    obtain_dep ⟨i, hi, atOrAbove⟩ := wf.1.cofinal βₛ finalSucc.predecessor_mem
    have lastMem : M.mem βₛ B := by
      rcases atOrAbove with eq | lt
      · exact eq.symm ▸ hi
      · rcases (finalSucc i).mp (wf.1.subset i hi) with below | eq
        · have lastOrdinal := coreₛ.diagram.order.ordinal.mem finalSucc.predecessor_mem
          exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l CM)) βₛ (lastOrdinal.transitive i below βₛ lt)).elim
        · exact (ZFC.models_zf_l CM).1.eq_of_same_members i βₛ eq ▸ hi
    exact badₛ (wf.node_wf_l (ZFC.models_zf_l CM) coreₛ.omega coreₛ.diagram lastMem terminalₛ modelₛ)
  exact ⟨o, X, π, r₀, f, fₛ, cₛ, Xₛ, Rₛ, αₛ, βₛ, γₛ, Tₛ, Qₛ, Gₛ, Eₛ, pₛ, Pₛ, Bₛ, Sₛ, νₛ, Λₛ, Fₛ, dₛ, Nₛ, Wₛ, r₁,
    κ, L₀, F₀, p₀, κₛ, L₀ₛ, F₀ₛ, A₀, A₀ₛ, empty, rootMem, restriction, countRoot, countTree,
    coreₛ, linearₛ, finalStep, noBranch, badₛ, atRoot o empty, hfₛ, edge, hf, ff, x₁, πP,
    atMem, rootLeg, limitMap, limitRestriction, commute, nn, ll, gg,
    moveₛ, payloadₛ, rootCritical, rootOp, bigPayload, rootTrace, smallTrace, smallOwned, active, smallCritical,
    κL, Lν, LLeg, FLeg, κr, Lr, Fr⟩

end YesMetaZFC.SetTheory.LargeCardinal
