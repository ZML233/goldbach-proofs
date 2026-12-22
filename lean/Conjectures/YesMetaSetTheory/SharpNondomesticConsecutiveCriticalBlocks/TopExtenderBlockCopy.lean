import Conjectures.YesMetaSetTheory.SharpNondomesticClassCutSemantics.TopExtenderClassStages
import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderStageCopy

/-! # 顶迭代后继复制的载荷相容性 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ nd_top_edge_payloads_l
    {ω c₀ α T Q G E C i k σ κ μ p q}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α) (edge : It_map_d G i k σ)
    (ia : Rd_entry_d i κ C) (kb : Rd_entry_d k μ C)
    (ip : Rd_entry_d i p E) (kq : Rd_entry_d k q E) :
    ∃ L L' F F', It_payload_d p κ L F ∧ It_payload_d q μ L' F' ∧
      Rd_entry_d L L' σ ∧ Rd_entry_d F F' σ := by
  obtain_dep ⟨_, _, _, _, _, _, _, _, L, L', F, F', _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, read, read', _⟩ := h.predicate_maps i k σ κ μ edge ia kb
  have left := read p ip
  have right := read' q kq
  exact ⟨L, L', F, F', left, right,
    h.limit_stage_length_measure_images_l Z lim edge ia kb ip kq left right⟩

/-- Lift a map of the original payloads through the two given successor
ultrapowers. The lifted map carries support points and commutes with the
original constant-function embeddings. -/
private theoremₛ nd_top_successor_copy_from_l
    {ω c₀ α T Q G E C i k i₁ k₁ κ μ σ f g c d c₁ d₁ X R Y S P W P' W'}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (si : M.SuccessorOf i₁ i) (sk : M.SuccessorOf k₁ k)
    (left : It_map_d G i i₁ f) (right : It_map_d G k k₁ g)
    (ia : Rd_entry_d i κ C) (kb : Rd_entry_d k μ C)
    (ic : Rd_entry_d i c Q) (kd : Rd_entry_d k d Q)
    (ic₁ : Rd_entry_d i₁ c₁ Q) (kd₁ : Rd_entry_d k₁ d₁ Q)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (mp : Smem_d (kp_pair_l (ZF.modelsKP Z)) c₁ P W) (mp' : Smem_d (kp_pair_l (ZF.modelsKP Z)) d₁ P' W')
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y σ) (critical : Rd_entry_d κ μ σ)
    (images : ∀ p q L L' F F', Rd_entry_d i p E → Rd_entry_d k q E →
      It_payload_d p κ L F → It_payload_d q μ L' F' →
      Rd_entry_d L L' σ ∧ Rd_entry_d F F' σ) :
    ∃ t, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c₁ d₁ P P' t ∧ Rd_entry_d κ μ t ∧
      ∀ x x' y y', Rd_entry_d x x' σ → Rd_entry_d x y f → Rd_entry_d x' y' g →
        Rd_entry_d y y' t := by
  obtain_dep ⟨_, L, F, p, ip, pay, source, family, coherent, atoms, normal, _, oL, small, ultra⟩ :=
    h.top i i₁ κ c c₁ X R f si ia ic ic₁ mx left
  obtain_dep ⟨_, L', F', q₀, kq, pay', target, family', coherent', atoms', normal', _, _, _, ultra'⟩ :=
    h.top k k₁ μ d d₁ Y S g sk kb kd kd₁ my right
  obtain_dep ⟨X₀, R₀, P₀, W₀, _, _, _, _, _, _, _, q, _, B, V, _, e,
    mx₀, mp₀, system, limit, model, wc, bij, _, _, constants, _, comp⟩ := ultra
  obtain_dep ⟨Y₀, S₀, P₁, W₁, _, _, _, _, _, _, _, q', _, B', V', _, e',
    my₀, mp₁, system', limit', model', wc', bij', forward, _, constants', _, comp'⟩ := ultra'
  obtain ⟨eqX, eqR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mx₀.1 mx.1
  obtain ⟨eqP, eqW⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mp₀.1 mp.1
  obtain ⟨eqY, eqS⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) my₀.1 my.1
  obtain ⟨eqP', eqW'⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mp₁.1 mp'.1
  subst X₀ R₀ P₀ W₀ Y₀ S₀ P₁ W₁
  have payload := images p q₀ L L' F F' ip kq pay pay'
  have oκ := h.criticals.2 i ((h.criticals.1.2.2 i).mpr ⟨κ, ia⟩) κ ia
  have agrees : Ea_maps_d ω κ X σ σ := by
    intro n D A A' hn hd hA sub entry
    exact entry
  obtain_dep ⟨τ, _, _, quotient, _, _, copied, _, _, _⟩ :=
    ep_copy_l Z source target mx my map critical source.transitive target.transitive mx my map
      source.theory source.omega_mem payload.1 payload.2 family family' coherent coherent' agrees
      system limit model system' limit' model'
  obtain_dep ⟨t, ht, _, _, square, seed⟩ :=
    ep_copy_collapse_l Z source target mx my map critical source.transitive target.transitive
      mx my map source.omega_mem payload.1 payload.2 oκ.transitive oL.transitive
      family family' coherent coherent' atoms atoms' normal normal' system limit system' limit'
      quotient copied model mp wc bij wc' bij' forward
  refine ⟨t, ht, seed κ μ small critical, ?_⟩
  intro x x' y y' xx' xy x'y'
  obtain_dep ⟨H, xH, Hy⟩ := (comp.2 x y).mp xy
  obtain_dep ⟨H', xH', Hy'⟩ := (comp'.2 x' y').mp x'y'
  obtain_dep ⟨u, a, D, v, _, _, fn, constant, hvD, tag, hq⟩ := constants x H xH
  obtain_dep ⟨u', a', D', v', _, _, fn', constant', hvD', tag', hq'⟩ := constants' x' H' xH'
  exact (square H H' y y' Hy Hy').mpr
    (ep_copy_constant_l Z source target mx my map critical
      source.transitive target.transitive mx my map source.omega_mem payload.1 payload.2
      family family' system limit system' limit' copied xx'
      (fn.function_l source.transitive) constant ⟨u, D, tag, hvD, hq⟩
      (fn'.function_l target.transitive) constant' ⟨u', D', tag', hvD', hq'⟩)

/-- A pure membership copy with images of both endpoints' actual top payloads. -/
structure Nd_top_payload_copy_d {ω : M.Domain}
    (left right : Nd_top_class_stage_d Z ω) (σ : M.Domain) : Prop where
  map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω left.code right.code left.carrier right.carrier σ
  critical : Rd_entry_d left.critical right.critical σ
  payload : ∃ L L' F F', It_payload_d left.move left.critical L F ∧
    It_payload_d right.move right.critical L' F' ∧
    Rd_entry_d L L' σ ∧ Rd_entry_d F F' σ

variable {ω c₀ : M.Domain} (h : Nd_top_prefix_family_d Z ω c₀)

/-- An original transition supplies the initial copy and fixes the earlier cut. -/
theoremₛ Nd_top_prefix_family_d.edge_payload_copy_l
    (i k : {a : M.Domain // M.IsOrdinal a})
    (ik : i.val = k.val ∨ M.mem i.val k.val) :
    ∃ σ, Nd_top_payload_copy_d Z (h.stage i) (h.stage k) σ ∧
      M.MemberSubset (h.cut Z i) (h.cut Z k) ∧
      ∀ x, M.mem x (h.cut Z i) → Rd_entry_d x x σ := by
  obtain_dep ⟨α, _, Q, G, _, C, _, _, _, _, hk, lim, old, _, _, _, stages, edges⟩ :=
    h.boundedPrefix k
  have hi : M.mem i.val α := ik.elim
    (fun eq => eq.symm ▸ hk) (lim.1.transitive k.val hk i.val)
  obtain ⟨ic, ia, ip⟩ := stages i hi
  obtain ⟨kd, kb, kq⟩ := stages k hk
  obtain_dep ⟨σ, hs, critical, _, sub, _, rows, _, _⟩ := h.edge_cut_l Z i k ik
  have edge := (edges i.val k.val σ hk).mpr hs
  let a := h.stage i
  let b := h.stage k
  have map := old.tree.diagram.elementary i.val k.val σ a.code a.carrier a.relation
    b.code b.carrier b.relation edge ic kd a.model.1 b.model.1
  exact ⟨σ, ⟨map, critical, nd_top_edge_payloads_l Z old lim edge ia kb ip kq⟩,
    sub, fun x hx => (rows x x hx).mpr rfl⟩

/-- Copy the actual successors and transport their own payloads. Every row
whose endpoints already belong to the respective cuts survives the copy,
and the old critical-point pair enters the two new cuts. -/
theoremₛ Nd_top_prefix_family_d.successor_payload_copy_l
    (i k i₁ k₁ : {a : M.Domain // M.IsOrdinal a})
    (si : M.SuccessorOf i₁.val i.val) (sk : M.SuccessorOf k₁.val k.val)
    {σ : M.Domain} (copy : Nd_top_payload_copy_d Z (h.stage i) (h.stage k) σ) :
    ∃ t, Nd_top_payload_copy_d Z (h.stage i₁) (h.stage k₁) t ∧
      M.MemberSubset (h.cut Z i) (h.cut Z i₁) ∧ M.MemberSubset (h.cut Z k) (h.cut Z k₁) ∧
      M.mem (h.stage i).critical (h.cut Z i₁) ∧
      M.mem (h.stage k).critical (h.cut Z k₁) ∧
      Rd_entry_d (h.stage i).critical (h.stage k).critical t ∧
      ∀ x y, M.mem x (h.cut Z i) → M.mem y (h.cut Z k) →
        Rd_entry_d x y σ → Rd_entry_d x y t := by
  have common : ∃ b : {a : M.Domain // M.IsOrdinal a},
      (i₁.val = b.val ∨ M.mem i₁.val b.val) ∧ (k₁.val = b.val ∨ M.mem k₁.val b.val) := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) i₁.property k₁.property with eq | lt | gt
    · exact ⟨k₁, Or.inl eq, Or.inl rfl⟩
    · exact ⟨k₁, Or.inr lt, Or.inl rfl⟩
    · exact ⟨i₁, Or.inl rfl, Or.inr gt⟩
  obtain ⟨b, ib, kb⟩ := common
  obtain_dep ⟨α, _, Q, G, E, C, _, _, _, _, hb, lim, old, _, _, _, stages, edges⟩ := h.boundedPrefix b
  have hi₁ : M.mem i₁.val α :=
    ib.elim (fun eq => eq.symm ▸ hb) (lim.1.transitive b.val hb i₁.val)
  have hk₁ : M.mem k₁.val α :=
    kb.elim (fun eq => eq.symm ▸ hb) (lim.1.transitive b.val hb k₁.val)
  have hi := lim.1.transitive i₁.val hi₁ i.val si.predecessor_mem
  have hk := lim.1.transitive k₁.val hk₁ k.val sk.predecessor_mem
  obtain ⟨ic, ia, ip⟩ := stages i hi
  obtain ⟨kd, ka, kp⟩ := stages k hk
  obtain ⟨ic₁, ia₁, ip₁⟩ := stages i₁ hi₁
  obtain ⟨kd₁, ka₁, kp₁⟩ := stages k₁ hk₁
  obtain_dep ⟨f, hf, leftCritical, rise, leftSub, _, leftRows, _, _⟩ :=
    h.edge_cut_l Z i i₁ (Or.inr si.predecessor_mem)
  obtain_dep ⟨g, hg, rightCritical, rise', rightSub, _, rightRows, _, _⟩ :=
    h.edge_cut_l Z k k₁ (Or.inr sk.predecessor_mem)
  have frow := (edges i.val i₁.val f hi₁).mpr hf
  have grow := (edges k.val k₁.val g hk₁).mpr hg
  obtain_dep ⟨L, L', F, F', pay, pay', length, measure⟩ := copy.payload
  have images p q L₀ L₁ F₀ F₁
      (ip₀ : Rd_entry_d i.val p E) (kq₀ : Rd_entry_d k.val q E)
      (pay₀ : It_payload_d p (h.stage i).critical L₀ F₀)
      (pay₁ : It_payload_d q (h.stage k).critical L₁ F₁) :
      Rd_entry_d L₀ L₁ σ ∧ Rd_entry_d F₀ F₁ σ := by
    have eqp := old.tree.move_function.2 i.val p (h.stage i).move ip₀ ip
    have eqq := old.tree.move_function.2 k.val q (h.stage k).move kq₀ kp
    subst p q
    obtain ⟨_, eL, eF⟩ := pay₀.unique_l pay
    obtain ⟨_, eL', eF'⟩ := pay₁.unique_l pay'
    subst L₀ L₁ F₀ F₁
    exact ⟨length, measure⟩
  let a := h.stage i₁
  let b₁ := h.stage k₁
  obtain_dep ⟨t, map, oldCritical, commute⟩ :=
    nd_top_successor_copy_from_l Z old si sk frow grow ia ka ic kd ic₁ kd₁
      (h.stage i).model (h.stage k).model a.model b₁.model copy.map copy.critical images
  obtain_dep ⟨L₀, L₁, F₀, F₁, pay₀, pay₁, lengthf, measuref⟩ :=
    nd_top_edge_payloads_l Z old lim frow ia ia₁ ip ip₁
  obtain_dep ⟨L₂, L₃, F₂, F₃, pay₂, pay₃, lengthg, measureg⟩ :=
    nd_top_edge_payloads_l Z old lim grow ka ka₁ kp kp₁
  obtain ⟨_, eL, eF⟩ := pay₀.unique_l pay
  obtain ⟨_, eL', eF'⟩ := pay₂.unique_l pay'
  subst L₀ L₂ F₀ F₂
  have cut₁ := h.cut_rank_l Z i₁
  have cut₂ := h.cut_rank_l Z k₁
  refine ⟨t, ⟨map, commute _ _ _ _ copy.critical leftCritical rightCritical,
    ⟨L₁, L₃, F₁, F₃, pay₁, pay₃, commute _ _ _ _ length lengthf lengthg,
      commute _ _ _ _ measure measuref measureg⟩⟩, leftSub, rightSub,
    cut₁.hierarchy.ordinal_subset_l Z a.source.transitive cut₁.member _
      (rise si.predecessor_mem),
    cut₂.hierarchy.ordinal_subset_l Z b₁.source.transitive cut₂.member _
      (rise' sk.predecessor_mem), oldCritical, ?_⟩
  intro x y hx hy row
  exact commute x y x y row ((leftRows x x hx).mpr rfl) ((rightRows y y hy).mpr rfl)

end YesMetaZFC.SetTheory.LargeCardinal
