import Conjectures.YesMetaSetTheory.SharpNondomesticClassCutSemantics.TopExtenderClassSemantics

/-! # 从原主动层搬运 Woodin 共尾性

Stacking mice §0 的 Woodin 共尾性在整个主动层中读取。将共尾性作为带临界点
参数的单个公式搬运，以便选取高于目标层任意下界的见证。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private def nd_woodin_bound_env {N : Structure.{u}} (κ : N.Domain) : Env N 1 :=
  ⟨fun _ => κ, fun _ => κ⟩

private def nd_woodin_bound_slots : Fin 2 → Fin 3 := Fin.cases 0 (fun _ => 2)

private noncomputable def nd_woodins_below_m : Formula 1 1 :=
  Formula.forallMem .newest
    (Formula.existsMem (.bound 1)
      (.conj (.mem (.bound 1) .newest) (nd_woodin_m.rename nd_woodin_bound_slots)))

private theorem nd_woodins_below_closed_l : nd_woodins_below_m.FreeClosed := by
  have body : (nd_woodin_m.rename nd_woodin_bound_slots).FreeClosed :=
    (Definitional.Formula.freeClosed_bind_iff_of_closed
      (fun i => .bound (nd_woodin_bound_slots i)) (fun _ => rfl) nd_woodin_m).mpr
      (woodin_closed_l .newest rfl)
  simp -implicitDefEqProofs [nd_woodins_below_m, Formula.forallMem, Formula.existsMem,
    Definitional.Formula.FreeClosed, body]

private theorem nd_woodins_below_sat_l {N : Structure.{u}} (κ : N.Domain) :
    Formula.satisfies (nd_woodin_bound_env κ) nd_woodins_below_m ↔
      Nd_cardinals_cofinal_d nd_woodin_m κ := by
  have read (α β : N.Domain) : Env.reindex
      (((nd_woodin_bound_env κ).push α).push β) nd_woodin_bound_slots =
        ⟨Fin.cases β (fun _ => κ), fun _ => κ⟩ := by
    have bound : (Env.reindex (((nd_woodin_bound_env κ).push α).push β)
        nd_woodin_bound_slots).bound = Fin.cases β (fun _ => κ) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    exact congrArg (fun values => (⟨values, fun _ => κ⟩ : Env N 2)) bound
  simp only [nd_woodins_below_m, Formula.satisfies_forallMem_iff,
    Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_rename, read, Nd_cardinals_cofinal_d] <;> rfl

private theoremₛ nd_woodins_below_image_l {ω c d X R Y S j a b}
    (hω : M.IsOmega ω) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j) (ab : Rd_entry_d a b j)
    (ha : M.mem a X) (hb : M.mem b Y)
    (woodins : Nd_cardinals_cofinal_d (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) mx.1.2.1)
      nd_woodin_m ⟨a, ha⟩) :
    Nd_cardinals_cofinal_d (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) my.1.2.1)
      nd_woodin_m ⟨b, hb⟩ := by
  have moved := smap_source_l (kp_pair_l (ZF.modelsKP Z)) Z hω mx.1 my.1 map nd_woodins_below_m nd_woodins_below_closed_l
    (nd_woodin_bound_env ⟨a, ha⟩) (nd_woodin_bound_env ⟨b, hb⟩) (fun _ => ab)
  exact (nd_woodins_below_sat_l _).mp (moved.mp ((nd_woodins_below_sat_l _).mpr woodins))

/-- 单个实际源阶段的共尾性经它的规范入腿传到同一个极限临界点。 -/
theoremₛ Nd_top_predicate_history_d.cone_woodins_from_stage_l
    {ω c₀ α T Q G E C d N W P i a c X R}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α) (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (tn : M.TransitiveSet N)
    (ia : Rd_entry_d i a C) (ic : Rd_entry_d i c Q) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (tx : M.TransitiveSet X) (ha : M.mem a X)
    (woodins : Nd_cardinals_cofinal_d (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) mx.1.2.1)
      nd_woodin_m ⟨a, ha⟩) :
    ∃ (ν f : M.Domain) (hν : M.mem ν N),
      M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν ∧ Rd_entry_d i f P ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f a ν ∧
      Nd_cardinals_cofinal_d (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W) mn.1.2.1) nd_woodin_m ⟨ν, hν⟩ := by
  obtain_dep ⟨ν, hν, cof, _, critical⟩ := h.critical_sequence_l Z lim cone mn tn
  have hi := (h.criticals.1.2.2 i).mpr ⟨a, ia⟩
  obtain_dep ⟨f, hf⟩ := (cone.domain i).mp hi
  have cr := critical i a f c X R ia hf ic mx tx ha
  have leg := cone.elementary i f c X R hf ic mx.1
  exact ⟨ν, f, hν, cof, hf, cr, nd_woodins_below_image_l Z h.tree.omega mx mn leg cr.image ha hν woodins⟩

/-- 在实际包含目标阶段的前缀里，从根主动层搬运整个共尾语句。 -/
theoremₛ Nd_top_prefix_family_d.stage_woodins_from_root_l {ω c₀}
    (h : Nd_top_prefix_family_d Z ω c₀) (i : {i : M.Domain // M.IsOrdinal i})
    (root : let s := h.stage h.root
      Nd_cardinals_cofinal_d (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := s.relation) s.model.1.2.1)
        nd_woodin_m ⟨s.critical, s.source.cardinal_mem⟩) :
    let s := h.stage i
    Nd_cardinals_cofinal_d (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := s.relation) s.model.1.2.1)
      nd_woodin_m ⟨s.critical, s.source.cardinal_mem⟩ := by
  obtain_dep ⟨α, T, Q, G, E, C, d, N, W, P, hi, lim, history, _, _, _, stages, _⟩ := h.boundedPrefix i
  have ri : h.root.val = i.val ∨ M.mem h.root.val i.val := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) h.root.property i.property with eq | lt | gt
    · exact Or.inl eq
    · exact Or.inr lt
    · exact (h.root_empty i.val gt).elim
  have hr : M.mem h.root.val α := ri.elim (fun eq => eq.symm ▸ hi) (lim.1.transitive i.val hi h.root.val)
  obtain ⟨rc, rk, _⟩ := stages h.root hr
  obtain ⟨ic, ik, _⟩ := stages i hi
  let r := h.stage h.root
  let s := h.stage i
  let diagram := history.tree.diagram
  obtain_dep ⟨f, edge⟩ := diagram.map_l Z (history.linear.forward_l diagram.order hr hi ri)
  have map := diagram.elementary h.root.val i.val f r.code r.carrier r.relation
    s.code s.carrier s.relation edge rc ic r.model.1 s.model.1
  exact nd_woodins_below_image_l Z history.tree.omega r.model s.model map
    (history.critical_image Z edge rk ik) r.source.cardinal_mem s.source.cardinal_mem root

/-- 任意类序数界都由一个实际截段接住。在该截段内取得同一序数的见证，
其完整 Woodin 公式由该阶段的主动层验证。 -/
theoremₛ Nd_top_prefix_family_d.class_stage_woodin_above_l {ω c₀}
    (h : Nd_top_prefix_family_d Z ω c₀)
    (root : let s := h.stage h.root
      Nd_cardinals_cofinal_d (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := s.relation) s.model.1.2.1)
        nd_woodin_m ⟨s.critical, s.source.cardinal_mem⟩)
    (a : (h.class_model_l Z).Domain) (oa : (h.class_model_l Z).IsOrdinal a) :
    ∃ (i : {i : M.Domain // M.IsOrdinal i}) (δ : M.Domain), M.mem δ (h.cut Z i) ∧ M.mem a.val δ ∧
      ∃ hδ : M.mem δ (h.stage i).carrier,
        let s := h.stage i
        let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := s.relation) s.model.1.2.1
        let κ : N.Domain := ⟨s.critical, s.source.cardinal_mem⟩
        Formula.satisfies (⟨Fin.cases ⟨δ, hδ⟩ (fun _ => κ), fun _ => κ⟩ : Env N 2) nd_woodin_m := by
  have ord := (h.class_ordinal_l Z a).mp oa
  obtain ⟨i, hi⟩ := h.cut_covers_ordinals_l Z a.val ord
  let s := h.stage i
  let cut := h.cut_rank_l Z i
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := s.relation) s.model.1.2.1
  let x : N.Domain := ⟨a.val, s.source.transitive (h.cut Z i) cut.member a.val hi⟩
  let κ : N.Domain := ⟨s.critical, s.source.cardinal_mem⟩
  have below := cut.hierarchy.ordinal_height_l Z s.source.transitive cut.member ord hi
  obtain_dep ⟨δ, δκ, xδ, wd⟩ := h.stage_woodins_from_root_l Z i root x
    ((smem_member_l (kp_pair_l (ZF.modelsKP Z)) s.model.1 s.model.2 x κ).mpr below)
  have small := (smem_member_l (kp_pair_l (ZF.modelsKP Z)) s.model.1 s.model.2 δ κ).mp δκ
  have δcut := cut.hierarchy.ordinal_subset_l Z s.source.transitive cut.member δ.val small
  exact ⟨i, δ.val, δcut, (smem_member_l (kp_pair_l (ZF.modelsKP Z)) s.model.1 s.model.2 x δ).mp xδ, δ.property, wd⟩

end YesMetaZFC.SetTheory.LargeCardinal
