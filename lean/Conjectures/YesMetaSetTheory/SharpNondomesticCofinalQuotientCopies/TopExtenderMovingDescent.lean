import Conjectures.YesMetaSetTheory.SharpNondomesticCofinalQuotientCopies.TopExtenderLimitCopySquare
import Conjectures.YesMetaSetTheory.SharpNondomesticCofinalQuotientCopies.TopExtenderMovingSchedule
import YesMetaZFC.SetTheory.LargeCardinal.Extender.FunctionValue

/-! # 在实际顶超幂之间逐步拉回极限商的下降链 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Nd_top_moving_rep_d / nd_top_moving_rep_m (H q n t) in M :=
  ⟪∃ m x y a f g p, Formula.satisfies_isSuccessor_iff(m, n) ∧
    Rd_entry_d(n, x, H) ∧ Rd_entry_d(m, y, H) ∧
    kpair_sat_l(t, a, p) ∧ kpair_sat_l(p, f, g) ∧ Ep_repr_d(q, a, f, x) ∧ Ep_repr_d(q, a, g, y)⟫

private theoremₛ nd_top_moving_rep_graph_l
    {ω ν J Λ N W F J₂ O₂ V₂ D₂ p₂ T₂ R₂ q₂ B₂ S₂ H}
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W) (sub : M.MemberSubset Λ N)
    (family : Em_source_d ω ν Λ N F)
    (sys : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N W F J₂ O₂ V₂ D₂ p₂ T₂ R₂)
    (limit : Di_limit_d D₂ p₂ T₂ R₂ q₂ B₂ S₂)
    (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) ω) (fn : Fn0_d ω B₂ H) :
    ∃ A, Fn0_d ω N A ∧ ∀ n t, Rd_entry_d n t A → Nd_top_moving_rep_d H q₂ n t := by
  let η : Env M 2 := ⟨Fin.cases q₂ (fun _ => H), fun _ => H⟩
  let ψ : BinarySchema 2 := { code := closedₛ nd_top_moving_rep_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat n t : ψ.denote η n t ↔ Nd_top_moving_rep_d H q₂ n t :=
    readₛ nd_top_moving_rep_sat_l Z.1 ..
  obtain_dep ⟨A, af, read⟩ := dc_uniformize_formula_l Z ψ η target.omega dc (X := N) (fun n hn => by
    obtain_dep ⟨m, succ, hm⟩ := target.omega.1.2 n hn
    obtain_dep ⟨x, hx, nx⟩ := fn.2.1 n hn
    obtain_dep ⟨y, hy, ny⟩ := fn.2.1 m hm
    let values : Fin 2 → M.Domain := Fin.cases x (fun _ => y)
    obtain_dep ⟨k, a, _, hk, _, ha, _, f, reps⟩ :=
      ep_finite_representatives_l Z target family sys limit values (Fin.cases hx (fun _ => hy))
    have aN := sc_finite_function_l (ZF.modelsKP Z) target.omega target.transitive (target.algebra_l (ZF.modelsKP Z)).pair
      (target.algebra_l (ZF.modelsKP Z)).union target.omega_mem sub hk ha
    obtain_dep ⟨p, hp, pair⟩ := target.kpair_l Z (reps 0).1 (reps 1).1
    obtain_dep ⟨t, ht, outer⟩ := target.kpair_l Z aN hp
    exact ⟨t, ht, (sat n t).mpr ⟨m, x, y, a, f 0, f 1, p, succ, nx, ny, outer, pair,
      (reps 0).2.2, (reps 1).2.2⟩⟩)
  exact ⟨A, af, fun n t nt => (sat n t).mp (read n t nt)⟩

private theoremₛ nd_top_moving_rep_preimage_l
    {ω κ ν Jx J c d X R N W f H q₂ B₂ n m x y t u}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ Jx X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W)
    (leg : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X N f) (fn : Fn0_d ω B₂ H)
    (ut : Rd_entry_d u t f) (data : Nd_top_moving_rep_d H q₂ n t)
    (succ : M.SuccessorOf m n) (nx : Rd_entry_d n x H) (my : Rd_entry_d m y H) :
    ∃ a a' g g' h h', Rd_entry_d a a' f ∧ Rd_entry_d g g' f ∧ Rd_entry_d h h' f ∧
      Ep_repr_d q₂ a' g' x ∧ Ep_repr_d q₂ a' h' y := by
  obtain_dep ⟨m', x', y', a', g', h', p', succ', nx', my', tag, pair, vx, vy⟩ := data
  have em := Structure.SuccessorOf.eq Z.1 succ' succ
  subst m'
  have ex := (fn0_function_l (ZF.modelsKP Z) fn).1.2 n x' x nx' nx
  have ey := (fn0_function_l (ZF.modelsKP Z) fn).1.2 m y' y my' my
  subst x' y'
  obtain_dep ⟨a, p, _, _, _, aa, pp⟩ := leg.kpair_preimage_l Z source.omega source.transitive
    target.transitive mx mn ut tag
  obtain_dep ⟨g, h, _, _, _, gg, hh⟩ := leg.kpair_preimage_l Z source.omega source.transitive
    target.transitive mx mn pp pair
  exact ⟨a, a', g, g', h, h', aa, gg, hh, vx, vy⟩

/-- 原阶段使用的商及其到原后继模型的坍塌。 -/
noncomputable def Nd_top_stage_quotient_d (ω Q G E C i L F b B S : M.Domain) : Prop :=
  ∃ κ c X R p j e Y RY σ J O V D r T₀ R₀ q g,
    Rd_entry_d i κ C ∧ Rd_entry_d i c Q ∧ Rd_entry_d i p E ∧ It_payload_d p κ L F ∧
    M.SuccessorOf j i ∧ Rd_entry_d j e Q ∧ It_map_d G i j σ ∧
    Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) e Y RY ∧
    Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O V D r T₀ R₀ ∧ Di_limit_d D r T₀ R₀ q B S ∧
    Smdl_d (kp_pair_l (ZF.modelsKP Z)) b B S ∧ Wc_graph_d B S g ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) g B Y ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b e B Y g

private theoremₛ nd_top_moving_actual_stage_l
    {ω c₀ α T Q G E C i κ c X R p L F}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (ik : Rd_entry_d i κ C) (ic : Rd_entry_d i c Q) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (ip : Rd_entry_d i p E) (payload : It_payload_d p κ L F) :
    ∃ J O V D r T₀ R₀ q b B S, Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O V D r T₀ R₀ ∧
      Di_limit_d D r T₀ R₀ q B S ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) b B S ∧ Wf_rel_d B S ∧
      Nd_top_stage_quotient_d Z ω Q G E C i L F b B S := by
  obtain_dep ⟨j, hj, succ⟩ := (h.tree.move_domain i).mp ⟨p, ip⟩
  obtain_dep ⟨e, je⟩ := (h.tree.diagram.model_domain j).mp hj
  have hi := (h.tree.diagram.model_domain i).mpr ⟨c, ic⟩
  obtain_dep ⟨σ, edge⟩ := h.tree.diagram.map_l Z
    (h.linear.forward_l h.tree.diagram.order hi hj (Or.inr succ.predecessor_mem))
  obtain_dep ⟨_, L', F', p', ip', pay', _, _, _, _, _, _, _, _, ultra⟩ :=
    h.top i j κ c e X R σ succ ik ic je mx edge
  have eq := h.tree.move_function.2 i p' p ip' ip
  subst p'
  obtain ⟨_, eL, eF⟩ := pay'.unique_l payload
  subst L' F'
  obtain_dep ⟨X', R', Y, RY, J, O, V, D, r, T₀, R₀, q, b, B, S, _, g,
    mx', my, system, limit, model, wc, bij, collapse, _⟩ := ultra
  obtain ⟨sameX, sameR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mx'.1 mx.1
  subst X' R'
  have targetWf : Wf_rel_d Y RY := by
    intro A _ hA
    obtain_dep ⟨x, hx, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) hA
    exact ⟨x, hx, fun y hy rel => minimal y hy ((my.2 y x).mp rel).2.2⟩
  have well : Wf_rel_d B S := wf_of_map_l Z targetWf (fn0_of_function_l (ZF.modelsKP Z) collapse.1.1)
    (fun _ _ _ _ rel ax by₀ => (collapse.relation_l (kp_pair_l (ZF.modelsKP Z)) Z h.tree.omega model my.1 ax by₀).mp rel)
  exact ⟨J, O, V, D, r, T₀, R₀, q, b, B, S, system, limit, model, well,
    κ, c, X, R, p, j, e, Y, RY, σ, J, O, V, D, r, T₀, R₀, q, g,
    ik, ic, ip, payload, succ, je, edge, mx, my, system, limit, model, wc, bij, collapse⟩

/-- 每一步在两个原顶超幂中回读三项下降数据。中间项在两边的代表
经支撑复制识别为同一项，三条复制图保持共同的极限商值。 -/
theoremₛ Nd_top_predicate_history_d.limit_moving_descent_l
    {ω c₀ α T Q G E C d N W P ν J Λ F A H
      J₂ O₂ V₂ D₂ p₂ T₂ R₂ q₂ b₂ B₂ S₂ V}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α) (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) ω)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W)
    (cof : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν)
    (stageCofinal : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) V ω α)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W) (sub : M.MemberSubset Λ N)
    (family : Em_source_d ω ν Λ N F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N F)
    (trace : Nd_top_predicate_d N F A)
    (readA : ∀ z, M.mem z A ↔ M.mem z N ∧ Nd_top_limit_accept_d E P z)
    (rows : ∀ a U, Rd_entry_d a U F → Nd_top_limit_row_d N A a U)
    (function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N W F J₂ O₂ V₂ D₂ p₂ T₂ R₂)
    (limit : Di_limit_d D₂ p₂ T₂ R₂ q₂ B₂ S₂) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b₂ B₂ S₂)
    (fn : Fn0_d ω B₂ H)
    (desc : ∀ n m x y, M.SuccessorOf m n → Rd_entry_d n x H → Rd_entry_d m y H →
      Rd_entry_d y x S₂) :
    ∃ D, Fn0_d ω α D ∧ (∀ i, M.mem i α → ∃ n k, Rd_entry_d n k D ∧ M.mem i k) ∧
      ∀ n m l i k x y z, M.SuccessorOf m n → M.SuccessorOf l m →
        Rd_entry_d n i D → Rd_entry_d m k D →
        Rd_entry_d n x H → Rd_entry_d m y H → Rd_entry_d l z H →
        ∃ σ L L' F₀ F₁ b₀ B₀ S₀ b₁ B₁ S₁ τ r s x₀ y₀ x₁ y₁ z₁,
          M.mem i k ∧ It_map_d G i k σ ∧ Rd_entry_d L L' σ ∧ Rd_entry_d F₀ F₁ σ ∧
          Nd_top_stage_quotient_d Z ω Q G E C i L F₀ b₀ B₀ S₀ ∧
          Nd_top_stage_quotient_d Z ω Q G E C k L' F₁ b₁ B₁ S₁ ∧
          Wf_rel_d B₀ S₀ ∧ Wf_rel_d B₁ S₁ ∧
          Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₀ b₁ B₀ B₁ τ ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₀ b₂ B₀ B₂ r ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₁ b₂ B₁ B₂ s ∧
          (∀ a b c, Rd_entry_d a b τ → (Rd_entry_d a c r ↔ Rd_entry_d b c s)) ∧
          Rd_entry_d x₀ x r ∧ Rd_entry_d y₀ y r ∧ Rd_entry_d x₁ x s ∧ Rd_entry_d y₁ y s ∧
          Rd_entry_d z₁ z s ∧ Rd_entry_d x₀ x₁ τ ∧ Rd_entry_d y₀ y₁ τ ∧
          Rd_entry_d y₀ x₀ S₀ ∧ Rd_entry_d y₁ x₁ S₁ ∧ Rd_entry_d z₁ y₁ S₁ := by
  obtain_dep ⟨A₀, af, read⟩ := nd_top_moving_rep_graph_l Z target sub family system limit dc fn
  obtain_dep ⟨D, df, hit, cofinal, edges⟩ :=
    h.limit_increasing_moving_legs_l Z lim dc cone stageCofinal af af
  refine ⟨D, df, cofinal, ?_⟩
  intro n m l i k x y z mn₀ ml ni mk nx my lz
  have hi := (df.bound_l ni).2
  have hk := (df.bound_l mk).2
  obtain_dep ⟨κ, ik⟩ := (h.criticals.1.2.2 i).mp hi
  obtain_dep ⟨μ, km⟩ := (h.criticals.1.2.2 k).mp hk
  obtain_dep ⟨c, X, R, Jx, L, F₀, _, p, ic, mx, source, family₀, _, ip, pay, _⟩ :=
    h.limit_stage_owned_l Z lim ik
  obtain_dep ⟨e, Y, S, Jy, L', F₁, _, p', ke, me, middle, family₁, _, kp, pay', _⟩ :=
    h.limit_stage_owned_l Z lim km
  obtain_dep ⟨σ, lt, edge, ll, ff⟩ :=
    edges n m i k κ μ p p' L F₀ L' F₁ mn₀ ni mk ik km ip kp pay pay'
  obtain_dep ⟨t, _, nt⟩ := af.2.1 n (fn.bound_l nx).1
  obtain_dep ⟨t', _, mt⟩ := af.2.1 m (fn.bound_l my).1
  obtain_dep ⟨f, u, _, hf, ut, _⟩ := hit n i t t ni nt nt
  obtain_dep ⟨g, v, _, hg, vt, _⟩ := hit m k t' t' mk mt mt
  have first := cone.elementary i f c X R hf ic mx.1
  have second := cone.elementary k g e Y S hg ke me.1
  obtain_dep ⟨a, a', fx, fx', fy, fy', aa, ffx, ffy, vx, vy⟩ :=
    nd_top_moving_rep_preimage_l Z source target mx mn first fn ut (read n t nt) mn₀ nx my
  obtain_dep ⟨w, w', gy, gy', gz, gz', ww, ggy, ggz, vy', vz⟩ :=
    nd_top_moving_rep_preimage_l Z middle target me mn second fn vt (read m t' mt) ml my lz
  obtain_dep ⟨_, _, _, _, _, _, _, q₀, b₀, B₀, S₀, sys₀, lim₀, mod₀, wf₀, real₀⟩ :=
    nd_top_moving_actual_stage_l Z h ik ic mx ip pay
  obtain_dep ⟨_, _, _, _, _, _, _, q₁, b₁, B₁, S₁, sys₁, lim₁, mod₁, wf₁, real₁⟩ :=
    nd_top_moving_actual_stage_l Z h km ke me kp pay'
  obtain_dep ⟨τ, r, s, mapτ, mapr, maps, commute, left, right⟩ :=
    h.limit_copy_triangle_l Z lim cone mn target cof family coherent trace sub readA rows function
      edge ik km ip kp pay pay' ic ke hf hg mx me source middle family₀ family₁
      sys₀ lim₀ mod₀ sys₁ lim₁ mod₁ system limit model
  obtain_dep ⟨x₀, _, rx⟩ := left a a' fx fx' x aa ffx vx
  obtain_dep ⟨y₀, _, ry⟩ := left a a' fy fy' y aa ffy vy
  obtain_dep ⟨y₁, _, sy⟩ := right w w' gy gy' y ww ggy vy'
  obtain_dep ⟨z₁, _, sz⟩ := right w w' gz gz' z ww ggz vz
  obtain_dep ⟨x₁, _, tx⟩ := mapτ.1.1.2.2 x₀ (mapr.1.1.input_mem_of_pairMember rx)
  obtain_dep ⟨y₁', _, ty'⟩ := mapτ.1.1.2.2 y₀ (mapr.1.1.input_mem_of_pairMember ry)
  have sx := (commute x₀ x₁ x tx).mp rx
  have sy' := (commute y₀ y₁' y ty').mp ry
  have ty : Rd_entry_d y₀ y₁ τ := maps.1.2 y₁' y₁ y sy' sy ▸ ty'
  have edge₀ := (mapr.relation_l (kp_pair_l (ZF.modelsKP Z)) Z h.tree.omega mod₀ model ry rx).mpr (desc n m x y mn₀ nx my)
  have edge₁ := (mapτ.relation_l (kp_pair_l (ZF.modelsKP Z)) Z h.tree.omega mod₀ mod₁ ty tx).mp edge₀
  have edge₂ := (maps.relation_l (kp_pair_l (ZF.modelsKP Z)) Z h.tree.omega mod₁ model sz sy).mpr (desc m l y z ml my lz)
  exact ⟨σ, L, L', F₀, F₁, b₀, B₀, S₀, b₁, B₁, S₁, τ, r, s, x₀, y₀, x₁, y₁, z₁,
    lt, edge, ll, ff, real₀, real₁, wf₀, wf₁, mapτ, mapr, maps, commute,
    rx, ry, sx, sy, sz, tx, ty, edge₀, edge₁, edge₂⟩

end YesMetaZFC.SetTheory.LargeCardinal
