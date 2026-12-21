import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderLimitOwnership

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
private theoremₛ nd_top_stage_support_length_unique_l
    {ω L L' F : M.Domain} (hw : M.IsOmega ω)
    (left : ∀ a, (∃ U, Rd_entry_d a U F) ↔
      ∃ n, M.mem n ω ∧ Fn0_d n L a)
    (right : ∀ a, (∃ U, Rd_entry_d a U F) ↔
      ∃ n, M.mem n ω ∧ Fn0_d n L' a) : L = L' := by
  have move {L₀ L₁ : M.Domain}
      (l : ∀ a, (∃ U, Rd_entry_d a U F) ↔
        ∃ n, M.mem n ω ∧ Fn0_d n L₀ a)
      (r : ∀ a, (∃ U, Rd_entry_d a U F) ↔
        ∃ n, M.mem n ω ∧ Fn0_d n L₁ a) :
      M.MemberSubset L₀ L₁ := by
    intro x hx
    obtain_dep ⟨n, ⟨o, _, succ⟩, hn⟩ := hw.exists_ordinalOne_mem
    obtainₛ a, function, graph := ⟪n ↦ x⟫ using (kp_pair_l (ZF.modelsKP Z)) via hx
    have edge := (graph o x).mpr ⟨succ.predecessor_mem, rfl⟩
    obtain_dep ⟨_, _, small⟩ :=
      (r a).mp ((l a).mpr ⟨n, hn, fn0_of_function_l (ZF.modelsKP Z) function⟩)
    exact (small.bound_l edge).2
  exact Z.1.eq_of_same_members L L'
    (fun x => ⟨move left right x, move right left x⟩)

/-- The original history edge carries both fields of the actual endpoint payloads. -/
theoremₛ Nd_top_predicate_history_d.limit_stage_length_measure_images_l
    {ω c₀ α T Q G E C i k σ κ μ p q L L' F F'}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α)
    (edge : It_map_d G i k σ)
    (ik : Rd_entry_d i κ C) (km : Rd_entry_d k μ C)
    (ip : Rd_entry_d i p E) (kq : Rd_entry_d k q E)
    (pay : It_payload_d p κ L F) (pay' : It_payload_d q μ L' F') :
    Rd_entry_d L L' σ ∧ Rd_entry_d F F' σ := by
  have ff := h.limit_stage_measure_image_l Z lim edge ik km ip kq pay pay'
  obtain_dep ⟨c, d, X, R, Y, S, J, J', L₀, L₁, F₀, F₁, A, B,
    ic, kd, mx, my, source, target, family, family', _, _, _, _,
    trace, trace', payload, payload', active⟩ :=
    h.predicate_maps i k σ κ μ edge ik km
  have eL := ((payload p ip).unique_l pay).2.1
  have eF := ((payload p ip).unique_l pay).2.2
  have eL' := ((payload' q kq).unique_l pay').2.1
  have eF' := ((payload' q kq).unique_l pay').2.2
  subst L₀ L₁ F₀ F₁
  have tx := source.transitive
  have ty := target.transitive
  have loc := h.limit_payload_owned_l Z lim ic mx tx ip pay
  have loc' := h.limit_payload_owned_l Z lim kd my ty kq pay'
  have owned := loc
  obtain_dep ⟨_, _, lX, _, _⟩ := owned
  have map := h.tree.diagram.elementary i k σ c X R d Y S edge ic kd mx.1 my.1
  obtain_dep ⟨L₂, _, ll⟩ := map.1.1.2.2 L lX
  have nw := map.omega_l (kp_pair_l (ZF.modelsKP Z)) Z h.tree.omega tx ty mx my source.omega_mem
  have kk := h.critical_image Z edge ik km
  have loc₂ := loc.map_l Z h.tree.omega mx.1 my.1 map nw kk ll ff
  have eq := nd_top_stage_support_length_unique_l Z h.tree.omega
    (nd_top_owned_supports_l Z target loc₂)
    (nd_top_owned_supports_l Z target loc')
  exact ⟨eq ▸ ll, ff⟩

/-- The recovered length image transports an actual finite support graph. -/
theoremₛ Nd_top_predicate_history_d.limit_stage_support_function_image_l
    {ω c₀ α T Q G E C i k σ κ μ p q L L' F F'
      c d X R Y S J J' n a a'}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α)
    (edge : It_map_d G i k σ)
    (ik : Rd_entry_d i κ C) (km : Rd_entry_d k μ C)
    (ip : Rd_entry_d i p E) (kq : Rd_entry_d k q E)
    (pay : It_payload_d p κ L F) (pay' : It_payload_d q μ L' F')
    (ic : Rd_entry_d i c Q) (kd : Rd_entry_d k d Q)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J X R)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ J' Y S)
    (hn : M.mem n ω) (aa : Rd_entry_d a a' σ)
    (support : Fn0_d n L a) : Fn0_d n L' a' := by
  have images := h.limit_stage_length_measure_images_l Z lim edge ik km ip kq pay pay'
  have map := h.tree.diagram.elementary i k σ c X R d Y S edge ic kd mx.1 my.1
  have nn := map.natural_l Z h.tree.omega source.transitive target.transitive mx my
    source.omega_mem n hn
  exact (map.function_l Z h.tree.omega source.transitive target.transitive mx my
    nn images.1 aa).mp support

/-- Actual rows and their tests are read along the same original history edge. -/
theoremₛ Nd_top_predicate_history_d.limit_stage_row_test_image_l
    {ω c₀ α T Q G E C i k σ κ μ p q L L' F F'
      c d X R Y S J J' a a' U U' B B'}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α)
    (edge : It_map_d G i k σ)
    (ik : Rd_entry_d i κ C) (km : Rd_entry_d k μ C)
    (ip : Rd_entry_d i p E) (kq : Rd_entry_d k q E)
    (pay : It_payload_d p κ L F) (pay' : It_payload_d q μ L' F')
    (ic : Rd_entry_d i c Q) (kd : Rd_entry_d k d Q)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J X R)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ J' Y S)
    (aa : Rd_entry_d a a' σ) (uu : Rd_entry_d U U' σ)
    (bb : Rd_entry_d B B' σ) :
    (Rd_entry_d a U F ↔ Rd_entry_d a' U' F') ∧
      (M.mem B U ↔ M.mem B' U') := by
  have images := h.limit_stage_length_measure_images_l Z lim edge ik km ip kq pay pay'
  have map := h.tree.diagram.elementary i k σ c X R d Y S edge ic kd mx.1 my.1
  exact ⟨map.entry_l Z h.tree.omega source.transitive target.transitive mx my aa uu images.2,
    map.member_l (kp_pair_l (ZF.modelsKP Z)) Z h.tree.omega mx my bb uu⟩

end YesMetaZFC.SetTheory.LargeCardinal
