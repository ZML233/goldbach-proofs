import Conjectures.YesMetaSetTheory.StackingConstructedCoveringTowerCollapseCertification.RegularHullRecursion
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! # 正则小壳的可数闭扩张

普通扩壳只收集上一行的 ω 序列。在正则非可数极限行，由同一内部图先统一
列出一条序列的取值阶段，再用有界性找到一行容纳全部值，并在其后继收集原序列。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

private set_predicate Stacking_regular_hull_hit_d / stacking_regular_hull_hit_m (g F n i) in M :=
  ⟪∃ x X, Rd_entry_d(n, x, g) ∧ Rd_entry_d(i, X, F) ∧ x ∈ X⟫

variable (C : M.Models ZFC)

/-- 大小有界且向下闭的原 κ 截迹是小于 κ 的实际序数。 -/
theoremₛ stacking_regular_hull_trace_l {κ X μ : M.Domain}
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) (μκ : M.mem μ κ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) X μ)
    (down : Stacking_regular_hull_trace_down_d κ X X) :
    ∃ a, M.mem a κ ∧ ∀ x, M.mem x a ↔ M.mem x κ ∧ M.mem x X := by
  let oκ := regular.isCardinal.1
  obtainₛ a, trace := ⟪x ∈ κ | x ∈ X⟫
  have subset : M.MemberSubset a κ := fun v hv => ((trace v).mp hv).1
  have subX : M.MemberSubset a X := fun v hv => ((trace v).mp hv).2
  have tr : M.TransitiveSet a := fun v hv x xv =>
    (trace x).mpr ⟨oκ.transitive v (subset v hv) x xv, down v (subX v hv) (subset v hv) x xv⟩
  have oa := oκ.of_transitive_subset subset tr
  have proper : ¬ M.SameMembers a κ := by
    intro same
    have eq := (ZFC.models_zf_l C).1.eq_of_same_members a κ same
    have incl : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ X := eq ▸ ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) subX
    obtain ⟨f, hf⟩ := incl
    obtain ⟨g, hg⟩ := small
    exact ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) regular.isCardinal μκ
      (ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) hf hg)
  exact ⟨a, oa.mem_of_properSubset (ZFC.models_zf_l C).1 oκ ⟨subset, proper⟩ (KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l C)) a κ), trace⟩

/-- 可数取值阶段由正则非可数性界在一行，随后同一链的真实后继收集整张原图。 -/
private theoremₛ stacking_hull_absorbing_limit_l
    {ω κ c T R e B tag Q F δ Y : M.Domain}
    (chain : Stacking_regular_hull_chain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ c T R e B tag Q F)
    (ordκ : M.IsOrdinal κ) (regδ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ) (wδ : M.mem ω δ) (δY : Rd_entry_d δ Y F) :
    Stacking_omega_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω Y := by
  intro g gf
  have lim := regδ.isLimitOrdinal
  have δκ := chain.function.input_mem_of_pairMember δY
  have atLimit := chain.continuous δ Y δY lim
  let φ : BinarySchema 2 := {
    code := closedₛ stacking_regular_hull_hit_m (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ : Env M 2 := ⟨Fin.cases F (fun _ => g), fun _ => Y⟩
  have sat n i : φ.denote ρ n i ↔ Stacking_regular_hull_hit_d g F n i :=
    readₛ stacking_regular_hull_hit_sat_l (ZFC.models_zf_l C).1 ..
  obtain_dep ⟨q, qf, read⟩ := ZFC.uniformize_formula_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C φ ρ (X := ω) (Y := δ) (by
    intro n hn
    obtain_dep ⟨x, xy, nx⟩ := gf.2.2 n hn
    obtain_dep ⟨i, A, iδ, iA, xA⟩ := (atLimit x).mp xy
    exact ⟨i, iδ, (sat n i).mpr ⟨x, A, nx, iA, xA⟩⟩)
  obtain_dep ⟨b, bδ, bound⟩ := ZF.ord_range_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) regδ wδ
    (ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (fun _ hn => hn)) qf
  obtain_dep ⟨A, _, bA⟩ := chain.function.2.2 b (ordκ.transitive δ δκ b bδ)
  obtainₛ j, succ := ⟪succₛ(b)⟫
  have jδ := mc_succ_mem_l (ZFC.models_zf_l C) lim bδ succ
  have jκ := ordκ.transitive δ δκ j jδ
  obtain_dep ⟨X, _, jX⟩ := chain.function.2.2 j jκ
  have gA : Fn0_d ω A g := (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l C)) gf).retarget_l (by
    intro n x nx
    obtain_dep ⟨i, ib, ni⟩ := bound.2.2 n (gf.input_mem_of_pairMember nx)
    obtain_dep ⟨y, V, ny, iV, yV⟩ := (sat n i).mp (read n i ni)
    have same := gf.1.2 n y x ny nx
    exact same ▸ (chain.increasing i b V A ib iV bA y yV))
  have step := (chain.step b j A X succ bA jX).1
  have gX := step.2.2.2 g (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l C)) gA)
  exact (atLimit g).mpr ⟨j, X, jδ, jX, gX⟩

/-- 连续链的极限行在 κ 上向下闭。每个已出现的序数的全部前驱进入紧随的一行。 -/
theoremₛ stacking_regular_hull_limit_trace_down_l
    {ω κ c T R e B tag Q F δ Y : M.Domain}
    (chain : Stacking_regular_hull_chain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ c T R e B tag Q F)
    (ordκ : M.IsOrdinal κ) (lim : M.IsLimitOrdinal δ) (δY : Rd_entry_d δ Y F) :
    Stacking_regular_hull_trace_down_d κ Y Y := by
  have δκ := chain.function.input_mem_of_pairMember δY
  have read := chain.continuous δ Y δY lim
  intro a ay ak x xa
  obtain_dep ⟨i, A, iδ, iA, aA⟩ := (read a).mp ay
  obtainₛ j, succ := ⟪succₛ(i)⟫
  have jδ := mc_succ_mem_l (ZFC.models_zf_l C) lim iδ succ
  obtain_dep ⟨D, _, jD⟩ := chain.function.2.2 j (ordκ.transitive δ δκ j jδ)
  have step := (chain.step i j A D succ iA jD).1
  exact (read x).mpr ⟨j, D, jδ, jD, step.2.2.1 a aA ak x xa⟩

/-- 从旧小壳产生可数闭的新小初等壳。初次扩壳保留旧集合及其 κ 截迹的严格增长。
    在整个内链取同一正则非可数极限行，得到新壳的序数截迹。 -/
theoremₛ stacking_countably_closed_hull_extension_l
    {ω κ θ T c R X μ δ : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ)
    (regθ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ) (κθ : M.mem κ θ) (hT : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ T)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c T R) (subX : M.MemberSubset X T)
    (μκ : M.mem μ κ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) X μ)
    (regδ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ) (wδ : M.mem ω δ) (δκ : M.mem δ κ)
    (countable : ∀ a U, M.mem a κ → M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U ω a →
      ∃ b, M.mem b κ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U b) :
    ∃ Y d S ν, Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c d T R Y S ∧ Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω c d ∧ M.mem ν κ ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Y ν ∧ Stacking_regular_hull_extension_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ X Y ∧
      Stacking_omega_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω Y ∧ Stacking_regular_hull_trace_down_d κ Y Y := by
  obtain_dep ⟨B, d, S, σ, subB, elemB, σκ, sizeB, extendB⟩ :=
    stacking_regular_hull_successor_l C hw wκ regular regθ κθ hT model subX μκ small countable
  obtainₛ e, empty := ⟪∅[M]⟫
  have base := stacking_regular_hull_state_l C empty (fun _ h => h) subB elemB σκ sizeB
  obtain_dep ⟨Q, F, chain⟩ := stacking_regular_hull_chain_l C (tag := e) hw wκ regular model base (by
    intro A state
    obtain_dep ⟨includes, a, U, ξ, subA, _, ξκ, sizeA, _⟩ := state
    obtain_dep ⟨D, b, V, ζ, subD, elemD, ζκ, sizeD, enlarge⟩ :=
      stacking_regular_hull_successor_l C hw wκ regular regθ κθ hT model subA.subset ξκ sizeA countable
    have next := stacking_regular_hull_state_l C empty
      (fun x hx => enlarge.1.1 x (includes x hx)) subD elemD ζκ sizeD
    exact ⟨D, next, enlarge, fun a ae => (empty a ae).elim⟩)
  obtain_dep ⟨Y, _, δY⟩ := chain.function.2.2 δ δκ
  obtain_dep ⟨includes, dy, sy, ν, subY, elemY, νκ, sizeY, _⟩ := chain.stages δ Y δY
  obtain ⟨sub, β, bκ, bB, higher⟩ := extendB.1
  have viaB : Stacking_regular_hull_extension_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ X Y :=
    ⟨⟨fun x hx => includes x (sub x hx), β, bκ, includes β bB, higher⟩, includes X extendB.2.1,
      fun a ax ak v va => includes v (extendB.2.2.1 a ax ak v va),
      fun f gf => includes f (extendB.2.2.2 f gf)⟩
  exact ⟨Y, dy, sy, ν, subY, elemY, νκ, sizeY, viaB,
    stacking_hull_absorbing_limit_l C chain regular.isCardinal.1 regδ wδ δY,
    stacking_regular_hull_limit_trace_down_l C chain regular.isCardinal.1 regδ.isLimitOrdinal δY⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
