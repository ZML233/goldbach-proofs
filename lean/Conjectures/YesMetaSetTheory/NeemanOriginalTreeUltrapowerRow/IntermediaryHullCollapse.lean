import YesMetaZFC.Model.SetTheory.Internal.Collapse
import Conjectures.YesMetaSetTheory.NeemanOriginalTreeUltrapowerRow.IntermediaryHullSource

/-! # 严格下降处 Skolem 壳的坍塌与有限幂一致性

Neeman 引理 4.2.9 中，壳包含截点及其下的相对秩层。逆坍塌图固定这些点。
有限幂测试在坍塌后的模型中仍然恰与原模型一致，故可在同一份扩张子上读取它们。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ it_intermediary_hull_collapse_l
    {ω κ L L' N RN U RU H RH c d ρ V : M.Domain}
    (stage : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L N RN) (tagged : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L' U RU)
    (taggedModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c U RU) (sub : Ssub_d (kp_pair_l (ZF.modelsKP Z)) c d U RU H RH) (elem : Selem_d (kp_pair_l (ZF.modelsKP Z)) ω c d)
    (within : M.MemberSubset U N) (vMem : M.mem V N) (rank : Vr_d N ρ V)
    (limit : M.IsLimitOrdinal ρ) (crit : M.mem κ V) (ordCrit : M.IsOrdinal κ)
    (contains : M.MemberSubset V H) (cut : M.mem ρ H) :
    ∃ K f k b RK LK, Mc_iso_d H K f ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k K H ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) b K RK ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b c K U k ∧ Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ LK K RK ∧
      Rd_entry_d ρ ρ k ∧ (∀ x, M.mem x V → Rd_entry_d x x k) ∧
      Ea_agree_d ω κ V K ∧ Ea_agree_d ω κ N K := by
  obtain_dep ⟨K, f, k, b, RK, trK, collapse, bij, read, model, map⟩ :=
    selem_collapse_l Z stage.omega tagged.transitive taggedModel sub elem
  have trV := rank.transitive_l stage.transitive vMem
  have canonical {x y} (xy : Rd_entry_d x y f) :=
    collapse.toMc_map_d.canonical_l (ZF.models_kpi_l Z) trK xy
  have fixed x (hx : M.mem x V) : Rd_entry_d x x k := by
    obtain ⟨y, _, yx⟩ := bij.2 x (contains x hx)
    have eq := mc_fixed_transitive_l (ZF.models_kpi_l Z) trV contains hx (canonical ((read x y).mp yx))
    exact eq.symm ▸ yx
  have fixedCut : Rd_entry_d ρ ρ k := by
    obtain ⟨y, _, yρ⟩ := bij.2 ρ cut
    have eq := mc_fixed_subset_l (ZF.models_kpi_l Z) trV contains
      (rank.ordinal_subset_l Z stage.transitive vMem) (canonical ((read ρ y).mp yρ))
    exact eq.symm ▸ yρ
  have ωV := rank.subset_mem_l stage.transitive vMem crit stage.omega_mem stage.below
  obtain ⟨LK, source⟩ := tagged.pull_l Z trK (map.1.1.input_mem_of_pairMember (fixed ω ωV))
    model taggedModel map (map.1.1.input_mem_of_pairMember (fixed κ crit)) ordCrit stage.below
  have low : Ea_agree_d ω κ V K := by
    intro n D A hn space subA
    refine ⟨fun hA => map.1.1.input_mem_of_pairMember (fixed A hA), ?_⟩
    intro hA
    have dLow := rank.relations_mem_l stage.transitive vMem limit ωV crit (stage.space_mem_l Z hn space)
      (fun g hg p hp => by
        obtain_dep ⟨i, hi, x, hx, pair⟩ := ((space g).mp hg).1 p hp
        exact ⟨i, stage.omega.transitive (ZF.modelsKP Z) n hn i hi, x, hx, pair⟩)
    have fixedA := map.fixed_subset_l Z stage.omega trK tagged.transitive model taggedModel
      (fixed D dLow) (fun x hx => fixed x (trV D dLow x hx)) hA subA
    exact (stage.rank_agree_l Z vMem rank limit crit n D A hn space subA).mpr
      (within A (map.1.1.output_mem_of_pairMember fixedA))
  refine ⟨K, f, k, b, RK, LK, collapse, bij, model, map, source, fixedCut, fixed, low, ?_⟩
  intro n D A hn space subA
  exact ((stage.rank_agree_l Z vMem rank limit crit n D A hn space subA).symm).trans (low n D A hn space subA)

/-- 原嵌入的值域包含于同一壳时，在实际的坍塌载体上构造图 15 的左侧源映射。 -/
theoremₛ it_intermediary_hull_copy_source_l
    {ω κ₀ κ L₀ L L' X R a N RN U RU H RH c d α ρ V₀ V π σ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ₀ L₀ X R)
    (stage : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L N RN) (tagged : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L' U RU)
    (taggedModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c U RU) (sub : Ssub_d (kp_pair_l (ZF.modelsKP Z)) c d U RU H RH) (elem : Selem_d (kp_pair_l (ZF.modelsKP Z)) ω c d)
    (within : M.MemberSubset U N) (vMem : M.mem V N) (rank : Vr_d N ρ V)
    (limit : M.IsLimitOrdinal ρ) (crit : M.mem κ V) (ordCrit : M.IsOrdinal κ)
    (contains : M.MemberSubset V H) (cut : M.mem ρ H)
    (left : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a c X U π) (range : ∀ x y, Rd_entry_d x y π → M.mem y H)
    (vMem₀ : M.mem V₀ X) (rank₀ : Vr_d X α V₀) (limit₀ : M.IsLimitOrdinal α) (crit₀ : M.mem κ₀ V₀)
    (below : ∀ x y, M.mem x V₀ → Rd_entry_d x y π → M.mem y V)
    (agreement : ∀ x y, M.mem x V₀ → Rd_entry_d x y π → Rd_entry_d x y σ) :
    ∃ K f k b RK LK φ, Mc_iso_d H K f ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) b K RK ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b c K U k ∧
      Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ LK K RK ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a b X K φ ∧ It_comp_d φ k π ∧
      Rd_entry_d ρ ρ k ∧ (∀ x, M.mem x V → Rd_entry_d x x k) ∧
      Ea_agree_d ω κ V K ∧ Ea_agree_d ω κ N K ∧ Ea_maps_d ω κ₀ X φ σ := by
  obtain_dep ⟨K, f, k, b, RK, LK, collapse, bij, model, map, hull, fixedCut, fixed, low, agree⟩ :=
    it_intermediary_hull_collapse_l Z stage tagged taggedModel sub elem within vMem rank limit crit ordCrit contains cut
  have covered x y (xy : Rd_entry_d x y π) : ∃ v, Rd_entry_d v y k :=
    (bij.2 y (range x y xy)).imp fun _ h => h.2
  obtain_dep ⟨φ, factor, _, composition, tests⟩ := it_intermediary_hull_source_l Z source left map
    covered vMem₀ rank₀ limit₀ crit₀ (fun x y hx xy => fixed y (below x y hx xy)) agreement
  exact ⟨K, f, k, b, RK, LK, φ, collapse, model, map, hull, factor, composition, fixedCut, fixed, low, agree, tests⟩

end YesMetaZFC.SetTheory.LargeCardinal
