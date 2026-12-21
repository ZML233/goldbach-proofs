import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawRankSource

/-! # 强性在实际传递截段中的秩见证

Stacking mice §0 在临界点处的初段内读取强性，在整个阶段读取 Woodin 性。
这里使用纯隶属语言中的有界秩强性见证：在任意指定的源高度之上，存在
带实际初等图和指定临界点的传递秩源强嵌入。所覆盖的层由同一模型的
累积层公式计算。Jensen 序列的强性判据与这个秩见证条件的对应另需证明。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 内部集合图见证。覆盖界是 η，源高度严格超过 θ。 -/
set_predicate Nd_bounded_rank_strength_d / nd_bounded_rank_strength_m (μ η θ) in M using I :=
  ⟪∃ ω δ X e N j W k, shd_omega(ω) ∧ μ ∈ δ ∧ η ∈ δ ∧ θ ∈ δ ∧
    v_sat_l(δ, X) ∧ v_sat_l(η, W) ∧ (∀ x, ¬ (x ∈ e)) ∧
    Formula.satisfies_isTransitive_iff(N) ∧ δ ⊆ N ∧ W ⊆ N ∧
    spred_emb_sat_l(ω, X, e, N, e, j) ∧ wd_crit_sat_l(X, j, μ, k) ∧ η ∈ k⟫

/-- 这个秩见证条件在模型的全部序数上量化两个界。 -/
set_predicate Nd_rank_strong_d / nd_rank_strong_m (μ) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(μ) ∧
    ∀ η θ, Formula.satisfies_isOrdinal_iff(η) → Formula.satisfies_isOrdinal_iff(θ) →
      Nd_bounded_rank_strength_d(μ, η, θ)⟫

/-- 把秩见证条件用于指定的两个内部序数界。 -/
theoremₛ Nd_rank_strong_d.bounded_l {μ η θ}
    (h : Nd_rank_strong_d I μ) (hη : M.IsOrdinal η) (hθ : M.IsOrdinal θ) :
    Nd_bounded_rank_strength_d I μ η θ :=
  h.2 η θ hη hθ

/-- 同一张实际图的空谓词展开构成一个内部强性见证。 -/
theoremₛ nd_bounded_rank_strength_of_map_l (Z : M.Models ZF)
    {ω μ η θ δ X c R N d S W j k}
    (hω : M.IsOmega ω) (hμ : M.mem μ δ) (hη : M.mem η δ) (hθ : M.mem θ δ)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ X)
    (low : V_d (kp_pair_l (ZF.modelsKP Z)) η W)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X N j)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k)
    (tn : M.TransitiveSet N) (cover : M.MemberSubset W N) (above : M.mem η k) :
    Nd_bounded_rank_strength_d (kp_pair_l (ZF.modelsKP Z)) μ η θ := by
  let J := kp_pair_l (ZF.modelsKP Z)
  obtainₛ e, empty := ⟪∅[M]⟫
  have hmap : Spred_emb_d J ω X e N e j :=
    ⟨c, R, d, S, mx.empty_pred_l J empty, mn.empty_pred_l J empty, map⟩
  have ordinals : M.MemberSubset δ N := fun β βδ =>
    map.ordinal_mem_l Z hω (v_transitive_l J rank) tn mx mn
      (ZF.v_ordinal_mem_l J Z rank βδ) ((v_ordinal_l J rank).mem βδ)
  exact ⟨ω, δ, X, e, N, j, W, k, hω, hμ, hη, hθ, rank, low, empty,
    tn, ordinals, cover, hmap, critical, above⟩

section
variable (C : M.Models ZFC)

/-- 从同一张原超幂图读取临界点、支撑秩层及给定覆盖界的内部见证。 -/
theoremₛ It_ultra_d.nd_bounded_rank_strength_l {ω μ η θ δ K L X R F c d N S j W k}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω μ K X R)
    (family : Em_source_d ω μ L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω μ L X F)
    (atoms : Ea_atoms_d ω μ L F) (normal : En_source_d ω μ L X F)
    (principal : Ep_positive_d ω μ X F)
    (hμ : M.IsOrdinal μ) (hL : M.IsOrdinal L) (hμL : M.mem μ L)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c X R) (mn : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d N S)
    (ultra : It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω μ L F c d j)
    (image : Rd_entry_d μ k j)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ X) (height : M.IsLimitOrdinal δ)
    (card : Sc_inaccessible_d ω X L) (strength : Ex_strength_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω μ L X F)
    (low : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) η W)
    (hμδ : M.mem μ δ) (hηδ : M.mem η δ) (hθδ : M.mem θ δ)
    (hηL : M.mem η L) : Nd_bounded_rank_strength_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) μ η θ := by
  have critical := It_ultra_d.critical_source_l (ZFC.models_zf_l C) source family coherent atoms normal hμ hL
    principal hμL mx mn ultra image
  have support := It_ultra_d.support_l (ZFC.models_zf_l C) source family coherent atoms normal hμ hL mx mn ultra image
  obtain_dep ⟨U, _, _, rankU, _, _, _, uN, _, _, _⟩ :=
    It_ultra_d.strength_rank_l C source rank height family mx mn card strength hμ image support ultra
  have tn := ultra.transitive_l (ZFC.models_zf_l C) mn.1
  have wN := tn U uN W (ZF.v_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) low rankU hηL)
  exact nd_bounded_rank_strength_of_map_l (ZFC.models_zf_l C) source.omega hμδ hηδ hθδ rank low mx mn
    (ultra.elementary_l (ZFC.models_zf_l C) mx.1 mn.1) critical tn (tn W wN) (support η hηL)

end

end YesMetaZFC.SetTheory.LargeCardinal
