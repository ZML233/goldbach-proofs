import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinStageConverse
import Conjectures.YesMetaSetTheory.SharpDevlinStageCofinalEnumeration.DevlinCofinalCollapse

/-! # 原跨层嵌入的共尾 Jensen 实现 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 原嵌入产生 V.4.2 的 ω₁ 个可移动坐标，作为 V.2.16 最小层论证的首个见证。
    保留原超幂限制图，并返回最小层中被同一个凝聚图送入共尾实现的实际枚举。 -/
theoremₛ sharp_devlin_stage_converse_cofinal_l
    {ω ν α A B cA RA cB RB j γ γ' : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν) (og : M.IsOrdinal γ)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ν)
    (source : J_d α A) (thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α ν)
    (trB : M.TransitiveSet B) (srcA : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cA A RA) (srcB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cB B RB)
    (elem : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω cA cB A B j) (row : Rd_entry_d γ γ' j) (seed : M.mem γ γ')
    (fixed : ∀ i, M.mem i γ → Rd_entry_d i i j) :
    ∃ θ κ C π r H₀ E₀ a L H E b X β Y F δ V G,
      M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ ω ∧ Jh_value_d κ C ∧ Rd_entry_d C C π ∧
      (∀ x y, Rd_entry_d x y r ↔ M.mem x C ∧ Rd_entry_d x y π) ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E₀ θ H₀ ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E₀ θ ∧
      (∃ hn : Nonempty {x // M.mem x C},
        SharpTailMoves_d (fun x : (rt_model_l C hn).Domain => M.mem x.val H₀)) ∧
      M.IsLimitOrdinal a ∧ Jh_value_d a L ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ ∧
      (∃ ha : Nonempty {x // M.mem x L}, ∃ hb : M.mem b L,
        M.MemberSubset H L ∧ (∀ x, ¬ M.mem x b) ∧
        SharpTailMoves_d (fun x : (rt_model_l L ha).Domain => M.mem x.val H) ∧
        SharpOrdinalHull_d ha (⟨b, hb⟩ : (rt_model_l L ha).Domain) H X ∧
        SharpTermCofinal_d ha H) ∧
      SharpHullCofinal_d X H ∧ J_d β Y ∧ Mc_iso_d X Y F ∧ M.IsOrdinal δ ∧
      (∀ x, M.mem x δ ↔ M.mem x Y ∧ M.IsOrdinal x) ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G θ V ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G θ ∧
      (∀ i y, Rd_entry_d i y G ↔ ∃ x, Rd_entry_d i x E ∧ Rd_entry_d x y F) ∧
      M.IsCofinalSubset V δ := by
  have standard := (std_omega_acc_iff_l (ZF.modelsKP (ZFC.models_zf_l ZC)) hw).mp (wf.apply ω)
  obtain_dep ⟨θ, κ, _, C, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, π, r, _,
    first, typed, _, layer, _, _, _, _, _, _, _, _, _, _, CC, _, reads,
    hn, _, _, _, _, _, _, _, _,
    _, _, _, _, E₀, H₀,
    _, _, _, _, bij₀, inc₀, _, inside, _, _, moves⟩ :=
    sharp_devlin_stage_converse_l ZC hw standard inf og small source thin trB srcA srcB
      elem row seed fixed
  have ωω : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω := ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (fun _ h => h)
  have infinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω := ⟨ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw, ωω⟩
  have reg := ZFC.hartogs_regular_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ZC hw infinite first
  have oκ := (sharp_gamma_type_zero_of_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) typed).1.1.1
  obtain_dep ⟨a, L, H, E, b, X, β, Y, F, δ, V, G, limit, lev, ha, hb, sub, bij, inc, slide, empty,
    shell, hullCofinal, terms, stage, iso, ord, height, out, grow, graph, cofinal⟩ :=
    sharp_devlin_minimal_cofinal_collapse_l (ZFC.models_zf_l ZC) hw standard wf reg ⟨oκ, layer⟩ hn inside bij₀ inc₀ moves
  exact ⟨θ, κ, C, π, r, H₀, E₀, a, L, H, E, b, X, β, Y, F, δ, V, G,
    first, layer, CC, reads, bij₀, inc₀, ⟨hn, moves⟩, limit, lev, bij, inc,
    ⟨ha, hb, sub, empty, slide, shell, terms⟩,
    hullCofinal, stage, iso, ord, height, out, grow, graph, cofinal⟩

end YesMetaZFC.SetTheory.InnerModel
