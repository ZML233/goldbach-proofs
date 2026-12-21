import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.DevlinStageConverse
import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.DevlinDefStageCriticalPoint

/-! # Devlin V.4.3 对原极限 Def 层的实数构造 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 从给定极限 Def 层的原嵌入取得 V.4.2 的实际不可分辨元和纯公式实数。
    超滤由原种子决定。限制自嵌入的每一条边都读回原函数商的常值代表。 -/
theoremₛ sharp_devlin_def_stage_converse_l
    {ω ν α A B E cA RA cB RB j γ γ' : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν)
    (lim : M.IsLimitOrdinal α) (thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α ν)
    (og : M.IsOrdinal γ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ν)
    (empty : ∀ x, ¬ M.mem x E)
    (source : Jpdef_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) lp_set_membership_schema (lp_set_membership_env_l E) ω α A)
    (trB : M.TransitiveSet B) (srcA : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cA A RA) (srcB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cB B RB)
    (elem : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω cA cB A B j) (row : Rd_entry_d γ γ' j) (seed : M.mem γ γ')
    (fixed : ∀ i, M.mem i γ → Rd_entry_d i i j) :
    ∃ θ κ Λ C X P U c R G d q Q T a Y f b S π r γ₁,
      M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ ω ∧ Sharp_gamma_type_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ θ κ ∧ M.IsCardinalSuccessor (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) Λ κ ∧
      Jh_value_d κ C ∧ Jh_value_d Λ X ∧ Source_d A γ P ∧
      (∀ s, M.mem s P ↔ L_d s ∧ M.MemberSubset s γ) ∧ Ed_filter_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) j γ γ U ∧ Rel_ultra_d γ P U ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R ∧ Rp_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ X U R d G q Q T ∧ Wf_rel_d Q T ∧ Wc_iso_d Q T Y f ∧
      J_d a Y ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b Y S ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c b X Y π ∧
      (∀ x y, Rd_entry_d x y π ↔ M.mem x X ∧
        ∃ g t, M.mem g G ∧ Rs_const_d γ x g ∧ Rd_entry_d g t q ∧ Rd_entry_d t y f) ∧
      Rd_entry_d C C π ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) r C C ∧
      (∀ x y, Rd_entry_d x y r ↔ M.mem x C ∧ Rd_entry_d x y π) ∧
      ∃ hn : Nonempty {x // M.mem x C}, ∃ δ : (rt_model_l C hn).Domain,
        ∃ e : (rt_model_l C hn).Domain → (rt_model_l C hn).Domain,
          δ.val = γ ∧ Pe_d e ∧ (∀ x, Rd_entry_d x.val (e x).val r) ∧
          (e δ).val = γ₁ ∧ M.mem γ γ₁ ∧
          (∀ x : (rt_model_l C hn).Domain, M.mem x.val γ → e x = x) ∧
          (∀ x : (rt_model_l C hn).Domain, M.mem x.val κ → Sharp_gamma_zero_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ x.val → e x = x) ∧
          ∃ c₀ R₀ z E H D, Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c₀ C R₀ ∧ M.mem z C ∧ (∀ x, ¬ M.mem x z) ∧
            M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ ∧
            ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) H ω ∧ M.MemberSubset H C ∧
            Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c₀ C z z H ∧ Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω C R₀ H D ∧
            SharpTailMoves_d (fun x : (rt_model_l C hn).Domain => M.mem x.val H) := by
  have carries := sharp_devlin_power_converse_l ZC hw standard og (fun P U =>
    Source_d A γ P ∧ (∀ s, M.mem s P ↔ L_d s ∧ M.MemberSubset s γ) ∧
      Ed_filter_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) j γ γ U ∧ Rel_ultra_d γ P U) (by
    intro height X stage reg wHeight γX
    obtain_dep ⟨P, U, c, R, G, d, q, Q, T, a, Y, f, b, S, π, γ₁,
      field, allowed, trace, ultra, src, _, power, wf, _, iso, layer, dst, map, graph,
      lower, γγ₁, moved, zero⟩ := sharp_devlin_def_stage_original_motion_l ZC hw inf lim thin og small
        empty source trB srcA srcB elem row seed fixed stage reg wHeight γX
    exact ⟨P, U, c, R, G, d, q, Q, T, a, Y, f, b, S, π, γ₁, ⟨field, allowed, trace, ultra⟩,
      src, power, wf, iso, layer, dst, map, graph, lower, γγ₁, moved, zero⟩)
  obtain_dep ⟨θ, κ, Λ, C, X, P, U, c, R, G, d, q, Q, T, a, Y, f, b, S, π, r, γ₁,
    first, typed, succ, layer, stage, ⟨field, allowed, trace, ultra⟩, src, power, wf, iso,
    layerY, dst, map, original, fixedLayer, fn, read, result⟩ := carries
  exact ⟨θ, κ, Λ, C, X, P, U, c, R, G, d, q, Q, T, a, Y, f, b, S, π, r, γ₁,
    first, typed, succ, layer, stage, field, allowed, trace, ultra, src, power, wf, iso,
    layerY, dst, map, original, fixedLayer, fn, read, result⟩

end YesMetaZFC.SetTheory.InnerModel
