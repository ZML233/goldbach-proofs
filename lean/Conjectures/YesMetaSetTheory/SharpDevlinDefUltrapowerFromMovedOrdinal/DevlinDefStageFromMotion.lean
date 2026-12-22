import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.DevlinDefStageConverse
import Conjectures.YesMetaSetTheory.SharpDevlinDefUltrapowerFromMovedOrdinal.DevlinDefStageLeastCritical

/-! # Devlin V.4.3 从给定小移动序数到原 Def 超幂 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 从任一小移动序数启动 V.4.3。原图的最小移动点决定超滤和函数商，
    该商的坍塌给出同一层的原限制自嵌入、不可分辨元及纯隶属公式实数。 -/
theoremₛ sharp_devlin_def_stage_converse_from_motion_l
    {ω α A B E cA RA cB RB j τ τ' κ₀ : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (lim : M.IsLimitOrdinal α) (empty : ∀ x, ¬ M.mem x E)
    (source : Jpdef_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) lp_set_membership_schema (lp_set_membership_env_l E) ω α A)
    (trB : M.TransitiveSet B) (srcA : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cA A RA) (srcB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cB B RB)
    (elem : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω cA cB A B j)
    (card : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ₀ α) (below : M.mem τ κ₀)
    (row : Rd_entry_d τ τ' j) (moved : τ' ≠ τ) :
    ∃ γ γ' ν θ κ Λ C X P U c R G d q Q T a Y f b S π r γ₁,
      M.IsOrdinal γ ∧ M.MemberSubset γ τ ∧ M.mem γ κ₀ ∧ M.mem ν κ₀ ∧
      M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ν ∧
      ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α ν ∧ Rd_entry_d γ γ' j ∧
      M.mem γ γ' ∧ (∀ i, M.mem i γ → Rd_entry_d i i j) ∧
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
  obtain_dep ⟨γ, γ', ν, oγ, γτ, γκ, νκ, inf, small, thin, criticalRow, upward, fixed⟩ :=
    sharp_devlin_def_stage_least_critical_l (ZFC.models_zf_l ZC) hw source trB srcA srcB elem card below row moved
  obtain_dep ⟨θ, κ, Λ, C, X, P, U, c, R, G, d, q, Q, T, a, Y, f, b, S, π, r, γ₁, construction⟩ :=
    sharp_devlin_def_stage_converse_l ZC hw standard inf lim thin oγ small empty source
      trB srcA srcB elem criticalRow upward fixed
  exact ⟨γ, γ', ν, θ, κ, Λ, C, X, P, U, c, R, G, d, q, Q, T, a, Y, f, b, S, π, r, γ₁,
    oγ, γτ, γκ, νκ, inf, small, thin, criticalRow, upward, fixed, construction⟩

end YesMetaZFC.SetTheory.InnerModel
