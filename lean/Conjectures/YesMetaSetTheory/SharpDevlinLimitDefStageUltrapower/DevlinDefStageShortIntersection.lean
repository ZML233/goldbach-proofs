import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.DevlinDefStageWellFounded
import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.DevlinStageSmallFiber

/-! # 原 Def 图产生的短交及大纤维

小凝聚壳固定原短序列的函数图，有界 Jensen 历史将该图放回原 Def
层。原测度的同一个种子读取短交及临界点以下的大纤维。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- V.4.4(v) 在原 Def 源给出的相对超滤上成立。短图的函数值
    和原图为同一集合，交仍取在原临界点上。 -/
theoremₛ sharp_devlin_def_stage_short_intersection_l
    {ω ν α A B E cA RA cB RB j γ γ' P U μ f : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν)
    (lim : M.IsLimitOrdinal α) (thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α ν)
    (oγ : M.IsOrdinal γ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ν)
    (empty : ∀ x, ¬ M.mem x E)
    (source : Jpdef_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) lp_set_membership_schema (lp_set_membership_env_l E) ω α A)
    (trB : M.TransitiveSet B) (srcA : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cA A RA) (srcB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cB B RB)
    (elem : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω cA cB A B j) (row : Rd_entry_d γ γ' j) (seed : M.mem γ γ')
    (trace : Ed_filter_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) j γ γ U) (ultra : Rel_ultra_d γ P U)
    (fixed : ∀ i, M.mem i γ → Rd_entry_d i i j)
    (low : M.mem μ γ) (cf : L_d f) (fn : Fn0_d μ U f) :
    ∃ H, L_d H ∧ M.mem H U ∧
      ∀ x, M.mem x H ↔ M.mem x γ ∧ ∀ i s, Rd_entry_d i s f → M.mem x s := by
  have trA := jpdef_value_trans_induction_l (ZFC.models_zf_l ZC) lp_set_membership_schema
    (lp_set_membership_env_l E) hw source
  have closed := jpdef_value_limit_rud_closed_l (ZFC.models_zf_l ZC) lp_set_membership_schema
    (lp_set_membership_env_l E) hw lim source
  have constructible (x : M.Domain) (hx : M.mem x A) : L_d x := by
    have h := jpdef_member_in_lp_zf_l (ZFC.models_zf_l ZC) lp_set_membership_schema (lp_set_membership_env_l E)
      hw lim.1 source hx
    obtain_dep ⟨i, H, oi, layer, xH⟩ := (lp_set_membership_iff_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) E x).mp h
    exact ⟨i, H, ⟨oi, ja_empty_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) empty layer⟩, xH⟩
  have fits (β H : M.Domain) (layer : J_d β H)
      (bound : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) β ν) : M.MemberSubset H A :=
    sharp_devlin_def_small_jensen_subset_l ZC hw inf lim thin empty source layer bound
  have covers (s : M.Domain) (ls : L_d s) (sub : M.MemberSubset s γ) : M.mem s A := by
    obtain_dep ⟨β, H, layer, bound, sH⟩ :=
      sharp_devlin_constructible_subset_condensation_l ZC hw inf oγ small ls sub
    exact fits β H layer bound s sH
  have emb : Spred_emb_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω A E B E j :=
    ⟨cA, RA, cB, RB, srcA.empty_pred_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) empty, srcB.empty_pred_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) empty, elem⟩
  exact sharp_devlin_source_short_intersection_l ZC hw inf oγ small trA trB closed emb row seed
    trace ultra constructible covers fits fixed low cf fn

/-- V.4.7(i) 的短纤维步骤使用原 Def 嵌入导出的超滤。用于计算纤维的
    函数是原可构造代表，短交、纤维和超幂同在原临界点上。 -/
theoremₛ sharp_devlin_def_stage_small_fiber_l
    {ω ν α A B E cA RA cB RB j γ γ' P U v g V : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν)
    (lim : M.IsLimitOrdinal α) (thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α ν)
    (oγ : M.IsOrdinal γ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ν)
    (empty : ∀ x, ¬ M.mem x E)
    (source : Jpdef_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) lp_set_membership_schema (lp_set_membership_env_l E) ω α A)
    (trB : M.TransitiveSet B) (srcA : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cA A RA) (srcB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cB B RB)
    (elem : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω cA cB A B j) (row : Rd_entry_d γ γ' j) (seed : M.mem γ γ')
    (power : ∀ H, M.mem H P ↔ L_d H ∧ M.MemberSubset H γ)
    (trace : Ed_filter_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) j γ γ U) (ultra : Rel_ultra_d γ P U)
    (fixed : ∀ i, M.mem i γ → Rd_entry_d i i j) (vγ : M.mem v γ)
    (cg : L_d g) (large : M.mem V U)
    (values : ∀ x, M.mem x V → ∃ i, M.mem i v ∧ Rd_entry_d x i g) :
    ∃ i H, M.mem i v ∧ M.mem H U ∧ ∀ x, M.mem x H → Rd_entry_d x i g :=
  sharp_devlin_source_small_fiber_l ZC oγ vγ power ultra
    (fun _ cF fn => sharp_devlin_def_stage_short_intersection_l ZC hw inf lim thin oγ small
      empty source trB srcA srcB elem row seed trace ultra fixed vγ cF fn) cg large values

end YesMetaZFC.SetTheory.InnerModel
