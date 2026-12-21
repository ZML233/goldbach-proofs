import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.DefJensenOrdinalBound
import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.DevlinCondensationHeight
import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.DevlinDefStageMeasure
import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.DevlinStageUltrapowerWellFounded

/-! # Devlin V.4.6 的原 Def 源与 Jensen 凝聚

小壳凝聚给出的 Jensen 高度严格低于原 Def 索引。有界历史把
同一个坍塌纳入原 Def 源，所得下降列可在原种子处求值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- Jensen 壳的内部容量控制其高度，原极限 Def 层实际包含该壳。
    用于容许幂集、短序列和下降列的同一类凝聚载体。 -/
theoremₛ sharp_devlin_def_small_jensen_subset_l
    {ω ν α A E β H : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν)
    (lim : M.IsLimitOrdinal α) (thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α ν)
    (empty : ∀ x, ¬ M.mem x E)
    (source : Jpdef_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) lp_set_membership_schema (lp_set_membership_env_l E) ω α A)
    (level : J_d β H) (bound : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) β ν) :
    M.MemberSubset H A := by
  obtain_dep ⟨δ, prod, _, below, _⟩ := sharp_devlin_jensen_height_below_l (ZFC.models_zf_l ZC) hw inf lim.1 thin level bound
  have hA := jpdef_jensen_below_limit_l (ZFC.models_zf_l ZC) hw empty lim source level prod below
  exact jpdef_value_trans_induction_l (ZFC.models_zf_l ZC) lp_set_membership_schema (lp_set_membership_env_l E) hw source H hA

/-- 保留原 Def 源上的超滤与原函数商。由有界历史取得凝聚壳的实际包含关系后，
    同一个坍塌逆图把降列搬到原嵌入的种子求值域。 -/
theoremₛ sharp_devlin_def_stage_ultrapower_l
    {ω ν α A B E cA RA cB RB j γ γ' height V : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν)
    (lim : M.IsLimitOrdinal α) (thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α ν)
    (og : M.IsOrdinal γ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ν)
    (empty : ∀ x, ¬ M.mem x E)
    (source : Jpdef_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) lp_set_membership_schema (lp_set_membership_env_l E) ω α A)
    (trB : M.TransitiveSet B) (srcA : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cA A RA) (srcB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cB B RB)
    (elem : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω cA cB A B j) (row : Rd_entry_d γ γ' j) (seed : M.mem γ γ')
    (stage : J_d height V) (γV : M.mem γ V) :
    ∃ P U c R G d q C T,
      Source_d A γ P ∧ (∀ s, M.mem s P ↔ L_d s ∧ M.MemberSubset s γ) ∧
      Ed_filter_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) j γ γ U ∧ Rel_ultra_d γ P U ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c V R ∧
      (∀ f, M.mem f G ↔ M.mem f V ∧ Fn0_d γ V f) ∧
      Rp_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ V U R d G q C T ∧ Wf_rel_d C T := by
  have trA := jpdef_value_trans_induction_l (ZFC.models_zf_l ZC) lp_set_membership_schema
    (lp_set_membership_env_l E) hw source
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
      sharp_devlin_constructible_subset_condensation_l ZC hw inf og small ls sub
    exact fits β H layer bound s sH
  have emb : Spred_emb_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω A E B E j :=
    ⟨cA, RA, cB, RB, srcA.empty_pred_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) empty, srcB.empty_pred_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) empty, elem⟩
  obtain_dep ⟨P, U, field, exactP, trace, ultra, _, _⟩ :=
    sharp_devlin_def_stage_measure_l (ZFC.models_zf_l ZC) hw lim empty source trB srcA srcB elem row seed covers
  obtain_dep ⟨c, R, hm, spec⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) ⟨γ, γV⟩
  have src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c V R := ⟨hm, spec⟩
  obtain_dep ⟨f, fV, fn⟩ :=
    FilterZF.source_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (jh_value_closed_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage.1 stage.2) γV
  obtain_dep ⟨G, d, q, C, T, family, power⟩ := rp_family_model_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) ultra.base fV fn R
  have wf := sharp_devlin_source_ultrapower_wf_l ZC hw inf og small trA trB emb row seed
    constructible covers field trace ultra fits stage γV src (fun g hg => ((family g).mp hg).1) power
  exact ⟨P, U, c, R, G, d, q, C, T, field, exactP, trace, ultra, src, family, power, wf⟩

end YesMetaZFC.SetTheory.InnerModel
