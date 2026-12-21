import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.DevlinDefStageShortIntersection
import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.DevlinStageZeroType

/-! # Devlin V.4.5–4.7 的原 Def 超幂坍塌

从原 Def 图的一次取商得到坍塌和常值箭头。同一超滤上的短纤维、
尾段及零型有界代表读回这个箭头的实际移动和定点。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

private theoremₛ devlin_def_above_omega_l
    {ω ν α A B E cA RA cB RB j γ γ' : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν)
    (lim : M.IsLimitOrdinal α) (thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α ν)
    (oγ : M.IsOrdinal γ)
    (source : Jpdef_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) lp_set_membership_schema (lp_set_membership_env_l E) ω α A)
    (trB : M.TransitiveSet B) (srcA : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cA A RA) (srcB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cB B RB)
    (elem : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω cA cB A B j) (row : Rd_entry_d γ γ' j) (seed : M.mem γ γ') :
    M.mem ω γ := by
  have ow := hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC))
  have wα := sharp_devlin_ordinal_below_l (ZFC.models_zf_l ZC) lim.1 ow thin inf.2
  have wA := (jpdef_ordinal_height_zf_l (ZFC.models_zf_l ZC) lp_set_membership_schema
    (lp_set_membership_env_l E) hw lim.1 source ow).mpr wα
  have trA := jpdef_value_trans_induction_l (ZFC.models_zf_l ZC) lp_set_membership_schema
    (lp_set_membership_env_l E) hw source
  have moved (same : Rd_entry_d γ γ j) : False :=
    KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) γ ((elem.1.1.1.2 γ γ γ' same row).symm ▸ seed)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) ow oγ with eq | lt | gt
  · subst γ
    exact (moved (elem.omega_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw trA trB srcA srcB wA)).elim
  · exact lt
  · exact (moved (elem.natural_l (ZFC.models_zf_l ZC) hw trA trB srcA srcB wA γ gt)).elim

/-- 原 Def 图产生的超滤及一次函数商同时见证内部 Łoś、实际坍塌、
    临界点移动和所有零型点的固定。常值箭头逐条读取该商的投影和坍塌。 -/
theoremₛ sharp_devlin_def_stage_original_motion_l
    {ω ν α A B E cA RA cB RB j γ γ' height X : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν)
    (lim : M.IsLimitOrdinal α) (thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α ν)
    (oγ : M.IsOrdinal γ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ν)
    (empty : ∀ x, ¬ M.mem x E)
    (source : Jpdef_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) lp_set_membership_schema (lp_set_membership_env_l E) ω α A)
    (trB : M.TransitiveSet B) (srcA : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cA A RA) (srcB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cB B RB)
    (elem : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω cA cB A B j) (row : Rd_entry_d γ γ' j) (seed : M.mem γ γ')
    (fixed : ∀ i, M.mem i γ → Rd_entry_d i i j)
    (stage : J_d height X) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) height) (wHeight : M.mem ω height)
    (γX : M.mem γ X) :
    ∃ P U c R G d q C T a Y f b S π γ₁,
      Source_d A γ P ∧ (∀ s, M.mem s P ↔ L_d s ∧ M.MemberSubset s γ) ∧
      Ed_filter_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) j γ γ U ∧ Rel_ultra_d γ P U ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R ∧
      (∀ g, M.mem g G ↔ L_d g ∧ Fn0_d γ X g) ∧
      Rp_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ X U R d G q C T ∧ Wf_rel_d C T ∧
      (∀ t, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) t ω G → ∃ D e F,
        M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) D ω X ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) e ω C ∧ Rs_eval_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω γ X R q t e ∧
        Scode_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω F ∧ ∀ z, M.mem z F →
          (Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω d z e ↔ ∃ Q, M.mem Q U ∧ ∀ v, M.mem v Q →
            ∃ u, M.mem u D ∧ Pe_assign_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω γ X R t u v ∧ Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c z u)) ∧
      Wc_iso_d C T Y f ∧ J_d a Y ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b Y S ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c b X Y π ∧
      (∀ x y, Rd_entry_d x y π ↔ M.mem x X ∧
        ∃ g t, M.mem g G ∧ Rs_const_d γ x g ∧ Rd_entry_d g t q ∧ Rd_entry_d t y f) ∧
      (∀ v, M.mem v γ → Rd_entry_d v v π) ∧ Rd_entry_d γ γ₁ π ∧ M.mem γ γ₁ ∧
      ∀ θ, M.mem θ X → Sharp_gamma_zero_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ θ → Rd_entry_d θ θ π := by
  obtain_dep ⟨P, U, c, R, G, d, q, C, T, field, allowed, trace, ultra, src, raw, power, wf⟩ :=
    sharp_devlin_def_stage_ultrapower_l ZC hw inf lim thin oγ small empty source trB srcA srcB
      elem row seed stage γX
  obtain_dep ⟨a, Y, f, b, S, π, family, los, iso, layer, dst, map, graph⟩ :=
    sharp_devlin_power_collapse_l ZC hw stage reg wHeight γX src allowed ultra raw power wf
  have trA := jpdef_value_trans_induction_l (ZFC.models_zf_l ZC) lp_set_membership_schema
    (lp_set_membership_env_l E) hw source
  have trX := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage.2
  have wγ := devlin_def_above_omega_l ZC hw inf lim thin oγ source trB srcA srcB elem row seed
  have emb : Spred_emb_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω A E B E j :=
    ⟨cA, RA, cB, RB, srcA.empty_pred_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) empty, srcB.empty_pred_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) empty, elem⟩
  have covers s (ls : L_d s) (sub : M.MemberSubset s γ) : M.mem s A :=
    ((field s).mp ((allowed s).mpr ⟨ls, sub⟩)).1
  have fiber v g V (vγ : M.mem v γ) (cg : L_d g) (large : M.mem V U)
      (values : ∀ i, M.mem i V → ∃ x, M.mem x v ∧ Rd_entry_d i x g) :=
    sharp_devlin_def_stage_small_fiber_l ZC hw inf lim thin oγ small empty source trB srcA srcB
      elem row seed allowed trace ultra fixed vγ cg large values
  have tails x (xγ : M.mem x γ) :=
    sharp_devlin_source_tail_l ZC hw oγ trA trB emb row seed trace covers xγ (fixed x xγ)
  have lower := sharp_devlin_power_fixed_below_l ZC hw oγ ultra fiber γX trX src family
    power iso dst map graph
  obtain_dep ⟨γ₁, _, γγ₁⟩ := map.1.1.2.2 γ γX
  have moved := sharp_devlin_power_critical_move_l ZC hw oγ ultra tails trX src family
    power iso dst map graph lower γγ₁
  refine ⟨P, U, c, R, G, d, q, C, T, a, Y, f, b, S, π, γ₁, field, allowed, trace, ultra,
    src, family, power, wf, los, iso, layer, dst, map, graph, lower, γγ₁, moved, ?_⟩
  intro θ θX typed
  obtain_dep ⟨y, _, θy⟩ := map.1.1.2.2 θ θX
  exact sharp_devlin_stage_zero_type_fixed_l ZC hw wγ typed trX src allowed ultra family power
    iso dst map graph θy

end YesMetaZFC.SetTheory.InnerModel
