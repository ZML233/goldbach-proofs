import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinStageCriticalPoint
import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.InternalJensenPrefixSize
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.PureFormulaMeasurableHeight
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity

/-! # Devlin V.4.7(iii) 中原商的有界代表 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

include ZC in
private theoremₛ devlin_stage_cut_representative_l {γ X v g a : M.Domain}
    (oγ : M.IsOrdinal γ) (ov : M.IsOrdinal v) (av : M.mem a v)
    (cg : L_d g) (gfn : Fn0_d γ X g) :
    ∃ h, L_d h ∧ Fn0_d γ v h ∧
      ∀ i y, M.mem y v → Rd_entry_d i y g → Rd_entry_d i y h := by
  classical
  let d : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨γ, l_ordinal_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) oγ⟩
  let b : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨v, l_ordinal_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) ov⟩
  let r : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨a, l_ordinal_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) (ov.mem av)⟩
  let F : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨g, cg⟩
  have native : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Models ZF := (l_model_zf_l (ZFC.models_zf_l ZC))
  have fn := fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) gfn
  have entry := sharp_l_entry_iff_l (ZFC.models_zf_l ZC)
  obtainₛ H, hFn, read := ⟪i ∈ d ↦ y ∈ b |
    (y ∈ b ∧ rd_entry0_sat_l(i, y, F)) ∨ (y = r ∧ ¬ ∃ s ∈ b, rd_entry0_sat_l(i, s, F))⟫ using (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC))))
  case total =>
    intro i _
    by_cases h : ∃ y, ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).mem y b ∧ Rd_entry_d i y F
    · obtain ⟨y, yb, edge⟩ := h
      exact ⟨y, Or.inl ⟨yb, edge⟩⟩
    · exact ⟨r, Or.inr ⟨rfl, h⟩⟩
  case unique =>
    intro i _ y z hy hz
    rcases hy with ⟨yb, hy⟩ | ⟨yr, hy⟩
    · rcases hz with ⟨_, hz⟩ | ⟨_, hz⟩
      · exact Subtype.ext (fn.1.2 i.val y.val z.val ((entry i y F).mp hy) ((entry i z F).mp hz))
      · exact (hz ⟨y, yb, hy⟩).elim
    · rcases hz with ⟨zb, hz⟩ | ⟨zr, _⟩
      · exact (hy ⟨z, zb, hz⟩).elim
      · exact yr.trans zr.symm
  case bound =>
    intro i y _ hy
    exact hy.elim And.left (fun ⟨yr, _⟩ => yr.symm ▸ av)
  let image : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain → M.Domain := Subtype.val
  have fnH := KP.kp_function_from_to_image_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC))) (ZF.modelsKP (ZFC.models_zf_l ZC)) image (sharp_l_val_inj_l (ZFC.models_zf_l ZC)) (sharp_l_val_full_l (ZFC.models_zf_l ZC)) hFn
  refine ⟨H.val, H.property, fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) fnH, fun i y hy edge => ?_⟩
  let i₀ : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨i, l_ordinal_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) (oγ.mem (fn.input_mem_of_pairMember edge))⟩
  let y₀ : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨y, l_ordinal_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) (ov.mem hy)⟩
  exact (entry i₀ y₀ H).mp ((read i₀ y₀).mpr
    ⟨fn.input_mem_of_pairMember edge, Or.inl ⟨hy, (entry i₀ y₀ F).mpr edge⟩⟩)

/-- 原常值像的每个成员都有值域落在原序数中的可构造代表。返回的仍是原投影和原坍塌的边。 -/
theoremₛ sharp_devlin_stage_bounded_rep_l {γ X P U R c G q C T Y f v y : M.Domain}
    (oγ : M.IsOrdinal γ) (ov : M.IsOrdinal v) (nonempty : ∃ a, M.mem a v)
    (ultra : Rel_ultra_d γ P U) (trX : M.TransitiveSet X) (vX : M.mem v X)
    {cX : M.Domain} (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cX X R)
    (family : ∀ g, M.mem g G ↔ L_d g ∧ Fn0_d γ X g)
    (power : Rp_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ X U R c G q C T) (iso : Wc_iso_d C T Y f)
    {h s : M.Domain} (hG : M.mem h G) (constant : Rs_const_d γ v h)
    (hs : Rd_entry_d h s q) (sy : Rd_entry_d s y f) :
    ∀ a, M.mem a y → ∃ g t, L_d g ∧ Fn0_d γ v g ∧ Rd_entry_d g t q ∧ Rd_entry_d t a f := by
  intro a ay
  obtain ⟨zero, zeroV⟩ := nonempty
  obtain_dep ⟨t, tC, ta⟩ := iso.onto a (iso.transitive y (iso.function.bound_l sy).2 a ay)
  obtain_dep ⟨g, gt⟩ := (power.map.range t).mp tC
  have gG := power.map.projection.input_mem_of_pairMember gt
  have hf := fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (power.map.functions h hG)
  obtain_dep ⟨D, DU, rel⟩ := (sharp_devlin_stage_rep_member_l ZC power iso gt hs ta sy).mp ay
  obtain_dep ⟨g', cg', fn', agree⟩ := devlin_stage_cut_representative_l ZC oγ ov zeroV
    ((family g).mp gG).1 (power.map.functions g gG)
  have g'G := (family g').mpr ⟨cg', fn'.mono_target_l (trX v vX)⟩
  obtain_dep ⟨t', _, gt'⟩ := power.map.projection.2.2 g' g'G
  have eqRep : Rp_eq_d X U g g' := by
    refine ⟨D, DU, fun i hi => ?_⟩
    obtain_dep ⟨x, xX, z, _, ix, iz, xz⟩ := rel i hi
    have eq := hf.1.2 i z v iz (constant i (ultra.base.bounds D DU i hi))
    have xv := eq ▸ ((src.2 x z).mp xz).2.2
    exact ⟨x, xX, ix, agree i x xv ix⟩
  have eq := (rp_kernel_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC).1 ultra.base power.map gt gt').mpr eqRep
  exact ⟨g', t, cg', fn', eq.symm ▸ gt', ta⟩

/-- 极限基数下的固定值域可构造代表全部落在较低的实际正则 Jensen 层。 -/
theoremₛ sharp_devlin_stage_bounded_pool_l {ω θ γ v P : M.Domain}
    (hw : M.IsOmega ω) (limit : M.IsLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ)
    (wθ : M.mem ω θ) (γθ : M.mem γ θ) (vθ : M.mem v θ)
    (power : ∀ s, M.mem s P ↔ L_d s ∧ M.MemberSubset s γ) :
    ∃ σ H, M.mem σ θ ∧ J_d σ H ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) H σ ∧
      ∀ g, L_d g → Fn0_d γ v g → M.mem g H := by
  obtain_dep ⟨ν, νθ, inf, smallγ, smallv⟩ := ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) limit.1.1 wθ γθ vθ
  obtain ⟨σ, hartogs⟩ := ZF.exists_hartogsNumber (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ν
  obtain ⟨τ, τθ, cardτ, ντ⟩ := limit.2 ν νθ
  have σθ : M.mem σ θ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) hartogs.1 cardτ.1 with eq | lt | gt
    · exact eq.symm ▸ τθ
    · exact limit.1.1.transitive τ τθ σ lt
    · exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) cardτ ντ ((hartogs.2 τ cardτ.1).mp gt)).elim
  have reg := ZFC.hartogs_regular_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ZC hw inf hartogs
  have wσ := (hartogs.2 ω (hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC)))).mpr inf.2
  have γσ := (hartogs.2 γ (limit.1.1.mem γθ)).mpr smallγ
  have vσ := (hartogs.2 v (limit.1.1.mem vθ)).mpr smallv
  obtain ⟨H, layer⟩ := jh_value_exists_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) σ
  have height := jh_uncountable_cardinal_height_l ZC hw reg.isCardinal wσ layer
  have γH := ((height γ).mp γσ).1
  have vH := ((height v).mp vσ).1
  obtain_dep ⟨b, R, model⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) ⟨γ, γH⟩
  obtain ⟨_, all, _, _⟩ := sharp_devlin_stage_power_source_l ZC hw ⟨hartogs.1, layer⟩ reg wσ γH model power
  have infσ : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω σ :=
    ⟨reg.isCardinal, ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (hartogs.1.transitive ω wσ)⟩
  have same : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) σ σ := ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (fun _ h => h)
  exact ⟨σ, H, σθ, ⟨hartogs.1, layer⟩, jh_cardinal_bound_l ZC hw infσ hartogs.1 same layer,
    fun g cg fn => all g cg (fn.mono_target_l (jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) layer v vH))⟩

end YesMetaZFC.SetTheory.InnerModel
