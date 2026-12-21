import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.GeneratorCardinalLayer
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.GeneratorCodeTransport
import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.GeneratorEnumeration

/-! # 原测度实数经实际生成元枚举在同一 Jensen 层比较 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 伸展到给定不可数基数后，同一坍塌层读取原实数，并保留实际生成元图的双射。 -/
theoremₛ Sharp_measurable_source_m.generator_realization_at_cardinal_l {ω κ α : M.Domain}
    (source : Sharp_measurable_source_m ZC ω κ) (wf : WellFounded M.mem)
    (card : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω α)
    (height : ∀ x, M.mem x κ ↔ M.mem x source.X ∧ M.IsOrdinal x) :
    ∃ U c R E H, Jh_value_d α U ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c U R ∧ M.MemberSubset H U ∧ M.mem source.B U ∧
      Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c U source.B source.B H ∧ Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω U R H source.real ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E α H ∧ M.IsNormalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E α ∧ Sharp_em_prefix_cover_d (ZFC.models_zf_l ZC) ω α E := by
  have hw := source.omega
  have oa := card.1.1
  have infinite := oa.transitive ω card.2
  have lim := ZF.infiniteCardinal_isLimitOrdinal (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hw (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw)
    ⟨card.1, ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) infinite⟩
  obtain_dep ⟨qM, _, b, o, p, B₀, A, W, F, _, _, _, U, _, _, g,
    layer, base, abc, words, terms, _, _, values, _, nu, j, bij, mem, read, _⟩ :=
    Sharp_measurable_source_m.stretch_internal_collapse_l ZC source wf oa infinite
  have trU := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) layer.2
  obtain_dep ⟨E, H, enum, normal, range, sub, rows, prefixCover, heights⟩ :=
    Sharp_measurable_source_m.generator_enumeration_l ZC source qM j oa infinite height
      trU bij.2 mem base abc words terms values read
  obtain_dep ⟨δ, cofinal, cut⟩ := heights lim
  have sameLayer := sharp_em_jensen_layer_of_cardinal_enum_l ZC hw card layer enum.1.1
    normal range prefixCover cofinal cut
  obtain_dep ⟨c, R, smem, point, ind, real⟩ :=
    Sharp_measurable_source_m.generator_internal_code_l ZC source qM j wf oa infinite trU bij.2 mem
      enum.1.1 normal.1 range sub rows
  exact ⟨U, c, R, E, H, sameLayer, smem, sub, point, ind, real, enum, normal, prefixCover⟩

/-- 伸展到给定不可数基数后，原实数在实际坍塌层上保有内部纯码读回。 -/
theoremₛ Sharp_measurable_source_m.generator_code_at_cardinal_l {ω κ α : M.Domain}
    (source : Sharp_measurable_source_m ZC ω κ) (wf : WellFounded M.mem)
    (card : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω α)
    (height : ∀ x, M.mem x κ ↔ M.mem x source.X ∧ M.IsOrdinal x) :
    ∃ U c R E H, Jh_value_d α U ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c U R ∧ M.MemberSubset H U ∧ M.mem source.B U ∧
      Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c U source.B source.B H ∧ Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω U R H source.real ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E α H ∧ M.IsNormalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E α ∧ Sharp_em_prefix_cover_d (ZFC.models_zf_l ZC) ω α E := by
  obtain_dep ⟨U, c, R, E, H, layer, smem, sub, point, ind, real, enum, normal, prefixCover⟩ :=
    Sharp_measurable_source_m.generator_realization_at_cardinal_l ZC source wf card height
  exact ⟨U, c, R, E, H, layer, smem, sub, point, ind, real, enum.1.1, normal, prefixCover⟩

/-- 两个精确高度的正规测度源伸展到同一个不可数基数，并在该层实际比较原实数。 -/
theoremₛ sharp_measurable_pure_real_unique_l {ω κ₀ κ₁ α ell : M.Domain}
    (source₀ : Sharp_measurable_source_m ZC ω κ₀) (source₁ : Sharp_measurable_source_m ZC ω κ₁)
    (wf : WellFounded M.mem) (card : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω α)
    (alephω : M.IsAlephNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω ell) (below : M.MemberSubset ell α)
    (height₀ : ∀ x, M.mem x κ₀ ↔ M.mem x source₀.X ∧ M.IsOrdinal x)
    (height₁ : ∀ x, M.mem x κ₁ ↔ M.mem x source₁.X ∧ M.IsOrdinal x) : source₀.real = source₁.real := by
  obtain_dep ⟨U₀, c₀, R₀, E₀, H₀, layer₀, smem₀, sub₀, point₀, ind₀, real₀, fn₀, normal₀, prefix₀⟩ :=
    Sharp_measurable_source_m.generator_code_at_cardinal_l ZC source₀ wf card height₀
  obtain_dep ⟨U₁, c₁, R₁, E₁, H₁, layer₁, smem₁, sub₁, point₁, ind₁, real₁, fn₁, normal₁, prefix₁⟩ :=
    Sharp_measurable_source_m.generator_code_at_cardinal_l ZC source₁ wf card height₁
  exact sharp4L_pure_real_unique_of_em_prefix_cover_l (ZFC.models_zf_l ZC) source₀.omega alephω below layer₀ layer₁
    smem₀ smem₁ sub₀ sub₁ point₀ point₁ ind₀ ind₁ real₀ real₁ fn₀ fn₁ normal₀ normal₁ prefix₀ prefix₁

end YesMetaZFC.SetTheory.InnerModel
