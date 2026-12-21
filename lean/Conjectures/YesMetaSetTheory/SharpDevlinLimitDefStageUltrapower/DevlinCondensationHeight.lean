import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.DevlinSmallCondensation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Card.Arithmetic.Equinumerosity

/-! # 原 Def 源所需的 Jensen 坍塌高度界 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 由实际的积双射取得坍塌层的序数高度界。-/
theoremₛ sharp_devlin_jensen_height_below_l {ω ν α b B : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω ν)
    (oα : M.IsOrdinal α) (thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) α ν)
    (layer : J_d b B) (bound : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) b ν) :
    ∃ δ, M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) δ ω b ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) δ ν ∧
      M.mem δ α ∧ Ra_height_d δ B := by
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  obtain ⟨δ, mul, _⟩ := ZF.ordinalMultiplication_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) ω layer.1
  obtain ⟨D, hD⟩ := ZF.exists_cartesianProduct Z (kp_pair_l (ZF.modelsKP Z)) ω b
  have smallD := ZF.infinite_product_l (kp_pair_l (ZF.modelsKP Z)) Z hw inf inf.2 bound hD
  have eq := ZF.equinumerous_cartesianProduct_ordinalMultiplication Z (kp_pair_l (ZF.modelsKP Z)) ow layer.1 hD mul
  obtain ⟨f, hf⟩ := eq.symm Z (kp_pair_l (ZF.modelsKP Z))
  obtain ⟨g, hg⟩ := smallD
  have smallδ : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) δ ν := ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) hf.1 hg
  have oδ := ZF.ordinalMultiplication_isOrdinal Z (kp_pair_l (ZF.modelsKP Z)) ow layer.1 mul
  obtain ⟨E, empty, _⟩ := hw.1.1
  obtain ⟨C, hC⟩ := ja_value_exists_l (ZF.models_kpi_l Z) E b
  have same := jh_value_unique_l (ZF.models_kpi_l Z) (ja_empty_l (ZF.models_kpi_l Z) empty hC) layer.2
  exact ⟨δ, mul, smallδ, sharp_devlin_ordinal_below_l Z oα oδ thin smallδ,
    same ▸ ja_height_l Z hw layer.1 mul hC⟩

variable (ZC : M.Models ZFC)

/-- 可构造临界点子集保持原集合，并属于严格低于原 Def 索引的 Jensen 坍塌层。 -/
theoremₛ sharp_devlin_constructible_subset_below_height_l
    {ω ν α γ x : M.Domain} (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν)
    (oα : M.IsOrdinal α) (thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α ν)
    (oγ : M.IsOrdinal γ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ν)
    (cx : L_d x) (sub : M.MemberSubset x γ) :
    ∃ b B δ, J_d b B ∧ M.mem x B ∧ M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) δ ω b ∧
      M.mem δ α ∧ Ra_height_d δ B := by
  obtain_dep ⟨b, B, layer, bound, xB⟩ :=
    sharp_devlin_constructible_subset_condensation_l ZC hw inf oγ small cx sub
  obtain_dep ⟨δ, mul, _, below, height⟩ :=
    sharp_devlin_jensen_height_below_l (ZFC.models_zf_l ZC) hw inf oα thin layer bound
  exact ⟨b, B, δ, layer, xB, mul, below, height⟩

end YesMetaZFC.SetTheory.InnerModel
