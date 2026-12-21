import Conjectures.YesMetaSetTheory.SharpMeasuredPureJensenTails.GeneratorCodeUniqueness
import Conjectures.YesMetaSetTheory.SharpMeasuredPureJensenTails.MeasuredJensenUnion
import Conjectures.YesMetaSetTheory.SharpMeasuredPureJensenTails.Nonconstructibility

/-! # 同一正规测度实数在任意高度以上的实际 Jensen 实现 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 给定高度以上的实际 Jensen 层读取同一测度实数。该层的生成元双射沿原项商
    的坍塌图取值，其极限初段基数界来自原项的支撑。对应 Devlin 第 V 章 2.11、3.2。 -/
theoremₛ Sharp_measurable_source_m.pure_jensen_tails_l {ω κ : M.Domain}
    (source : Sharp_measurable_source_m ZC ω κ) (wf : WellFounded M.mem)
    (height : ∀ x, M.mem x κ ↔ M.mem x source.X ∧ M.IsOrdinal x) :
    Sharp_pure_jensen_tails_d (ZFC.models_zf_l ZC) ω source.real := by
  intro γ ord
  obtain_dep ⟨a, above⟩ := sharp_measured_stage_cardinal_above_l source ord
  have hw := source.omega
  have inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a.val := ⟨a.property.1,
    ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (a.property.1.1.transitive ω a.property.2)⟩
  have lim := ZF.infiniteCardinal_isLimitOrdinal (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hw (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw) inf
  obtain_dep ⟨U, c, R, E, H, layer, smem, sub, point, ind, real, enum, normal, cover⟩ :=
    Sharp_measurable_source_m.generator_realization_at_cardinal_l ZC source wf a.property height
  have base : M.MemberSubset source.B U := fun x hx => (source.empty x hx).elim
  exact ⟨a.val, U, c, R, source.B, source.B, H, E, lim, above, layer, smem, sub, base, point,
    ind, real, enum, normal, sharp_em_prefix_cover_size_l (ZFC.models_zf_l ZC) hw lim.1 enum.1.1 cover⟩

end YesMetaZFC.SetTheory.InnerModel
