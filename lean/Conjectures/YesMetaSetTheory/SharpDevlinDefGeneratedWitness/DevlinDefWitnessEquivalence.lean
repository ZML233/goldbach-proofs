import Conjectures.YesMetaSetTheory.SharpDevlinDefGeneratedWitness.DevlinDefGeneratedWitness
import Conjectures.YesMetaSetTheory.SharpDevlinDefIndiscerniblesFullL.DevlinDefIndiscerniblesFullL

/-! # Devlin V.2.16 的三个命题 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 在原空谓词的 Def 层内，有一份实际不可数的序数不可分辨集。 -/
noncomputable def Devlin_def_uncountable_indiscernibles_d (ω α : M.Domain) : Prop :=
  ∃ A b H c R, (∀ x, ¬ M.mem x b) ∧
    Jpdef_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) lp_set_membership_schema (lp_set_membership_env_l b) ω α A ∧
    Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c A R ∧ M.mem b A ∧ M.MemberSubset H A ∧
    (∀ x, M.mem x H → M.IsOrdinal x) ∧ ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) H ω ∧
    Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c A b b H

/-- 将已有的全 (L) 锐锋实现、每个不可数基数处的原 Def 见证，以及某个
    不可数基数处的原 Def 见证接成等价。两个方向均对实际 Def 层作构造。 -/
theoremₛ sharp_devlin_def_witness_equivalences_l {ω : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem) :
    let sharpExists := ∃ κ, ∃ source : Sharp_remarkable_source_m ZC ω κ,
      Nonempty (Sharp_remarkable_l_shift_m ZC source)
    let allLevels := ∀ α, M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω α →
      Devlin_def_uncountable_indiscernibles_d ZC ω α
    let someLevel := ∃ α, M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω α ∧
      Devlin_def_uncountable_indiscernibles_d ZC ω α
    (sharpExists ↔ allLevels) ∧ (allLevels ↔ someLevel) := by
  intro sharpExists allLevels someLevel
  have forward : sharpExists → allLevels := by
    rintro ⟨κ, source, ⟨shift⟩⟩ α card
    let a : {x : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω x} := ⟨α, card⟩
    let stage := shift.stages a
    obtain_dep ⟨level, _, _, _, large, inside, ordinals, _, _, c, R, smem, point, ind, _⟩ :=
      sharp_devlin_def_witness_of_full_l_l wf shift a
    exact ⟨stage.U, source.B, stage.generator_range, c, R, source.empty, level, smem, point,
      inside, ordinals, large, ind⟩
  have chooseLevel : allLevels → someLevel := by
    intro all
    obtain_dep ⟨α, card, wα⟩ := ZF.exists_cardinalAbove (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC)))
    exact ⟨α, ⟨card, wα⟩, all α ⟨card, wα⟩⟩
  have backward : someLevel → sharpExists := by
    rintro ⟨α, card, A, b, H, c, R, empty, level, smem, point, inside, ordinals, large, ind⟩
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, collapsed⟩ :=
      sharp_devlin_def_indiscernibles_full_l_l ZC hw wf card empty level smem point empty
        inside ordinals large ind
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, δ, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, source, shift, _⟩ :=
      collapsed
    exact ⟨δ, source, ⟨shift⟩⟩
  exact ⟨⟨forward, fun all => backward (chooseLevel all)⟩, ⟨chooseLevel, fun some => forward (backward some)⟩⟩

end YesMetaZFC.SetTheory.InnerModel
