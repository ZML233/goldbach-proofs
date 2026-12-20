import Conjectures.YesMetaSetTheory.StackingLevyGroundSuccessor.LevyPairDistributivity
import YesMetaZFC.Model.Forcing.Distributive.NoNewCountable
import YesMetaZFC.Model.Forcing.Ground.Ordinals
import YesMetaZFC.SetTheory.Card.Cofinality.LimitLength

/-! # 二元 Lévy 坍缩保持坍缩域的正则性

扩张中的短函数图由分配性整体回拉。地模型中值域的上界经检查嵌入
仍然界住扩张中的图，从而排除较短的满射与共尾列。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}} {B R : M.Domain} {U : M.Domain → Prop}
variable (C : M.Models ZFC) (O : Cond_order_d M B R B) (gen : Generic_d M B R B U)


variable {ω κ Y b : M.Domain}
  (hw : M.IsOmega ω) (wκ : M.mem ω κ) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ)
  (conditions : ∀ p, M.mem p B ↔ Levy_pair_cond_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ κ Y p)
  (order : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
  (hb : U b) (e : M.Domain → ((extension_l M (ZFC.models_zf_l C) B R B U)).Domain)
  (checks : ∀ x t, Check_d M b x t → Qval_d M B R B U t (e x))
  (full : ∀ x y, ((extension_l M (ZFC.models_zf_l C) B R B U)).mem y (e x) ↔ ∃ z, M.mem z x ∧ e z = y)
  (inj : Function.Injective e)

include hw wκ reg conditions order hb checks full inj

/-- 扩张内部起于任意短序数的 κ 值函数有一个地模型上界。 -/
theoremₛ levy_pair_short_sequence_bound_l {δ F : ((extension_l M (ZFC.models_zf_l C) B R B U)).Domain} (short : ((extension_l M (ZFC.models_zf_l C) B R B U)).mem δ (e κ))
    (fn : ((extension_l M (ZFC.models_zf_l C) B R B U)).IsSetFunctionFromTo (kpair_interpretation_l (extension_l M (ZFC.models_zf_l C) B R B U) (extension_ext_l O (ZFC.models_zf_l C) gen) (internal_pair_l O (ZFC.models_zf_l C) gen)) F δ (e κ)) :
    ∃ γ, M.mem γ κ ∧ ∀ i x, Entry_d (extension_l M (ZFC.models_zf_l C) B R B U) i x F → x = e γ ∨ ((extension_l M (ZFC.models_zf_l C) B R B U)).mem x (e γ) := by
  obtain ⟨α, aκ, rfl⟩ := (full κ δ).mp short
  have dist := levy_pair_short_distributive_l C hw wκ reg conditions order O aκ
  obtain_dep ⟨G, gFn, gEq⟩ := no_new_functions_l O (ZFC.models_zf_l C) gen dist hb e checks full fn
  have ZG : M.Models ZF := (ZFC.models_zf_l C)
  obtain ⟨A, ran⟩ := ZF.exists_range_of_setFunction ZG (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) gFn.1 gFn.2.1
  obtain_dep ⟨γ, gκ, bound⟩ := (reg.range_bounded_of_domain_mem ZG (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) aκ gFn ran).exists_bound
  refine ⟨γ, gκ, fun i x ix => ?_⟩
  rw [← gEq] at ix
  obtain_dep ⟨j, y, jy, _, rfl⟩ := (image_entries_l e full gFn.1.1 i x).mp ix
  exact (bound y ((ran y).mpr ⟨j, jy⟩)).imp (congrArg e) (image_member_l e inj full).mpr

/-- 二元坍缩的定义域 κ 在同一泛型扩张中仍为正则基数。 -/
theoremₛ levy_pair_preserves_regular_l : ((extension_l M (ZFC.models_zf_l C) B R B U)).IsRegularCardinal (kpair_interpretation_l (extension_l M (ZFC.models_zf_l C) B R B U) (extension_ext_l O (ZFC.models_zf_l C) gen) (internal_pair_l O (ZFC.models_zf_l C) gen)) (e κ) := by
  let ZE := preserves_zf_l O (ZFC.models_zf_l C) gen
  let KE := ZF.modelsKP ZE
  have lim := (image_limit_kp_iff_l e inj full (ZF.modelsKP (ZFC.models_zf_l C)) KE).mp reg.isLimitOrdinal
  have noAbove {v t : ((extension_l M (ZFC.models_zf_l C) B R B U)).Domain} (vt : ((extension_l M (ZFC.models_zf_l C) B R B U)).mem v t) (vk : ((extension_l M (ZFC.models_zf_l C) B R B U)).mem v (e κ))
      (upper : t = v ∨ ((extension_l M (ZFC.models_zf_l C) B R B U)).mem t v) : False := by
    rcases upper with eq | tv
    · exact KP.mem_irrefl_d KE v (eq ▸ vt)
    · exact KP.mem_irrefl_d KE v ((lim.1.mem vk).transitive t tv v vt)
  refine ⟨⟨lim.1, ?_⟩, lim.hasCofinalOrdinalSequence_self ZE (kpair_interpretation_l (extension_l M (ZFC.models_zf_l C) B R B U) (extension_ext_l O (ZFC.models_zf_l C) gen) (internal_pair_l O (ZFC.models_zf_l C) gen)), ?_⟩
  · intro δ dκ equal
    obtain_dep ⟨F, bij⟩ := equal
    obtain_dep ⟨γ, gκ, bound⟩ :=
      levy_pair_short_sequence_bound_l C O gen hw wκ reg conditions order hb e checks full inj dκ bij.1.1
    have eg : ((extension_l M (ZFC.models_zf_l C) B R B U)).mem (e γ) (e κ) := (image_member_l e inj full).mpr gκ
    obtain_dep ⟨x, xκ, gx⟩ := lim.2.2 (e γ) eg
    obtain_dep ⟨i, _, ix⟩ := bij.2 x xκ
    exact noAbove gx eg (bound i x ix)
  · intro δ ⟨F, cf⟩
    rcases KP.ordinal_trichotomy_l KE lim.1 cf.isIncreasing.1.1.1 with eq | kd | dk
    · exact Or.inl eq
    · exact Or.inr kd
    · have seq := cf.isIncreasing.1.1
      have fn : ((extension_l M (ZFC.models_zf_l C) B R B U)).IsSetFunctionFromTo (kpair_interpretation_l (extension_l M (ZFC.models_zf_l C) B R B U) (extension_ext_l O (ZFC.models_zf_l C) gen) (internal_pair_l O (ZFC.models_zf_l C) gen)) F δ (e κ) := ⟨seq.2.1, seq.2.2, fun i hi => by
        obtain_dep ⟨x, ix⟩ := (seq.2.2 i).mp hi
        exact ⟨x, cf.value_mem hi ix, ix⟩⟩
      obtain_dep ⟨γ, gκ, bound⟩ :=
        levy_pair_short_sequence_bound_l C O gen hw wκ reg conditions order hb e checks full inj dk fn
      have eg : ((extension_l M (ZFC.models_zf_l C) B R B U)).mem (e γ) (e κ) := (image_member_l e inj full).mpr gκ
      obtain_dep ⟨A, ran, union⟩ := cf.isLimit.2.2
      obtain_dep ⟨x, xA, gx⟩ := (union (e γ)).mp eg
      obtain_dep ⟨i, ix⟩ := (ran x).mp xA
      exact (noAbove gx eg (bound i x ix)).elim

end YesMetaZFC.Model.Forcing.Internal
