import Conjectures.YesMetaSetTheory.JensenSteelCollapsingUltrapowerHeight.CollapsingUltrapowerHeight
import Conjectures.YesMetaSetTheory.JensenSteelPowerCollapsingUltrapowerHeight.PowerRepresentativePool

/-! # 幂集后继背景中的坍塌超幂高度

Jensen–Steel Claim 5.12 的坍塌 weasel 情形。用原超幂的有限幂字母表
构造每个低序数的实际代表池，再用连续性和源内最大基数编号控制高度。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在 `Ω = (2^θ)^+` 的背景选择下，由源和派生分量本身构造所需代表池。 -/
theoremₛ js_power_collapsing_ultrapower_height_l
    {ω μ μ' K X R N V A B π κ κ' L slots F ν γ Γ c d Y S j Ω θ P χ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d j)
    (Ntrans : M.TransitiveSet N) (Vtrans : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N π κ κ')
    (πμ : Rd_entry_d μ μ' π) (supports : M.MemberSubset L μ') (μ'Ω : M.mem μ' Ω)
    (slotV : M.MemberSubset slots V) (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) π μ L slots F)
    (algebra : Sc_algebra_d N) (rud : Rd_closed_d N) (closed : Ec_closed_d ν N)
    (νκ : M.mem ν κ) (agree : Ea_subset_d ω μ X N)
    (cf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν γ) (family : Em_source_d ω μ L X F)
    (image : Rd_entry_d γ Γ j) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (γΩ : M.mem γ Ω)
    (indices : ∀ a, M.mem a X → M.IsOrdinal a → ∃ f, M.mem f X ∧ Sc_index_d γ a f)
    (har : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP Z)) Ω χ) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω θ)
    (pow : M.IsPowerSetOf P θ) (card : M.IsCardinalOf (kp_pair_l (ZF.modelsKP Z)) χ P)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) μ θ) :
    M.mem Γ Ω ∧ ∃ height, M.IsOrdinal height ∧
      (∀ a, M.mem a height ↔ M.mem a Y ∧ M.IsOrdinal a) ∧ M.MemberSubset height Ω := by
  have pools b bγ := js_power_representative_pool_l Z source reg.isLimitOrdinal har inf
    pow card small μ'Ω supports γΩ b bγ
  exact js_collapsing_ultrapower_height_l Z source sourceCode targetCode actual Ntrans Vtrans
    emb crit πμ supports slotV derived algebra rud closed νκ agree cf family image reg γΩ indices
    (fun b bγ => by
      obtain ⟨G, χΩ, chiInf, supportBound, poolBound, cover⟩ := pools b bγ
      exact ⟨χ, G, χΩ, chiInf, supportBound, poolBound, cover⟩)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
