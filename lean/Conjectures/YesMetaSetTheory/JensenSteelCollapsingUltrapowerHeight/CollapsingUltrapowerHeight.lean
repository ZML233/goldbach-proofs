import Conjectures.YesMetaSetTheory.JensenSteelCollapsingUltrapowerContinuity.CollapsingUltrapowerContinuity
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingUltrapowerHeight.UltrapowerOrdinalBound

/-! # 坍塌 weasel 的超幂高度界

Jensen–Steel Claim 5.12。正则性给最大基数的实际像一个严格界。
源内每个序数的低基数编号随原映射搬运，排除背景基数 Ω 属于目标载体。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_ultrapower_index_transfer_l
    {ω c d X R Y S j γ Γ : M.Domain}
    (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (codeX : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (codeY : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j) (image : Rd_entry_d γ Γ j)
    (indices : ∀ a, M.mem a X → M.IsOrdinal a → ∃ f, M.mem f X ∧ Sc_index_d γ a f) :
    ∀ a, M.mem a Y → M.IsOrdinal a → ∃ f, M.mem f Y ∧ Sc_index_d Γ a f := by
  let φ : Formula 1 1 := .forallE (.imp (KP.ord0_m .newest)
    (.existsE (sc_index_m (.bound 2) (.bound 1) .newest)))
  have read {U : M.Domain} (tr : M.TransitiveSet U)
      (ne : Nonempty {x // M.mem x U}) (g : (rt_model_l U ne).Domain) :
      Formula.satisfies (⟨fun _ => g, fun _ => g⟩ : Env (rt_model_l U ne) 1) φ ↔
        ∀ a, M.mem a U → M.IsOrdinal a → ∃ f, M.mem f U ∧ Sc_index_d g.val a f := by
    let ρ : Env (rt_model_l U ne) 1 := ⟨fun _ => g, fun _ => g⟩
    have ord (a : (rt_model_l U ne).Domain) :
        Formula.satisfies (ρ.push a) (KP.ord0_m .newest) ↔ M.IsOrdinal a.val :=
      (rt_model_delta_l tr ne (KP.ord0_delta_l _) (ρ.push a)).trans (KP.ord0_sat_l (ZF.modelsKP Z) ..)
    have index (a f : (rt_model_l U ne).Domain) :
        Formula.satisfies ((ρ.push a).push f) (sc_index_m (.bound 2) (.bound 1) .newest) ↔
          Sc_index_d g.val a.val f.val :=
      (rt_model_delta_l tr ne (sc_index_delta_l ..) ((ρ.push a).push f)).trans (sc_index_sat_l (ZF.modelsKP Z) ..)
    change Formula.satisfies ρ φ ↔ _
    simp only [φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_exists_iff, ord, index]
    constructor
    · intro h a ha oa
      obtain ⟨f, hf⟩ := h ⟨a, ha⟩ oa
      exact ⟨f.val, f.property, hf⟩
    · intro h a oa
      obtain ⟨f, hU, hf⟩ := h a.val a.property oa
      exact ⟨⟨f, hU⟩, hf⟩
  let γ₀ : {x // M.mem x X} := ⟨γ, map.1.1.input_mem_of_pairMember image⟩
  let Γ₀ : {y // M.mem y Y} := ⟨Γ, map.1.1.output_mem_of_pairMember image⟩
  let nx : Nonempty {x // M.mem x X} := ⟨γ₀⟩
  let ny : Nonempty {y // M.mem y Y} := ⟨Γ₀⟩
  obtainₛ z, hz := ⟪∅[M]⟫
  have transfer := spred_source_l (kp_pair_l (ZF.modelsKP Z)) Z hw
    ⟨c, R, d, S, codeX.empty_pred_l (kp_pair_l (ZF.modelsKP Z)) hz, codeY.empty_pred_l (kp_pair_l (ZF.modelsKP Z)) hz, map⟩
    nx ny φ (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed])
    ⟨fun _ => γ₀, fun _ => γ₀⟩ ⟨fun _ => Γ₀, fun _ => Γ₀⟩ (fun _ => image)
  exact (read trY ny Γ₀).mp (transfer.mp ((read trX nx γ₀).mpr indices))

/-- 由实际扩张子超幂求得坍塌 weasel 一支的高度界。源内编号与每个低序数
    的代表函数池分别见证最大基数性质与逐点大小估计。 -/
theoremₛ js_collapsing_ultrapower_height_l
    {ω μ μ' K X R N V A B π κ κ' L slots F ν γ Γ c d Y S j Ω : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d j)
    (Ntrans : M.TransitiveSet N) (Vtrans : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N π κ κ')
    (πμ : Rd_entry_d μ μ' π) (supports : M.MemberSubset L μ')
    (slotV : M.MemberSubset slots V) (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) π μ L slots F)
    (algebra : Sc_algebra_d N) (rud : Rd_closed_d N) (closed : Ec_closed_d ν N)
    (νκ : M.mem ν κ) (agree : Ea_subset_d ω μ X N)
    (cf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν γ) (family : Em_source_d ω μ L X F)
    (image : Rd_entry_d γ Γ j) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (γΩ : M.mem γ Ω)
    (indices : ∀ a, M.mem a X → M.IsOrdinal a → ∃ f, M.mem f X ∧ Sc_index_d γ a f)
    (smallPools : ∀ b, M.mem b γ → ∃ χ G, M.mem χ Ω ∧ M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω χ ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) L χ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) G χ ∧
      ∀ n D f, M.mem n ω → Ep_space_d μ n D → M.mem f X →
        Fn0_d D b f → M.mem f G) :
    M.mem Γ Ω ∧ ∃ height, M.IsOrdinal height ∧
      (∀ a, M.mem a height ↔ M.mem a Y ∧ M.IsOrdinal a) ∧ M.MemberSubset height Ω := by
  obtain ⟨T, cofinal, actualImage⟩ := js_collapsing_ultrapower_continuous_l Z source sourceCode
    Ntrans Vtrans emb crit πμ supports slotV derived algebra rud closed νκ agree cf family actual image
  have oΩ := reg.isCardinal.1
  have oγ := oΩ.mem γΩ
  have transY := actual.transitive_l Z targetCode.1
  have map := actual.elementary_l Z sourceCode.1 targetCode.1
  have γX := map.1.1.input_mem_of_pairMember image
  obtain ⟨g, cut⟩ := ZF.exists_restriction Z (kp_pair_l (ZF.modelsKP Z)) j γ
  have fnY := cut.isSetFunctionFromTo map.1.1 (source.transitive γ γX)
  have fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g γ Ω := by
    refine ⟨fnY.1, fnY.2.1, fun b hb => ?_⟩
    obtain ⟨y, _, by'⟩ := fnY.2.2 b hb
    have imageB := ((cut.2 b y).mp by').2
    obtain ⟨χ, G, χΩ, infinite, smallSupports, smallFunctions, cover⟩ := smallPools b hb
    exact ⟨y, js_ultrapower_ordinal_bound_l Z source sourceCode targetCode actual family (oγ.mem hb)
      imageB reg.isCardinal χΩ infinite smallSupports smallFunctions cover, by'⟩
  obtainₛ U, range := ⟪ranₛ(g)⟫ using (kp_pair_l (ZF.modelsKP Z)) via fn
  obtain ⟨b, bΩ, upper⟩ := (reg.range_bounded_of_domain_mem Z (kp_pair_l (ZF.modelsKP Z)) γΩ fn range).exists_bound
  have Γb : M.MemberSubset Γ b := by
    intro x hx
    obtain ⟨y, hyT, xy⟩ := (cofinal.2.2 x).mp hx
    obtain ⟨a, aγ, ay⟩ := (actualImage y).mp hyT
    have yU := (range y).mpr ⟨a, (cut.2 a y).mpr ⟨aγ, ay⟩⟩
    exact (upper y yU).elim (fun eq => eq ▸ xy)
      (fun yb => (oΩ.mem bΩ).transitive y yb x xy)
  have ΓΩ := ordinal_down_l (ZF.modelsKP Z) cofinal.1.1 oΩ Γb bΩ
  have targetIndices := js_ultrapower_index_transfer_l Z source.omega source.transitive
    transY sourceCode targetCode map image indices
  have noΩ (h : M.mem Ω Y) : False := by
    obtain ⟨f, _, idx⟩ := targetIndices Ω h oΩ
    exact ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP Z)) Z reg.isCardinal ΓΩ (idx.bound_l (ZF.modelsKP Z))
  obtain ⟨height, ht, read⟩ := KP.ordinal_part_l (ZF.modelsKP Z) transY
  refine ⟨ΓΩ, height, ht, read, fun a ha => ?_⟩
  obtain ⟨aY, oa⟩ := (read a).mp ha
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oa oΩ with eq | lt | gt
  · exact (noΩ (eq ▸ aY)).elim
  · exact lt
  · exact (noΩ (transY a aY Ω gt)).elim

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
