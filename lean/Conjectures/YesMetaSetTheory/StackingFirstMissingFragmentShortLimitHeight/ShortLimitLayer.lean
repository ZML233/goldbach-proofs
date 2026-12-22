import Conjectures.YesMetaSetTheory.StackingFirstMissingFragmentShortLimitHeight.PrincipalRangeCofinality
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCondensation
import Conjectures.YesMetaSetTheory.StackingFullSupportPassiveJensenPrefix.ExtenderPredicatePrincipal

/-! # Stacking 引理 2.12 的短载体

短坍塌诱导原扩张子序列的谓词。从原宏层的实际历史取得每个真初段的像。
共尾性使这些像覆盖短载体，因而确定它的 Jensen 层级和原主图的 Σ₁ 真值。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ stacking_cofinal_limit_layer_l
    {X A Y B a c R d S j : M.Domain}
    (lim : M.IsLimitOrdinal a) (src : Ja_value_d A a X) (trY : M.TransitiveSet Y)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S)
    (map : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j sx.1 sy.1) (cof : Ra_cofinal_d Y j) :
    ∃ b, M.IsLimitOrdinal b ∧ Ja_value_d B b Y ∧
      ∀ y, M.mem y Y → ∃ i h U V, M.mem i a ∧ M.mem h b ∧ Ja_value_d A i U ∧
        Ja_value_d B h V ∧ Rd_entry_d i h j ∧ Rd_entry_d U V j ∧ M.mem y V := by
  let L := ZF.models_kpi_l Z
  have trX := ja_value_trans_l L src
  have clX := ja_value_closed_l L lim.1 src
  have finMap := map.fin_map_l (ZF.modelsKP Z) sx sy trX trY
  have image y (yY : M.mem y Y) : ∃ i h U V, M.mem i a ∧ M.IsOrdinal h ∧
      Ja_value_d A i U ∧ Ja_value_d B h V ∧ Rd_entry_d i h j ∧ Rd_entry_d U V j ∧ M.mem y V := by
    obtain_dep ⟨D, W, dw, yW⟩ := cof y yY
    obtain_dep ⟨i, ia, U, hU, dU⟩ := (ja_limit_l L lim src D).mp
      (map.inject.1.input_mem_of_pairMember dw)
    obtain_dep ⟨h, _, ih⟩ := map.inject.1.2.2 i (ja_value_ordinals_l L lim.1 src i ia)
    obtain_dep ⟨V, vY, uv⟩ := map.inject.1.2.2 U (ja_value_mem_l L ia hU src)
    obtain_dep ⟨oh, hV⟩ := map.level_l (kp_pair_l (ZF.modelsKP Z)) Z sx sy trX trY clX ih uv (lim.1.mem ia) hU
    exact ⟨i, h, U, V, ia, oh, hU, hV, ih, uv, (ja_value_trans_l L hV) W
      ((finMap.member dw uv).mp dU) y yW⟩
  have cover y (yY : M.mem y Y) : ∃ V, M.mem V Y ∧ Ra_level_d B V ∧ M.mem y V := by
    obtain_dep ⟨_, h, _, V, _, oh, _, hV, _, uv, yV⟩ := image y yY
    exact ⟨V, map.inject.1.output_mem_of_pairMember uv, ⟨h, oh, hV⟩, yV⟩
  have common {U V : M.Domain} (uY : M.mem U Y) (vY : M.mem V Y)
      (hU : Ra_level_d B U) (hV : Ra_level_d B V) :
      ∃ W, M.mem W Y ∧ Ra_level_d B W ∧ M.MemberSubset U W ∧ M.MemberSubset V W := by
    obtain_dep ⟨i, oi, li⟩ := hU
    obtain_dep ⟨h, oh, lh⟩ := hV
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oi oh with eq | ih | hi
    · subst h
      exact ⟨V, vY, ⟨i, oi, lh⟩, ja_value_mono_l L (fun _ k => k) li lh, fun _ k => k⟩
    · exact ⟨V, vY, ⟨h, oh, lh⟩, ja_value_mono_l L (oh.transitive i ih) li lh, fun _ k => k⟩
    · exact ⟨U, uY, ⟨i, oi, li⟩, fun _ k => k, ja_value_mono_l L (oi.transitive h hi) lh li⟩
  have clY : Ra_closed_d B Y := by
    constructor
    · intro r x y z xY yY zY w graph
      obtain_dep ⟨U, uY, hU, xu⟩ := cover x xY
      obtain_dep ⟨V, vY, hV, yv⟩ := cover y yY
      obtain_dep ⟨Q, qY, hQ, zq⟩ := cover z zY
      obtain_dep ⟨S₀, sY, hS, us, vs⟩ := common uY vY hU hV
      obtain_dep ⟨W, wY, ⟨i, oi, hW⟩, sw, qw⟩ := common sY qY hS hQ
      have wW := (ja_value_closed_l L oi hW).1 r x y z (sw x (us x xu)) (sw y (vs y yv))
        (qw z zq) w graph
      exact trY W wY w wW
    · intro x xY W cut
      obtain_dep ⟨V, vY, ⟨i, oi, hV⟩, xV⟩ := cover x xY
      exact trY V vY W ((ja_value_closed_l L oi hV).2 x xV W cut)
  obtain_dep ⟨b, limB, dst⟩ := ra_level_cover_l Z trY clY.1 sy.1.2.1 cover
  refine ⟨b, limB, dst, ?_⟩
  intro y yY
  obtain_dep ⟨i, h, U, V, ia, oh, hU, hV, ih, uv, yV⟩ := image y yY
  have hb := ra_level_lt_l L limB.1 oh dst hV (map.inject.1.output_mem_of_pairMember uv)
  exact ⟨i, h, U, V, ia, hb, hU, hV, ih, uv, yV⟩

/-- 短主图从一个极限宏层出发时，同一坍塌和诱导谓词组成实际 Jensen 极限层。
    真实前缀像共尾，因此同一张主图保持并反映带谓词 Σ₁ 真值。 -/
theoremₛ stacking_short_limit_layer_l
    {κ γ α A B j E a G V F p c R : M.Domain}
    (lim : M.IsLimitOrdinal a) (lev : Ja_value_d E a A)
    (pool : Dj_stock_d κ A G (fun f => M.mem f A)) (choice : Dj_choice_d κ A G)
    (real : Dj_real_d (ZF.modelsKP Z) κ A γ α B j A G V F)
    (main : Dj_principal_d κ α A G V F p) (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c A E R) :
    ∃ P d S b, ∃ dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) d V P S,
      Dj_ext_predicate_d α G V F j E P ∧ M.IsLimitOrdinal b ∧ Ja_value_d P b V ∧
      Ra_cofinal_d V p ∧ Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S p src.1 dst.1 ∧
      ∀ y, M.mem y V → ∃ i h U W, M.mem i a ∧ M.mem h b ∧ Ja_value_d E i U ∧
        Ja_value_d P h W ∧ Rd_entry_d i h p ∧ Rd_entry_d U W p ∧ M.mem y W := by
  have cof := stacking_principal_range_cofinal_l Z lim.1 lev pool real main
  have traces := ja_ext_pred_traces_l Z lim.1 lev pool.index (fun f fg => ((pool.read f).mp fg).2)
  obtain_dep ⟨P, marked⟩ := dj_ext_predicate_exists_l Z α G V F j E
  obtain_dep ⟨x, xA⟩ := src.1.2.1
  obtain_dep ⟨y, yV, _⟩ := main.1.2.1 x xA
  obtain_dep ⟨d, S, dst⟩ := spred_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨y, yV⟩ (fun t ht => ((marked t).mp ht).1)
  have s0 := real.principal_predicate_s0_l Z main traces marked choice lim.1 lev src dst
  have trV := real.trans_l Z
  obtain_dep ⟨b, limB, target, images⟩ := stacking_cofinal_limit_layer_l Z lim lev trV src dst s0 cof
  have trA := ja_value_trans_l (ZF.models_kpi_l Z) lev
  have s1 := (s0.fin_map_l (ZF.modelsKP Z) src dst trA trV).sigma1_l Z ⟨a, lim.1, lev⟩
    ⟨b, limB.1, target⟩ cof src dst
  exact ⟨P, d, S, b, dst, marked, limB, target, cof, s1, images⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
