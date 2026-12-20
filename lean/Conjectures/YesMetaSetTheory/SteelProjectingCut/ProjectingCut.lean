import Conjectures.YesMetaSetTheory.SteelFirstProjectingLayer.FirstProjectingLayer
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight

/-! # 第一度投影候选的实际底部

从第一投影低于 δ 的候选计算高度 δ 的 Jensen 初段。候选的标准参数
给出一个实际的低序数遗漏集。这个遗漏集在候选及其底部都不存在。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 由精确的序数高度和层上的序数包含识别初段，包括高度恰等于 δ 的情形。 -/
theoremₛ steel_jensen_cut_initial_l (Z : M.Models ZF) {ω A δ a U b V : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    (upper : Ja_value_d A a U) (lower : Ja_value_d A b V) (height : Ra_height_d δ V)
    (sub : M.MemberSubset δ U) :
    (b = a ∨ M.mem b a) ∧ (V = U ∨ M.mem V U) ∧ M.MemberSubset V U := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have le : M.MemberSubset b a :=
    ja_index_le_of_ordinals_l Z hw ob oa lower upper fun x xV ox =>
      sub x ((height x).mpr ⟨xV, ox⟩)
  rcases KP.ordinal_trichotomy_l k ob oa with eq | ba | ab
  · subst b
    have e := ja_value_unique_l K lower upper
    subst V
    exact ⟨Or.inl rfl, Or.inl rfl, fun _ hx => hx⟩
  · have vU := ja_value_mem_l K ba lower upper
    exact ⟨Or.inr ba, Or.inr vU, ja_value_trans_l K upper V vU⟩
  · exact (KP.mem_irrefl_d k a (le a ab)).elim

/-- 以同一个扩张子谓词和它在候选上的迹计算底部。遗漏见证保留原程序和标准参数。 -/
theoremₛ Steel_first_projecting_layer_d.cut_l (Z : M.Models ZF)
    {ω A δ a U P c R ρ p : M.Domain} (hw : M.IsOmega ω) (limit : M.IsLimitOrdinal δ)
    (first : Steel_first_projecting_layer_d (ZF.modelsKP Z) ω A δ a U P c R ρ p) :
    ∃ b V B W, M.IsOrdinal b ∧
      M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) δ ω b ∧
      Ja_value_d A b V ∧ Ra_height_d δ V ∧
      (b = a ∨ M.mem b a) ∧ (V = U ∨ M.mem V U) ∧ M.MemberSubset V U ∧
      Ra_cut_d A V B ∧ Ra_cut_d P V B ∧
      M.MemberSubset W ρ ∧ ¬ M.mem W U ∧ ¬ M.mem W V ∧
      Ra_s1_p_subset_d (ZF.modelsKP Z) ω c U ρ p W := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨b, V, ob, mult, lower, height⟩ := ja_height_exists_l Z hw (A := A) limit
  obtain_dep ⟨ba, sameOrMem, sub⟩ := steel_jensen_cut_initial_l Z hw first.ordinal ob
    first.layer.1 lower height first.layer.2.1
  have original : Ra_cut_d A U P := first.layer.2.2.1
  obtain_dep ⟨B, bottom⟩ := ra_cut_exists_l k A V
  have trace : Ra_cut_d P V B := ra_cut_iff_l.mpr fun x =>
    ((ra_cut_iff_l.mp bottom) x).trans (and_congr_right fun xV =>
      ⟨fun xA => original.2 x (sub x xV) xA, fun xP => (original.1 x xP).2⟩)
  obtain_dep ⟨W, omitted, defined⟩ := first.omitted_l k
  have small : M.MemberSubset W ρ := by
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, read⟩ := defined
    exact fun x xW => ((read x).mp xW).1
  exact ⟨b, V, B, W, ob, mult, lower, height, ba, sameOrMem, sub, bottom, trace,
    small, omitted, fun wV => omitted (sub W wV), defined⟩

/-- 从分支末段中的实际 Σ₁ 遗漏找到投影候选、它所截取的底部和可检查的遗漏集。
    候选在末段中是一个真正的初段或者整个末段。 -/
theoremₛ steel_projection_cut_of_omission_l (Z : M.Models ZF)
    {ω A δ α Y P c R ξ W : M.Domain} (hw : M.IsOmega ω) (limit : M.IsLimitOrdinal δ)
    (oa : M.IsOrdinal α) (level : Ja_value_d A α Y) (sub : M.MemberSubset δ Y)
    (trace : Ra_cut_d A Y P) (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c Y P R)
    (lt : M.mem ξ δ) (absent : ¬ M.mem W Y)
    (defined : Ra_s1_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c Y ξ W)
    (sound : ∀ r p, Ra_p1_d (ZF.modelsKP Z) ω c Y r p → ∃ T b L,
      (∀ x, M.mem x T ↔ M.mem x r ∨ x = p) ∧ M.IsOrdinal b ∧ Ra_order_value_d P b Y L ∧
      Ra_sw_hull_d (ZF.modelsKP Z) ω P Y L T Y) :
    ∃ a U P' c' R' ρ p b V B D,
      (a = α ∨ M.mem a α) ∧ (U = Y ∨ M.mem U Y) ∧
      Steel_first_projecting_layer_d (ZF.modelsKP Z) ω A δ a U P' c' R' ρ p ∧
      Ja_value_d A b V ∧ Ra_height_d δ V ∧ (b = a ∨ M.mem b a) ∧
      Ra_cut_d A V B ∧ Ra_cut_d P' V B ∧ M.MemberSubset D ρ ∧ M.MemberSubset D δ ∧
      ¬ M.mem D U ∧ ¬ M.mem D V ∧ Ra_s1_p_subset_d (ZF.modelsKP Z) ω c' U ρ p D := by
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨a, U, P', c', R', ρ, p, aα, first⟩ :=
    steel_first_projecting_layer_of_omission_l Z hw limit.1 oa level sub trace src lt absent defined sound
  have initial : U = Y ∨ M.mem U Y := by
    rcases aα with e | lt
    · exact Or.inl (ja_value_unique_l K (e ▸ first.layer.1) level)
    · exact Or.inr (ja_value_mem_l K lt first.layer.1 level)
  obtain_dep ⟨b, V, B, D, _, _, bottom, height, ba, _, _, cut, localCut, small, noU, noV, code⟩ :=
    first.cut_l Z hw limit
  have ρδ : M.mem ρ δ := first.layer.2.2.2.2.2.1
  exact ⟨a, U, P', c', R', ρ, p, b, V, B, D, aα, initial, first, bottom,
    height, ba, cut, localCut, small, fun x xD => limit.1.transitive ρ ρδ x (small x xD), noU, noV, code⟩

end YesMetaZFC.SetTheory.InnerModel
