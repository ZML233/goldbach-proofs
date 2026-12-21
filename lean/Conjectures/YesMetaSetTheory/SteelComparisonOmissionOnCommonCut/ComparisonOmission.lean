import Conjectures.YesMetaSetTheory.SteelIndexedCutAndComparisonBottom.ProjectingCutComparisonBranches
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaComposition

/-! # 第一投影遗漏集在比较枝上的原像

实际比较枝固定截点以下的有界序数子集。沿图反射集合包含关系，
利用固定的序数读回每一个成员，再用外延性识别有界子集的原像。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

private theoremₛ steel_fixed_bounded_subset_l (k : M.Models KP)
    {X P c R C Q e T f ρ x y : M.Domain}
    (sx : Spred_d (kp_pair_l k) c X P R) (st : Spred_d (kp_pair_l k) e C Q T)
    (hf : Spred_s0map_d (kp_pair_l k) c R e T f sx.1 st.1)
    (tx : M.TransitiveSet X) (tc : M.TransitiveSet C)
    (rhoFixed : Rd_entry_d ρ ρ f)
    (fixed : ∀ a, M.mem a ρ → Rd_entry_d a a f)
    (xy : Rd_entry_d x y f) (small : M.MemberSubset x ρ ∨ M.MemberSubset y ρ) :
    x = y := by
  have subset := hf.subset_l (kp_pair_l k) k sx st tx tc xy rhoFixed
  have xSmall : M.MemberSubset x ρ := small.elim (fun h => h) subset.mpr
  have ySmall := subset.mp xSmall
  exact k.1.eq_of_same_members x y fun a =>
    ⟨fun h => (hf.mem_l k sx st (fixed a (xSmall a h)) xy).mp h,
      fun h => (hf.mem_l k sx st (fixed a (ySmall a h)) xy).mpr h⟩

/-- 共同比较目标中不存在原第一投影遗漏集的左枝原像。
    若右层包含该集，右枝中的原像恰为该集本身。
    实际公共底部的限制图也不能取到该集。 -/
theoremₛ Steel_first_projecting_layer_d.comparison_omission_l
    (Z : M.Models ZF) {ω A B δ a U P c R ρ p b V d S C Q e T f g : M.Domain}
    (hw : M.IsOmega ω) (limit : M.IsLimitOrdinal δ) (ob : M.IsOrdinal b)
    (first : Steel_first_projecting_layer_d (ZF.modelsKP Z) ω A δ a U P c R ρ p)
    (right : Ja_value_d B b V) (rightLow : M.MemberSubset δ V)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c U P R)
    (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d V B S)
    (st : Spred_d (kp_pair_l (ZF.modelsKP Z)) e C Q T)
    (hf : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R e T f sx.1 st.1)
    (hg : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) d S e T g sy.1 st.1)
    (target : M.TransitiveSet C)
    (leftLeg : Steel_above_cut_leg_d Z ω δ U C f)
    (rightLeg : Steel_above_cut_leg_d Z ω δ V C g) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ β L D q W,
      Ja_value_d A β L ∧ Ja_value_d B β L ∧ Ra_height_d δ L ∧
      (L = U ∨ M.mem L U) ∧ (L = V ∨ M.mem L V) ∧
      Ra_cut_d A L D ∧ Ra_cut_d B L D ∧
      M.IsSetInjectionFromTo I q L C ∧ M.IsRestrictionOf I q f L ∧ M.IsRestrictionOf I q g L ∧
      M.MemberSubset W ρ ∧ M.MemberSubset W δ ∧
      ¬ M.mem W L ∧ ¬ M.mem W U ∧ Ra_s1_p_subset_d (ZF.modelsKP Z) ω c U ρ p W ∧
      (¬ ∃ x, Rd_entry_d x W f) ∧ (¬ ∃ x, Rd_entry_d x W q) ∧
      (∀ x, Rd_entry_d x W g ↔ x = W ∧ M.mem W V) := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨β, L, D, q, W, levelA, levelB, height, initialU, initialV, cutA, cutB,
    inject, restrictF, restrictG, small, smallCut, noL, noU, defined⟩ :=
    first.common_cut_of_comparison_branches_l Z hw limit ob right rightLow sx sy st hf hg target
      leftLeg rightLeg
  have rhoLow : M.mem ρ δ := first.layer.2.2.2.2.2.1
  have leftFixed := leftLeg.fixed_l Z limit.1 first.layer.2.1
  have rightFixed := rightLeg.fixed_l Z limit.1 rightLow
  have leftFixedBelow a (ha : M.mem a ρ) : Rd_entry_d a a f :=
    leftFixed a (limit.1.transitive ρ rhoLow a ha)
  have rightFixedBelow a (ha : M.mem a ρ) : Rd_entry_d a a g :=
    rightFixed a (limit.1.transitive ρ rhoLow a ha)
  have leftTrans := ja_value_trans_l K first.layer.1
  have rightTrans := ja_value_trans_l K right
  have noLeft : ¬ ∃ x, Rd_entry_d x W f := by
    rintro ⟨x, xW⟩
    have same := steel_fixed_bounded_subset_l k sx st hf leftTrans target
      (leftFixed ρ rhoLow) leftFixedBelow xW (Or.inr small)
    exact noU (same ▸ hf.inject.1.input_mem_of_pairMember xW)
  have noBottom : ¬ ∃ x, Rd_entry_d x W q := by
    rintro ⟨x, xW⟩
    exact noLeft ⟨x, ((restrictF.2 x W).mp xW).2⟩
  have rightRead x : Rd_entry_d x W g ↔ x = W ∧ M.mem W V := by
    constructor
    · intro xW
      have same := steel_fixed_bounded_subset_l k sy st hg rightTrans target
        (rightFixed ρ rhoLow) rightFixedBelow xW (Or.inr small)
      exact ⟨same, same ▸ hg.inject.1.input_mem_of_pairMember xW⟩
    · rintro ⟨same, wV⟩
      subst x
      obtain_dep ⟨y, _, Wy⟩ := hg.inject.1.2.2 W wV
      have fixed := steel_fixed_bounded_subset_l k sy st hg rightTrans target
        (rightFixed ρ rhoLow) rightFixedBelow Wy (Or.inl small)
      exact fixed.symm ▸ Wy
  exact ⟨β, L, D, q, W, levelA, levelB, height, initialU, initialV, cutA, cutB, inject,
    restrictF, restrictG, small, smallCut, noL, noU, defined, noLeft, noBottom, rightRead⟩

end YesMetaZFC.SetTheory.InnerModel
