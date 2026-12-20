import Conjectures.YesMetaSetTheory.SteelProjectingCut.ProjectingCut
import Conjectures.YesMetaSetTheory.SteelFirstProjectingLayer.ProjectingLayerAgreement

/-! # 两个投影候选的公共底部与限制图

首层比较固定了原层的全条目。用这个结论取两张比较图在共同底部的同一
实际限制，并从两条原谓词读回同一个底部及同一个遗漏见证。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 匹配的投影层产生实际公共底部和同一张底部比较图。 -/
theoremₛ Steel_first_projecting_layer_d.common_cut_of_initial_agreement_l (Z : M.Models ZF)
    {ω A B δ a U P c R ρ p b V d S C Q e T f g : M.Domain}
    (hw : M.IsOmega ω) (limit : M.IsLimitOrdinal δ) (ob : M.IsOrdinal b)
    (first : Steel_first_projecting_layer_d (ZF.modelsKP Z) ω A δ a U P c R ρ p)
    (right : Ja_value_d B b V)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c U P R)
    (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d V B S)
    (st : Spred_d (kp_pair_l (ZF.modelsKP Z)) e C Q T)
    (hf : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R e T f sx.1 st.1)
    (hg : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) d S e T g sy.1 st.1)
    (target : M.TransitiveSet C)
    (ord : ∀ i y, M.IsOrdinal i → Rd_entry_d i y f → Rd_entry_d i y g) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ β L D q W,
      Steel_first_projecting_layer_d (ZF.modelsKP Z) ω B δ a U P c R ρ p ∧
      Ja_value_d A β L ∧ Ja_value_d B β L ∧ Ra_height_d δ L ∧
      Ra_cut_d A L D ∧ Ra_cut_d B L D ∧
      M.IsSetInjectionFromTo I q L C ∧ M.IsRestrictionOf I q f L ∧ M.IsRestrictionOf I q g L ∧
      M.MemberSubset W ρ ∧ ¬ M.mem W L ∧ ¬ M.mem W U ∧
      Ra_s1_p_subset_d (ZF.modelsKP Z) ω c U ρ p W := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  obtain_dep ⟨matched, entryAgreement, _⟩ :=
    first.matches_of_initial_agreement_l Z hw ob right sx sy st hf hg target ord
  obtain_dep ⟨β, L, D, W, oβ, _, lower, height, _, _, sub, cut, pCut, small, noU, noL, defined⟩ :=
    first.cut_l Z hw limit
  have rightCut : Ra_cut_d B U P := matched.layer.2.2.1
  have cutB : Ra_cut_d B L D := ra_cut_iff_l.mpr fun x =>
    ((ra_cut_iff_l.mp pCut) x).trans (and_congr_right fun xL =>
      ⟨fun xP => (rightCut.1 x xP).2, fun xB => rightCut.2 x (sub x xL) xB⟩)
  have same x (xL : M.mem x L) : M.mem x A ↔ M.mem x B :=
    ⟨fun xA => (cutB.1 x (cut.2 x xL xA)).2, fun xB => (cut.1 x (cutB.2 x xL xB)).2⟩
  have lowerB := ja_value_congr_l K oβ lower same
  obtainₛ q, restrict := ⟪f ↾ L⟫ using I
  have qInj : M.IsSetInjectionFromTo I q L C :=
    ⟨restrict.isSetFunctionFromTo hf.inject.1 sub, fun x y z xz yz =>
      hf.inject.2 x y z ((restrict.2 x z).mp xz).2 ((restrict.2 y z).mp yz).2⟩
  have agrees x y (xL : M.mem x L) : Rd_entry_d x y f ↔ Rd_entry_d x y g := by
    refine ⟨entryAgreement x y, ?_⟩
    intro xy
    obtain_dep ⟨z, _, xz⟩ := hf.inject.1.2.2 x (sub x xL)
    have eq := hg.inject.1.1.2 x z y (entryAgreement x z xz) xy
    exact eq ▸ xz
  have restrictG : M.IsRestrictionOf I q g L :=
    ⟨restrict.1, fun x y => (restrict.2 x y).trans (and_congr_right (agrees x y))⟩
  exact ⟨β, L, D, q, W, matched, lower, lowerB, height, cut, cutB, qInj, restrict, restrictG,
    small, noL, noU, defined⟩

end YesMetaZFC.SetTheory.InnerModel
