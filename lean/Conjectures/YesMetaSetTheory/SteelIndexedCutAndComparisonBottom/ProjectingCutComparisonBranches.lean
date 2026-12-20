import Conjectures.YesMetaSetTheory.SteelIndexedCutAndComparisonBottom.ComparisonBranchFixation
import Conjectures.YesMetaSetTheory.SteelIndexedCutAndComparisonBottom.ProjectingCutLowAgreement

/-! # 实际比较枝的公共投影截点

两条入腿分别来自各自的比较树与极限图。它们固定截点以下的序数。
同一张左入腿作为带谓词比较图时，其单值性给出右图的同值边。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 有实际高临界点比较枝时，共同底部和两图的限制由原极限入腿给出。 -/
theoremₛ Steel_first_projecting_layer_d.common_cut_of_comparison_branches_l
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
      ¬ M.mem W L ∧ ¬ M.mem W U ∧ Ra_s1_p_subset_d (ZF.modelsKP Z) ω c U ρ p W := by
  have leftFixed := leftLeg.fixed_l Z limit.1 first.layer.2.1
  have rightFixed := rightLeg.fixed_l Z limit.1 rightLow
  have agrees x y (hx : M.mem x δ) (xy : Rd_entry_d x y f) : Rd_entry_d x y g := by
    have equal := hf.inject.1.1.2 x y x xy (leftFixed x hx)
    subst y
    exact rightFixed x hx
  exact first.common_cut_of_low_ordinal_agreement_l Z hw limit ob right sx sy st hf hg target agrees

end YesMetaZFC.SetTheory.InnerModel
