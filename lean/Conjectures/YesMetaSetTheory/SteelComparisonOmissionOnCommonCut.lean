import Conjectures.YesMetaSetTheory.SteelFirstProjectingLayer.FirstProjectingLayer
import Conjectures.YesMetaSetTheory.SteelIndexedCutAndComparisonBottom.ComparisonBranchFixation
import Conjectures.YesMetaSetTheory.JensenSteelJensenUltrapowerLowHeight.PredicateHeightCardinal
import Conjectures.YesMetaSetTheory.SteelComparisonOmissionOnCommonCut.ComparisonOmission

theorem Conjectures.YesMetaSetTheory.SteelComparisonOmissionOnCommonCut :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {ω A B δ a U P c R ρ p b V d S C Q e T f g : M.Domain}
    (hw : M.IsOmega ω) (limit : M.IsLimitOrdinal δ) (ob : M.IsOrdinal b)
    (first : YesMetaZFC.SetTheory.InnerModel.Steel_first_projecting_layer_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) ω A δ a U P c R ρ p)
    (right : YesMetaZFC.SetTheory.InnerModel.Ja_value_d B b V) (rightLow : M.MemberSubset δ V)
    (sx : YesMetaZFC.SetTheory.Internal.Spred_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c U P R)
    (sy : YesMetaZFC.SetTheory.Internal.Spred_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) d V B S)
    (st : YesMetaZFC.SetTheory.Internal.Spred_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) e C Q T)
    (hf : YesMetaZFC.SetTheory.InnerModel.Spred_s0map_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c R e T f sx.1 st.1)
    (hg : YesMetaZFC.SetTheory.InnerModel.Spred_s0map_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) d S e T g sy.1 st.1)
    (target : M.TransitiveSet C)
    (leftLeg : YesMetaZFC.SetTheory.LargeCardinal.Steel_above_cut_leg_d Z ω δ U C f)
    (rightLeg : YesMetaZFC.SetTheory.LargeCardinal.Steel_above_cut_leg_d Z ω δ V C g),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
    ∃ β L D q W,
      YesMetaZFC.SetTheory.InnerModel.Ja_value_d A β L ∧ YesMetaZFC.SetTheory.InnerModel.Ja_value_d B β L ∧ (∀ ξ, M.mem ξ δ ↔ M.mem ξ L ∧ M.IsOrdinal ξ) ∧
      (L = U ∨ M.mem L U) ∧ (L = V ∨ M.mem L V) ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A L D ∧ YesMetaZFC.SetTheory.InnerModel.Ra_cut_d B L D ∧
      M.IsSetInjectionFromTo I q L C ∧ M.IsRestrictionOf I q f L ∧ M.IsRestrictionOf I q g L ∧
      M.MemberSubset W ρ ∧ M.MemberSubset W δ ∧
      ¬ M.mem W L ∧ ¬ M.mem W U ∧ YesMetaZFC.SetTheory.InnerModel.Ra_s1_p_subset_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) ω c U ρ p W ∧
      (¬ ∃ x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x W f) ∧ (¬ ∃ x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x W q) ∧
      (∀ x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x W g ↔ x = W ∧ M.mem W V) := by
  exact @YesMetaZFC.SetTheory.InnerModel.Steel_first_projecting_layer_d.comparison_omission_l
