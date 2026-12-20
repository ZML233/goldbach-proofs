import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstCore
import Conjectures.YesMetaSetTheory.SteelFirstProjectingLayer.FirstProjectingLayer
import Conjectures.YesMetaSetTheory.SteelFirstProjectingLayer.ProjectingLayerAgreement

theorem Conjectures.YesMetaSetTheory.SteelFirstProjectingLayer :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {ω A δ α Y P c R ξ W : M.Domain},
  let k := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l k
  let sound := fun (U Q σ q : M.Domain) => ∃ T b L,
    (∀ x, M.mem x T ↔ M.mem x σ ∨ x = q) ∧ M.IsOrdinal b ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d Q b U L ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_sw_hull_d k ω Q U L T U
  let projecting := fun (a U Q d S σ q : M.Domain) =>
    YesMetaZFC.SetTheory.InnerModel.Ja_value_d A a U ∧ M.MemberSubset δ U ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A U Q ∧
      YesMetaZFC.SetTheory.Internal.Spred_d I d U Q S ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_p1_d k ω d U σ q ∧ M.mem σ δ ∧ sound U Q σ q
  M.IsOmega ω → M.IsOrdinal δ → M.IsOrdinal α →
  YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α Y → M.MemberSubset δ Y →
  YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A Y P →
  YesMetaZFC.SetTheory.Internal.Spred_d I c Y P R →
  M.mem ξ δ → ¬ M.mem W Y →
  YesMetaZFC.SetTheory.InnerModel.Ra_s1_subset_d I ω c Y ξ W →
  (∀ r p, YesMetaZFC.SetTheory.InnerModel.Ra_p1_d k ω c Y r p → sound Y P r p) →
  ∃ a U Q d S ρ p, (a = α ∨ M.mem a α) ∧ M.IsOrdinal a ∧ projecting a U Q d S ρ p ∧
    ∀ b, M.mem b a → ∀ V Q' d' S' σ q, ¬ projecting b V Q' d' S' σ q := by
  intro M Z ω A δ α Y P c R ξ W k I sound projecting hw oδ oa level sub trace src
    below absent defined hull
  obtain ⟨a,U,Q,d,S,ρ,p,bound,first⟩ :=
    YesMetaZFC.SetTheory.InnerModel.steel_first_projecting_layer_of_omission_l Z
      hw oδ oa level sub trace src below absent defined hull
  exact ⟨a,U,Q,d,S,ρ,p,bound,first.ordinal,first.layer,first.earlier⟩
