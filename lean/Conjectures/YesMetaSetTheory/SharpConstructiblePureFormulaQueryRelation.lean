import YesMetaZFC.SetTheory.InnerModel.Jensen.ZF.Model
import Conjectures.YesMetaSetTheory.SharpConstructiblePureFormulaQueryRelation.PureFormulaQuery

theorem Conjectures.YesMetaSetTheory.SharpConstructiblePureFormulaQueryRelation :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {ω D : M.Domain} (hw : M.IsOmega ω) (hD : YesMetaZFC.SetTheory.InnerModel.L_d D),
  let L := YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let J := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
    (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.InnerModel.l_model_zf_l Z))
  let table := fun (N : YesMetaZFC.SetTheory.Structure)
      (K : YesMetaZFC.SetTheory.kpair_convention_l.Interpretation N) (w d G : N.Domain) =>
    N.IsSetRelation K G ∧ ∀ a n, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a n G ↔
      N.mem n w ∧ ∃ l F r q b : N.Domain,
        YesMetaZFC.SetTheory.Internal.Sformula_d K w a l F r ∧
        YesMetaZFC.SetTheory.Internal.Sbound_d K F n ∧
        YesMetaZFC.SetTheory.Internal.Sc_num_d K w a q ∧
        YesMetaZFC.SetTheory.Oc_pair_d K q n b ∧ N.mem b d
  ∃ w d G : L.Domain, w.val = ω ∧ d.val = D ∧ L.IsOmega w ∧
    table L J w d G ∧ table M I ω D G.val ∧
    ∀ H : M.Domain, table M I ω D H → H = G.val := by
  exact fun {M} Z {ω D} hw hD => by
    obtain ⟨w, d, G, hω, hD', hwL, inner, outer⟩ :=
      YesMetaZFC.SetTheory.InnerModel.sharp_query_table_constructible_l Z hw hD
    refine ⟨w, d, G, hω, hD', hwL, ⟨inner.relation, inner.rows⟩,
      ⟨outer.relation, outer.rows⟩, ?_⟩
    intro H hH
    exact YesMetaZFC.SetTheory.InnerModel.Sharp_query_table_d.unique_l Z
      ⟨hH.1, hH.2⟩ outer
