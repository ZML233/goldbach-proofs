import YesMetaZFC.SetTheory.InnerModel.Jensen.Hierarchy
import Conjectures.YesMetaSetTheory.SharpJensenUncountableCardinalHeight.PureFormulaMeasurableHeight

theorem Conjectures.YesMetaSetTheory.SharpJensenUncountableCardinalHeight :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC) {ω κ X : M.Domain}, M.IsOmega ω → YesMetaZFC.SetTheory.Structure.IsCardinal (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l ZC))) κ → M.mem ω κ → YesMetaZFC.SetTheory.InnerModel.Jh_value_d κ X → ∀ (x : M.Domain), M.mem x κ ↔ M.mem x X ∧ M.IsOrdinal x := by
  exact @YesMetaZFC.SetTheory.InnerModel.jh_uncountable_cardinal_height_l
