import YesMetaZFC.SetTheory.LargeCardinal.Extender.Ultrapower
import YesMetaZFC.SetTheory.CountableChoice
import YesMetaZFC.SetTheory.FunctionCoordinates
import Conjectures.YesMetaSetTheory.StackingThreadTopExtenderRepresentativeSequence.TopExtenderRepresentatives

theorem Conjectures.YesMetaSetTheory.StackingThreadTopExtenderRepresentativeSequence :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {ω κ L X R U J O P A₀ p T V q C W s : M.Domain}
    (hw : M.IsOmega ω) (dc : YesMetaZFC.SetTheory.Dc_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X U)
    (system : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω κ L X R U J O P A₀ p T V)
    (limit : YesMetaZFC.SetTheory.Internal.Di_limit_d A₀ p T V q C W) (seq : YesMetaZFC.SetTheory.InnerModel.Fn0_d ω C s),
    ∃ A F, YesMetaZFC.SetTheory.InnerModel.Fn0_d ω J A ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d ω X F ∧
      ∀ i a f x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a A → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f F → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x s → YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d q a f x := by
  exact @YesMetaZFC.SetTheory.Ideal.stacking_top_representative_sequence_l
