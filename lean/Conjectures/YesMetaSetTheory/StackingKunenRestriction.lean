import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.SetTheory.Collapse.NumericReference
import Conjectures.YesMetaSetTheory.StackingKunenRestriction.CriticalTrace

theorem Conjectures.YesMetaSetTheory.StackingKunenRestriction :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {ω X R Y S c d π : M.Domain}
      (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y),
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
    ∀ (src : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (dst : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
      (map : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d X Y π)
      (ny : Nonempty {x // M.mem x Y})
      (nx : Nonempty {x // M.mem x X})
      (kx : (YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx).Models YesMetaZFC.SetTheory.KP) (ky : (YesMetaZFC.SetTheory.InnerModel.rt_model_l Y ny).Models YesMetaZFC.SetTheory.KP)
      (sep : YesMetaZFC.SetTheory.Sep_schema_d (YesMetaZFC.SetTheory.InnerModel.rt_model_l Y ny))
      {κ κImage P Q : M.Domain} (κX : M.mem κ X) (pX : M.mem P X)
      (shift : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d κ κImage π) (above : M.mem κ κImage) (pImage : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d P Q π)
      (fixed : ∀ i, M.mem i κ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i i π)
      (transP : M.TransitiveSet P)
      (small : ∃ f : (YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx).Domain,
        (YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx).IsSetInjectionFromTo (YesMetaZFC.SetTheory.InnerModel.kp_pair_l kx) f ⟨P, pX⟩ ⟨κ, κX⟩),
      M.mem P Y ∧ ∃ h, M.mem h Y ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d P Q h ∧
        ∀ x y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y h ↔ M.mem x P ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y π := by
  exact @YesMetaZFC.SetTheory.InnerModel.Stacking.stacking_kunen_restriction_l
