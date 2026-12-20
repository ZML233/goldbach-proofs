import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.Model.SetTheory.Embedding.Range
import YesMetaZFC.Model.SetTheory.Embedding.TransitiveRestriction
import Conjectures.YesMetaSetTheory.StackingKunenComposition.CollapseWitness

theorem Conjectures.YesMetaSetTheory.StackingKunenComposition :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
    ∀ {ω X Y R S c d π P Q H T χ χ' h Stack p e t Rₚ Rₑ Rₜ : M.Domain}
      (wf : WellFounded M.mem)
      (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
      (src : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (dst : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
      (πmap : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d X Y π)
      (trP : M.TransitiveSet P) (trStack : M.TransitiveSet Stack)
      (trH : M.TransitiveSet H) (trT : M.TransitiveSet T)
      (pCode : YesMetaZFC.SetTheory.Internal.Smem_d I p P Rₚ) (hCode : YesMetaZFC.SetTheory.Internal.Smem_d I e H Rₑ) (tCode : YesMetaZFC.SetTheory.Internal.Smem_d I t T Rₜ)
      (χmap : YesMetaZFC.SetTheory.Internal.Smap_d I ω p e P H χ)
      (cover : ∀ a, M.mem a Stack → ∃ b, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b a χ)
      (pImage : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d P Q π) (hImage : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d H T π)
      (χImage : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d χ χ' π)
      (pY : M.mem P Y) (hY : M.mem h Y) (hFn : YesMetaZFC.SetTheory.InnerModel.Fn0_d P Q h)
      (restrict : ∀ x y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y h ↔ M.mem x P ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y π)
      (ny : Nonempty {x // M.mem x Y}) (ky : (YesMetaZFC.SetTheory.InnerModel.rt_model_l Y ny).Models YesMetaZFC.SetTheory.KP),
      ∃ k, M.mem k Y ∧ YesMetaZFC.SetTheory.Internal.Smap_d I ω p t P T k ∧
        (∀ x z, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x z k ↔
          M.mem x P ∧ ∃ y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y z χ') ∧
        M.MemberSubset Stack P ∧
        (∀ x, M.mem x Stack → ∀ z, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x z k ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x z π) := by
  exact @YesMetaZFC.SetTheory.InnerModel.Stacking.stacking_kunen_certifying_graph_l
