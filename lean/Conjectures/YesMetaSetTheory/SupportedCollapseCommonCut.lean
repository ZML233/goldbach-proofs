import YesMetaZFC.SetTheory.Collapse.TransitiveImage
import Conjectures.YesMetaSetTheory.SupportedCollapseCommonCut.Proof

theorem Conjectures.YesMetaSetTheory.SupportedCollapseCommonCut :
    ∀ {M : YesMetaZFC.SetTheory.Structure}, M.Models YesMetaZFC.SetTheory.KPi → ∀ {H H' B B' F F' T : M.Domain}, YesMetaZFC.SetTheory.Mc_iso_d H B F → YesMetaZFC.SetTheory.Mc_iso_d H' B' F' → M.TransitiveSet B → M.TransitiveSet B' → M.TransitiveSet T → (∀ (x : M.Domain), M.mem x T → (M.mem x H ↔ M.mem x H')) → ∃ A C G, (∀ (x : M.Domain), M.mem x A ↔ M.mem x H ∧ M.mem x T) ∧ M.TransitiveSet C ∧ YesMetaZFC.SetTheory.Mc_iso_d A C G ∧ M.MemberSubset C B ∧ M.MemberSubset C B' ∧ (∀ (x y : M.Domain), YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y G ↔ M.mem x T ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y F) ∧ ∀ (x y : M.Domain), YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y G ↔ M.mem x T ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y F' :=
  @YesMetaZFC.SetTheory.Mc_iso_d.common_cut_l
