import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryInput
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ReturnFactor
import Conjectures.YesMetaSetTheory.IterationLimitPrefix.Proof

theorem Conjectures.YesMetaSetTheory.IterationLimitPrefix :
    ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {ω c₀ α T Q G E β : M.Domain}, YesMetaZFC.SetTheory.LargeCardinal.It_tree_core_d Z ω c₀ α T Q G E → M.mem β α → M.IsLimitOrdinal β → ∃ U Q' G' E' B c X R P, YesMetaZFC.SetTheory.LargeCardinal.It_tree_core_d Z ω c₀ β U Q' G' E' ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d β c Q ∧ YesMetaZFC.SetTheory.LargeCardinal.It_branch_d β U B ∧ (∀ (i : M.Domain), M.mem i B ↔ M.mem i β ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i β T) ∧ YesMetaZFC.SetTheory.LargeCardinal.It_cone_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω B Q' G' c X R P ∧ (∀ (i f : M.Domain), YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f P ↔ M.mem i B ∧ YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i β f) ∧ (YesMetaZFC.SetTheory.Wf_rel_d X R → YesMetaZFC.SetTheory.LargeCardinal.It_wf_branch_d Z ω β U Q' G' B) :=
  @YesMetaZFC.SetTheory.LargeCardinal.It_tree_core_d.limit_prefix_l
