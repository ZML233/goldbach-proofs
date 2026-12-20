import Conjectures.YesMetaSetTheory.NeemanSelfJustifyingLimits
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ReturnFactor
import Conjectures.YesMetaSetTheory.NeemanCanonicalSwitchLimit.ShrubCanonicalLimit

theorem Conjectures.YesMetaSetTheory.NeemanCanonicalSwitchLimit :
  (∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
      {ω c₀ α T Q G E Θ β : M.Domain},
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
    let switch := fun (s : M.Domain) =>
      ∃ n k f θₖ θₛ y, M.SuccessorOf s n ∧ YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T k s ∧ YesMetaZFC.SetTheory.LargeCardinal.It_map_d G k s f ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d k θₖ Θ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s θₛ Θ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d θₖ y f ∧ M.mem θₛ y
    ∀
      (witness : YesMetaZFC.SetTheory.LargeCardinal.It_drop_witness_d Z ω α Q G E Θ)
      (tree : YesMetaZFC.SetTheory.LargeCardinal.It_tree_core_d Z ω c₀ α T Q G E)
      (literal : ∀ i c, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I c)
      (hβ : M.mem β α) (lim : M.IsLimitOrdinal β),
      ∃ S D C L d N W P A p H R q,
        (∀ s, M.mem s S ↔ switch s) ∧
        (∀ s n k f θₖ θₛ y, M.SuccessorOf s n → YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T k s → YesMetaZFC.SetTheory.LargeCardinal.It_map_d G k s f →
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d k θₖ Θ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s θₛ Θ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d θₖ y f →
          (M.mem s S ↔ M.mem θₛ y) ∧ (¬ M.mem s S ↔ θₛ = y)) ∧
        YesMetaZFC.SetTheory.Finite_d I ω D ∧
        (∀ i, M.mem i D ↔ M.mem i β ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i β T ∧ M.mem i S) ∧
        (∀ i, M.mem i C ↔ M.mem i β ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i β T ∧ ∀ s, M.mem s D → M.mem s i) ∧
        (∀ i j, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j L ↔ M.mem i C ∧ M.mem j C ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j T) ∧
        (∀ i, M.mem i β → ∃ j, M.mem j C ∧ M.mem i j) ∧
        (∀ i s, M.mem i C → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i s T → M.mem s β → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s β T → ¬ M.mem s S) ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d β d Q ∧ YesMetaZFC.SetTheory.LargeCardinal.It_cone_d I ω C Q G d N W P ∧
        (∀ i f, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f P ↔ M.mem i C ∧ YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i β f) ∧
        YesMetaZFC.SetTheory.LargeCardinal.It_system_d C L Q G A p H R ∧ YesMetaZFC.SetTheory.Internal.Di_limit_d A p H R q N W ∧
        ∀ a i x y, YesMetaZFC.SetTheory.KPair_d M a i x →
          (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a y q ↔ M.mem a A ∧ ∃ f, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f P ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f)) := by
  intro M Z ω c₀ α T Q G E Θ β
  dsimp only
  intro witness tree literal hβ lim
  exact YesMetaZFC.SetTheory.LargeCardinal.It_drop_witness_d.canonical_switch_limit_l
    Z witness tree literal hβ lim
