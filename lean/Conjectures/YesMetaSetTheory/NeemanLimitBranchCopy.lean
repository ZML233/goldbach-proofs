import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ReturnFactor
import Conjectures.YesMetaSetTheory.NeemanLimitBranchCopy.BranchLimitCopy

theorem Conjectures.YesMetaSetTheory.NeemanLimitBranchCopy :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
      {ω α T Q G E c₀ θ U Q' G' E' d₀ S φ copies c : M.Domain},
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
    ∀ (source : YesMetaZFC.SetTheory.LargeCardinal.It_tree_d Z ω c₀ α T Q G E)
      (target : YesMetaZFC.SetTheory.LargeCardinal.It_tree_d Z ω d₀ θ U Q' G' E')
      (hα : M.IsLimitOrdinal α)
      (inside : M.MemberSubset S α)
      (cofinal : ∀ i, M.mem i α → ∃ j, M.mem j S ∧ (i = j ∨ M.mem i j))
      (indices : M.IsSetFunctionFromTo I φ S θ)
      (onto : M.IsSetSurjectiveOnto I φ S θ)
      (monotone : ∀ i j ξ η, M.mem i j → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i ξ φ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j η φ →
        ξ = η ∨ M.mem ξ η)
      (treeOrder : ∀ i j ξ η, M.mem i j → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i ξ φ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j η φ →
        (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j T ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ξ η U))
      (rows : M.IsSetFunction I copies) (domain : M.IsDomainOf I S copies)
      (copy : ∀ i ξ π a X R d Y V, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i ξ φ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i π copies →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a Q → YesMetaZFC.SetTheory.Internal.Smdl_d I a X R → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ξ d Q' → YesMetaZFC.SetTheory.Internal.Smdl_d I d Y V →
        YesMetaZFC.SetTheory.Internal.Smap_d I ω a d X Y π)
      (squares : ∀ i j ξ η π ψ f g, M.mem i j → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i ξ φ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j η φ →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i π copies → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j ψ copies → YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i j f → YesMetaZFC.SetTheory.LargeCardinal.It_map_d G' ξ η g →
        ∀ x y t u, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x t π → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d t u g → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y u ψ)
      (well : YesMetaZFC.SetTheory.LargeCardinal.It_wf_branch_d Z ω θ U Q' G' c),
      ∃ b a X V K d N W P σ,
        YesMetaZFC.SetTheory.LargeCardinal.It_wf_branch_d Z ω α T Q G b ∧
        (∀ i, M.mem i b ↔ ∃ j ξ, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j T ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j ξ φ ∧ M.mem ξ c) ∧
        (∀ i ξ, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i ξ φ → (M.mem i b ↔ M.mem ξ c)) ∧
        YesMetaZFC.SetTheory.Internal.Smem_d I a X V ∧ M.TransitiveSet X ∧ YesMetaZFC.SetTheory.LargeCardinal.It_cone_d I ω b Q G a X V K ∧
        YesMetaZFC.SetTheory.Internal.Smem_d I d N W ∧ M.TransitiveSet N ∧ YesMetaZFC.SetTheory.LargeCardinal.It_cone_d I ω c Q' G' d N W P ∧
        YesMetaZFC.SetTheory.Internal.Smap_d I ω a d X N σ ∧
        ∀ i ξ π f g, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i ξ φ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i π copies →
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f K → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ξ g P →
          ∃ u, YesMetaZFC.SetTheory.LargeCardinal.It_comp_d π g u ∧ YesMetaZFC.SetTheory.LargeCardinal.It_comp_d f σ u :=
  @YesMetaZFC.SetTheory.LargeCardinal.It_tree_d.copy_limit_from_branch_l
