import Conjectures.YesMetaSetTheory.NeemanLimitCommonRank
import YesMetaZFC.SetTheory.Collapse.Uniqueness
import Conjectures.YesMetaSetTheory.NeemanEnumeratedRankAgreement.EnumeratedRankAgreement

theorem Conjectures.YesMetaSetTheory.NeemanEnumeratedRankAgreement :
  (∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
      {ω c₀ α T Q G E B H a c X R d N W P b σ ℓ V : M.Domain},
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
    ∀
      (tree : YesMetaZFC.SetTheory.LargeCardinal.It_tree_d Z ω c₀ α T Q G E) (branch : YesMetaZFC.SetTheory.LargeCardinal.It_branch_d α T B)
      (labels : YesMetaZFC.SetTheory.LargeCardinal.It_rho_labels_d Z α H) (moves : YesMetaZFC.SetTheory.LargeCardinal.It_rho_moves_d Z ω T Q G E B H)
      (ha : M.mem a B) (root : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a c Q) (mx : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (tx : M.TransitiveSet X)
      (label : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b σ H) (ba : M.mem b a) (low : M.MemberSubset σ X)
      (hℓ : M.mem ℓ σ) (hV : M.mem V X) (rank : YesMetaZFC.SetTheory.Vr_d X ℓ V) (sizes : YesMetaZFC.SetTheory.Internal.Sc_rank_size_d I X σ)
      (mn : YesMetaZFC.SetTheory.Internal.Smem_d I d N W) (tn : M.TransitiveSet N) (cone : YesMetaZFC.SetTheory.LargeCardinal.It_cone_d I ω B Q G d N W P),
      ∀ r, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a r P → M.mem V N ∧ YesMetaZFC.SetTheory.Vr_d N ℓ V ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ℓ ℓ r ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d V V r ∧ ∀ x, M.mem x V → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x r) := by
  intro M Z ω c₀ α T Q G E B H a c X R d N W P b σ ℓ V
  dsimp only
  intro tree branch labels moves ha root mx tx label ba low hℓ hV rank sizes mn tn cone
  exact YesMetaZFC.SetTheory.LargeCardinal.It_tree_d.rho_branch_enumerated_rank_l
    Z tree branch labels moves ha root mx tx label ba low hℓ hV rank sizes mn tn cone
