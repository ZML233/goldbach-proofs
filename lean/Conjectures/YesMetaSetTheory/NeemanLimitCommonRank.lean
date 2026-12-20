import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial
import Conjectures.YesMetaSetTheory.NeemanLimitCommonRank.LimitRankAgreement

theorem Conjectures.YesMetaSetTheory.NeemanLimitCommonRank :
  (∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
      {ω c₀ α T Q G E β a c X R κ V : M.Domain},
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
    ∀ (tree : YesMetaZFC.SetTheory.LargeCardinal.It_tree_core_d Z ω c₀ α T Q G E) (hβ : M.mem β α) (lim : M.IsLimitOrdinal β)
      (ha : M.mem a β) (aβ : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a β T) (root : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a c Q) (mx : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
      (tx : M.TransitiveSet X) (hV : M.mem V X) (rank : YesMetaZFC.SetTheory.Vr_d X κ V)
      (literal : ∀ d, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d β d Q → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I d)
      (anchors : ∀ i, M.mem i β → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i β T → ∃ k f b Y S,
        M.mem k β ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d k β T ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i k T ∧ YesMetaZFC.SetTheory.LargeCardinal.It_map_d G a k f ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d k b Q ∧
        YesMetaZFC.SetTheory.Internal.Smem_d I b Y S ∧ M.TransitiveSet Y ∧ M.mem V Y ∧ YesMetaZFC.SetTheory.Vr_d Y κ V ∧
        (∀ x, M.mem x κ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x f) ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d κ κ f),
      ∃ d N W r, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d β d Q ∧ YesMetaZFC.SetTheory.Internal.Smem_d I d N W ∧ M.TransitiveSet N ∧ YesMetaZFC.SetTheory.LargeCardinal.It_map_d G a β r ∧
        M.mem V N ∧ YesMetaZFC.SetTheory.Vr_d N κ V ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d κ κ r ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d V V r ∧
        ∀ x, M.mem x V → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x r) ∧
  (∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
      {ω c₀ α T Q G E B H a c X R d N W P q b ρ σ V : M.Domain},
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
    ∀ (tree : YesMetaZFC.SetTheory.LargeCardinal.It_tree_d Z ω c₀ α T Q G E) (branch : YesMetaZFC.SetTheory.LargeCardinal.It_branch_d α T B)
      (labels : YesMetaZFC.SetTheory.LargeCardinal.It_rho_labels_d Z α H) (moves : YesMetaZFC.SetTheory.LargeCardinal.It_rho_moves_d Z ω T Q G E B H)
      (ha : M.mem a B) (root : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a c Q) (mx : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (tx : M.TransitiveSet X)
      (label : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d q ρ H) (higher : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b σ H) (qb : M.mem q b) (ba : M.mem b a)
      (hρX : M.mem ρ X) (hV : M.mem V X) (rank : YesMetaZFC.SetTheory.Vr_d X ρ V)
      (mn : YesMetaZFC.SetTheory.Internal.Smem_d I d N W) (tn : M.TransitiveSet N) (cone : YesMetaZFC.SetTheory.LargeCardinal.It_cone_d I ω B Q G d N W P)
      (anchors : ∀ i, M.mem i B → ∃ k e Y S,
        M.mem k B ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i k T ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a k T ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d k e Q ∧
        YesMetaZFC.SetTheory.Internal.Smem_d I e Y S ∧ M.TransitiveSet Y ∧ M.mem V Y ∧ YesMetaZFC.SetTheory.Vr_d Y ρ V),
      ∀ r, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a r P → M.mem V N ∧ YesMetaZFC.SetTheory.Vr_d N ρ V ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ρ ρ r ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d V V r ∧
        ∀ x, M.mem x V → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x r) := by
  constructor
  · intro M Z ω c₀ α T Q G E β a c X R κ V
    dsimp only
    intro tree hβ lim ha aβ root mx tx hV rank literal anchors
    exact YesMetaZFC.SetTheory.LargeCardinal.It_tree_core_d.limit_common_rank_l
      Z tree hβ lim ha aβ root mx tx hV rank literal anchors
  · intro M Z ω c₀ α T Q G E B H a c X R d N W P q b ρ σ V
    dsimp only
    intro tree branch labels moves ha root mx tx label higher qb ba hρX hV rank mn tn cone anchors
    exact YesMetaZFC.SetTheory.LargeCardinal.It_tree_d.rho_branch_common_rank_l
      Z tree branch labels moves ha root mx tx label higher qb ba hρX hV rank mn tn cone anchors
