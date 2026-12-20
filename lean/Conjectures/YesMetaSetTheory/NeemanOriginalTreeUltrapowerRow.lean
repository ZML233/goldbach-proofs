import Conjectures.YesMetaSetTheory.NeemanCanonicalSwitchLimit
import YesMetaZFC.SetTheory.LargeCardinal.Extender.StrengthAgreement
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial
import Conjectures.YesMetaSetTheory.NeemanOriginalTreeUltrapowerRow.IntermediaryHullSource
import Conjectures.YesMetaSetTheory.NeemanOriginalTreeUltrapowerRow.IntermediaryCopyValues
import Conjectures.YesMetaSetTheory.NeemanOriginalTreeUltrapowerRow.IntermediaryCopyTriangle
import Conjectures.YesMetaSetTheory.NeemanOriginalTreeUltrapowerRow.IntermediaryMiddleUltrapower
import Conjectures.YesMetaSetTheory.NeemanOriginalTreeUltrapowerRow.IntermediaryDropMaps
import Conjectures.YesMetaSetTheory.NeemanOriginalTreeUltrapowerRow.IntermediarySuccessor
import Conjectures.YesMetaSetTheory.NeemanOriginalTreeUltrapowerRow.IntermediarySourceTable
import Conjectures.YesMetaSetTheory.NeemanOriginalTreeUltrapowerRow.IntermediaryDropSuccessor
import Conjectures.YesMetaSetTheory.NeemanOriginalTreeUltrapowerRow.IntermediaryHullCollapse
import Conjectures.YesMetaSetTheory.NeemanOriginalTreeUltrapowerRow.IntermediaryTreeSuccessor

theorem Conjectures.YesMetaSetTheory.NeemanOriginalTreeUltrapowerRow :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {ω root len T Q G E Θ i n s a d b X R Y S P U p κ L F j θᵢ θₛ : M.Domain}
    (tree : YesMetaZFC.SetTheory.LargeCardinal.It_tree_d Z ω root len T Q G E)
    (witness : YesMetaZFC.SetTheory.LargeCardinal.It_drop_witness_d Z ω len Q G E Θ)
    (atStage : M.mem s len) (succ : M.SuccessorOf s n) (pred : YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T i s)
    (ownerRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n a Q) (parentRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i d Q) (targetRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s b Q)
    (edge : YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i s j) (moveRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n p E) (payload : YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ L F)
    (ownerModel : YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) a X R) (ownerTrans : M.TransitiveSet X) (ownerPower : YesMetaZFC.SetTheory.Internal.Sc_power_d X)
    (parentModel : YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) d Y S) (parentTrans : M.TransitiveSet Y)
    (targetModel : YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) b P U) (targetTrans : M.TransitiveSet P)
    (before : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i θᵢ Θ) (after : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s θₛ Θ),
    YesMetaZFC.SetTheory.LargeCardinal.It_active_d Z ω a d b j p ∧ YesMetaZFC.SetTheory.LargeCardinal.It_local_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω X R κ L F ∧ YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ X Y ∧ M.IsOrdinal κ ∧
    ∃ K y, YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω κ K Y S ∧ YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L Y F ∧ YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω κ L Y F ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω κ L F d b j ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d θᵢ y j ∧ YesMetaZFC.SetTheory.Internal.Sc_inaccessible_d ω P y ∧
      (YesMetaZFC.SetTheory.LargeCardinal.It_witness_switch_d T G Θ s ↔ M.mem θₛ y) ∧ (¬ YesMetaZFC.SetTheory.LargeCardinal.It_witness_switch_d T G Θ s ↔ θₛ = y) := by
  intro M Z ω root len T Q G E Θ i n s a d b X R Y S P U p κ L F j θᵢ θₛ tree witness atStage succ pred ownerRow parentRow targetRow edge moveRow payload ownerModel ownerTrans ownerPower parentModel parentTrans targetModel targetTrans before after
  exact YesMetaZFC.SetTheory.LargeCardinal.It_tree_d.intermediary_ultra_row_l Z tree witness atStage succ pred ownerRow parentRow targetRow edge moveRow payload ownerModel ownerTrans ownerPower parentModel parentTrans targetModel targetTrans before after
