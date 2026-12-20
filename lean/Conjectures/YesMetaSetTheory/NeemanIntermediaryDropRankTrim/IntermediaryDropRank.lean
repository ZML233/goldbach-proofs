import Conjectures.YesMetaSetTheory.NeemanIntermediaryDropRankTrim.IntermediaryOmegaBound
import Conjectures.YesMetaSetTheory.NeemanOriginalTreeUltrapowerRow.IntermediaryTreeSuccessor
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RankAgreement
import YesMetaZFC.SetTheory.CumulativeRelativeRestriction

/-! # 原树严格下降后继的实际秩截取

在原树的同一条入边上读取降落和规整秩层的超幂。目标模型内部正则性支配
其自身的有限加法图，从而在截取超幂内部实现新标签以上的极限秩层。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 图 15 的左下方使用原超幂的真实后继秩层。返回的短边仍是原边的限制，
    供 §4.2.6(8) 在新标签以上的切片内应用原常值方块。 -/
theoremₛ It_tree_d.intermediary_drop_rank_l
    {ω root len T Q G E Θ i n s a d b X R Y S P U p κ L F j θᵢ θₛ : M.Domain}
    (tree : It_tree_d (ZFC.models_zf_l C) ω root len T Q G E)
    (witness : It_drop_witness_d (ZFC.models_zf_l C) ω len Q G E Θ)
    (atStage : M.mem s len) (succ : M.SuccessorOf s n) (pred : It_pred_d T i s)
    (ownerRow : Rd_entry_d n a Q) (parentRow : Rd_entry_d i d Q) (targetRow : Rd_entry_d s b Q)
    (edge : It_map_d G i s j) (moveRow : Rd_entry_d n p E) (payload : It_payload_d p κ L F)
    (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) a X R) (ownerTrans : M.TransitiveSet X) (ownerPower : Sc_power_d X)
    (parentModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d Y S) (parentTrans : M.TransitiveSet Y)
    (targetModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) b P U) (targetTrans : M.TransitiveSet P)
    (before : Rd_entry_d i θᵢ Θ) (after : Rd_entry_d s θₛ Θ)
    (closure : Sc_inaccessible_closure_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω Y) (crit : M.mem κ θᵢ)
    (switch : It_witness_switch_d T G Θ s) :
    ∃ V B W α β c₀ R₀ K₀ c₁ R₁ K₁ c₂ R₂ r,
      M.mem V Y ∧ Vr_d Y θᵢ V ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c₀ V R₀ ∧ Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ K₀ V R₀ ∧
      Em_source_d ω κ L V F ∧ Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ L V F ∧
      M.mem β P ∧ Rd_entry_d θᵢ β j ∧ M.mem B P ∧ Vr_d P β B ∧ Sc_regular_d P β ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c₁ B R₁ ∧ Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω ω K₁ B R₁ ∧
      It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ L F c₀ c₁ r ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω c₀ c₁ V B r ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) r j V ∧
      M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) α θₛ ω ∧ M.IsLimitOrdinal α ∧ M.mem θₛ α ∧ M.mem α β ∧
      M.mem α B ∧ M.mem W B ∧ Vr_d B α W ∧ Vr_d P α W ∧ M.mem θₛ W ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c₂ W R₂ := by
  obtain_dep ⟨_, _, _, ordκ, K, y, parentSource, family, coherent, ultra, image, inaccessibleImage, branch, _⟩ :=
    tree.intermediary_ultra_row_l (ZFC.models_zf_l C) witness atStage succ pred ownerRow parentRow targetRow edge moveRow payload
      ownerModel ownerTrans ownerPower parentModel parentTrans targetModel targetTrans before after
  have inaccessible := witness.inaccessible i d Y S θᵢ parentRow parentModel before
  obtain_dep ⟨regular, sizes⟩ := closure θᵢ inaccessible
  obtain_dep ⟨V, _, hV, rankV, _, _⟩ := sizes.level
  have hκV := rankV.ordinal_subset_l (ZFC.models_zf_l C) parentTrans hV κ crit
  obtain_dep ⟨limθ, K₀, c₀, R₀, β, B, c₁, R₁, r, cut, src, hβ, imageβ, hB, rankB, regβ, trg,
    short, rest, K₁, next⟩ :=
    it_ultra_rank_l C parentSource family coherent parentModel targetModel ultra hV rankV regular hκV ordκ
  have cutAgree : Ea_agree_d ω κ Y V := fun n D A hn hd sub =>
    (parentSource.rank_agree_l (ZFC.models_zf_l C) hV rankV limθ hκV n D A hn hd sub).symm
  have elementary := ultra.elementary_l (ZFC.models_zf_l C) parentModel.1 targetModel.1
  have eq := elementary.1.1.1.2 θᵢ y β image imageβ
  subst y
  obtain_dep ⟨P', U', K', model', targetSource⟩ :=
    (tree.sources s b targetRow).mem_l (ZFC.models_zf_l C) ⟨P, U, targetModel, targetTrans⟩
  obtain_dep ⟨eP, eU⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) model'.1 targetModel.1
  subst P' U'
  have limβ := inaccessibleImage.limit_l (ZF.modelsKP (ZFC.models_zf_l C)) targetTrans (targetSource.algebra_l (ZF.modelsKP (ZFC.models_zf_l C))).pair
  have ωβ := rankB.ordinal_height_l (ZFC.models_zf_l C) targetTrans hB (tree.omega.isOrdinal (ZF.modelsKP (ZFC.models_zf_l C))) next.omega_mem
  obtain_dep ⟨α, _, _, sum, limα, θₛα, αβ, _, _, _, _⟩ :=
    it_intermediary_omega_bound_l (ZFC.models_zf_l C) targetSource targetModel hβ limβ (branch.mp switch) (regβ ω ωβ)
  have αB := rankB.ordinal_subset_l (ZFC.models_zf_l C) targetTrans hB α αβ
  have history := rankB
  obtain_dep ⟨D, H, hD, hH, cert⟩ := history
  obtain_dep ⟨W, wD, αW⟩ := (cert B hB).2.1.2.1 α αβ
  have wP := targetTrans D hD W wD
  have rankW := sc_rank_stage_l (ZFC.models_zf_l C) tree.omega targetTrans targetModel targetSource.theory hB hD hH cert αβ αW
  obtain_dep ⟨wB, rankWB⟩ := rankB.rank_l (ZFC.models_zf_l C) targetTrans hB limβ αB wP rankW
  have θₛW := rankW.ordinal_subset_l (ZFC.models_zf_l C) targetTrans wP θₛ θₛα
  obtain_dep ⟨c₂, R₂, mdl, mem⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) ⟨θₛ, θₛW⟩
  exact ⟨V, B, W, α, β, c₀, R₀, K₀, c₁, R₁, K₁, c₂, R₂, r, hV, rankV, src, cut,
    family.transfer_l cutAgree, coherent.transfer_l (ZFC.models_zf_l C) cutAgree, hβ, imageβ, hB, rankB, regβ, trg, next, short, short.elementary_l (ZFC.models_zf_l C) src.1 trg.1, rest,
    sum, limα, θₛα, αβ, αB, wB, rankWB, rankW, θₛW, mdl, mem⟩

end YesMetaZFC.SetTheory.LargeCardinal
