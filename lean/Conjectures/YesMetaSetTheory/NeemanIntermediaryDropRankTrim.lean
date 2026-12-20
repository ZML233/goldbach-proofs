import Conjectures.YesMetaSetTheory.NeemanOriginalTreeUltrapowerRow
import Conjectures.YesMetaSetTheory.NeemanIntermediaryDropRankTrim.IntermediaryOmegaBound
import Conjectures.YesMetaSetTheory.NeemanIntermediaryDropRankTrim.IntermediaryDropRank
import Conjectures.YesMetaSetTheory.NeemanIntermediaryDropRankTrim.IntermediaryRankImage
import Conjectures.YesMetaSetTheory.NeemanIntermediaryDropRankTrim.IntermediaryCopyRank
import Conjectures.YesMetaSetTheory.NeemanIntermediaryDropRankTrim.IntermediaryDropPostCopy
import Conjectures.YesMetaSetTheory.NeemanIntermediaryDropRankTrim.IntermediaryDropTrim

theorem Conjectures.YesMetaSetTheory.NeemanIntermediaryDropRankTrim :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω root len T Q G E Θ i n s a d b X R Y S P U p κ L F j θᵢ θₛ
      V A c B' R' b' r' N S₁ d₁ P₂ U₂ d₂ j₁ j₂ φ ψ π τ σ : M.Domain}
    (tree : YesMetaZFC.SetTheory.LargeCardinal.It_tree_d Z ω root len T Q G E)
    (witness : YesMetaZFC.SetTheory.LargeCardinal.It_drop_witness_d Z ω len Q G E Θ)
    (atStage : M.mem s len) (succ : M.SuccessorOf s n) (pred : YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T i s)
    (ownerRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n a Q) (parentRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i d Q) (targetRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s b Q)
    (edge : YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i s j) (moveRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n p E) (payload : YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ L F)
    (ownerModel : YesMetaZFC.SetTheory.Internal.Smem_d I a X R) (ownerTrans : M.TransitiveSet X) (ownerPower : YesMetaZFC.SetTheory.Internal.Sc_power_d X)
    (parentModel : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S) (parentTrans : M.TransitiveSet Y)
    (targetModel : YesMetaZFC.SetTheory.Internal.Smem_d I b P U) (targetTrans : M.TransitiveSet P)
    (before : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i θᵢ Θ) (after : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s θₛ Θ)
    (closure : YesMetaZFC.SetTheory.Internal.Sc_inaccessible_closure_d I ω Y) (crit : M.mem κ θᵢ)
    (switch : YesMetaZFC.SetTheory.LargeCardinal.It_witness_switch_d T G Θ s)
    (vMem : M.mem V Y) (vRank : YesMetaZFC.SetTheory.Vr_d Y θᵢ V) (vModel : YesMetaZFC.SetTheory.Internal.Smem_d I c V A)
    (copiedBottom : YesMetaZFC.SetTheory.Internal.Smem_d I b' B' R') (copiedUltra : YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω κ L F c b' r')
    (middle : YesMetaZFC.SetTheory.Internal.Smem_d I d₁ N S₁) (target : YesMetaZFC.SetTheory.Internal.Smem_d I d₂ P₂ U₂)
    (transN : M.TransitiveSet N) (transP₂ : M.TransitiveSet P₂)
    (left : YesMetaZFC.SetTheory.Internal.Smap_d I ω b' d₁ B' N π) (right : YesMetaZFC.SetTheory.Internal.Smap_d I ω d₁ d₂ N P₂ τ)
    (triangle : YesMetaZFC.SetTheory.LargeCardinal.It_comp_d π τ σ)
    (leftSquare : ∀ x x' y y', YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x' φ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y r' →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x' y' j₁ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y y' π)
    (rightSquare : ∀ x x' y y', YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x' ψ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y j₁ →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x' y' j₂ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y y' τ),
      ∃ W α w Q₀, M.IsOrdinalAddition I α θₛ ω ∧ M.mem W P ∧ YesMetaZFC.SetTheory.Vr_d P α W ∧
      M.mem W B' ∧ YesMetaZFC.SetTheory.Vr_d B' α W ∧ M.mem θₛ W ∧ YesMetaZFC.SetTheory.Internal.Smem_d I w W Q₀ ∧
      ∃ χ η α₁ α₂ W₁ W₂ b₁ R₁ b₂ R₂ π' τ' σ',
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d θₛ χ π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d χ η τ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d θₛ η σ ∧
        M.IsOrdinalAddition I α₁ χ ω ∧ M.IsOrdinalAddition I α₂ η ω ∧
        YesMetaZFC.SetTheory.Vr_d N α₁ W₁ ∧ YesMetaZFC.SetTheory.Vr_d P₂ α₂ W₂ ∧ M.mem W₁ N ∧ M.mem W₂ P₂ ∧
        M.mem χ W₁ ∧ M.mem η W₂ ∧ YesMetaZFC.SetTheory.Internal.Smem_d I b₁ W₁ R₁ ∧ YesMetaZFC.SetTheory.Internal.Smem_d I b₂ W₂ R₂ ∧
        M.IsRestrictionOf I π' π W ∧ M.IsRestrictionOf I τ' τ W₁ ∧ M.IsRestrictionOf I σ' σ W ∧
        YesMetaZFC.SetTheory.Internal.Smap_d I ω w b₁ W W₁ π' ∧ YesMetaZFC.SetTheory.Internal.Smap_d I ω b₁ b₂ W₁ W₂ τ' ∧
        YesMetaZFC.SetTheory.Internal.Smap_d I ω w b₂ W W₂ σ' ∧ YesMetaZFC.SetTheory.LargeCardinal.It_comp_d π' τ' σ' ∧
        (∀ x x' y y', M.mem x V → M.mem y W → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x' φ →
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y j → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x' y' j₁ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y y' π') ∧
        (∀ x x' y y', M.mem y W₁ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x' ψ →
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y j₁ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x' y' j₂ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y y' τ') := by
  intro M C Z I ω root len T Q G E Θ i n s a d b X R Y S P U p κ L F j θᵢ θₛ
    V A c B' R' b' r' N S₁ d₁ P₂ U₂ d₂ j₁ j₂ φ ψ π τ σ tree witness atStage succ pred
    ownerRow parentRow targetRow edge moveRow payload ownerModel ownerTrans ownerPower parentModel parentTrans
    targetModel targetTrans before after closure crit switch vMem vRank vModel copiedBottom copiedUltra
    middle target transN transP₂ left right triangle leftSquare rightSquare
  exact YesMetaZFC.SetTheory.LargeCardinal.It_tree_d.intermediary_drop_trim_l C tree witness atStage succ pred ownerRow parentRow targetRow edge moveRow payload
    ownerModel ownerTrans ownerPower parentModel parentTrans targetModel targetTrans before after closure crit
    switch vMem vRank vModel copiedBottom copiedUltra middle target transN transP₂ left right triangle leftSquare rightSquare
