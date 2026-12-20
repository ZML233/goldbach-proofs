import Conjectures.YesMetaSetTheory.NeemanIntermediaryDropRankTrim.IntermediaryDropPostCopy

/-! # 原树严格下降行的复制截取

相对秩历史及字面隶属码的唯一性识别复制出发的前驱截取。
由此可以直接从原树的入边读回截取方块，并在两处复制目标读出标签加 ω 的模型。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 图 15 的底边从严格下降行读出。给定已构造的复制两腿，返回两个标签截取和原树的常值方块。 -/
theoremₛ It_tree_d.intermediary_drop_trim_l
    {ω root len T Q G E Θ i n s a d b X R Y S P U p κ L F j θᵢ θₛ
      V A c B' R' b' r' N S₁ d₁ P₂ U₂ d₂ j₁ j₂ φ ψ π τ σ : M.Domain}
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
    (switch : It_witness_switch_d T G Θ s)
    (vMem : M.mem V Y) (vRank : Vr_d Y θᵢ V) (vModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c V A)
    (copiedBottom : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) b' B' R') (copiedUltra : It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ L F c b' r')
    (middle : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d₁ N S₁) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d₂ P₂ U₂)
    (transN : M.TransitiveSet N) (transP₂ : M.TransitiveSet P₂)
    (left : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω b' d₁ B' N π) (right : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω d₁ d₂ N P₂ τ)
    (triangle : It_comp_d π τ σ)
    (leftSquare : ∀ x x' y y', Rd_entry_d x x' φ → Rd_entry_d x y r' →
      Rd_entry_d x' y' j₁ → Rd_entry_d y y' π)
    (rightSquare : ∀ x x' y y', Rd_entry_d x x' ψ → Rd_entry_d x y j₁ →
      Rd_entry_d x' y' j₂ → Rd_entry_d y y' τ) :
    ∃ W α w Q₀, M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) α θₛ ω ∧ M.mem W P ∧ Vr_d P α W ∧
      M.mem W B' ∧ Vr_d B' α W ∧ M.mem θₛ W ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) w W Q₀ ∧
      ∃ χ η α₁ α₂ W₁ W₂ b₁ R₁ b₂ R₂ π' τ' σ',
        Rd_entry_d θₛ χ π ∧ Rd_entry_d χ η τ ∧ Rd_entry_d θₛ η σ ∧
        M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) α₁ χ ω ∧ M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) α₂ η ω ∧
        Vr_d N α₁ W₁ ∧ Vr_d P₂ α₂ W₂ ∧ M.mem W₁ N ∧ M.mem W₂ P₂ ∧
        M.mem χ W₁ ∧ M.mem η W₂ ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) b₁ W₁ R₁ ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) b₂ W₂ R₂ ∧
        M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) π' π W ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) τ' τ W₁ ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) σ' σ W ∧
        Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω w b₁ W W₁ π' ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω b₁ b₂ W₁ W₂ τ' ∧
        Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω w b₂ W W₂ σ' ∧ It_comp_d π' τ' σ' ∧
        (∀ x x' y y', M.mem x V → M.mem y W → Rd_entry_d x x' φ →
          Rd_entry_d x y j → Rd_entry_d x' y' j₁ → Rd_entry_d y y' π') ∧
        (∀ x x' y y', M.mem y W₁ → Rd_entry_d x x' ψ →
          Rd_entry_d x y j₁ → Rd_entry_d x' y' j₂ → Rd_entry_d y y' τ') := by
  obtain_dep ⟨V', B, W, α, β, c₀, R₀, K₀, c₁, R₁, K₁, c₂, R₂, r,
    hV, rankV, modelV, source, family, _, _, _, hB, _, _, modelB, sourceB, ultra, _, rest,
    sum, _, _, _, hα, hW, rankWB, rankWP, θW, modelW⟩ :=
    It_tree_d.intermediary_drop_rank_l C tree witness atStage succ pred ownerRow parentRow targetRow
      edge moveRow payload ownerModel ownerTrans ownerPower parentModel parentTrans
      targetModel targetTrans before after closure crit switch
  have eqV := Vr_d.unique_l (ZFC.models_zf_l C) parentTrans hV vMem rankV vRank
  subst V'
  obtain_dep ⟨eqCode, eqRel⟩ := smem_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C).1 modelV vModel
  subst c₀ R₀
  obtain_dep ⟨eqB, _, _, trims⟩ :=
    it_intermediary_drop_postcopy_l (ZFC.models_zf_l C) source family modelV modelB ultra rest sourceB copiedBottom copiedUltra
      hα hW θW rankWB sum modelW middle target transN transP₂ left right triangle leftSquare rightSquare
  subst B
  exact ⟨W, α, c₂, R₂, sum, targetTrans B' hB W hW, rankWP, hW, rankWB, θW, modelW, trims⟩

end YesMetaZFC.SetTheory.LargeCardinal
