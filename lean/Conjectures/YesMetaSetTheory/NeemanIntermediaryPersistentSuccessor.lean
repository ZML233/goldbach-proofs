import Conjectures.YesMetaSetTheory.NeemanOriginalTreeUltrapowerRow
import Conjectures.YesMetaSetTheory.NeemanIntermediaryPersistentSuccessor.IntermediaryPersistentSuccessor
import Conjectures.YesMetaSetTheory.NeemanIntermediaryPersistentSuccessor.IntermediaryPersistentRanks
import Conjectures.YesMetaSetTheory.NeemanIntermediaryPersistentSuccessor.IntermediaryPersistentCopy
import Conjectures.YesMetaSetTheory.NeemanIntermediaryPersistentSuccessor.IntermediaryRankSquare

theorem Conjectures.YesMetaSetTheory.NeemanIntermediaryPersistentSuccessor :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let query := fun (x y g : M.Domain) => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y g
  let memCode := fun (m P R : M.Domain) => YesMetaZFC.SetTheory.Internal.Smem_d I m P R
  let elementary := fun (w m n P Q g : M.Domain) => YesMetaZFC.SetTheory.Internal.Smap_d I w m n P Q g
  ∀    {ω root len T Q G E Θ i n s a d b X R Y S P U p κ L F j θᵢ θₛ
      κ₁ κ₂ K₁ K₂ Kₙ L₁ L₂ F₁ F₂ X₁ X₂ R₁ R₂ c₁ c₂ N₁ N₂ S₁ S₂ b₁ b₂
      π₀₁ π₁₂ σ₀₁ σ₁₂ P₂ U₂ m₂ j₂ A α B β Switch Nrows Krows : M.Domain}
    (tree : YesMetaZFC.SetTheory.LargeCardinal.It_tree_d Z ω root len T Q G E)
    (witness : YesMetaZFC.SetTheory.LargeCardinal.It_drop_witness_d Z ω len Q G E Θ)
    (terminal : M.SuccessorOf len s) (succ : M.SuccessorOf s n) (pred : YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T i s)
    (ownerRow : query n a Q) (parentRow : query i d Q) (targetRow : query s b Q)
    (edge : YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i s j) (moveRow : query n p E) (payload : YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ L F)
    (ownerModel : memCode a X R) (ownerTrans : M.TransitiveSet X) (ownerPower : YesMetaZFC.SetTheory.Internal.Sc_power_d X)
    (parentModel : memCode d Y S) (parentTrans : M.TransitiveSet Y)
    (targetModel : memCode b P U) (targetTrans : M.TransitiveSet P)
    (before : query i θᵢ Θ) (after : query s θₛ Θ)
    (noSwitch : ¬ YesMetaZFC.SetTheory.LargeCardinal.It_witness_switch_d T G Θ s)
    (oldSwitch : ∀ t, M.mem t Switch ↔ M.mem t s ∧ YesMetaZFC.SetTheory.LargeCardinal.It_witness_switch_d T G Θ t)
    (fullRows : M.IsSetFunction I Nrows) (hullRows : M.IsSetFunction I Krows)
    (rows : ∀ k t, M.mem t len → YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T k t →
      (∃ c, query k c Nrows) ∧ (∃ c, query k c Krows))
    (midParent : query i c₁ Nrows)
    (middleSource : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ₁ K₁ X₁ R₁) (copySource : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ₂ K₂ X₂ R₂)
    (middleModel : memCode c₁ X₁ R₁) (copyModel : memCode c₂ X₂ R₂)
    (midOwnerSource : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ₁ Kₙ N₁ S₁)
    (midOwner : memCode b₁ N₁ S₁) (copyOwner : memCode b₂ N₂ S₂)
    (copyOwnerTrans : M.TransitiveSet N₂)
    (oldLeft : elementary ω d c₁ Y X₁ π₀₁) (oldRight : elementary ω c₁ c₂ X₁ X₂ π₁₂)
    (ownerLeft : elementary ω a b₁ X N₁ σ₀₁) (ownerRight : elementary ω b₁ b₂ N₁ N₂ σ₁₂)
    (critLeft : query κ κ₁ π₀₁) (critRight : query κ₁ κ₂ π₁₂)
    (lengthLeft : query L L₁ σ₀₁) (lengthRight : query L₁ L₂ σ₁₂)
    (extenderLeft : query F F₁ σ₀₁) (extenderRight : query F₁ F₂ σ₁₂)
    (mapsLeft : YesMetaZFC.SetTheory.LargeCardinal.Ea_maps_d ω κ Y π₀₁ σ₀₁) (mapsRight : YesMetaZFC.SetTheory.LargeCardinal.Ea_maps_d ω κ₁ X₁ π₁₂ σ₁₂)
    (midFamily : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ₁ L₁ N₁ F₁) (midCoherent : YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d I ω κ₁ L₁ N₁ F₁)
    (copyFamily : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ₂ L₂ X₂ F₂) (copyCoherent : YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d I ω κ₂ L₂ X₂ F₂)
    (commonOwner : M.mem B N₁) (ownerRank : YesMetaZFC.SetTheory.Vr_d N₁ β B)
    (commonParent : M.mem B X₁) (parentRank : YesMetaZFC.SetTheory.Vr_d X₁ β B)
    (limit : M.IsLimitOrdinal β) (critIn : M.mem κ₁ B)
    (copyEnd : memCode m₂ P₂ U₂) (copied : YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω κ₂ L₂ F₂ c₂ m₂ j₂)
    (hA : M.mem A Y) (rank : YesMetaZFC.SetTheory.Vr_d Y α A) (sum : M.IsOrdinalAddition I α θᵢ ω),
    query θᵢ θₛ j ∧ ¬ M.mem s Switch ∧
    (∀ t, M.mem t Switch ↔ YesMetaZFC.SetTheory.LargeCardinal.It_witness_switch_d T G Θ t) ∧
    ∃ Nodes Apply P₁ U₁ m₁ j₁ πₛ τₛ σₛ,
      M.IsSetFunction I Apply ∧ M.IsDomainOf I Nodes Apply ∧ query s c₁ Apply ∧
      memCode m₁ P₁ U₁ ∧ M.TransitiveSet P₁ ∧ YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω κ₁ L₁ F₁ c₁ m₁ j₁ ∧
      elementary ω b m₁ P P₁ πₛ ∧ elementary ω m₁ m₂ P₁ P₂ τₛ ∧
      elementary ω b m₂ P P₂ σₛ ∧ YesMetaZFC.SetTheory.LargeCardinal.It_comp_d πₛ τₛ σₛ ∧
      ∃ χ ψ χ' ψ' αP αN αM AP AN AM p₀ n₀ m₀ QP QN QM f g h,
        query θᵢ χ π₀₁ ∧ query χ ψ π₁₂ ∧ query χ χ' j₁ ∧ query ψ ψ' j₂ ∧
        query θₛ χ' πₛ ∧ query χ' ψ' τₛ ∧ query θₛ ψ' σₛ ∧
        M.IsOrdinalAddition I αP θₛ ω ∧ M.IsOrdinalAddition I αN χ' ω ∧ M.IsOrdinalAddition I αM ψ' ω ∧
        M.mem AP P ∧ M.mem AN P₁ ∧ M.mem AM P₂ ∧ M.mem θₛ AP ∧ M.mem χ' AN ∧ M.mem ψ' AM ∧
        YesMetaZFC.SetTheory.Vr_d P αP AP ∧ YesMetaZFC.SetTheory.Vr_d P₁ αN AN ∧ YesMetaZFC.SetTheory.Vr_d P₂ αM AM ∧
        memCode p₀ AP QP ∧ memCode n₀ AN QN ∧ memCode m₀ AM QM ∧
        M.IsRestrictionOf I f πₛ AP ∧ M.IsRestrictionOf I g τₛ AN ∧ M.IsRestrictionOf I h σₛ AP ∧
        elementary ω p₀ n₀ AP AN f ∧ elementary ω n₀ m₀ AN AM g ∧ elementary ω p₀ m₀ AP AM h ∧
        YesMetaZFC.SetTheory.LargeCardinal.It_comp_d f g h ∧
        ∃ AY AV aY aV QY QV a₀ QA π₀ τ₀ i₀ i₁ i₂ d₁ d₂,
          memCode a₀ A QA ∧ memCode aY AY QY ∧ memCode aV AV QV ∧
          M.IsRestrictionOf I π₀ π₀₁ A ∧ M.IsRestrictionOf I τ₀ π₁₂ AY ∧
          M.IsRestrictionOf I i₀ j A ∧ M.IsRestrictionOf I i₁ j₁ AY ∧ M.IsRestrictionOf I i₂ j₂ AV ∧
          elementary ω a₀ aY A AY π₀ ∧ elementary ω aY aV AY AV τ₀ ∧
          elementary ω a₀ p₀ A AP i₀ ∧ elementary ω aY n₀ AY AN i₁ ∧ elementary ω aV m₀ AV AM i₂ ∧
          YesMetaZFC.SetTheory.LargeCardinal.It_comp_d i₀ f d₁ ∧ YesMetaZFC.SetTheory.LargeCardinal.It_comp_d π₀ i₁ d₁ ∧ YesMetaZFC.SetTheory.LargeCardinal.It_comp_d i₁ g d₂ ∧ YesMetaZFC.SetTheory.LargeCardinal.It_comp_d τ₀ i₂ d₂ := by
  intro M Z I query memCode elementary ω root len T Q G E Θ i n s a d b X R Y S P U p κ L F j θᵢ θₛ κ₁ κ₂
    K₁ K₂ Kₙ L₁ L₂ F₁ F₂ X₁ X₂ R₁ R₂ c₁ c₂ N₁ N₂ S₁ S₂ b₁ b₂ π₀₁ π₁₂ σ₀₁ σ₁₂ P₂ U₂ m₂ j₂ A α B β Switch
    Nrows Krows tree witness terminal succ pred ownerRow parentRow targetRow edge moveRow payload
    ownerModel ownerTrans ownerPower parentModel parentTrans targetModel targetTrans before after noSwitch
    oldSwitch fullRows hullRows rows midParent middleSource copySource middleModel copyModel
    midOwnerSource midOwner copyOwner copyOwnerTrans oldLeft oldRight ownerLeft ownerRight critLeft
    critRight lengthLeft lengthRight extenderLeft extenderRight mapsLeft mapsRight midFamily midCoherent
    copyFamily copyCoherent commonOwner ownerRank commonParent parentRank limit critIn copyEnd copied hA
    rank sum
  exact YesMetaZFC.SetTheory.LargeCardinal.It_tree_d.intermediary_persistent_successor_l Z tree witness
    terminal succ pred ownerRow parentRow targetRow edge moveRow payload ownerModel ownerTrans ownerPower
    parentModel parentTrans targetModel targetTrans before after noSwitch oldSwitch fullRows hullRows rows
    midParent middleSource copySource middleModel copyModel midOwnerSource midOwner copyOwner
    copyOwnerTrans oldLeft oldRight ownerLeft ownerRight critLeft critRight lengthLeft lengthRight
    extenderLeft extenderRight mapsLeft mapsRight midFamily midCoherent copyFamily copyCoherent
    commonOwner ownerRank commonParent parentRank limit critIn copyEnd copied hA rank sum
