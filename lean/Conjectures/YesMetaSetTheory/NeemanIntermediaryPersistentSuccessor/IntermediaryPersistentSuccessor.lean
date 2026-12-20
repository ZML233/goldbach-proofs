import Conjectures.YesMetaSetTheory.NeemanIntermediaryPersistentSuccessor.IntermediaryPersistentCopy
import Conjectures.YesMetaSetTheory.NeemanIntermediaryPersistentSuccessor.IntermediaryPersistentRanks
import Conjectures.YesMetaSetTheory.NeemanOriginalTreeUltrapowerRow.IntermediaryTreeSuccessor
import Conjectures.YesMetaSetTheory.NeemanOriginalTreeUltrapowerRow.IntermediarySourceTable

/-! # Neeman 引理 4.2.9 的无换源后继

原树入边把旧标签送到新标签。旧的换源集合仍是延长后见证的换源集合；
施加源表从同一原前驱读出完整中介模型。新标签的三张秩层及其限制初等图
由这一构造给出，原树和背景入边分别满足图 14 右半边的交换式。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 无换源时，实际原入边给出超幂证书和标签像。共同低秩层提供施加条件，
    旧源切片沿入边与两侧复制腿传输，得到可直接用于中介后继行的限制方块。 -/
theoremₛ It_tree_d.intermediary_persistent_successor_l
    {ω root len T Q G E Θ i n s a d b X R Y S P U p κ L F j θᵢ θₛ
      κ₁ κ₂ K₁ K₂ Kₙ L₁ L₂ F₁ F₂ X₁ X₂ R₁ R₂ c₁ c₂ N₁ N₂ S₁ S₂ b₁ b₂
      π₀₁ π₁₂ σ₀₁ σ₁₂ P₂ U₂ m₂ j₂ A α B β Switch Nrows Krows : M.Domain}
    (tree : It_tree_d Z ω root len T Q G E)
    (witness : It_drop_witness_d Z ω len Q G E Θ)
    (terminal : M.SuccessorOf len s) (succ : M.SuccessorOf s n) (pred : It_pred_d T i s)
    (ownerRow : Rd_entry_d n a Q) (parentRow : Rd_entry_d i d Q) (targetRow : Rd_entry_d s b Q)
    (edge : It_map_d G i s j) (moveRow : Rd_entry_d n p E) (payload : It_payload_d p κ L F)
    (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) a X R) (ownerTrans : M.TransitiveSet X) (ownerPower : Sc_power_d X)
    (parentModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (parentTrans : M.TransitiveSet Y)
    (targetModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) b P U) (targetTrans : M.TransitiveSet P)
    (before : Rd_entry_d i θᵢ Θ) (after : Rd_entry_d s θₛ Θ)
    (noSwitch : ¬ It_witness_switch_d T G Θ s)
    (oldSwitch : ∀ t, M.mem t Switch ↔ M.mem t s ∧ It_witness_switch_d T G Θ t)
    (fullRows : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Nrows) (hullRows : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Krows)
    (rows : ∀ k t, M.mem t len → It_pred_d T k t →
      (∃ c, Rd_entry_d k c Nrows) ∧ (∃ c, Rd_entry_d k c Krows))
    (midParent : Rd_entry_d i c₁ Nrows)
    (middleSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ₁ K₁ X₁ R₁) (copySource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ₂ K₂ X₂ R₂)
    (middleModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c₁ X₁ R₁) (copyModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c₂ X₂ R₂)
    (midOwnerSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ₁ Kₙ N₁ S₁)
    (midOwner : Smem_d (kp_pair_l (ZF.modelsKP Z)) b₁ N₁ S₁) (copyOwner : Smem_d (kp_pair_l (ZF.modelsKP Z)) b₂ N₂ S₂)
    (copyOwnerTrans : M.TransitiveSet N₂)
    (oldLeft : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d c₁ Y X₁ π₀₁) (oldRight : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c₁ c₂ X₁ X₂ π₁₂)
    (ownerLeft : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a b₁ X N₁ σ₀₁) (ownerRight : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₁ b₂ N₁ N₂ σ₁₂)
    (critLeft : Rd_entry_d κ κ₁ π₀₁) (critRight : Rd_entry_d κ₁ κ₂ π₁₂)
    (lengthLeft : Rd_entry_d L L₁ σ₀₁) (lengthRight : Rd_entry_d L₁ L₂ σ₁₂)
    (extenderLeft : Rd_entry_d F F₁ σ₀₁) (extenderRight : Rd_entry_d F₁ F₂ σ₁₂)
    (mapsLeft : Ea_maps_d ω κ Y π₀₁ σ₀₁) (mapsRight : Ea_maps_d ω κ₁ X₁ π₁₂ σ₁₂)
    (midFamily : Em_source_d ω κ₁ L₁ N₁ F₁) (midCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ₁ L₁ N₁ F₁)
    (copyFamily : Em_source_d ω κ₂ L₂ X₂ F₂) (copyCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ₂ L₂ X₂ F₂)
    (commonOwner : M.mem B N₁) (ownerRank : Vr_d N₁ β B)
    (commonParent : M.mem B X₁) (parentRank : Vr_d X₁ β B)
    (limit : M.IsLimitOrdinal β) (critIn : M.mem κ₁ B)
    (copyEnd : Smem_d (kp_pair_l (ZF.modelsKP Z)) m₂ P₂ U₂) (copied : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ₂ L₂ F₂ c₂ m₂ j₂)
    (hA : M.mem A Y) (rank : Vr_d Y α A) (sum : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) α θᵢ ω) :
    Rd_entry_d θᵢ θₛ j ∧ ¬ M.mem s Switch ∧
    (∀ t, M.mem t Switch ↔ It_witness_switch_d T G Θ t) ∧
    ∃ Nodes Apply P₁ U₁ m₁ j₁ πₛ τₛ σₛ,
      M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Apply ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) Nodes Apply ∧ Rd_entry_d s c₁ Apply ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) m₁ P₁ U₁ ∧ M.TransitiveSet P₁ ∧ It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ₁ L₁ F₁ c₁ m₁ j₁ ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b m₁ P P₁ πₛ ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω m₁ m₂ P₁ P₂ τₛ ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b m₂ P P₂ σₛ ∧ It_comp_d πₛ τₛ σₛ ∧
      ∃ χ ψ χ' ψ' αP αN αM AP AN AM p₀ n₀ m₀ QP QN QM f g h,
        Rd_entry_d θᵢ χ π₀₁ ∧ Rd_entry_d χ ψ π₁₂ ∧ Rd_entry_d χ χ' j₁ ∧ Rd_entry_d ψ ψ' j₂ ∧
        Rd_entry_d θₛ χ' πₛ ∧ Rd_entry_d χ' ψ' τₛ ∧ Rd_entry_d θₛ ψ' σₛ ∧
        M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) αP θₛ ω ∧ M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) αN χ' ω ∧ M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) αM ψ' ω ∧
        M.mem AP P ∧ M.mem AN P₁ ∧ M.mem AM P₂ ∧ M.mem θₛ AP ∧ M.mem χ' AN ∧ M.mem ψ' AM ∧
        Vr_d P αP AP ∧ Vr_d P₁ αN AN ∧ Vr_d P₂ αM AM ∧
        Smem_d (kp_pair_l (ZF.modelsKP Z)) p₀ AP QP ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) n₀ AN QN ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) m₀ AM QM ∧
        M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) f πₛ AP ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) g τₛ AN ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) h σₛ AP ∧
        Smap_d (kp_pair_l (ZF.modelsKP Z)) ω p₀ n₀ AP AN f ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω n₀ m₀ AN AM g ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω p₀ m₀ AP AM h ∧
        It_comp_d f g h ∧
        ∃ AY AV aY aV QY QV a₀ QA π₀ τ₀ i₀ i₁ i₂ d₁ d₂,
          Smem_d (kp_pair_l (ZF.modelsKP Z)) a₀ A QA ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) aY AY QY ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) aV AV QV ∧
          M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) π₀ π₀₁ A ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) τ₀ π₁₂ AY ∧
          M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) i₀ j A ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) i₁ j₁ AY ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) i₂ j₂ AV ∧
          Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a₀ aY A AY π₀ ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω aY aV AY AV τ₀ ∧
          Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a₀ p₀ A AP i₀ ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω aY n₀ AY AN i₁ ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω aV m₀ AV AM i₂ ∧
          It_comp_d i₀ f d₁ ∧ It_comp_d π₀ i₁ d₁ ∧ It_comp_d i₁ g d₂ ∧ It_comp_d τ₀ i₂ d₂ := by
  obtain_dep ⟨_, _, _, _, _, θ', source, family, coherent, original, tagRead, _, _, keep⟩ :=
    tree.intermediary_ultra_row_l Z witness terminal.predecessor_mem succ pred ownerRow parentRow targetRow
      edge moveRow payload ownerModel ownerTrans ownerPower parentModel parentTrans targetModel targetTrans before after
  have tagEdge : Rd_entry_d θᵢ θₛ j := (keep.mp noSwitch).symm ▸ tagRead
  obtain_dep ⟨S', Nodes, Apply, readS, _, applyFn, applyDomain, readApply⟩ :=
    witness.intermediary_sources_l Z tree.diagram fullRows hullRows rows
  have oldEq := Z.1.eq_of_same_members Switch S' fun t => ⟨fun ht => (readS t).mpr ((oldSwitch t).mp ht).2,
    fun ht => by
      have desc := (readS t).mp ht
      obtain_dep ⟨_, k, f, _, _, _, _, _, edge', _⟩ := desc
      have inside := (tree.diagram.order.bound k t (tree.diagram.map_bound_l Z edge')).2
      rcases (terminal t).mp inside with ht' | same
      · exact (oldSwitch t).mpr ⟨ht', (readS t).mp ht⟩
      · exact (noSwitch ((Z.1.eq_of_same_members t s same) ▸ (readS t).mp ht)).elim⟩
  subst S'
  have chosen := (readApply s n i j θᵢ θₛ θₛ c₁ succ pred edge before after tagEdge).mpr
    (Or.inr ⟨rfl, midParent⟩)
  obtain_dep ⟨X', R', _, ownerModel', ownerSource⟩ :=
    (tree.sources n a ownerRow).mem_l Z ⟨X, R, ownerModel, ownerTrans⟩
  obtain_dep ⟨eqX, eqR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) ownerModel'.1 ownerModel.1
  subst X' R'
  have agree : Ea_agree_d ω κ₁ N₁ X₁ := fun k D H hk space sub =>
    ((midOwnerSource.rank_agree_l Z commonOwner ownerRank limit critIn k D H hk space sub).symm).trans
      (middleSource.rank_agree_l Z commonParent parentRank limit critIn k D H hk space sub)
  obtain_dep ⟨P₁, U₁, m₁, j₁, πₛ, τₛ, σₛ, midEnd, transP₁, ultra, left, right, direct, triangle,
    leftSquare, rightSquare⟩ :=
    it_intermediary_persistent_copy_l Z source middleSource copySource parentModel middleModel copyModel
      oldLeft oldRight critLeft critRight ownerTrans midOwnerSource.transitive copyOwnerTrans ownerModel midOwner copyOwner
      ownerLeft ownerRight ownerSource.theory midOwnerSource.theory ownerSource.omega_mem midOwnerSource.omega_mem
      lengthLeft lengthRight extenderLeft extenderRight mapsLeft mapsRight family coherent midFamily midCoherent
      agree copyFamily copyCoherent targetModel copyEnd original copied
  obtain_dep ⟨_, sourceω⟩ := source.rebase_l source.omega_mem (fun _ h => h)
    (sc_ordinal_small_l Z tree.omega parentTrans parentModel source.theory source.omega_mem (tree.omega.isOrdinal (ZF.modelsKP Z)))
  obtain_dep ⟨D, H, hD, hH, hist⟩ := rank
  have hα := sc_function_domain_mem_l Z tree.omega parentTrans parentModel source.theory hH (hist A hA).2.1
  have rank : Vr_d Y α A := ⟨D, H, hD, hH, hist⟩
  obtain_dep ⟨zero, empty, hzero⟩ := tree.omega.1.1
  have θα : M.mem θᵢ α := (ZF.ordinalAddition_mem_iff Z (kp_pair_l (ZF.modelsKP Z)) (tree.omega.isOrdinal (ZF.modelsKP Z)) sum).mpr
    (Or.inr ⟨zero, hzero, (ZF.ordinalAddition_zero_iff Z (kp_pair_l (ZF.modelsKP Z)) empty).mpr rfl⟩)
  have θA := rank.ordinal_subset_l Z parentTrans hA θᵢ θα
  obtain_dep ⟨a₀, QA, sliceModel, sliceRel⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨θᵢ, θA⟩
  have slice : Smem_d (kp_pair_l (ZF.modelsKP Z)) a₀ A QA := ⟨sliceModel, sliceRel⟩
  obtain_dep ⟨χ, ψ, χ', ψ', αP, αN, αM, AP, AN, AM, p₀, n₀, m₀, QP, QN, QM, f, g, h,
    θχ, χψ, χχ', ψψ', θχ', χ'ψ', θψ', sumP, sumN, sumM, hAP, hAN, hAM, θAP, χAN, ψAM,
    rankP, rankN, rankM, cutP, cutN, cutM, rf, rg, rh, mf, mg, mh, cmp, AY, AV, aY, aV, QY, QV,
    π₀, τ₀, i₀, i₁, i₂, d₁, d₂, cutY, cutV, tp, tt, di₀, di₁, di₂, mp, mt, mi₀, mi₁, mi₂,
    d₁a, d₁b, d₂a, d₂b⟩ :=
    it_intermediary_persistent_ranks_l Z sourceω parentModel middleModel copyModel targetModel midEnd copyEnd
      middleSource.transitive copySource.transitive targetTrans transP₁ (copied.transitive_l Z copyEnd.1)
      oldLeft oldRight (original.elementary_l Z parentModel.1 targetModel.1)
      (ultra.elementary_l Z middleModel.1 midEnd.1) (copied.elementary_l Z copyModel.1 copyEnd.1)
      left right leftSquare rightSquare triangle tagEdge hα hA θA rank sum slice
  exact ⟨tagEdge, fun hs => noSwitch ((readS s).mp hs), readS, Nodes, Apply, P₁, U₁, m₁, j₁, πₛ, τₛ, σₛ,
    applyFn, applyDomain, chosen, midEnd, transP₁, ultra, left, right, direct, triangle,
    χ, ψ, χ', ψ', αP, αN, αM, AP, AN, AM, p₀, n₀, m₀, QP, QN, QM, f, g, h,
    θχ, χψ, χχ', ψψ', θχ', χ'ψ', θψ', sumP, sumN, sumM, hAP, hAN, hAM, θAP, χAN, ψAM,
    rankP, rankN, rankM, cutP, cutN, cutM, rf, rg, rh, mf, mg, mh, cmp, AY, AV, aY, aV, QY, QV, a₀, QA,
    π₀, τ₀, i₀, i₁, i₂, d₁, d₂, slice, cutY, cutV, tp, tt, di₀, di₁, di₂, mp, mt, mi₀, mi₁, mi₂,
    d₁a, d₁b, d₂a, d₂b⟩

end YesMetaZFC.SetTheory.LargeCardinal
