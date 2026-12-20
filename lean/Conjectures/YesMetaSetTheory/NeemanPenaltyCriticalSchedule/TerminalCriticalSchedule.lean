import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule.TreePrefixRead
import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule.StrictBranchSchedule

/-! # Neeman Lemma 4.1.2 的极限节点

从原树在极限节点的入腿构造严格临界点共尾列。使用原树在极限节点之前的
ρ 标签，结论中的末端入腿也逐项由原树的映射表读出。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ It_tree_d.rho_limit_critical_sequence_l {ω c₀ α T Q G E H β}
    (tree : It_tree_d Z ω c₀ α T Q G E) (hβ : M.mem β α)
    (lim : M.IsLimitOrdinal β) (labels : It_rho_labels_d Z β H)
    (stages : ∀ i a, M.mem i α → Rd_entry_d i a Q →
      ∃ X R, Smem_d (kp_pair_l (ZF.modelsKP Z)) a X R ∧ M.TransitiveSet X ∧ Sc_power_d X)
    (active : ∀ n p, M.mem n β → Rd_entry_d n p E → ∃ κ L F, It_payload_d p κ L F)
    (support : ∀ n p κ L F ρ, M.mem n β → Rd_entry_d n p E → It_payload_d p κ L F →
      Rd_entry_d n ρ H → M.mem ρ L)
    (least : ∀ n i j p κ L F, M.mem j β → M.SuccessorOf j n → It_pred_d T i j →
      Rd_entry_d n p E → It_payload_d p κ L F →
      (∀ ρ, Rd_entry_d i ρ H → M.mem κ ρ) ∧
      ∀ q ρ, M.mem q i → Rd_entry_d q ρ H → ¬ M.mem κ ρ)
    (countable : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) β ω) :
    ∃ B P F, (∀ i, M.mem i B ↔ M.mem i β ∧ Rd_entry_d i β T) ∧
      (∀ i f, Rd_entry_d i f P ↔ M.mem i B ∧ It_map_d G i β f) ∧
      M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) F ω β ∧
      ∀ n i, Rd_entry_d n i F → M.mem i B ∧ It_penalty_critical_d Z Q H P i := by
  obtain_dep ⟨U, Q', G', E', B, c, X, R, P, core, hc, branch, branchRead, cone, legRead, _,
    orderRead, modelRead, _, moveRead⟩ := tree.toIt_tree_core_d.limit_prefix_read_l Z hβ lim
  have short : It_tree_d Z ω c₀ β U Q' G' E' :=
    ⟨core, fun i a ha => tree.sources i a ((modelRead i a).mp ha).2⟩
  have originalMove {n p} (hp : Rd_entry_d n p E') : M.mem n β ∧ Rd_entry_d n p E := by
    obtain_dep ⟨⟨j, hj, succ⟩, old⟩ := (moveRead n p).mp hp
    exact ⟨lim.1.transitive j hj n succ.predecessor_mem, old⟩
  have originalPred {i j} (hj : M.mem j β) (pred : It_pred_d U i j) : It_pred_d T i j := by
    refine ⟨pred.1, ?_⟩
    intro k
    have hi := lim.1.transitive j hj i pred.1
    exact (((orderRead k j).trans (and_iff_left hj)).symm.trans (pred.2 k)).trans
      (or_congr Iff.rfl ((orderRead k i).trans (and_iff_left hi)))
  have moves : It_rho_moves_d Z ω U Q' G' E' B H := by
    apply short.rho_moves_of_support_l Z branch labels
    · intro i a hi ha
      exact stages i a (tree.diagram.order.ordinal.transitive β hβ i hi)
        ((modelRead i a).mp ha).2
    · intro n p hp
      exact active n p (originalMove hp).1 (originalMove hp).2
    · intro n p κ L F ρ hp payload hρ
      exact support n p κ L F ρ (originalMove hp).1 (originalMove hp).2 payload hρ
    · intro n i j p κ L F succ pred hp payload
      obtain_dep ⟨⟨k, hk, sk⟩, hpOld⟩ := (moveRead n p).mp hp
      have eq := Z.1.eq_of_same_members j k (fun x => (succ x).trans (sk x).symm)
      have hj : M.mem j β := eq.symm ▸ hk
      exact least n i j p κ L F hj succ (originalPred hj pred) hpOld payload
  obtain_dep ⟨X₀, R₀, topMem, topTrans, _⟩ := stages β c hβ hc
  obtain_dep ⟨eX, eR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) topMem.1 cone.model
  subst X₀ R₀
  obtain_dep ⟨F, sequence, terms⟩ :=
    short.rho_cone_critical_sequence_l Z lim branch labels moves topMem topTrans cone countable
  refine ⟨B, P, F, branchRead, legRead, sequence, ?_⟩
  intro n i hn
  obtain_dep ⟨hi, a, Y, S, f, r, κ, k, row, model, trans, leg, floor, crit, strict⟩ := terms n i hn
  exact ⟨hi, a, Y, S, f, r, κ, k, ((modelRead i a).mp row).2, model, trans, leg, floor,
    crit, strict⟩

end YesMetaZFC.SetTheory.LargeCardinal
