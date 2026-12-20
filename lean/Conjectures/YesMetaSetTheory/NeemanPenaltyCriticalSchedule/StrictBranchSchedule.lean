import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule.PenaltyCut
import YesMetaZFC.SetTheory.Card.Cofinality.Countable

/-! # Neeman Lemma 4.1.2 的严格共尾序列

在同一条已经实现的极限枝上收集满足严格临界点界的阶段。严格界的共尾性
给出候选集的并等于长度。沿长度的可数单射及已有 ZF 共尾递归构造实际序列。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The sequence retains the original branch and its original limit legs. -/
theoremₛ It_tree_d.rho_cone_critical_sequence_l {ω c₀ θ U Q G E B H d N W P}
    (tree : It_tree_d Z ω c₀ θ U Q G E) (lim : M.IsLimitOrdinal θ)
    (branch : It_branch_d θ U B) (labels : It_rho_labels_d Z θ H)
    (moves : It_rho_moves_d Z ω U Q G E B H)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (tn : M.TransitiveSet N)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d N W P)
    (countable : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) θ ω) :
    ∃ F, M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) F ω θ ∧
      ∀ i ξ, Rd_entry_d i ξ F → M.mem ξ B ∧ It_penalty_critical_d Z Q H P ξ := by
  obtain_dep ⟨A, function, domain, read⟩ := labels.floor_exists_l Z
  obtainₛ C, members := ⟪i ∈ B | It_penalty_critical_d(Q, H, P, i)⟫
  have sub : M.MemberSubset C θ := fun i hi => branch.subset i ((members i).mp hi).1
  have covers : M.IsUnionOf θ C := by
    intro x
    constructor
    · intro hx
      obtain_dep ⟨i, a, X, R, f, r, κ, k, xi, hi, row, mx, tx, leg, hr, crit, strict⟩ :=
        tree.rho_cone_critical_cofinal_l Z lim branch labels moves function domain read mn tn cone x hx
      have candidate : It_penalty_critical_d Z Q H P i :=
        ⟨a, X, R, f, r, κ, k, row, mx, tx, leg, ((read i r).mp hr).2, crit, strict⟩
      exact ⟨i, (members i).mpr ⟨hi, candidate⟩, xi⟩
    · rintro ⟨i, hi, xi⟩
      exact lim.1.transitive i (sub i hi) x xi
  obtainₛ inclusion, injective := ⟪C ↪ θ⟫ using (kp_pair_l (ZF.modelsKP Z)) via sub
  obtain_dep ⟨e, he⟩ := countable
  have countC : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) C ω := ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) injective he
  obtain_dep ⟨F, fn, cofinal⟩ := ZF.cc_strict_cofinal_l (kp_pair_l (ZF.modelsKP Z)) Z tree.omega
    (show M.IsCofinalSubset C θ from ⟨lim, sub, covers⟩) countC
  exact ⟨F, cofinal, fun i ξ row => (members ξ).mp (fn.output_mem_of_pairMember row)⟩

end YesMetaZFC.SetTheory.LargeCardinal
