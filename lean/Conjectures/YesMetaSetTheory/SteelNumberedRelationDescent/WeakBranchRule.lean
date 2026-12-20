import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.BranchPrefixClosure
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakBranchResponse

/-! # Steel 弱迭代博弈的选枝条件 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}}

/-- 选枝走法给出某个极限前缀的共尾分支。若前缀上确界在原树中，
    原树在该节点的前驱链不能继续这条分支。 -/
structure It_weak_selected_branch_d (α T B δ U : M.Domain) : Prop where
  limit : M.IsLimitOrdinal δ
  cutoff : δ = α ∨ M.mem δ α
  order : It_order_d δ U
  cofinal_branch : It_branch_d δ U B
  restrict : ∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∧ M.mem j δ
  uncontinued : M.mem δ α → ¬ ∀ i, M.mem i B → Rd_entry_d i δ T

variable (Z : M.Models ZF)

include Z in
/-- 每条原文所指的选中分支都是没有最大节点的极大链。
    后续原树节点不能跳过上确界继续这条共尾链。 -/
theorem It_weak_selected_branch_d.maximal_l {α T B δ U : M.Domain}
    (selected : It_weak_selected_branch_d α T B δ U) (tree : It_order_d α T) :
    It_maximal_branch_d α T B ∧
      (∀ i, M.mem i B → ∃ j, M.mem j B ∧ M.mem i j) := by
  let branch := selected.cofinal_branch
  have cut : M.MemberSubset δ α := by
    intro i hi
    rcases selected.cutoff with eq | inside
    · exact eq ▸ hi
    · exact tree.ordinal.transitive δ inside i hi
  have later (i : M.Domain) (hi : M.mem i δ) : ∃ j, M.mem j B ∧ M.mem i j := by
    obtain ⟨k, hk, ik⟩ := selected.limit.2.2 i hi
    obtain ⟨j, hj, kj⟩ := branch.cofinal k hk
    exact ⟨j, hj, kj.elim (fun eq => eq ▸ ik)
      (fun lt => (selected.limit.1.mem (branch.subset j hj)).transitive k lt i ik)⟩
  have down (i j : M.Domain) (ij : Rd_entry_d i j T) (hj : M.mem j B) : M.mem i B :=
    branch.down i j ((selected.restrict i j).mpr ⟨ij, branch.subset j hj⟩) hj
  have nonempty : ∃ i, M.mem i B := by
    obtain ⟨i, hi⟩ := selected.limit.2.1
    obtain ⟨j, hj, _⟩ := branch.cofinal i hi
    exact ⟨j, hj⟩
  refine ⟨⟨fun i hi => cut i (branch.subset i hi), nonempty, ?_, down, ?_⟩,
    fun i hi => later i (branch.subset i hi)⟩
  · intro i j hi hj
    exact (branch.chain i j hi hj).imp
      (fun ij => ((selected.restrict i j).mp ij).1)
      (fun ji => ((selected.restrict j i).mp ji).1)
  · intro j hj compares
    have stop (past : δ = j ∨ M.mem δ j) : False := by
      have hδα : M.mem δ α := past.elim (fun eq => eq.symm ▸ hj)
        (fun lt => tree.ordinal.transitive j hj δ lt)
      have common (b : M.Domain) (hb : M.mem b B) : Rd_entry_d b j T := by
        have bδ := branch.subset b hb
        have bj := past.elim (fun eq => eq ▸ bδ)
          (fun lt => (tree.ordinal.mem hj).transitive δ lt b bδ)
        rcases compares b hb with edge | reverse
        · exact edge
        · exact (tree.not_reverse_l (ZF.modelsKP Z) bj reverse).elim
      exact selected.uncontinued hδα
        (tree.limit_ancestor_l Z selected.limit branch.subset branch.cofinal hj past common).2
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (tree.ordinal.mem hj) selected.limit.1
      with eq | before | after
    · exact (stop (Or.inl eq.symm)).elim
    · obtain ⟨b, hb, jb⟩ := later j before
      rcases compares b hb with reverse | edge
      · exact (tree.not_reverse_l (ZF.modelsKP Z) jb reverse).elim
      · exact down j b edge hb
    · exact (stop (Or.inr after)).elim

include Z in
/-- 在一棵实际树中，极限前缀的选枝规则与无最大节点的极大链等价。 -/
theorem it_weak_selected_branch_iff_l {α T B : M.Domain} (tree : It_order_d α T) :
    (It_maximal_branch_d α T B ∧ (∀ i, M.mem i B → ∃ j, M.mem j B ∧ M.mem i j)) ↔
      ∃ δ U, It_weak_selected_branch_d α T B δ U := by
  constructor
  · rintro ⟨maximal, later⟩
    obtain ⟨δ, U, _, lim, _, cutoff, order, _, branch, read, stop⟩ :=
      It_maximal_branch_d.limit_prefix_l Z tree maximal later
    exact ⟨δ, U, lim, cutoff, order, branch, read, stop⟩
  · rintro ⟨δ, U, selected⟩
    exact selected.maximal_l Z tree

/-- 选枝走法的应答由原分支上的规范直极限给出。该应答的良基性就是
    II 的合法性所检验的良基性。 -/
theorem It_weak_selected_branch_d.response_l {α T Q G B δ U : M.Domain}
    (selected : It_weak_selected_branch_d α T B δ U) (diagram : It_rel_diagram_d (kp_pair_l (ZF.modelsKP Z)) α T Q G) :
    ∃ L A p H R q d C S,
      (∀ i j, Rd_entry_d i j L ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j T) ∧
      It_system_d B L Q G A p H R ∧ Di_limit_d A p H R q C S ∧ Di_classes_d A H q ∧
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) d C S ∧ (It_wf_d (kp_pair_l (ZF.modelsKP Z)) d ↔ Wf_rel_d C S) := by
  obtain ⟨maximal, later⟩ := selected.maximal_l Z diagram.order
  rcases It_maximal_branch_d.response_l Z maximal diagram with terminal | infinite
  · obtain ⟨j, _, _, _, hj, top, _⟩ := terminal
    obtain ⟨i, hi, ji⟩ := later j hj
    exact (diagram.order.not_reverse_l (ZF.modelsKP Z) ji ((top i).mp hi)).elim
  · obtain ⟨_, _, L, A, p, H, R, q, d, C, S, _, _, _, _, _, _, _, read,
      system, quotient, classes, response, wf⟩ := infinite
    exact ⟨L, A, p, H, R, q, d, C, S, read, system, quotient, classes, response, wf⟩

end YesMetaZFC.SetTheory.LargeCardinal
