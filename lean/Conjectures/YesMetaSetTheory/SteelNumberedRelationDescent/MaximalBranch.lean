import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryInput

/-! # 极大迭代分支的终点和序数前缀

弱迭代博弈允许选取极大分支。若没有最大节点，就在其上确界截取原树。
即使上确界仍在原树中，原分支也未接到该节点。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}}

/-- 一条非空向下闭树序链。每个与其全部节点可比的节点已经在链上。 -/
structure It_maximal_branch_d (α T B : M.Domain) : Prop where
  subset : M.MemberSubset B α
  nonempty : ∃ i, M.mem i B
  chain : ∀ i j, M.mem i B → M.mem j B → Rd_entry_d i j T ∨ Rd_entry_d j i T
  down : ∀ i j, Rd_entry_d i j T → M.mem j B → M.mem i B
  maximal : ∀ j, M.mem j α →
    (∀ i, M.mem i B → Rd_entry_d i j T ∨ Rd_entry_d j i T) → M.mem j B

/-- 有终点的分支读回该节点的全部前驱。其余分支中每个节点都有更晚的节点。 -/
theoremₛ It_maximal_branch_d.last_or_later_l {α T B}
    (order : It_order_d α T) (branch : It_maximal_branch_d α T B) :
    (∃ j, M.mem j B ∧ ∀ i, M.mem i B ↔ Rd_entry_d i j T) ∨
    (∀ i, M.mem i B → ∃ j, M.mem j B ∧ M.mem i j) := by
  classical
  by_cases tip : ∃ j, M.mem j B ∧ ∀ i, M.mem i B → Rd_entry_d i j T
  · obtain ⟨j, hj, top⟩ := tip
    exact Or.inl ⟨j, hj, fun i => ⟨top i, fun ij => branch.down i j ij hj⟩⟩
  · right
    intro i hi
    apply Classical.byContradiction
    intro missing
    apply tip
    refine ⟨i, hi, ?_⟩
    intro j hj
    rcases branch.chain j i hj hi with ji | ij
    · exact ji
    · rcases order.forward i j ij with rfl | later
      · exact ij
      · exact (missing ⟨j, hj, later⟩).elim

variable (Z : M.Models ZF)

include Z in
/-- 序数长度为后继时，末节点的全部前驱组成原树的一条极大分支。 -/
theoremₛ it_last_maximal_branch_l {α T j}
    (order : It_order_d α T) (last : M.SuccessorOf α j) :
    ∃ B, It_maximal_branch_d α T B ∧
      ∀ i, M.mem i B ↔ Rd_entry_d i j T := by
  have hj := last.predecessor_mem
  obtainₛ B, hs := ⟪i ∈ α | Rd_entry_d(i, j, T)⟫
  have read i : M.mem i B ↔ Rd_entry_d i j T :=
    (hs i).trans ⟨And.right, fun ij => ⟨(order.bound i j ij).1, ij⟩⟩
  have tip := (read j).mpr (order.refl j hj)
  refine ⟨B, ⟨fun i hi => (order.bound i j ((read i).mp hi)).1,
    ⟨j, tip⟩, ?_, ?_, ?_⟩, read⟩
  · intro i k hi hk
    exact (order.chain i k j ((read i).mp hi) ((read k).mp hk)).imp
      id id
  · intro i k ik hk
    exact (read i).mpr (order.trans i k j ik ((read k).mp hk))
  · intro k hk compare
    rcases compare j tip with jk | kj
    · rcases order.forward j k jk with eq | lt
      · exact eq ▸ tip
      · rcases (last k).mp hk with before | same
        · have self := (order.ordinal.mem hk).transitive j lt k before
          exact (KP.mem_irrefl_d (ZF.modelsKP Z) k self).elim
        · have eq := Z.1.eq_of_same_members k j same
          exact (KP.mem_irrefl_d (ZF.modelsKP Z) j (eq ▸ lt)).elim
    · exact (read k).mpr kj

include Z in
/-- 无最大节点的极大分支是原树在其上确界处的共尾分支。 -/
theoremₛ It_maximal_branch_d.limit_prefix_l {α T B}
    (order : It_order_d α T) (branch : It_maximal_branch_d α T B)
    (later : ∀ i, M.mem i B → ∃ j, M.mem j B ∧ M.mem i j) :
    ∃ δ U, M.IsUnionOf δ B ∧ M.IsLimitOrdinal δ ∧ M.MemberSubset δ α ∧
      (δ = α ∨ M.mem δ α) ∧ It_order_d δ U ∧ M.MemberSubset U T ∧ It_branch_d δ U B ∧
      (∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∧ M.mem j δ) ∧
      (M.mem δ α → ¬ ∀ i, M.mem i B → Rd_entry_d i δ T) := by
  let K := ZF.modelsKP Z
  obtain ⟨δ, union⟩ := KP.exists_union K B
  have ordinal : M.IsOrdinal δ := Structure.IsOrdinal.of_union K union
    (fun i hi => order.ordinal.mem (branch.subset i hi))
  have inside : M.MemberSubset δ α := by
    intro i hi
    obtain ⟨j, hj, ij⟩ := (union i).mp hi
    exact order.ordinal.transitive j (branch.subset j hj) i ij
  have bounded : M.MemberSubset B δ := by
    intro i hi
    obtain ⟨j, hj, ij⟩ := later i hi
    exact (union i).mpr ⟨j, hj, ij⟩
  have limit : M.IsLimitOrdinal δ := by
    obtain ⟨i, hi⟩ := branch.nonempty
    refine ⟨ordinal, ⟨i, bounded i hi⟩, ?_⟩
    intro j hj
    obtain ⟨k, hk, jk⟩ := (union j).mp hj
    exact ⟨k, bounded k hk, jk⟩
  have cutoff : δ = α ∨ M.mem δ α := by
    rcases KP.ordinal_trichotomy_l K ordinal order.ordinal with eq | lt | gt
    · exact Or.inl eq
    · exact Or.inr lt
    · exact (KP.mem_irrefl_d K α (inside α gt)).elim
  obtain ⟨U, small, us, read⟩ := Pmax.il_order_prefix_l Z order ordinal inside
  have cofinal : It_branch_d δ U B := by
    refine ⟨bounded, ?_, ?_, ?_⟩
    · intro i j hi hj
      exact (branch.chain i j hi hj).imp
        (fun ij => (read i j).mpr ⟨ij, bounded j hj⟩)
        (fun ji => (read j i).mpr ⟨ji, bounded i hi⟩)
    · intro i j ij hj
      exact branch.down i j ((read i j).mp ij).1 hj
    · intro i hi
      obtain ⟨j, hj, ij⟩ := (union i).mp hi
      exact ⟨j, hj, Or.inr ij⟩
  refine ⟨δ, U, union, limit, inside, cutoff, small, us, cofinal, read, ?_⟩
  intro δα continued
  have hδ := branch.maximal δ δα (fun i hi => Or.inl (continued i hi))
  exact KP.mem_irrefl_d K δ (bounded δ hδ)

end YesMetaZFC.SetTheory.LargeCardinal
