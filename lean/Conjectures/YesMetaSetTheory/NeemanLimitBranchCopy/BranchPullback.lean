import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail

/-! # 受限迭代博弈中背景枝的原像

在相关阶段上的单调满射可以有非单点纤维。取背景枝原像的树序向下闭包，
得到源树的实际共尾枝。沿相关阶段读取该枝精确恢复背景枝的原像。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Neeman §2 条件 (2)、(3)、(5) 给出 Cases 2–3 使用的实际共尾枝。
最后一个等价式在满射的每一条图记录处恢复原像。 -/
theoremₛ It_branch_d.pullback_surjection_l {α T θ U S φ c}
    (source : It_order_d α T) (target : It_order_d θ U)
    (inside : M.MemberSubset S α)
    (cofinal : ∀ i, M.mem i α → ∃ j, M.mem j S ∧ (i = j ∨ M.mem i j))
    (indices : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) φ S θ)
    (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) φ S θ)
    (monotone : ∀ i j ξ η, M.mem i j → Rd_entry_d i ξ φ → Rd_entry_d j η φ →
      ξ = η ∨ M.mem ξ η)
    (treeOrder : ∀ i j ξ η, M.mem i j → Rd_entry_d i ξ φ → Rd_entry_d j η φ →
      (Rd_entry_d i j T ↔ Rd_entry_d ξ η U))
    (branch : It_branch_d θ U c) :
    ∃ b, It_branch_d α T b ∧
      (∀ i, M.mem i b ↔ ∃ j ξ, Rd_entry_d i j T ∧ Rd_entry_d j ξ φ ∧ M.mem ξ c) ∧
      ∀ i ξ, Rd_entry_d i ξ φ → (M.mem i b ↔ M.mem ξ c) := by
  obtainₛ b, read := ⟪i ∈ α | ∃ j ξ, Rd_entry_d(i, j, T) ∧ Rd_entry_d(j, ξ, φ) ∧ ξ ∈ c⟫
  have closure i : M.mem i b ↔ ∃ j ξ, Rd_entry_d i j T ∧ Rd_entry_d j ξ φ ∧ M.mem ξ c := by
    refine (read i).trans ⟨And.right, ?_⟩
    rintro ⟨j, ξ, edge, image, member⟩
    exact ⟨(source.bound i j edge).1, j, ξ, edge, image, member⟩
  have sourceMem {i ξ} (image : Rd_entry_d i ξ φ) : M.mem i α :=
    inside i (indices.input_mem_of_pairMember image)
  have lifted {i ξ} (image : Rd_entry_d i ξ φ) (member : M.mem ξ c) : M.mem i b :=
    (closure i).mpr ⟨i, ξ, source.refl i (sourceMem image), image, member⟩
  have sourceLt {i j ξ η} (left : Rd_entry_d i ξ φ) (right : Rd_entry_d j η φ)
      (lt : M.mem ξ η) : M.mem i j := by
    have hξ := indices.output_mem_of_pairMember left
    have hη := indices.output_mem_of_pairMember right
    rcases source.ordinal.wellOrder.linear.compare i (sourceMem left) j (sourceMem right)
      with equal | lt' | gt'
    · have equal := Z.1.eq_of_same_members i j equal
      subst j
      have eq := indices.1.2 i ξ η left right
      exact (target.ordinal.wellOrder.linear.irrefl ξ hξ (eq.symm ▸ lt)).elim
    · exact lt'
    · rcases monotone j i η ξ gt' right left with eq | back
      · exact (target.ordinal.wellOrder.linear.irrefl ξ hξ (eq ▸ lt)).elim
      · exact (target.ordinal.wellOrder.linear.irrefl η hη
          ((target.ordinal.mem hη).transitive ξ lt η back)).elim
  have comparable {i j ξ η} (left : Rd_entry_d i ξ φ) (right : Rd_entry_d j η φ)
      (hξ : M.mem ξ c) (hη : M.mem η c) : Rd_entry_d i j T ∨ Rd_entry_d j i T := by
    rcases source.ordinal.wellOrder.linear.compare i (sourceMem left) j (sourceMem right)
      with equal | lt | gt
    · have eq := Z.1.eq_of_same_members i j equal
      subst j
      exact Or.inl (source.refl i (sourceMem left))
    · exact Or.inl ((treeOrder i j ξ η lt left right).mpr
        (branch.forward_l target hξ hη (monotone i j ξ η lt left right)))
    · exact Or.inr ((treeOrder j i η ξ gt right left).mpr
        (branch.forward_l target hη hξ (monotone j i η ξ gt right left)))
  refine ⟨b, ⟨fun i hi => ((read i).mp hi).1, ?_, ?_, ?_⟩, closure, ?_⟩
  · intro i j hi hj
    obtain_dep ⟨k, ξ, ik, kξ, hξ⟩ := (closure i).mp hi
    obtain_dep ⟨l, η, jl, lη, hη⟩ := (closure j).mp hj
    rcases comparable kξ lη hξ hη with kl | lk
    · exact source.chain i j l (source.trans i k l ik kl) jl
    · exact source.chain i j k ik (source.trans j l k jl lk)
  · intro i j ij hj
    obtain_dep ⟨k, ξ, jk, kξ, hξ⟩ := (closure j).mp hj
    exact (closure i).mpr ⟨k, ξ, source.trans i j k ij jk, kξ, hξ⟩
  · intro i hi
    obtain_dep ⟨k, hk, below⟩ := cofinal i hi
    obtain_dep ⟨ξ, hξ, kξ⟩ := indices.2.2 k hk
    obtain_dep ⟨η, hη, above⟩ := branch.cofinal ξ hξ
    rcases above with rfl | ξη
    · exact ⟨k, lifted kξ hη, below⟩
    · obtain_dep ⟨j, _, jη⟩ := onto η (branch.subset η hη)
      have kj := sourceLt kξ jη ξη
      refine ⟨j, lifted jη hη, Or.inr ?_⟩
      rcases below with rfl | ik
      · exact kj
      · exact (source.ordinal.mem (sourceMem jη)).transitive k kj i ik
  · intro i ξ iξ
    refine ⟨?_, lifted iξ⟩
    intro hi
    obtain_dep ⟨j, η, ij, jη, hη⟩ := (closure i).mp hi
    rcases source.forward i j ij with rfl | lt
    · exact (indices.1.2 i ξ η iξ jη).symm ▸ hη
    · exact branch.down ξ η ((treeOrder i j ξ η lt iξ jη).mp ij) hη

/-- 两条不同的背景枝不能诱导同一源枝。满射使任意背景阶段的
成员资格都可由源枝读取。 -/
theoremₛ it_pullback_branches_distinct_l {θ U S φ c₀ c₁ b₀ b₁}
    (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) φ S θ)
    (left : It_branch_d θ U c₀) (right : It_branch_d θ U c₁)
    (trace₀ : ∀ i ξ, Rd_entry_d i ξ φ → (M.mem i b₀ ↔ M.mem ξ c₀))
    (trace₁ : ∀ i ξ, Rd_entry_d i ξ φ → (M.mem i b₁ ↔ M.mem ξ c₁))
    (distinct : c₀ ≠ c₁) : b₀ ≠ b₁ := by
  intro equal
  subst b₁
  apply distinct
  apply Z.1.eq_of_same_members
  intro ξ
  have read (hξ : M.mem ξ θ) : M.mem ξ c₀ ↔ M.mem ξ c₁ := by
    obtain_dep ⟨i, _, image⟩ := onto ξ hξ
    exact (trace₀ i ξ image).symm.trans (trace₁ i ξ image)
  exact ⟨fun h => (read (left.subset ξ h)).mp h,
    fun h => (read (right.subset ξ h)).mpr h⟩

end YesMetaZFC.SetTheory.LargeCardinal
