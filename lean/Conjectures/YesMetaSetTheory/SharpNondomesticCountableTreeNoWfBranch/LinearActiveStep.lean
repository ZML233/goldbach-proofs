import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail

/-! # 线性树上由原活动边给出的后继步骤 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 全线性树中，序数直接前驱也是同一实际树图中的直接前驱。
    原所属与前驱重合时，指定活动边在这张图中实现后继，末端只需活动边给出的原关系码。 -/
theoremₛ it_linear_active_step_l {ω α T Q G E i j a b f p}
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω α T Q G) (linear : It_branch_d α T α)
    (hj : M.mem j α) (succ : M.SuccessorOf j i)
    (ia : Rd_entry_d i a Q) (jb : Rd_entry_d j b Q)
    (edge : It_map_d G i j f) (ip : Rd_entry_d i p E)
    (active : It_active_d Z ω a a b f p) :
    It_step_d Z ω T Q G E i j := by
  have order := diagram.order
  have hi := order.ordinal.transitive j hj i succ.predecessor_mem
  have ij := linear.forward_l order hi hj (Or.inr succ.predecessor_mem)
  have pred : It_pred_d T i j := by
    refine ⟨succ.predecessor_mem, fun k => ⟨?_, ?_⟩⟩
    · intro kj
      rcases order.forward k j kj with eq | lt
      · exact Or.inl eq
      · have ki : k = i ∨ M.mem k i :=
          ((succ k).mp lt).elim Or.inr (fun eq => Or.inl (Z.1.eq_of_same_members k i eq))
        exact Or.inr (linear.forward_l order (order.bound k j kj).1 hi ki)
    · rintro (rfl | ki)
      · exact order.refl _ hj
      · exact order.trans k i j ki ij
  exact ⟨i, a, a, b, f, p, pred, ia, ia, jb, edge, ip, Or.inr active⟩

end YesMetaZFC.SetTheory.LargeCardinal
