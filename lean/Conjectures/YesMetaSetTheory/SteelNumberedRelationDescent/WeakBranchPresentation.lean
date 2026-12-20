import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakBranchRule
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakBranchCollapse

/-! # 极限选枝绕开拟迭代树的末模型 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)


include Z in
/-- 极限选枝不经过全树的末节点。任何分支节点后面还有更晚的节点。 -/
theorem It_weak_selected_branch_d.excludes_last_l {α T B δ U j : M.Domain}
    (selected : It_weak_selected_branch_d α T B δ U) (tree : It_order_d α T)
    (last : M.SuccessorOf α j) : ¬ M.mem j B := by
  intro hj
  obtain ⟨branch, later⟩ := selected.maximal_l Z tree
  obtain ⟨i, hi, ji⟩ := later j hj
  have inside := branch.subset i hi
  rcases (last i).mp inside with before | equal
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) i ((tree.ordinal.mem inside).transitive j ji i before)
  · have eq := Z.1.eq_of_same_members i j equal
    exact KP.mem_irrefl_d (ZF.modelsKP Z) j (eq ▸ ji)

/-- 一个选枝应答所用的阶段关系都位于拟迭代树的非末节点。
    从这些阶段的外延性推出原分支商的外延性，并识别它的传递呈现。 -/
theorem It_weak_selected_branch_d.transitive_reply_l {α T Q G B δ U : M.Domain}
    (selected : It_weak_selected_branch_d α T B δ U) (diagram : It_rel_diagram_d (kp_pair_l (ZF.modelsKP Z)) α T Q G)
    (earlier : ∀ i c X W, Rd_entry_d i c Q → Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X W →
      (¬ M.SuccessorOf α i) → Wc_ext_d X W) :
    ∃ L A p H R q d C S, It_system_d B L Q G A p H R ∧
      Di_limit_d A p H R q C S ∧ Di_classes_d A H q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) d C S ∧ Wc_ext_d C S ∧
      (It_wf_d (kp_pair_l (ZF.modelsKP Z)) d ↔ ∃ Y F e V, Wc_iso_d C S Y F ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) e Y V ∧
        ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F →
          (Rd_entry_d a b S ↔ Rd_entry_d x y V)) := by
  obtain ⟨L, A, p, H, R, q, d, C, S, _, system, quotient, classes, reply, wellfounded⟩ :=
    selected.response_l Z diagram
  have onTree := (selected.maximal_l Z diagram.order).1.subset
  have stages (i c X W : M.Domain) (hi : M.mem i B)
      (ic : Rd_entry_d i c Q) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X W) : Wc_ext_d X W :=
    earlier i c X W ic model (fun last => selected.excludes_last_l Z diagram.order last hi)
  obtain ⟨ext, collapse⟩ :=
    it_branch_membership_collapse_l Z diagram onTree system quotient reply stages
  exact ⟨L, A, p, H, R, q, d, C, S, system, quotient, classes, reply, ext,
    wellfounded.trans collapse⟩

end YesMetaZFC.SetTheory.LargeCardinal
