import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakBranchPredicateCollapse
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakBranchLeg
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakBranchPresentation
import YesMetaZFC.Model.SetTheory.DirectedSystem.Isomorphism
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakBranchPredicateAtoms

/-! # 带谓词的弱迭代选枝应答 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)


/-- 从原树的带谓词关系图取指定分支的规范商。只检验隶属商的良基性。
    传递应答逐阶段给出实际映射，保留隶属和谓词，并与原树过渡交换。 -/
theorem It_weak_selected_branch_d.predicate_reply_l {α T Q G B δ U : M.Domain}
    (selected : It_weak_selected_branch_d α T B δ U) (diagram : It_rel_diagram_d (kp_pair_l (ZF.modelsKP Z)) α T Q G)
    (earlier : ∀ i c X W, Rd_entry_d i c Q → Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X W → (¬ M.SuccessorOf α i) →
      ∃ V, M.TransitiveSet X ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) c X V W) :
    ∃ L A p H R q C S E,
      (∀ i j, Rd_entry_d i j L ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j T) ∧
      It_system_d B L Q G A p H R ∧
      Di_limit_d A p H R q C S ∧ Di_classes_d A H q ∧ Di_mem_d C S E ∧ Wc_ext_d C E ∧
      (Wf_rel_d C E → ∃ Y F V e W r P,
        Wc_iso_d C E Y F ∧ Di_mark_d S Y F V ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) e Y V W ∧
        Di_limit_d A p H R r Y W ∧
        (∀ a y, Rd_entry_d a y r ↔ M.mem a A ∧ ∃ b, Rd_entry_d a b q ∧ Rd_entry_d b y F) ∧
        M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) P ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) B P ∧
        (∀ i f, Rd_entry_d i f P ↔ M.mem i B ∧ It_project_d r i f) ∧
        (∀ i f c X V₀ W₀, Rd_entry_d i f P → Rd_entry_d i c Q → Spred_d (kp_pair_l (ZF.modelsKP Z)) c X V₀ W₀ →
          M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Y ∧
          (∀ x y u v, Rd_entry_d x u f → Rd_entry_d y v f → (M.mem x y ↔ M.mem u v)) ∧
          (∀ x u, Rd_entry_d x u f → (M.mem x V₀ ↔ M.mem u V))) ∧
        (∀ i j g f h x y z, It_map_d G i j g → Rd_entry_d i f P → Rd_entry_d j h P →
          Rd_entry_d x y g → Rd_entry_d y z h → Rd_entry_d x z f) ∧
        ∀ y, M.mem y Y → ∃ i f x, Rd_entry_d i f P ∧ Rd_entry_d x y f) := by
  obtain ⟨L, A, p, H, R, q, d, C, S, order, system, quotient, classes, reply, _⟩ :=
    selected.response_l Z diagram
  have inside := (selected.maximal_l Z diagram.order).1.subset
  have stages (i c X W : M.Domain) (hi : M.mem i B) (ic : Rd_entry_d i c Q)
      (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X W) : ∃ V, M.TransitiveSet X ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) c X V W :=
    earlier i c X W ic model (fun last => selected.excludes_last_l Z diagram.order last hi)
  obtain ⟨E, pure, ext, collapse⟩ := it_branch_predicate_collapse_l Z diagram inside system quotient reply stages
  refine ⟨L, A, p, H, R, q, C, S, E, order, system, quotient, classes, pure, ext, ?_⟩
  intro wf
  obtain ⟨Y, F, V, e, W, iso, mark, target, atomic⟩ := collapse.mp wf
  obtainₛ r, rf, read := ⟪F ∘ q⟫ via (fn0_function_l (ZF.modelsKP Z) quotient.projection), (fn0_function_l (ZF.modelsKP Z) iso.function)
  have moved := di_limit_iso_l (ZF.modelsKP Z) quotient (iso.bijection_l (ZF.modelsKP Z))
    (fn0_of_function_l (ZF.modelsKP Z) rf) read target.1.2.2 atomic
  obtain ⟨P, fn, dom, project, embeds, commute, cover⟩ :=
    it_branch_rel_legs_l Z diagram inside system moved
  refine ⟨Y, F, V, e, W, r, P, iso, mark, target, moved, read, fn, dom, project, ?_, commute, cover⟩
  intro i f c X V₀ W₀ fi ic source
  obtain ⟨injection, relation⟩ := embeds i f c X W₀ fi ic source.1
  obtain ⟨member, mark⟩ := it_predicate_graph_atoms_l (ZF.modelsKP Z) source target injection relation
  exact ⟨injection, member, mark⟩

end YesMetaZFC.SetTheory.LargeCardinal
