import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakBranchCollapse
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakBranchLeg
import YesMetaZFC.Model.SetTheory.DirectedSystem.Isomorphism

/-! # 原分支腿在同一传递应答内取值 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)


/-- 良基分支的原商投影与坍塌图复合。传递应答保留每一条原枝腿及其交换律。 -/
theoremₛ it_branch_membership_legs_l {α T Q G B L A p H R q C S d}
    (diagram : It_rel_diagram_d (kp_pair_l (ZF.modelsKP Z)) α T Q G) (inside : M.MemberSubset B α)
    (system : It_system_d B L Q G A p H R) (quotient : Di_limit_d A p H R q C S)
    (response : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d C S) (wf : Wf_rel_d C S)
    (stages : ∀ i c X W, M.mem i B → Rd_entry_d i c Q → Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X W →
      Wc_ext_d X W) :
    ∃ Y F e V r P, Wc_iso_d C S Y F ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) e Y V ∧ Di_limit_d A p H R r Y V ∧
      (∀ a y, Rd_entry_d a y r ↔ M.mem a A ∧ ∃ z, Rd_entry_d a z q ∧ Rd_entry_d z y F) ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) P ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) B P ∧
      (∀ i f, Rd_entry_d i f P ↔ M.mem i B ∧ It_project_d r i f) ∧
      (∀ i f c X W, Rd_entry_d i f P → Rd_entry_d i c Q → Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X W →
        M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Y ∧
        ∀ x y u v, Rd_entry_d x u f → Rd_entry_d y v f →
          (Rd_entry_d x y W ↔ M.mem u v)) ∧
      (∀ i j f u v x y z, It_map_d G i j f → Rd_entry_d i u P → Rd_entry_d j v P →
        Rd_entry_d x y f → Rd_entry_d y z v → Rd_entry_d x z u) ∧
      ∀ y, M.mem y Y → ∃ i f x, Rd_entry_d i f P ∧ Rd_entry_d x y f := by
  have collapse := (it_branch_membership_collapse_l Z diagram inside system quotient response stages).2
  obtain ⟨Y, F, e, V, iso, member, atomic⟩ := collapse.mp wf
  obtainₛ r, fn, read := ⟪F ∘ q⟫ via (fn0_function_l (ZF.modelsKP Z) quotient.projection), (fn0_function_l (ZF.modelsKP Z) iso.function)
  have limit := di_limit_iso_l (ZF.modelsKP Z) quotient (iso.bijection_l (ZF.modelsKP Z)) (fn0_of_function_l (ZF.modelsKP Z) fn) read member.1.2.2 atomic
  obtain ⟨P, pf, pd, project, legs, commute, cover⟩ := it_branch_rel_legs_l Z diagram inside system limit
  refine ⟨Y, F, e, V, r, P, iso, member, limit, read, pf, pd, project, ?_, commute, cover⟩
  intro i f c X W hf ic model
  obtain ⟨injective, preserve⟩ := legs i f c X W hf ic model
  refine ⟨injective, fun x y u v xu yv => (preserve x y u v xu yv).trans ?_⟩
  exact (member.2 u v).trans
    ((and_iff_right (injective.1.output_mem_of_pairMember xu)).trans
      (and_iff_right (injective.1.output_mem_of_pairMember yv)))

end YesMetaZFC.SetTheory.LargeCardinal
