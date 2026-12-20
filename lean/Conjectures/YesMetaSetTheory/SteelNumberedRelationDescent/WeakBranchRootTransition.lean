import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakBranchResponse
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakBranchTransitiveLegs

/-! # 弱迭代应答的根模型映射 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)


/-- 选中分支若有终点，原树的根到终点图已经是这一轮的完整过渡。
    末模型的隶属由原模型码读回，且图保持和反映实际隶属。 -/
theoremₛ it_weak_tip_transition_l {α T Q G B z j c X W d Y V}
    (diagram : It_rel_diagram_d (kp_pair_l (ZF.modelsKP Z)) α T Q G) (branch : It_maximal_branch_d α T B)
    (empty : ∀ x, ¬ M.mem x z) (hj : M.mem j B)
    (root : Rd_entry_d z c Q) (tip : Rd_entry_d j d Q)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X W) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y V) :
    ∃ f, It_map_d G z j f ∧ M.mem z B ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Y ∧
      ∀ x y u v, Rd_entry_d x u f → Rd_entry_d y v f → (M.mem x y ↔ M.mem u v) := by
  have edge := diagram.order.root_l Z empty j (branch.subset j hj)
  obtain ⟨a, azj, ha⟩ := edge
  obtain ⟨f, af⟩ := (diagram.map_domain a).mp ha
  have map : It_map_d G z j f := ⟨a, azj, af⟩
  obtain ⟨inj, atom⟩ := diagram.relation z j f c X W d Y V map root tip source.1 target.1
  refine ⟨f, map, branch.down z j ⟨a, azj, ha⟩ hj, inj, ?_⟩
  intro x y u v xu yv
  have before := (source.2 x y).trans
    ((and_iff_right (inj.1.input_mem_of_pairMember xu)).trans
      (and_iff_right (inj.1.input_mem_of_pairMember yv)))
  have after := (target.2 u v).trans
    ((and_iff_right (inj.1.output_mem_of_pairMember xu)).trans
      (and_iff_right (inj.1.output_mem_of_pairMember yv)))
  exact before.symm.trans ((atom x y u v xu yv).trans after)

/-- 良基极限应答的根映射沿实际规范商与其传递坍塌计算。
    原分支任一图的根边再接该节点的腿，得到同一轮次的根映射。 -/
theoremₛ it_weak_limit_root_transition_l {α T Q G B L A p H R q C S d z c X W}
    (diagram : It_rel_diagram_d (kp_pair_l (ZF.modelsKP Z)) α T Q G) (branch : It_maximal_branch_d α T B)
    (empty : ∀ x, ¬ M.mem x z) (root : Rd_entry_d z c Q) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X W)
    (system : It_system_d B L Q G A p H R) (quotient : Di_limit_d A p H R q C S)
    (response : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d C S) (wf : Wf_rel_d C S)
    (stages : ∀ i b Y V, M.mem i B → Rd_entry_d i b Q → Smdl_d (kp_pair_l (ZF.modelsKP Z)) b Y V →
      Wc_ext_d Y V) :
    ∃ Y F e V P f, Wc_iso_d C S Y F ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) e Y V ∧
      Rd_entry_d z f P ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Y ∧
      (∀ x y, Rd_entry_d x y f ↔ ∃ a b, KPair_d M a z x ∧
        Rd_entry_d a b q ∧ Rd_entry_d b y F) ∧
      (∀ x y u v, Rd_entry_d x u f → Rd_entry_d y v f → (M.mem x y ↔ M.mem u v)) ∧
      ∀ i h g x y u, It_map_d G z i h → Rd_entry_d i g P →
        Rd_entry_d x y h → Rd_entry_d y u g → Rd_entry_d x u f := by
  obtain ⟨j, hj⟩ := branch.nonempty
  have hz := branch.down z j (diagram.order.root_l Z empty j (branch.subset j hj)) hj
  obtain ⟨Y, F, e, V, r, P, iso, target, _, read, _, dom, project, legs, commute, _⟩ :=
    it_branch_membership_legs_l Z diagram branch.subset system quotient response wf stages
  obtain ⟨f, zf⟩ := (dom z).mp hz
  obtain ⟨inj, atom⟩ := legs z f c X W zf root source.1
  refine ⟨Y, F, e, V, P, f, iso, target, zf, inj, ?_, ?_, ?_⟩
  · intro x y
    refine (((project z f).mp zf).2.2 x y).trans ⟨?_, ?_⟩
    · rintro ⟨a, pair, ay⟩
      obtain ⟨_, b, ab, by'⟩ := (read a y).mp ay
      exact ⟨a, b, pair, ab, by'⟩
    · rintro ⟨a, b, pair, ab, by'⟩
      exact ⟨a, pair, (read a y).mpr ⟨(quotient.projection.bound_l ab).1, b, ab, by'⟩⟩
  · intro x y u v xu yv
    have before := (source.2 x y).trans
      ((and_iff_right (inj.1.input_mem_of_pairMember xu)).trans
        (and_iff_right (inj.1.input_mem_of_pairMember yv)))
    exact before.symm.trans (atom x y u v xu yv)
  · intro i h g x y u zh ig xy yu
    exact commute z i h f g x y u zh zf ig xy yu

end YesMetaZFC.SetTheory.LargeCardinal
