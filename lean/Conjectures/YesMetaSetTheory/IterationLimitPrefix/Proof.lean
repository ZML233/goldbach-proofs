import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryInput
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ReturnFactor

/-! # 粗迭代树的序数初段与极限入腿

截取原操作表时，以后继结点是否仍在初段为准。在已有极限结点处，
严格前驱构成初段上的共尾枝，原入腿把该枝实现到极限模型。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ It_tree_core_d.prefix_l {ω c₀ α T Q G E β}
    (tree : It_tree_core_d Z ω c₀ α T Q G E) (hβ : M.mem β α)
    (nonempty : ∃ i, M.mem i β) :
    ∃ U Q' G' E', It_tree_core_d Z ω c₀ β U Q' G' E' ∧
      (∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∧ M.mem j β) ∧
      (∀ i b, Rd_entry_d i b Q' ↔ M.mem i β ∧ Rd_entry_d i b Q) ∧
      (∀ i j f, It_map_d G' i j f ↔ M.mem j β ∧ It_map_d G i j f) ∧
      ∀ i p, Rd_entry_d i p E' ↔
        (∃ j, M.mem j β ∧ M.SuccessorOf j i) ∧ Rd_entry_d i p E := by
  have ordinal := tree.diagram.order.ordinal
  have ob := ordinal.mem hβ
  have inside : M.MemberSubset β α := ordinal.transitive β hβ
  obtain_dep ⟨U, order, sub, orderRead⟩ := Pmax.il_order_prefix_l Z tree.diagram.order ob inside
  obtain_dep ⟨Q', G', diagram, _, _, modelRead, mapRead⟩ :=
    Pmax.il_diagram_prefix_l Z tree.diagram inside order sub orderRead
  obtainₛ A, index := ⟪i ∈ β | ∃ j ∈ β, KP.succ0_sat_l(j, i)⟫
  have stage i : M.mem i A ↔ ∃ j, M.mem j β ∧ M.SuccessorOf j i :=
    (index i).trans ⟨And.right, fun ⟨j, hj, succ⟩ =>
      ⟨ob.transitive j hj i succ.predecessor_mem, j, hj, succ⟩⟩
  obtainₛ E', cut := ⟪E ↾ A⟫ using (kp_pair_l (ZF.modelsKP Z))
  have moveRead i p := (cut.2 i p).trans (and_congr (stage i) Iff.rfl)
  have root z (zero : ∀ x, ¬ M.mem x z) : Rd_entry_d z c₀ Q' :=
    (modelRead z c₀).mpr
      ⟨Structure.IsOrdinal.empty_mem_of_nonempty (ZF.modelsKP Z) ob nonempty zero, tree.root z zero⟩
  have domain i : (∃ p, Rd_entry_d i p E') ↔ ∃ j, M.mem j β ∧ M.SuccessorOf j i := by
    constructor
    · rintro ⟨p, hp⟩
      exact ((moveRead i p).mp hp).1
    · rintro ⟨j, hj, hs⟩
      obtain_dep ⟨p, hp⟩ := (tree.move_domain i).mpr ⟨j, inside j hj, hs⟩
      exact ⟨p, (moveRead i p).mpr ⟨⟨j, hj, hs⟩, hp⟩⟩
  have step i j (hj : M.mem j β) (hs : M.SuccessorOf j i) : It_step_d Z ω U Q' G' E' i j := by
    obtain_dep ⟨k, c, d, b, f, p, ⟨hkj, pred⟩, hc, hd, hb, hf, hp, valid⟩ :=
      tree.steps i j (inside j hj) hs
    have hi := ob.transitive j hj i hs.predecessor_mem
    have hk := ob.transitive j hj k hkj
    have pred' : It_pred_d U k j :=
      ⟨hkj, fun l => (orderRead l j).trans ((and_iff_left hj).trans
        ((pred l).trans (or_congr Iff.rfl ((orderRead l k).trans (and_iff_left hk)).symm)))⟩
    exact_pack ⟨k, c, d, b, f, p, pred', (modelRead i c).mpr ⟨hi, hc⟩,
      (modelRead k d).mpr ⟨hk, hd⟩, (modelRead j b).mpr ⟨hj, hb⟩,
      (mapRead k j f).mpr ⟨hj, hf⟩, (moveRead i p).mpr ⟨⟨j, hj, hs⟩, hp⟩, valid⟩
  have limit δ (hδ : M.mem δ β) (hl : M.IsLimitOrdinal δ) : It_limit_d U Q' G' δ := by
    intro c X R hc tag y hy
    obtain_dep ⟨i, hi, hiδ, f, hf, x, hxy⟩ :=
      tree.limits δ (inside δ hδ) hl c X R ((modelRead δ c).mp hc).2 tag y hy
    exact_pack ⟨i, hi, (orderRead i δ).mpr ⟨hiδ, hδ⟩, f, (mapRead i δ f).mpr ⟨hδ, hf⟩, x, hxy⟩
  exact_pack ⟨U, Q', G', E',
    ⟨tree.omega, diagram, root, cut.isSetFunction tree.move_function, domain, step, limit⟩,
    orderRead, modelRead, mapRead, moveRead⟩

/-- 已有极限节点的全部严格前驱和实际入腿给出一个共尾枝及其实现。
    该节点良基时，同一枝的原始直接极限也良基。 -/
theoremₛ It_tree_core_d.limit_prefix_l {ω c₀ α T Q G E β}
    (tree : It_tree_core_d Z ω c₀ α T Q G E) (hβ : M.mem β α)
    (hl : M.IsLimitOrdinal β) :
    ∃ U Q' G' E' B c X R P, It_tree_core_d Z ω c₀ β U Q' G' E' ∧
      Rd_entry_d β c Q ∧ It_branch_d β U B ∧
      (∀ i, M.mem i B ↔ M.mem i β ∧ Rd_entry_d i β T) ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q' G' c X R P ∧
      (∀ i f, Rd_entry_d i f P ↔ M.mem i B ∧ It_map_d G i β f) ∧
      (Wf_rel_d X R → It_wf_branch_d Z ω β U Q' G' B) := by
  obtain_dep ⟨U, Q', G', E', initialTree, orderRead, modelRead, mapRead, _⟩ :=
    tree.prefix_l Z hβ hl.2.1
  obtain_dep ⟨c, X, R, hc, model⟩ := tree.diagram.model_l Z hβ
  obtainₛ B, index := ⟪i ∈ β | Rd_entry_d(i, β, T)⟫
  have branch : It_branch_d β U B := by
    refine ⟨fun i hi => ((index i).mp hi).1, ?_, ?_, ?_⟩
    · intro i j hi hj
      obtain_dep ⟨hiβ, hiT⟩ := (index i).mp hi
      obtain_dep ⟨hjβ, hjT⟩ := (index j).mp hj
      exact (tree.diagram.order.chain i j β hiT hjT).imp
        (fun hij => (orderRead i j).mpr ⟨hij, hjβ⟩)
        (fun hji => (orderRead j i).mpr ⟨hji, hiβ⟩)
    · intro i j hij hj
      exact (index i).mpr ⟨(initialTree.diagram.order.bound i j hij).1,
        tree.diagram.order.trans i j β ((orderRead i j).mp hij).1 ((index j).mp hj).2⟩
    · intro i hi
      obtain_dep ⟨j, hj, hjT, above⟩ := tree.diagram.order.cofinal β hβ hl i hi
      exact ⟨j, (index j).mpr ⟨hj, hjT⟩, above⟩
  obtainₛ D, _range, P, function, legs := ⟪i ∈ B ↦ f | It_map_d(G, i, β, f)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    exact tree.diagram.map_l Z ((index i).mp hi).2
  case unique =>
    intro i _ f g hf hg
    exact tree.diagram.map_unique_l Z hf hg
  have embedding : It_embedding_d (kp_pair_l (ZF.modelsKP Z)) ω B Q' G' c X R P := by
    refine ⟨model, function.1, function.2.1, ?_, ?_⟩
    · intro i f d Y S hf hd my
      exact tree.diagram.elementary i β f d Y S c X R
        ((legs i f).mp hf).2 ((modelRead i d).mp hd).2 hc my model
    · intro i j f u v hf hu hv x y z hxy hyz
      exact tree.diagram.comp i j β f v u
        ((mapRead i j f).mp hf).2 ((legs j v).mp hv).2 ((legs i u).mp hu).2 x y z hxy hyz
  have cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q' G' c X R P := by
    refine ⟨embedding, ?_⟩
    intro y hy
    obtain_dep ⟨i, hi, hiβ, f, hf, x, hxy⟩ :=
      tree.limits β hβ hl c X R hc model.1 y hy
    exact ⟨i, f, x, (legs i f).mpr ⟨(index i).mpr ⟨hi, hiβ⟩, hf⟩, hxy⟩
  obtain_dep ⟨i, hi⟩ := hl.2.1
  obtain_dep ⟨j, hj, _⟩ := branch.cofinal i hi
  exact_pack ⟨U, Q', G', E', B, c, X, R, P, initialTree, hc, branch, index, cone, legs,
    fun wf => it_realized_branch_l Z tree.omega initialTree.diagram branch ⟨j, hj⟩
      (embedding.realizer_l Z tree.omega) wf⟩

end YesMetaZFC.SetTheory.LargeCardinal
