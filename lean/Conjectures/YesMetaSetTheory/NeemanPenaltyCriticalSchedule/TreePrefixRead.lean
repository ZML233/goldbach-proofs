import Conjectures.YesMetaSetTheory.IterationLimitPrefix

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 截取已有极限节点时，保留原树操作、模型、映射及节点入腿的逐行读数。 -/
theoremₛ It_tree_core_d.limit_prefix_read_l {ω c₀ α T Q G E β}
    (tree : It_tree_core_d Z ω c₀ α T Q G E) (hβ : M.mem β α)
    (hl : M.IsLimitOrdinal β) :
    ∃ U Q' G' E' B c X R P, It_tree_core_d Z ω c₀ β U Q' G' E' ∧
      Rd_entry_d β c Q ∧ It_branch_d β U B ∧
      (∀ i, M.mem i B ↔ M.mem i β ∧ Rd_entry_d i β T) ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q' G' c X R P ∧
      (∀ i f, Rd_entry_d i f P ↔ M.mem i B ∧ It_map_d G i β f) ∧
      (Wf_rel_d X R → It_wf_branch_d Z ω β U Q' G' B) ∧
      (∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∧ M.mem j β) ∧
      (∀ i a, Rd_entry_d i a Q' ↔ M.mem i β ∧ Rd_entry_d i a Q) ∧
      (∀ i j f, It_map_d G' i j f ↔ M.mem j β ∧ It_map_d G i j f) ∧
      ∀ i p, Rd_entry_d i p E' ↔
        (∃ j, M.mem j β ∧ M.SuccessorOf j i) ∧ Rd_entry_d i p E := by
  obtain_dep ⟨U, Q', G', E', initialTree, orderRead, modelRead, mapRead, moveRead⟩ :=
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
    (fun wf => it_realized_branch_l Z tree.omega initialTree.diagram branch ⟨j, hj⟩
      (embedding.realizer_l Z tree.omega) wf), orderRead, modelRead, mapRead, moveRead⟩

end YesMetaZFC.SetTheory.LargeCardinal
