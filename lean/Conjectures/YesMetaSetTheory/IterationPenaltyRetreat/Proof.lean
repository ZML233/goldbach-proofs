import Conjectures.YesMetaSetTheory.IterationLimitPrefix
import YesMetaZFC.SetTheory.Pmax.Prep.MASyntax

/-! # 受限迭代博弈中的实际树初段

沿良基共尾枝限制时，旧直极限给出短枝的良基实现。Neeman 定义 2.3
的唯一选枝性质沿初段保持，并排除有界的良基极大枝。受罚后在所选枝
上截去尾段，保留未被禁止的阶段及截点的实际嵌入图。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 共尾的枝迹有自己的良基直极限。其向长枝直极限的实现沿原腿函数逐点限制。 -/
theoremₛ It_wf_branch_d.restrict_prefix_l {ω α T Q G B β U Q₀ G₀}
    (wf : It_wf_branch_d Z ω α T Q G B) (hω : M.IsOmega ω)
    (long : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω α T Q G) (short : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω β U Q₀ G₀)
    (orderRead : ∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∧ M.mem j β)
    (modelRead : ∀ i c, Rd_entry_d i c Q₀ ↔ M.mem i β ∧ Rd_entry_d i c Q)
    (mapRead : ∀ i j f, It_map_d G₀ i j f ↔ M.mem j β ∧ It_map_d G i j f)
    (nonempty : ∃ i, M.mem i β)
    (cofinal : ∀ i, M.mem i β → ∃ j, M.mem j β ∧ M.mem j B ∧ (i = j ∨ M.mem i j)) :
    ∃ C c X R P P₀, (∀ i, M.mem i C ↔ M.mem i β ∧ M.mem i B) ∧
      It_wf_branch_d Z ω β U Q₀ G₀ C ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G c X R P ∧ Wf_rel_d X R ∧
      It_embedding_d (kp_pair_l (ZF.modelsKP Z)) ω C Q₀ G₀ c X R P₀ ∧
      ∀ i f, Rd_entry_d i f P₀ ↔ M.mem i C ∧ Rd_entry_d i f P := by
  obtain_dep ⟨branch, L, A, p, H, V, q, c, X, R, _, system, elementary, limit, model, well⟩ := wf
  obtainₛ C, members := ⟪i ∈ β | i ∈ B⟫
  have shortBranch : It_branch_d β U C := by
    refine ⟨fun i hi => ((members i).mp hi).1, ?_, ?_, ?_⟩
    · intro i j hi hj
      obtain_dep ⟨hiβ, hiB⟩ := (members i).mp hi
      obtain_dep ⟨hjβ, hjB⟩ := (members j).mp hj
      exact (branch.chain i j hiB hjB).imp
        (fun h => (orderRead i j).mpr ⟨h, hjβ⟩) (fun h => (orderRead j i).mpr ⟨h, hiβ⟩)
    · intro i j hij hj
      exact (members i).mpr ⟨(short.order.bound i j hij).1,
        branch.down i j ((orderRead i j).mp hij).1 ((members j).mp hj).2⟩
    · intro i hi
      obtain_dep ⟨j, hjβ, hjB, above⟩ := cofinal i hi
      exact ⟨j, (members j).mpr ⟨hjβ, hjB⟩, above⟩
  obtain_dep ⟨e, identity, identityRead⟩ := smap_identity_l (kp_pair_l (ZF.modelsKP Z)) Z (c := c) (X := X) hω
  obtain_dep ⟨P, _, cone, _, _, _⟩ := it_limit_cone_l Z hω long branch.subset system elementary limit model model identity
    (fun x hx => ⟨x, hx, (identityRead x x).mpr ⟨hx, rfl⟩⟩)
  obtainₛ P₀, restriction := ⟪P ↾ C⟫ using (kp_pair_l (ZF.modelsKP Z))
  have legs : It_embedding_d (kp_pair_l (ZF.modelsKP Z)) ω C Q₀ G₀ c X R P₀ := by
    refine ⟨model, restriction.isSetFunction cone.function, ?_, ?_, ?_⟩
    · intro i
      refine ⟨?_, fun ⟨f, hf⟩ => ((restriction.2 i f).mp hf).1⟩
      intro hi
      obtain_dep ⟨f, hf⟩ := (cone.domain i).mp ((members i).mp hi).2
      exact ⟨f, (restriction.2 i f).mpr ⟨hi, hf⟩⟩
    · intro i f d Y S hf hd my
      exact cone.elementary i f d Y S ((restriction.2 i f).mp hf).2 ((modelRead i d).mp hd).2 my
    · intro i j f v w hf hv hw x y z hxy hyz
      exact cone.commute i j f v w ((mapRead i j f).mp hf).2
        ((restriction.2 i v).mp hv).2 ((restriction.2 j w).mp hw).2 x y z hxy hyz
  obtain_dep ⟨i, hi⟩ := nonempty
  obtain_dep ⟨j, hj, _⟩ := shortBranch.cofinal i hi
  have shortWf := it_realized_branch_l Z hω short shortBranch ⟨j, hj⟩ (legs.realizer_l Z hω) well
  exact_pack ⟨C, c, X, R, P, P₀, members, shortWf, cone, well, legs, restriction.2⟩

/-- Neeman 定义 2.3 在实际粗树初段上的表述。 -/
noncomputable def It_picks_unique_wf_branches_d (ω α T Q G : M.Domain) : Prop :=
  ∀ β U Q₀ G₀, M.mem β α → M.IsLimitOrdinal β → It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω β U Q₀ G₀ →
    (∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∧ M.mem j β) →
    (∀ i c, Rd_entry_d i c Q₀ ↔ M.mem i β ∧ Rd_entry_d i c Q) →
    (∀ i j f, It_map_d G₀ i j f ↔ M.mem j β ∧ It_map_d G i j f) →
    ∃ B, It_wf_branch_d Z ω β U Q₀ G₀ B ∧
      (∀ i, M.mem i B ↔ M.mem i β ∧ Rd_entry_d i β T) ∧
      ∀ C, It_wf_branch_d Z ω β U Q₀ G₀ C → C = B

/-- 截取初段之后，内部的每一处先前选择仍由同一条枝给出。 -/
theoremₛ It_picks_unique_wf_branches_d.prefix_l {ω α T Q G β U Q₀ G₀}
    (picks : It_picks_unique_wf_branches_d Z ω α T Q G)
    (ob : M.IsOrdinal β) (inside : M.MemberSubset β α)
    (orderRead : ∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∧ M.mem j β)
    (modelRead : ∀ i c, Rd_entry_d i c Q₀ ↔ M.mem i β ∧ Rd_entry_d i c Q)
    (mapRead : ∀ i j f, It_map_d G₀ i j f ↔ M.mem j β ∧ It_map_d G i j f) :
    It_picks_unique_wf_branches_d Z ω β U Q₀ G₀ := by
  intro δ S D F hδ hl diagram subOrder subModel subMap
  have bound i (hi : M.mem i δ) : M.mem i β := ob.transitive δ hδ i hi
  have edge i j : Rd_entry_d i j S ↔ Rd_entry_d i j T ∧ M.mem j δ := by
    refine (subOrder i j).trans ⟨fun ⟨h, hj⟩ => ⟨((orderRead i j).mp h).1, hj⟩,
      fun ⟨h, hj⟩ => ⟨(orderRead i j).mpr ⟨h, bound j hj⟩, hj⟩⟩
  have row i c : Rd_entry_d i c D ↔ M.mem i δ ∧ Rd_entry_d i c Q := by
    refine (subModel i c).trans ⟨fun ⟨hi, h⟩ => ⟨hi, ((modelRead i c).mp h).2⟩,
      fun ⟨hi, h⟩ => ⟨hi, (modelRead i c).mpr ⟨bound i hi, h⟩⟩⟩
  have arrow i j f : It_map_d F i j f ↔ M.mem j δ ∧ It_map_d G i j f := by
    refine (subMap i j f).trans ⟨fun ⟨hj, h⟩ => ⟨hj, ((mapRead i j f).mp h).2⟩,
      fun ⟨hj, h⟩ => ⟨hj, (mapRead i j f).mpr ⟨bound j hj, h⟩⟩⟩
  obtain_dep ⟨B, wf, read, unique⟩ := picks δ S D F (inside δ hδ) hl diagram edge row arrow
  exact ⟨B, wf, fun i => (read i).trans (and_congr_right fun _ =>
    ((orderRead i δ).trans (and_iff_left hδ)).symm), unique⟩

/-- 有界的良基共尾枝由其上确界处的旧顶点继续。该顶点使用原图的全部入腿。 -/
theoremₛ It_tree_core_d.bounded_wf_branch_target_l {ω c₀ α T Q G E β U Q₀ G₀ B}
    (tree : It_tree_core_d Z ω c₀ α T Q G E)
    (picks : It_picks_unique_wf_branches_d Z ω α T Q G)
    (hβ : M.mem β α) (hl : M.IsLimitOrdinal β)
    (short : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω β U Q₀ G₀)
    (orderRead : ∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∧ M.mem j β)
    (modelRead : ∀ i c, Rd_entry_d i c Q₀ ↔ M.mem i β ∧ Rd_entry_d i c Q)
    (mapRead : ∀ i j f, It_map_d G₀ i j f ↔ M.mem j β ∧ It_map_d G i j f)
    (wf : It_wf_branch_d Z ω β U Q₀ G₀ B) :
    (∀ i, M.mem i B ↔ M.mem i β ∧ Rd_entry_d i β T) ∧
      ¬ M.mem β B ∧
      ∃ c X R P, Rd_entry_d β c Q ∧ It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q₀ G₀ c X R P ∧
        ∀ i f, Rd_entry_d i f P ↔ M.mem i B ∧ It_map_d G i β f := by
  obtain_dep ⟨C, _, read, unique⟩ := picks β U Q₀ G₀ hβ hl short orderRead modelRead mapRead
  have eq := unique B wf
  have branchRead i : M.mem i B ↔ M.mem i β ∧ Rd_entry_d i β T := eq.symm ▸ read i
  obtain_dep ⟨_, _, _, _, D, c, X, R, P, _, hc, _, canonicalRead, cone, legsRead, _⟩ :=
    tree.limit_prefix_l Z hβ hl
  have same : D = B := Z.1.eq_of_same_members D B (fun i => (canonicalRead i).trans (branchRead i).symm)
  subst D
  have incoming : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q₀ G₀ c X R P := by
    refine ⟨⟨cone.model, cone.function, cone.domain, ?_, ?_⟩, cone.cover⟩
    · intro i f d Y S hf hd my
      exact tree.diagram.elementary i β f d Y S c X R
        ((legsRead i f).mp hf).2 ((modelRead i d).mp hd).2 hc my cone.model
    · intro i j f v w hf hv hw x y z hxy hyz
      exact tree.diagram.comp i j β f w v
        ((mapRead i j f).mp hf).2 ((legsRead j w).mp hw).2 ((legsRead i v).mp hv).2 x y z hxy hyz
  exact ⟨branchRead, fun h => hl.1.wellOrder.linear.irrefl β ((branchRead β).mp h).1 ((branchRead β).mp h).1,
    c, X, R, P, hc, incoming, legsRead⟩

/-- 受罚分支在某个不低于罚则起点的枝顶截取。未被此轮罚则禁止的旧
阶段仍在初段，截得的短枝由同一长枝的实际良基极限实现。 -/
theoremₛ It_tree_d.retreat_along_branch_l {ω c₀ α T Q G E η B}
    (tree : It_tree_d Z ω c₀ α T Q G E) (hl : M.IsLimitOrdinal α) (hη : M.mem η α)
    (picks : It_picks_unique_wf_branches_d Z ω α T Q G)
    (wf : It_wf_branch_d Z ω α T Q G B) :
    ∃ k β U Q₀ G₀ E₀ C c X R P P₀, M.mem k B ∧ (η = k ∨ M.mem η k) ∧
      M.SuccessorOf β k ∧ M.mem β α ∧ It_tree_d Z ω c₀ β U Q₀ G₀ E₀ ∧
      It_picks_unique_wf_branches_d Z ω β U Q₀ G₀ ∧
      (∀ i, M.mem i α → ¬ (η = i ∨ M.mem η i) → M.mem i β) ∧
      (∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∧ M.mem j β) ∧
      (∀ i a, Rd_entry_d i a Q₀ ↔ M.mem i β ∧ Rd_entry_d i a Q) ∧
      (∀ i j f, It_map_d G₀ i j f ↔ M.mem j β ∧ It_map_d G i j f) ∧
      (∀ i p, Rd_entry_d i p E₀ ↔
        (∃ j, M.mem j β ∧ M.SuccessorOf j i) ∧ Rd_entry_d i p E) ∧
      (∀ i, M.mem i C ↔ M.mem i β ∧ M.mem i B) ∧ M.mem k C ∧
      It_wf_branch_d Z ω β U Q₀ G₀ C ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G c X R P ∧ Wf_rel_d X R ∧
      It_embedding_d (kp_pair_l (ZF.modelsKP Z)) ω C Q₀ G₀ c X R P₀ ∧
      ∀ i f, Rd_entry_d i f P₀ ↔ M.mem i C ∧ Rd_entry_d i f P := by
  obtain_dep ⟨k, hk, past⟩ := wf.1.cofinal η hη
  have hkα := wf.1.subset k hk
  obtain_dep ⟨β, ob, succ⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (hl.1.mem hkα)
  have hβ := Pmax.Prep.succ_mem_limit_l Z hl hkα succ
  have nonempty : ∃ i, M.mem i β := ⟨k, succ.predecessor_mem⟩
  obtain_dep ⟨U, Q₀, G₀, E₀, short, orderRead, modelRead, mapRead, moveRead⟩ :=
    tree.toIt_tree_core_d.prefix_l Z hβ nonempty
  have prefixTree : It_tree_d Z ω c₀ β U Q₀ G₀ E₀ :=
    ⟨short, fun i c hc => tree.sources i c ((modelRead i c).mp hc).2⟩
  have prefixPicks := picks.prefix_l Z ob (hl.1.transitive β hβ) orderRead modelRead mapRead
  have cofinal i (hi : M.mem i β) : ∃ j, M.mem j β ∧ M.mem j B ∧ (i = j ∨ M.mem i j) :=
    ⟨k, succ.predecessor_mem, hk, ((succ i).mp hi).elim Or.inr
      (fun eq => Or.inl (Z.1.eq_of_same_members i k eq))⟩
  obtain_dep ⟨C, c, X, R, P, P₀, members, shortWf, cone, well, legs, legRead⟩ :=
    wf.restrict_prefix_l Z tree.omega tree.diagram short.diagram orderRead modelRead mapRead nonempty cofinal
  have retained i (hi : M.mem i α) (allowed : ¬ (η = i ∨ M.mem η i)) : M.mem i β := by
    rcases hl.1.wellOrder.linear.compare i hi η hη with same | hiη | hηi
    · exact (allowed (Or.inl (Z.1.eq_of_same_members i η same).symm)).elim
    · rcases past with rfl | hηk
      · exact (succ i).mpr (Or.inl hiη)
      · exact (succ i).mpr (Or.inl ((hl.1.mem hkα).transitive η hηk i hiη))
    · exact (allowed (Or.inr hηi)).elim
  exact_pack ⟨k, β, U, Q₀, G₀, E₀, C, c, X, R, P, P₀, hk, past, succ, hβ, prefixTree,
    prefixPicks, retained, orderRead, modelRead, mapRead, moveRead,
    members, (members k).mpr ⟨succ.predecessor_mem, hk⟩, shortWf, cone, well, legs, legRead⟩

end YesMetaZFC.SetTheory.LargeCardinal
