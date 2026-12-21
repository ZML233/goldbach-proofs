module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.DeskBridge
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.DoubleStarReconstruct
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.PrunedDiameter
import Mathlib.Tactic.FinCases

section

public section

namespace DiameterSix.DoubleStar
open Classical Finset SimpleGraph Graph CoreTypesGraph
noncomputable section

private theorem occupied {V A : Type*} [Fintype V] [Fintype A]
    {T : SimpleGraph V} (p : A → Fin 2)
    (i : attachLeaves (⊤ : SimpleGraph (Fin 2)) p ≃g T)
    (h : ∀ j, ¬ originalLeaf T (i (.inl j))) (j : Fin 2) : Nonempty (Fiber p j) := by
  classical
  by_contra not_here
  have hp : leafCount p j = 0 := by
    unfold leafCount
    apply card_eq_zero.mpr
    ext a
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    exact fun e => not_here ⟨⟨a,e⟩⟩
  have he := iso_degree i (Sum.inl j)
  rw [attach_degree_inl, hp, add_zero] at he
  have hl : originalLeaf (⊤ : SimpleGraph (Fin 2)) j := by
    fin_cases j
    · refine ⟨1, by decide, fun k hk => ?_⟩
      fin_cases k
      · exact (hk rfl).elim
      · rfl
    · refine ⟨0, by decide, fun k hk => ?_⟩
      fin_cases k
      · rfl
      · exact (hk rfl).elim
  apply h j
  apply degree_eq_one_iff_existsUnique_adj.mp
  rw [he]
  refine (@degree_eq_one_iff_existsUnique_adj (Fin 2) ⊤ j ?_).mpr hl

private theorem positive_leaf_count {V : Type*} [Fintype V]
    {G : SimpleGraph V} (g : G.IsTree) (ng : 2 < Fintype.card V)
    (u : CoreVertices G) (h : originalLeaf (prunedGraph G) u) :
    0 < leafCount (originalParent G g.connected ng) u := by
  classical
  obtain ⟨a,ha,hea⟩ := original_leaf_neighbor u h
  have parent_eq : originalParent G g.connected ng ⟨a,ha⟩ = u :=
    Subtype.ext (ha.unique ha.exists.choose_spec hea.symm)
  unfold leafCount
  exact card_pos.mpr ⟨⟨a,ha⟩, by simpa only [mem_filter, mem_univ, true_and] using parent_eq⟩

private theorem multiset_fin_two (f : Fin 2 → ℕ) : univ.val.map f = {f 0,f 1} := by
  classical
  have he : (univ : Finset (Fin 2)) = {0,1} := by decide
  rw [he]
  rw [insert_val_of_notMem (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)))]
  rfl

theorem reconstruct_five {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (g : G.IsTree) (h : H.IsTree)
    (hd : G.diam = 5) (hx : OrdinaryCSFEq G H) : Nonempty (G ≃g H) := by
  classical
  have hdH : H.diam = 5 := (diam_eq_of_ordinaryCSFEq g h hx).symm.trans hd
  obtain ⟨ng,dg⟩ := pruned_diam_eq_of_three_le g (by omega)
  obtain ⟨nh,dh⟩ := pruned_diam_eq_of_three_le h (by omega)
  have dg3 : (prunedGraph G).diam = 3 := by omega
  have dh3 : (prunedGraph H).diam = 3 := by omega
  obtain ⟨p,i,gi,ga,⟨ig⟩⟩ := standard g ng dg3
  obtain ⟨q,j,hj,ha,⟨ih⟩⟩ := standard h nh dh3
  let c (u : Fin 2) := leafCount (originalParent G g.connected ng) (i (.inl u))
  let d (u : Fin 2) := leafCount (originalParent H h.connected nh) (j (.inl u))
  let w (a : OriginalLeaves (prunedGraph G)) :=
    leafCount (originalParent G g.connected ng) (i (.inr a))
  let v (b : OriginalLeaves (prunedGraph H)) :=
    leafCount (originalParent H h.connected nh) (j (.inr b))
  have il (a : OriginalLeaves (prunedGraph G)) : originalLeaf (prunedGraph G) (i (.inr a)) :=
    (ga a).symm ▸ a.property
  have jl (b : OriginalLeaves (prunedGraph H)) : originalLeaf (prunedGraph H) (j (.inr b)) :=
    (ha b).symm ▸ b.property
  obtain ⟨wG,cG⟩ := observed_labels g ng p i il gi
  obtain ⟨wH,cH⟩ := observed_labels h nh q j jl hj
  have obs := (degreeLeaves_of_ordinaryCSFEq G H g h ng nh hx).2.2
  have hw : univ.val.map w = univ.val.map v := wG.symm.trans (obs ▸ wH)
  have hc : ({c 0,c 1} : Multiset ℕ) = {d 0,d 1} := by
    rw [← multiset_fin_two c, ← multiset_fin_two d]
    exact cG.symm.trans (obs ▸ cH)
  have eq : OrdinaryCSFEq (joined p c w) (joined q d v) :=
    fun k => (ordinaryCSFEq_of_iso ig k).trans ((hx k).trans (ordinaryCSFEq_of_iso ih k).symm)
  obtain ⟨e⟩ := reconstruct_joined p q c d w v (occupied p i gi) (occupied q j hj)
    (fun a => positive_leaf_count g ng _ (il a)) (fun b => positive_leaf_count h nh _ (jl b)) hc hw eq
  exact ⟨ig.symm.trans (e.trans ih)⟩

end
end DiameterSix.DoubleStar
end
end
