module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.EvenDiameter
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.PrunedDiameter
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.LabeledCore

section

public section

namespace DiameterSix
open Classical Finset SimpleGraph Graph CoreTypesGraph
noncomputable section

private theorem pruned_diam_le_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (g : G.IsTree) (ng : 2 < Fintype.card V) (hd : G.diam ≤ 3) :
    (prunedGraph G).diam ≤ 1 := by
  classical
  cases subsingleton_or_nontrivial (CoreVertices G) with
  | inl hs => simp [diam_eq_zero.mpr (Or.inr hs)]
  | inr hn => have hh := pruned_diam_add_two_le g ng; omega

theorem reconstruct_diam_le_three {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph U} {H : SimpleGraph V} (g : G.IsTree) (h : H.IsTree)
    (hd : G.diam ≤ 3) (hx : OrdinaryCSFEq G H) : Nonempty (G ≃g H) := by
  classical
  by_cases ng : 2 < Fintype.card U
  · have nh := (order_eq g h hx) ▸ ng
    let S := prunedGraph G
    let T := prunedGraph H
    have gs : S.IsTree := UniformLeafExtension.core_isTree G g ng
    have ht : T.IsTree := UniformLeafExtension.core_isTree H h nh
    have hdH : H.diam ≤ 3 := (diam_eq_of_ordinaryCSFEq g h hx) ▸ hd
    have ds : S.diam ≤ 1 := pruned_diam_le_one g ng hd
    have dt : T.diam ≤ 1 := pruned_diam_le_one h nh hdH
    let p := originalParent G g.connected ng
    let q := originalParent H h.connected nh
    have heq := (degreeLeaves_of_ordinaryCSFEq G H g h ng nh hx).2.2
    change univ.val.map (fun v => (S.degree v, leafCount p v)) =
      univ.val.map (fun w => (T.degree w, leafCount q w)) at heq
    obtain ⟨e,he⟩ := exists_equiv_of_label_multiset_eq _ _ heq
    let i : S ≃g T := ⟨e, by
      intro a b
      rw [adj_iff_ne ht.connected dt, adj_iff_ne gs.connected ds, e.injective.ne_iff]⟩
    obtain ⟨j⟩ := attach_iso_of_leafCounts i p q (fun u => (congrArg Prod.snd (he u)).symm)
    exact ⟨(pruningIso G g.connected ng).symm.trans (j.trans (pruningIso H h.connected nh))⟩
  · have hl := diam_lt_card g.connected
    exact reconstruct_diam_le_one g h (by omega) hx

end
end DiameterSix
end
end
