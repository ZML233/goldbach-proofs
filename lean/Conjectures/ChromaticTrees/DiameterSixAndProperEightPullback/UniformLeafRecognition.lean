module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.PrunedDiameter
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.CoreTypesGraph

section

public section

namespace DiameterSix.UniformLeafExtension
open Classical Finset SimpleGraph Graph CoreTypesGraph
noncomputable section

private theorem parent_count {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (g : G.IsTree) (ng : 2 < Fintype.card (Fin n)) (v : CoreVertices G) :
    leafCount (originalParent G g.connected ng) v =
      (univ.filter fun u => G.Adj v.val u ∧ G.degree u = 1).card := by
  classical
  have eq := Fintype.card_congr (parentFiberEquiv G g.connected ng v)
  rw [Fintype.card_coe] at eq
  simp only [leafCount, Fintype.card_subtype] at eq ⊢
  convert! eq using 2 <;> ext w <;> simp

theorem uniform_neighbor_count_transfer {n m r : ℕ}
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : G.IsTree) (h : H.IsTree) (ng : 2 < n) (nh : 2 < m) (hx : OrdinaryCSFEq G H)
    (hu : ∀ v, 2 ≤ G.degree v → (univ.filter fun u => G.Adj v u ∧ G.degree u = 1).card = r) :
    ∀ v, 2 ≤ H.degree v → (univ.filter fun u => H.Adj v u ∧ H.degree u = 1).card = r := by
  classical
  have ng' : 2 < Fintype.card (Fin n) := by simpa using ng
  have nh' : 2 < Fintype.card (Fin m) := by simpa using nh
  letI : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have ht := (degreeLeaves_of_ordinaryCSFEq G H g h ng' nh' hx).2.2
  intro v hv
  let w : CoreVertices H := ⟨v, fun hl => by
    have eq := degree_eq_one_iff_existsUnique_adj.mpr hl
    omega⟩
  let value (T : SimpleGraph (Fin n)) (t : T.IsTree) (u : CoreVertices T) :=
    ((prunedGraph T).degree u, leafCount (originalParent T t.connected ng') u)
  let a := ((prunedGraph H).degree w, leafCount (originalParent H h.connected nh') w)
  have hm : a ∈ degreeLeaves G g ng' := by
    rw [ht, degreeLeaves]
    refine Multiset.mem_map.mpr ⟨w, by simp, ?_⟩
    simp only [a, ← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] <;> congr 2
  change a ∈ univ.val.map (value G g) at hm
  obtain ⟨u,_,hu'⟩ := Multiset.mem_map.mp hm
  have he := congrArg Prod.snd hu'
  change leafCount (originalParent G g.connected ng') u =
    leafCount (originalParent H h.connected nh') w at he
  have hp := g.connected.preconnected.degree_pos_of_nontrivial u.val
  have hn : G.degree u.val ≠ 1 := fun hz => u.property (degree_eq_one_iff_existsUnique_adj.mp hz)
  rw [parent_count G g, parent_count H h] at he
  exact he.symm.trans (hu u.val (by omega))

end
end DiameterSix.UniformLeafExtension
end
end
