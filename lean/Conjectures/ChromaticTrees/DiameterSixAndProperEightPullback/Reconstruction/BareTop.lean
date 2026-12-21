module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.SlotProduct
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.GeometryBase
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.StarTransport
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.SignatureFibres

section

public section


namespace DiameterSix
open Classical Finset SimpleGraph Graph Assembly LevelsMarkings LevelsSteiner
open BareComparison CoreStarCuts StarBlocks
open scoped BigOperators
noncomputable section

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]


abbrev allClusters (s : Levels A B C) : Multiset ℕ :=
  univ.val.map fun d : Cluster s => Fintype.card (Leaf s d) - 1

private theorem fibre_size (s : Levels A B C) (d : Cluster s) :
    (univ.filter (fun l : Geometry.L s => l.1 = d)).card =
      (Fintype.card (Leaf s d) - 1) + 1 := by
  have hn : 0 < Fintype.card (Leaf s d) := by
    obtain ⟨v,h,he⟩ := d.property
    exact Fintype.card_pos_iff.mpr ⟨⟨v,h,he⟩⟩
  have h : (univ.filter (fun l : Geometry.L s => l.1 = d)).card =
      Fintype.card (Leaf s d) := by
    rw [card_filter, Fintype.sum_sigma, sum_eq_single d]
    · simp
    · intro c _ hc
      simp [hc]
    · simp
  omega


theorem pruned_top_of_levels {V : Type*} [Fintype V] (G : SimpleGraph V) (g : G.IsTree)
    (ng : 2 < Fintype.card V) (s : Levels A B C) (e : s.graph ≃g G)
    (hd : s.graph.diam = 6) (hb : BareLevels s) :
    (coreSum (prunedGraph G) (originalParent G g.connected ng) (starBlock gradedSlot)).coeff
      ((allClusters s).card + 1) =
      ((allClusters s).map slot).prod * levelsClassifiedTop s := by
  let m := fun d : Cluster s => Fintype.card (Leaf s d) - 1
  let q := fun l : Geometry.L s => l.1
  have hq (d : Cluster s) :
      ((@Finset.univ (Geometry.L s) _).filter (fun l => q l = d)).card = m d+1 := fibre_size s d
  have hm := model_top (site s) q m (fun d => by
    refine Eq.trans (congrArg Finset.card ?_) (hq d)
    ext l
    simp only [mem_filter,mem_univ,true_and])
  have family : siteFamily (site s) m = sitePool s := by
    funext i
    unfold siteFamily sitePool
    apply Multiset.map_congr
    · apply congrArg Finset.val
      ext
      simp
    · exact fun _ _ => rfl
  have hp : (∏ d, slot (m d)) = ((allClusters s).map slot).prod := by
    simp only [allClusters, Finset.prod, Multiset.map_map, Function.comp_def, m]
  have hcard : (allClusters s).card = Fintype.card (Cluster s) := by
    simp only [allClusters,Multiset.card_map, ← Finset.card_def, card_univ]
  rw [hp, family] at hm
  rw [hcard, pruned_eq_model G g ng (Cuts.core (site s)) (Geometry.markedParent s)
    ((Geometry.bareModelIso s hd hb).trans e) gradedSlot]
  exact hm

end
end DiameterSix
end
end
