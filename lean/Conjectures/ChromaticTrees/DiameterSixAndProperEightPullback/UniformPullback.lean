module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.UniformLeafRecognition
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.UniformLeafIso
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.EvenDiameter
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.DeskBridge
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.DiameterThree
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.DiameterFive
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.General

section

public section

namespace DiameterSix.UniformLeafExtension
open Classical Finset SimpleGraph Graph UniformLeafColoring
noncomputable section


theorem uniform_pullback (d : ℕ)
    (core_reconstruction : ∀ {V W : Type} [Fintype V] [Fintype W]
      (S : SimpleGraph V) (T : SimpleGraph W), S.IsTree → T.IsTree →
        S.diam ≤ d → OrdinaryCSFEq S T → Nonempty (S ≃g T))
    {n m r : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hr : 0 < r) (g : G.IsTree) (h : H.IsTree)
    (hu : ∀ v, 2 ≤ G.degree v → (univ.filter fun u => G.Adj v u ∧ G.degree u = 1).card = r)
    (hd : G.diam ≤ d+2) (hx : OrdinaryCSFEq G H) : Nonempty (G ≃g H) := by
  classical
  by_cases ng : 2 < n
  · have eq : n = m := by simpa using order_eq g h hx
    have nh : 2 < m := eq ▸ ng
    have nhl := uniform_neighbor_count_transfer G H g h ng nh hx hu
    obtain ⟨i⟩ := from_original G g.connected ng hu
    obtain ⟨j⟩ := from_original H h.connected nh nhl
    let S := prunedGraph G
    let T := prunedGraph H
    have gs : S.IsTree := core_isTree G g (by simpa using ng)
    have ht : T.IsTree := core_isTree H h (by simpa using nh)
    have ge : (extend S r).IsTree := attachLeaves_isTree _ _ gs
    have he : OrdinaryCSFEq (extend S r) (extend T r) :=
      fun k => (ordinaryCSFEq_of_iso i k).symm.trans ((hx k).trans (ordinaryCSFEq_of_iso j k))
    have coreEq := reflect gs ht hr he
    apply reconstruct_of_core_iso G H g.connected h.connected ng nh hu nhl
    cases subsingleton_or_nontrivial (CoreVertices G) with
    | inl hs =>
      exact reconstruct_diam_le_one gs ht (by simp [diam_eq_zero.mpr (Or.inr hs)]) coreEq
    | inr hn =>
      have dg := diam_eq_of_ordinaryCSFEq g ge (ordinaryCSFEq_of_iso i)
      rw [extend_diam gs hr] at dg
      exact core_reconstruction S T gs ht (by omega) coreEq
  · have hl := diam_lt_card g.connected
    rw [Fintype.card_fin] at hl
    exact reconstruct_diam_le_one g h (by omega) hx

end
end DiameterSix.UniformLeafExtension
end
end

section

public section

namespace DiameterSix
open SimpleGraph Graph
noncomputable section

theorem reconstruct_le_six {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (g : G.IsTree) (h : H.IsTree)
    (d : G.diam ≤ 6) (hx : OrdinaryCSFEq G H) : Nonempty (G ≃g H) := by
  by_cases h3 : G.diam ≤ 3
  · exact reconstruct_diam_le_three g h h3 hx
  by_cases h4 : G.diam = 4
  · exact reconstruct_diam_four g h h4 hx
  by_cases h5 : G.diam = 5
  · exact DoubleStar.reconstruct_five G H g h h5 hx
  exact diameterSix_against_arbitrary G H g h (by omega) hx

end
end DiameterSix

theorem DiameterSix.BundleEndpoint.proof : (by
  classical
  let chromSymPoly {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : MvPolynomial (Fin k) ℤ :=
    ∑ c : (Fin n → Fin k),
      if (∀ u v : Fin n, T.Adj u v → c u ≠ c v) then ∏ v : Fin n, MvPolynomial.X (c v) else 0
  let OrdinaryCSFEq {n m : ℕ} (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)) : Prop :=
    ∀ k : ℕ, chromSymPoly T k = chromSymPoly T' k
  let leafNeighborCount {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
    (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ T.degree u = 1).card
  let IsProperTree {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    ∀ v : Fin n, T.degree v = 1 ∨ ∃ u : Fin n, T.Adj v u ∧ T.degree u = 1
  let IsKWeightedProper {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
    IsProperTree T ∧ ∀ v : Fin n, (2 ≤ T.degree v → leafNeighborCount T v = k - 1)
  exact
    (∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
      T.IsTree → T'.IsTree → T.diam ≤ 6 → OrdinaryCSFEq T T' → Nonempty (T ≃g T')) ∧
    (∀ (n m k : ℕ) (P : SimpleGraph (Fin n)) (P' : SimpleGraph (Fin m)),
      2 ≤ k → P.IsTree → P'.IsTree → IsKWeightedProper P k → P.diam ≤ 8 →
      OrdinaryCSFEq P P' → Nonempty (P ≃g P'))) := by
  classical
  constructor
  · intro n m G H g h hd hx
    exact DiameterSix.reconstruct_le_six G H g h hd ((DiameterSix.DeskBridge.ordinary_iff G H).mp hx)
  · intro n m k G H hk g h hw hd hx
    have hr : 0 < k - 1 := by omega
    exact DiameterSix.UniformLeafExtension.uniform_pullback 6 DiameterSix.reconstruct_le_six
      G H hr g h hw.2 hd ((DiameterSix.DeskBridge.ordinary_iff G H).mp hx)
end
end
