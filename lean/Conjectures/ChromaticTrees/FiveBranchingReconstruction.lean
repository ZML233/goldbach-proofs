import Mathlib
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part59

/- A tree with five vertices of degree at least three is determined among
all finite trees by its ordinary chromatic symmetric function. We use the
Apache-2.0 Goldbach library for subforest signatures and spider decompositions.
The starting point for the two-state transfer and cut statistics is the
four-branch tree manuscript by Carptopus (MathExplore-Notes, four-branch-tree-csf).

For five branches the reduced tree is a path, a fork or a star.
The proof distinguishes the arrangements by marked leaf identities,
coefficient comparisons and the multiplicities of poles. The final
assembly combines the three shapes with the comparisons across shapes. -/

theorem Conjectures.ChromaticTrees.FiveBranchingReconstruction : (by
  classical
  let chromSymPoly {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : MvPolynomial (Fin k) ℤ :=
    ∑ c : (Fin n → Fin k),
      if (∀ u v : Fin n, T.Adj u v → c u ≠ c v) then ∏ v : Fin n, MvPolynomial.X (c v) else 0
  let OrdinaryCSFEq {n m : ℕ} (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)) : Prop :=
    ∀ k : ℕ, chromSymPoly T k = chromSymPoly T' k
  let branchCount {n : ℕ} (T : SimpleGraph (Fin n)) : ℕ :=
    (Finset.univ.filter fun v : Fin n => 3 ≤ T.degree v).card
  exact ∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
    T.IsTree → T'.IsTree → branchCount T = 5 → OrdinaryCSFEq T T' → Nonempty (T ≃g T')) := by
  classical
  intro chromSymPoly OrdinaryCSFEq branchCount n m T T' ht hu hb he
  refine LeafSplit.Lens.Five.suffice ht hu hb he ?_
  intro r G H x y v
  exact LeafSplit.Atlas.finish_five v
