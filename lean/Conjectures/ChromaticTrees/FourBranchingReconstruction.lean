import Mathlib
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Assembly

/- The ordinary chromatic symmetric function determines a tree with four
branch vertices among all trees. The proof uses the Apache-2.0 Goldbach
library for subforest signatures and the decomposition into spiders.

The two-state transfer and cut statistics follow the four-branch tree
manuscript by Carptopus (MathExplore-Notes, four-branch-tree-csf).
Here, marking leaves gives additional low-order moment identities.
In particular the final path exchange is detected by a cubic algebra
with relation X^3 = X + 1. See PathCubic and PathExchange. -/

theorem Conjectures.ChromaticTrees.FourBranchingReconstruction : (by
  classical
  let chromSymPoly {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : MvPolynomial (Fin k) ℤ :=
    ∑ c : (Fin n → Fin k),
      if (∀ u v : Fin n, T.Adj u v → c u ≠ c v) then ∏ v : Fin n, MvPolynomial.X (c v) else 0
  let OrdinaryCSFEq {n m : ℕ} (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)) : Prop :=
    ∀ k : ℕ, chromSymPoly T k = chromSymPoly T' k
  let branchCount {n : ℕ} (T : SimpleGraph (Fin n)) : ℕ :=
    (Finset.univ.filter fun v : Fin n => 3 ≤ T.degree v).card
  exact ∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
    T.IsTree → T'.IsTree → branchCount T = 4 → OrdinaryCSFEq T T' → Nonempty (T ≃g T')) := by
  classical
  intro chromSymPoly OrdinaryCSFEq branchCount n m T T' ht hu hb he
  exact FourBoughs.reconstruct_four ht hu hb he
