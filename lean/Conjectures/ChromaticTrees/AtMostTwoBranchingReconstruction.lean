import Mathlib
import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Reconstruct

theorem Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction : (by
  classical
  let chromSymPoly {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : MvPolynomial (Fin k) ℤ :=
    ∑ c : (Fin n → Fin k),
      if (∀ u v : Fin n, T.Adj u v → c u ≠ c v) then ∏ v : Fin n, MvPolynomial.X (c v) else 0
  let OrdinaryCSFEq {n m : ℕ} (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)) : Prop :=
    ∀ k : ℕ, chromSymPoly T k = chromSymPoly T' k
  let branchCount {n : ℕ} (T : SimpleGraph (Fin n)) : ℕ :=
    (Finset.univ.filter fun v : Fin n => 3 ≤ T.degree v).card
  exact ∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
    T.IsTree → T'.IsTree → branchCount T ≤ 2 → OrdinaryCSFEq T T' → Nonempty (T ≃g T')) := by
  classical
  intro chromSymPoly OrdinaryCSFEq branchCount n m T T' ht hu hb he
  exact TwigTree.reconstruct ht hu hb he
