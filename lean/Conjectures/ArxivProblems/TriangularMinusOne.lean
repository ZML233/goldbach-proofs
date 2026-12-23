import Conjectures.ArxivProblems.TriangularMinusOne.Assembly

theorem Conjectures.ArxivProblems.TriangularMinusOne : (by
  classical
  exact
    let X := EuclideanSpace ℝ (Fin 2)
    ∀ k : ℕ, 2 ≤ k → ∀ (P : Finset X) (s : ℝ), P.card = k*(k+1)/2-1 →
    (Set.Pairwise (P : Set X) (fun x y => 1 ≤ dist x y)) →
    (∃ V : Finset X, V.card = 3 ∧ (V : Set X).Pairwise (fun x y => dist x y = s) ∧ (P : Set X) ⊆ convexHull ℝ (V : Set X)) → (k : ℝ)-1 ≤ s) := by
  exact Conjectures.ArxivProblems.TriangularMinusOneAux.Vacancy.packing
