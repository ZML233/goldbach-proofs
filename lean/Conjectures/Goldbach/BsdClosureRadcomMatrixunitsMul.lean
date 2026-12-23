import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomMatrixunitsMul : (by
  classical
  exact ∀ {I R : Type*} [Fintype I] [DecidableEq I] [Semiring R] (e : I → I → R),
    (∀ i j k : I, e i j * e j k = e i k) →
    (∀ i j k l : I, j ≠ k → e i j * e k l = 0) →
    ∀ i j k l : I, e i j * e k l = if j = k then e i l else 0) := by
  intro I R _ _ _ e h1 h2 i j k l
  by_cases hjk : j = k
  · subst hjk
    simp [h1]
  · simp [hjk, h2 i j k l hjk]
