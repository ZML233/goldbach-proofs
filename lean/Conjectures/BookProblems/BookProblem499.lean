import Conjectures.BookProblems.BookProblem499.Base
import Conjectures.BookProblems.BookProblem499.Schedule
import Conjectures.BookProblems.BookProblem499.Branches
import Conjectures.BookProblems.BookProblem499.Measures
import Conjectures.BookProblems.BookProblem499.Envelope
import Conjectures.BookProblems.BookProblem499.Recursion
import Conjectures.BookProblems.BookProblem499.Construction
import Conjectures.BookProblems.BookProblem499.Space
import Conjectures.BookProblems.BookProblem499.Normality

/- This construction uses a schedule of finite samples under CH.
   A clopen enlargement preserves the smallness of each of its layers.
   The ordinal lemmas and interval product criterion are adapted from
   Conjectures.BookProblems.BookProblem489, Apache License 2.0.
   Copyright (c) 2026 Deklan Webster, Lucas Wiman and David R. MacIver.
   https://www.apache.org/licenses/LICENSE-2.0
   The statement is due to the Formal Conjectures Authors, Apache 2.0. -/

open Local499

theorem Conjectures.BookProblems.BookProblem499 : by
  classical
  exact
    (Cardinal.continuum : Cardinal.{0}) = (Cardinal.aleph 1) →
          ∃ (X : Type) (_ : TopologicalSpace X), (T4Space (X) ∧ ¬ NormalSpace ((X) × unitInterval)) ∧ LocallyCompactSpace X := by
  intro h
  obtain ⟨g, hg⟩ := richPlan h
  obtain ⟨r, hr⟩ := makeRows (makeCut makeShrink) (makeBase makeFan) g
  obtain ⟨t, ho, ht, hl⟩ := makeSpace g r hr
  exact conclude g r hg hr t ho ht hl
