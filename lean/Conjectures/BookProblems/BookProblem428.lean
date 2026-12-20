import Conjectures.BookProblems.BookProblem428.Base
import Conjectures.BookProblems.BookProblem428.Sections
import Conjectures.BookProblems.BookProblem428.Covers
import Conjectures.BookProblems.BookProblem428.Recursion
import Conjectures.BookProblems.BookProblem428.Separation
import Conjectures.BookProblems.BookProblem428.Fibers
import Conjectures.BookProblems.BookProblem428.Reflection
import Conjectures.BookProblems.BookProblem428.Rectangles

/- Countable families of open tests and their closed fibers.
   The ordinal lemmas are adapted from Conjectures.BookProblems.BookProblem489,
   Apache License 2.0. Copyright (c) 2026 Deklan Webster, Lucas Wiman
   and David R. MacIver. https://www.apache.org/licenses/LICENSE-2.0
   Statement from the Formal Conjectures Authors, Apache License 2.0. -/

open Squares428

theorem Conjectures.BookProblems.BookProblem428 : by
  classical
  exact
    ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
          CompletelyNormalSpace (X × X) → TopologicalSpace.SeparableSpace X := by
  intro X t ht hc hn
  letI := t
  letI := ht
  letI := hc
  by_contra hs
  have ho := sigmaOfSquare hn
  obtain ⟨s,h⟩ := makeSystem hs (refineOfSigma ho)
  have hf := fiberFacts s h
  obtain ⟨U,V,W,q⟩ := rectangles s h hf (cloudOpen hn s h)
  exact impossible (hlOfSigma ho) s h (fun a => (hf a).2.1) U V W q
