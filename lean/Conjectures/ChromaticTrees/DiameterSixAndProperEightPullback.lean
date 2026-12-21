import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.UniformPullback

/-
Diameter six proof adapted from Keyang Feng, repository diameter-six-chromatic-trees at 2f6dc0b04f3ce33c1e4c7e4ee3843f832499426a.
Diameter five central split follows Gonzalez, Orellana and Tomba, arXiv:2507.15986.
The field construction follows Mathlib's splitting field construction.

MIT License

Copyright (c) 2026 Keyang Feng

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

theorem Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback : (by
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
      OrdinaryCSFEq P P' → Nonempty (P ≃g P'))) :=
  DiameterSix.BundleEndpoint.proof
