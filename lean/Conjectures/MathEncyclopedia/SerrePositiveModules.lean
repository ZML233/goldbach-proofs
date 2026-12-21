import Conjectures.MathEncyclopedia.SerrePositiveModules.Conclusion

-- SPDX-License-Identifier: Apache-2.0
/-!
# Serre positivity over a regular local ring

The proof uses the derived Tor functor on modules. Finite free resolutions
give a finite range for the length sum. Additivity and a prime filtration
reduce the sign to vanishing below the dimension bound and strict positivity
at equality for two prime quotients.

## Guide to the proof

* The reduction to complete rings, the Cohen presentations and the diagonal
  argument over a field or an unramified discrete valuation ring are in
  Resolutions through Reduction. In the ramified case the hypersurface
  comparison in sign_vertical applies if both primes contain p.
* Complex constructs bounded projective complexes with degree projections
  on a total module. Exterior builds the derived exterior powers using an
  explicit simplicial resolution, normalization and base change. An index
  is an additive real-valued function invariant in polynomial families with
  controlled support.
* Operations and Bounds prove Ch.vanishing_index. The key dimension estimate
  uses frames chosen on the punctured spectrum and a polynomial deformation
  of two complexes. The exterior power of order m+1 after adding m free
  generators has zero index in dimension at most m for the balanced
  complexes in the argument. Computing on Koszul complexes and taking
  finite differences gives the vanishing needed for descent.
* Bounds and Towers also construct a normalized length on modules over a
  product of opposite endomorphism rings. Its additivity and continuity give
  an index for complexes with coefficients in certain infinite modules.
  Weighted triangular monic relations give finite free algebras. A tower
  of such algebras and a completion provide flat coefficients.
* Rays and Comparison lift the diagonal and compare with Koszul homology.
  After raising the parameters to powers, a lower bound for length in
  degree zero dominates the higher homology bounds. This yields strict
  positivity for each selected component. Ch.descent uses the value
  of the Euler sum on a finite direct sum of conjugates. The cokernel in
  this comparison is killed by a nonzero denominator, so its index vanishes.
* Conclusion splits monic polynomials on a generating set, separates the
  conjugates by the discriminant, and constructs the normalization of the
  horizontal quotient. A flat extension to a Witt coefficient ring supplies
  a bijective Frobenius lift. Descent and completion give Serre.all_positive.

## References and source credits

The ramified argument draws on OpenAI, Positivity of Serre's Intersection
Multiplicity (OAI-193, September 23, 2026), and Linquan Ma, A short proof of
Serre positivity (arXiv 2611.31796). Related references are Ma, Lech's
conjecture in all characteristics, and Bhatt and Scholze, Prisms and
prismatic cohomology. The exterior power estimate and the use of weighted
monic towers here are proved directly.

Parts of the preliminary reductions and the equal and unramified proofs
adapt Apache-2.0 sources from https://github.com/lefttosolve2/open-math-agents
by treybeathard-jpg, mattdorman, LordMike and peters. The individual files
record the origins of these parts and the changes made for this proof.
-/

theorem Conjectures.MathEncyclopedia.SerrePositiveModules : (by
  classical
  exact
    let U := Type*
    ∀ (R : U) [CommRing R] [IsRegularLocalRing R], ∀ (M N : U) [AddCommGroup M] [Module R M] [Module.Finite R M] [AddCommGroup N] [Module R N] [Module.Finite R N],
     IsFiniteLength R (TensorProduct R M N) → Module.supportDim R M + Module.supportDim R N = ringKrullDim R →
     0 < ∑ᶠ i : ℕ, (-1 : ℤ)^i * (Module.length R (((CategoryTheory.Tor (ModuleCat R) i).obj (ModuleCat.of R M)).obj (ModuleCat.of R N))).toNat) := by
  intro U R _ _
  exact SerrePositiveModulesAux.Serre.all_positive R
