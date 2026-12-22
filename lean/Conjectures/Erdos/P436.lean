import Mathlib
import New.Main
import Conjectures.Erdos.P436.A22CandidateSeparation
import Conjectures.Erdos.P436.Core

-- SPDX-License-Identifier: Apache-2.0
/- Copyright 2026 Alexander J. D. Russell and The Formal Conjectures Authors.
Adapted for v4.36.0 from Alexander J. D. Russell, Erdős Problem 436, part (ii).
https://github.com/AlexxRussell/erdos-436-parts-ii-palomar/tree/390af4092413f2f48b383e03a6c1e70369fdd96b
DOI 10.5281/zenodo.25476716. Apache-2.0. Statement from Goldbach.
Modified for the shared v4.36 dependencies and Goldbach proof checker. -/

/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

/- Attribution from the upstream NOTICE of affine-elliott-lean, with terminology adapted to the submission language. File names and versions refer to the upstream distribution.
Affine Elliott formalization
Based on the paper by Brice Pouly, DOI 10.5281/zenodo.25210647.
New proofs and notes prepared by OpenAI Codex (GPT-6).

proof assistant 4.37.0
The present revision targets the stable proof assistant and Mathlib 4.37.0 releases.
The 4.37.0-rc2 headers below and in the proof assistant files identify earlier ports.
Further changes in this revision include explicit coercions, local
type checking settings, proof updates for coefficients of polynomials and
finitely supported functions, and adjustments to library interfaces.
The manifests under docs, scripts/grh and THIRD_PARTY/OAI record the
current sources and the upstream revisions. The proof assistant and Mathlib pins
are in lean-toolchain and lake-manifest.json.

Prime estimates
The directories Chowla/PrimeTwist and ErdosGRH contain the dependency
closure of Chowla.PrimeTwist.PrimeSum from Vlado Vojdanovski's
ordinary-chowla, Apache License 2.0.
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
The 21 proof assistant files are byte-identical to the pinned sources. See
docs/prime-source.json, ErdosGRH/NOTICE and the accompanying licenses.
The analytic bridge is due to Rahil Banthia, with material from
Anthropic and Mathlib. ErdosGRH/NOTICE records the prior adaptations.
AffineElliott/PrimePole.lean adapts parts of the prime estimates with
the principal term retained. AffineElliott/PrimeCells.lean adapts the
Abel summation step to subtract a complex-valued measure.

Optional Dirichlet nonvanishing input
AffineGRH contains an adaptation of the Dirichlet GRH proof in the New.Main dependency
closure of https://github.com/Goldbach-Proofs/binary-goldbach-chowla/tree/ed8973cdab5372e520a9be0f301d96791eddc615
It includes the readable edition by Anthropic, PBC of Levent Alpöge's proof assistant
proof. See scripts/grh/GRH-NOTICE and scripts/grh/GRH-ATTRIBUTION.md.
The grh.json manifest selects the 802 required modules and records changes
to names, imports, coercions and proofs for the new proof assistant and Mathlib versions.
The module port is recorded in scripts/grh/modules.json. It adjusts module
headers, imports, declaration visibility and type checking for proof assistant 4.37.0-rc2.
The GRH build script and manifest derive from the Apache-2.0 software in
https://github.com/Vulkin-prog/quartic-liouville-below-half-lean/tree/97795c32c5525b6291f43518447c4075b584aca2/scripts/chowla
and https://github.com/Vulkin-prog/reflected-liouville-patterns-lean/tree/1e8a414fd91d8a2b2ae825ec2d23511a2057c6c4/scripts/goldbach
The application here composes New.grh with a new prime sum estimate.

Divisor concentration
Chowla/Basic.lean, Chowla/Law, Chowla/Swap and Chowla/Divisors
are the 25 modules needed for Chowla.Divisors.Families from the same
revision of Vlado Vojdanovski's ordinary-chowla, Apache License 2.0.
See docs/divisor-source.json for 24 modules and docs/array-source.json
for the adapted Chowla/Law/Basic.lean. In Divisors/Tags.lean a trailing blank
was removed and a file header added. The proof is unchanged.

Complex change of length
The array modules in docs/array-source.json use the same Apache-2.0
ordinary-chowla revision named above. The manifest separates unchanged
modules, compatibility edits (including whitespace), substantive edits
and new files. Adapted files are marked at their head. They generalize
the recursion, the harmonic adjoint, the energy argument, the aligned
wave estimates, the two changes of length and the scale bookkeeping to
varying complex arrays. Chowla/Ladder/Array.lean is new. The two extra
ErdosGRH modules are attributed by the same ErdosGRH/NOTICE.
The compatibility port derives from the port in
https://github.com/Vulkin-prog/quartic-liouville-below-half-lean/tree/97795c32c5525b6291f43518447c4075b584aca2/scripts/chowla

Mellin estimates
The array manifest also includes the adapted Mellin, periodic twist,
ordered tuple and scale arguments from the same ordinary-chowla
revision. New proofs include the weighted fourth moment, the sum
over the grid, the full range of sharp prefixes and the application
to arrays. The license for these files is Apache-2.0.

Inverse witnesses and terminal reduction
The OAI/Combinatorics/Progressions files are from OpenAI's
Quasipolynomial Bounds for Arithmetic Progressions, via the same
revision of ordinary-chowla, Apache License 2.0.
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Combinatorics/Progressions
See THIRD_PARTY/OAI for the license and the two ports.
The compatibility work for proof assistant 4.37.0-rc2 draws on the same
quartic-liouville-below-half-lean port credited above. Modifications
of the Vojdanovski proof cover complex prime factors, the terminal
pairing, the marked graph, the scale filter, the interface to the
inverse family and the composition in Chowla/Ladder/Native.lean.

Recovery of complex moments
Chowla/Law, Chowla/Sample, Chowla/Rows, Chowla/Prefix, Chowla/Waves
and their dependencies use the same ordinary-chowla revision and license.
The modifications include a varying real-valued observable, rounding
and a finite collection of exact dilation laws on each late row.
Chowla/Waves/Scores.lean was adapted from Chowla/Waves/Prefix.lean.
Chowla/Tuning and Chowla/Projection supply the phase correction and
the return from the real observables to complex moments.

Mean values and prime harmonic mass
OAI/NumberTheory and the Erdos970 files in PrimeNumberTheoremAnd and
StrongPNT are selected from the OpenAI math release under Apache-2.0,
pinned at https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
The latter two groups are complete files from patches accompanying
that release. The adapted module headers, exposure, options and proof assistant
4.37.0-rc2 compatibility changes come through the port in
https://github.com/Vulkin-prog/shifted-cofactor-cancellation-lean/tree/f891ac6f67b81e72327cc8dfdf5a9efa1ac7792c/scripts/two_point
See THIRD_PARTY/OAI/README.md and halasz.json for provenance, authors,
transformations and file digests. The prior credits are retained.

Fixed-dimension descent
AffineElliott/FixedDescent.lean adapts Chowla/Horizontal/Descent.lean,
Chowla/Vertical/Drop.lean and Chowla/Vertical/Dichotomy.lean by Vlado
Vojdanovski from the same ordinary-chowla revision, Apache-2.0. The
changes select the target geometry independently of the scale, handle
the abelian case and retain the full central character in nonzero modes.

The rational pullback half_pull in AffineElliott/EvenOrbits.lean adapts
Geometry.word_affine in Chowla/Direct/NativeSource.lean, also by Vlado
Vojdanovski from the same revision under Apache-2.0.

Terminal dyads
AffineElliott/TerminalMass.lean, CommonTerminal.lean and TerminalMaximum.lean
adapt material from Chowla/Terminal/{Locations,Test,Proof}.lean and
Chowla/MarkedArithmetic/Scene.lean by Vlado Vojdanovski (ordinary-chowla
revision above, Apache-2.0). They track all fixed rate indices, varying
geometries and a supremum over the complete family of tests.

Power estimates
AffineElliott/PowerBudget.lean, PowerMellin.lean and PowerRanges.lean
adapt Chowla/Mellin/{Cofactor,Controls,Archimedean}.lean and
Chowla/Archimedean/Transfer.lean by Vlado Vojdanovski (ordinary-chowla,
Apache-2.0). They keep a power of the logarithm through the finite
estimates and use the original real scale. PowerWindows.lean adapts
Chowla/Archimedean/Blocks.lean to residue classes of all starts.

Real polynomial phases
AffineElliott/PhaseCut.lean, PhasePair.lean, PowerSlide.lean, PowerCosts.lean,
PowerGraph.lean, PowerBlocks.lean, PowerFit.lean, PowerExclude.lean and
PowerPeak.lean adapt parts of the following ordinary-chowla modules by
Vlado Vojdanovski (Apache-2.0, revision above).
  Direct/{Cyclic,Padding,Periodic,Weighted}
  MarkedArithmetic/{Criteria,Uniform,Scene}
  MarkedGraph/{Abelian,Arithmetic,Piece,Polynomial,Scene}
  Archimedean/Estimate and Abelian/{Assembly,Local,Rates}
They use a direct polynomial cutoff on the occupied half of the cyclic
group, a fixed moment, independent detection and error parameters, and
an explicit power budget for graph extraction and synchronization.

Central modes
AffineElliott/CircleCost.lean, PowerModes.lean and StrongMode.lean adapt
arguments from Chowla/Vertical/{Central,Modes,Selection,Abelian}.lean by
Vlado Vojdanovski (Apache-2.0, revision above). The frequency bounds
depend separately on a fixed dimension cap. Blocks may select modes
independently on their own geometries.

Flexible growth in the terminal proof
Chowla/Terminal/Limits.lean introduces a second growth parameter. The
files listed as adapted in docs/array-source.json include changes in
Adapted, Bipartition, Forbidden, Horizontal, MarkedGraph, PrimeTwist and
Terminal to carry that parameter through the descent. Across these files,
and in AffineElliott/FlexibleDescent.lean, the geometric arguments and
the original descent are adapted from Vlado Vojdanovski's ordinary-chowla
(Apache-2.0, revision identified above). The fixed exponent extraction
is specific to the present application.

Common geometries with polynomial losses
AffineElliott/FixedCover.lean, FixedPigeonhole.lean, FixedModel.lean
and BoundedModel.lean adapt the geometric constructions in
OAI/Combinatorics/Progressions/{Sampling/IntegralGridBudget,
Estimates/LinearMapIntegralCover, Geometry/CommonRationalModelCoordinates,
Estimates/CommonIntegralModelEquivalences, Nilpotent/CommonVariableDimensionNiltests}.
They come from the OpenAI math release at 0a7d702ba75db81ba09de7600adeefcd637588c1
under Apache-2.0, via the port identified above. The estimates now
separate the dimension from logarithmic height throughout selection,
base changes and transport of the observable.

Dilation of tests and unweighted graph extraction
AffineElliott/DividedOrbits.lean adapts the orbit construction in
Chowla/Direct/Operations.lean. PlainEnergy.lean, PlainGraph.lean,
GraphThreshold.lean and UniversalGraph.lean adapt the normalizations and
selection in Chowla/MarkedGraph/{Cofactor,Phases,Expansion,Graph,Scene}.lean
by Vlado Vojdanovski (ordinary-chowla revision above, Apache-2.0).
Cauchy-Schwarz now keeps the entire marked weight with the signal,
and the resulting graph estimate works for arbitrary supported unit tests.

Fixed-dimensional central reduction
The files FixedCenter, CommonMode, PowerCenter, PolynomialQuotient,
PowerDrop, AdaptedGrid, AdaptedMetric and AdaptedFamily in AffineElliott
adapt Chowla/Terminal/{Center,Line}, Chowla/Vertical/{Modes,Dichotomy,Drop},
Chowla/LocalLift/QuotientModel and Chowla/Adapted/{Basis,Niltest,Many}
from Vlado Vojdanovski's ordinary-chowla (Apache-2.0, revision above).
LieHeights, MetricHeights, FixedReconstruction, QuotientTest and the
comparison of distances in AdaptedMetric draw on the OpenAI release
referenced above (Apache-2.0), specifically the rational grid transport,
BCH constants, Dynamics/ReconstructionBudget, the adapted model metric,
and Nilpotent/IdealInvariantNiltestBudget in OAI/Combinatorics/Progressions.
The new estimates keep dimension, step and logarithmic complexity
separate and use exponents depending on dimension and step.

Polynomial horizontal descent and graph pruning
The subgroup, alignment, rational cases and graph arguments in
AffineElliott/{FixedSubalgebra,KernelObservable,KernelComponent,
HorizontalStep,CommonObstruction,the fixed cases module,PowerAligned,
LinearLinks,PowerPrune,GraphDescent} adapt the Apache-2.0 sources of
Vlado Vojdanovski cited above, in particular Chowla/Freeze/{Comap,Model},
Chowla/Horizontal/{Pull,Component,Budget,One,Descent,Kernel},
Chowla/Terminal/{Pair,Incidence,Clean,Linked,Vertical},
Chowla/Forbidden/{Aligned,Scene} and Chowla/Subdirect/Budget.
PreimageBasis, PreimageGrid, ProductCoordinates and TranslationLip use
the OpenAI grid and BCH coordinate arguments cited above (Apache-2.0).
These changes isolate fixed-dimensional bounds and track the degree,
logarithmic cost and density separately.

Polynomial projection
The new modules TwoStepFrame, FrameProbes, LinearWindow, LinearProjected,
PaletteCost, LinearCut, PowerGeometry, PullSymmetry, ProjectedObstruction
and PowerProjection in AffineElliott adapt Chowla/Subdirect/{Projection,
Pull,Samples,Factors,Window,Linked,Projected}, Chowla/Bipartition/{Budget,
Projected,Symmetric} and Chowla/PrimeTwist/{SceneGeometry,ObstructionPull,
LinksObstruction,SceneObstruction} by Vlado Vojdanovski (Apache-2.0).
Dimension-dependent exponents allow polynomially growing input parameters.

Pair comparison and coordinate equidistribution
The modules PairGeometry, ProductLip, LinearCriterion and PairCriterion
adapt parts of Chowla/Pair/{Comparison,Statement,Reduction,Cofactor},
Chowla/Direct/{Cross,Joint}, Chowla/Vertical/Combination and
Chowla/StepDrop/Statement by Vlado Vojdanovski (Apache-2.0). The product
metric arguments also use the OpenAI results cited above.

The twenty modules in PaperLib/Dynamics/NilfactorGowers are derived from
google-deepmind/formal-papers at 6fbdced1be1cb1154052f19f5ca64052e32dc819
under the Apache License, Version 2.0. The paths use the original names.
The port extracts the circle calculations in MalcevEquidistribution
and the group filtration and polynomial sequence closure in Nilmanifold.
It adjusts imports and proof assistant 4.37 compatibility. The source hashes and
line changes are recorded in scripts/malcev.json. No endorsement by
upstream authors or their employers is implied.

FramePath, FrameBias and FrameCharacter use coordinate and sampling
arguments from Chowla/OrbitNet, Chowla/OrbitReduction and Chowla/Subdirect.
CoordinateBCH uses the polynomial evaluation identity in the proof of
the group law in MalcevBridge from the same formal-papers revision.
The comparison through Lie algebra jets uses the OpenAI BCH library.

Polynomial bounds for the factorization
The modules on the horizontal axis, sampling and the return map in
AffineElliott adapt the arguments of Chowla/Horizontal/{Kernel,Period,
Factor,Slow,Variation}, Chowla/Freeze, and Chowla/StepDrop/{Statement,
Progression,Small,TransportCost,Through,Lift,Outer,Zero,Sample} by
Vlado Vojdanovski (Apache-2.0). They retain the original filtration and
give fixed-dimensional costs. The rational and height calculations also
adapt OpenAI's RationalLieSubalgebra, ScaledPolynomialDualBounds and
BCHDenominatorBudget (Apache-2.0).

The Malcev cover and metric comparison use OpenAI's BCHOuterGridChangeBasis,
ConjugationCoordinates, BCHLatticeImageGap, FrozenCosetVariation,
WeightedTranslationTwistedNiltest and LogCharacterBudget. Adaptations in
MalcevOrbit use Chowla/Horizontal/Slow and Chowla/OrbitReduction/Integral.
The triangular coordinate maps and their estimates use the formal-papers
modules credited above.

The real-band extension uses the divisibility slicing and mark identities
of Chowla/Swap/Division and Chowla/Levels/Marks by Vlado Vojdanovski.

-/

namespace Erdos436

private theorem analyticInput : Core.Input where
  ordinary := by
    intro k M a b ha hM j g hs f w hf hw he
    exact AffineElliott.elliott_ordinary New.grh ha hM hs f w hf hw he
  gap := AffineElliott.gap_fraction New.grh
  amplify := @AffineElliott.amplify_distance
  cost := @AffineElliott.unit_power_cost
  twistPow := @AffineElliott.twist_nat_mul
  phase := @AffineElliott.phase_norm
  mono := @AffineElliott.distance_mono
  cont := @AffineElliott.continuous_twist_distance

end Erdos436

theorem Conjectures.Erdos.P436 : (
letI := Classical.propDecidable;
let IsPowerResidue (k p a : ℕ) : Prop :=
  (a : ZMod p) ≠ 0 ∧ ∃ x : ZMod p, x ^ k = (a : ZMod p);
let r (k m p : ℕ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n ∧ ∀ i < m, IsPowerResidue k p (n + i)), (n : ℕ∞);
let Λ (k m : ℕ) : ℕ∞ :=
  Filter.limsup (r k m) (Filter.atTop ⊓ Filter.principal {p : ℕ | Nat.Prime p});
∀ k : ℕ, 3 ≤ k → Odd k → Λ k 3 < ⊤
) :=
  Erdos436.Core.erdos_436.parts.ii Erdos436.analyticInput
