import Conjectures.Erdos.Oai14OrderTriple.Pooled
import Conjectures.Goldbach.FctLargepair.Bridge.BAuxWindowPriceCostReduction
import Conjectures.Erdos.Oai14Beal.BosePart01
import Conjectures.Erdos.Oai14Beal.GaussPart01
import Conjectures.Erdos.Oai14Beal.PowerPricePart01
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart06
import Conjectures.Erdos.Oai14Beal.WindowPricePart01
import Conjectures.Goldbach.FctLargepair.Bridge.BWindowProtocolPart01
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Positive.Ring
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Data.Fintype.BigOperators

/-
SPDX-License-Identifier: Apache-2.0
Adapted for combined comparison and quartic estimates from goldbach-proofs.
Registered source module: Conjectures.Erdos.Oai14Beal.WindowPricePart02
Registered SHA-256: 3f31204ea6c49ceea9d2f30d6a6e9033878da480a72a0f76f18cdb18468d5ef1
The global declarations shared with OrderTriple are imported only once.
Local module paths keep the two comparisons in the same environment.
-/


/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Fusion adaptation: reuse shared declarations from OrderTriple.
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/
