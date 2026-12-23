import Conjectures.TriangleLogSaving.Jr15.LightCheck0
import Conjectures.TriangleLogSaving.Jr15.LightCheck1
import Conjectures.TriangleLogSaving.Jr15.LightCheck2
import Conjectures.TriangleLogSaving.Jr15.LightCheck3
import Conjectures.TriangleLogSaving.Jr15.LightCheck4
import Conjectures.TriangleLogSaving.Jr15.LightCheck5
import Conjectures.TriangleLogSaving.Jr15.LightCheck6
import Conjectures.TriangleLogSaving.Jr15.LightCheck7

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset

lemma safeRowPass : Checked safeRow 0 287 :=
  (Checked.merge (Checked.merge (Checked.merge LightCheck0Pass LightCheck1Pass) (Checked.merge LightCheck2Pass LightCheck3Pass)) (Checked.merge (Checked.merge LightCheck4Pass LightCheck5Pass) (Checked.merge LightCheck6Pass LightCheck7Pass)))

end TLS09.J15
