import Conjectures.TriangleLogSaving.Jr14.LightCheck0
import Conjectures.TriangleLogSaving.Jr14.LightCheck1
import Conjectures.TriangleLogSaving.Jr14.LightCheck2
import Conjectures.TriangleLogSaving.Jr14.LightCheck3
import Conjectures.TriangleLogSaving.Jr14.LightCheck4
import Conjectures.TriangleLogSaving.Jr14.LightCheck5
import Conjectures.TriangleLogSaving.Jr14.LightCheck6
import Conjectures.TriangleLogSaving.Jr14.LightCheck7
import Conjectures.TriangleLogSaving.Jr14.LightCheck8
import Conjectures.TriangleLogSaving.Jr14.LightCheck9
import Conjectures.TriangleLogSaving.Jr14.LightCheck10

/- SPDX-License-Identifier: Apache-2.0
Data regenerated for the nine-point gadget tile; layout and checking
scheme adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs. -/

namespace TLS14
open Finset

lemma safeRowPass : Checked safeRow 0 140 :=
  (Checked.merge (Checked.merge (Checked.merge LightCheck0Pass LightCheck1Pass) (Checked.merge LightCheck2Pass (Checked.merge LightCheck3Pass LightCheck4Pass))) (Checked.merge (Checked.merge LightCheck5Pass (Checked.merge LightCheck6Pass LightCheck7Pass)) (Checked.merge LightCheck8Pass (Checked.merge LightCheck9Pass LightCheck10Pass))))

end TLS14
