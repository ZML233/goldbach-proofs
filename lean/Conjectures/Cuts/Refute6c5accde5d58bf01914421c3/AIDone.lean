import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.AIBlock0
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.AIBlock9000
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.AIBlock18000
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.AIBlock27000

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Coverage by small-start witnesses.
-/
namespace Neighbours.Sieve
lemma allInitial : Initial 344 524290 := (Initial.join (Initial.join AIBlock0 AIBlock9000) (Initial.join AIBlock18000 AIBlock27000))
end Neighbours.Sieve
