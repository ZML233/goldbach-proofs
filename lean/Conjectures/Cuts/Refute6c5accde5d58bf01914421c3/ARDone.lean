import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.ARCase0
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.ARCase10240
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.ARCase20480
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.ARCase30720
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.ARCase40960
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.ARCase51200

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
All periods of the small primes.
-/
namespace Neighbours.Sieve

lemma slotsAll : ShortRange 0 60060 :=
  (ShortRange.join (ShortRange.join coverS0 (ShortRange.join coverS10240 coverS20480)) (ShortRange.join coverS30720 (ShortRange.join coverS40960 coverS51200)))

end Neighbours.Sieve
