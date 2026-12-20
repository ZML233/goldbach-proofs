import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row16Seed0
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.G2Table

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse PackedNat Outer186OrderTwo.G2

namespace Outer186OrderTwo.Row16
noncomputable section

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
noncomputable def x2 : {l : List Row // l = Swift.shortPowers 49152 95639 12 (profG2Raw r2.val 49152 46487)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
noncomputable def x3 : {l : List Row // l = Swift.shortPowers 73728 95639 12 (profG2Raw r3.val 73728 21911)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

end
end Outer186OrderTwo.Row16
