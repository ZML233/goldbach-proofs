import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row16Seed0
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.G2Table

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse PackedNat Outer186OrderTwo.G2

namespace Outer186OrderTwo.Row16
noncomputable section

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
noncomputable def x0 : {l : List Row // l = Swift.shortPowers 0 95639 12 (profG2Raw r0.val 0 95639)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
noncomputable def x1 : {l : List Row // l = Swift.shortPowers 24576 95639 12 (profG2Raw r1.val 24576 71063)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

end
end Outer186OrderTwo.Row16
