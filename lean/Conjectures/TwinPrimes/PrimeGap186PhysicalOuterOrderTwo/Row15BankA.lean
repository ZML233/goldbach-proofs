import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row15Seed1

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse PackedNat

namespace Outer186OrderTwo.Row15
noncomputable section

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
noncomputable def bankCache0 : {x : ℕ // x =
    Store.valueBundle m (Store.listOf (pageBank m viaSeed blockFace.code) (allOuts.take 106))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

end
end Outer186OrderTwo.Row15
