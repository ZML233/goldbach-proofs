import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row12Seed0

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse PackedNat

namespace Outer186OrderTwo.Row12
noncomputable section

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
noncomputable def seedPack1 : Store.freezeSet m init ((List.range 24).map (· + 24)) := by
  unfold Store.freezeSet
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

def viaSeed : ℕ → Cell := Outer186OrderTwo.Trim.viaTwo seedPack0 seedPack1

theorem viaSeed_eq : viaSeed = init := funext (Outer186OrderTwo.Trim.viaTwo_eq seedPack0 seedPack1)

end
end Outer186OrderTwo.Row12
