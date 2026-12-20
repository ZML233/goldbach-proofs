import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell656

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tr288.value :
    Landau.weightedTripleChunk 1200 300 656 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 656 - 3) (72 * 1200 * 300)) 288 11 = 98890445272 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells656Through671.Cell656
