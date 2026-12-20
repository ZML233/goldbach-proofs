import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr252.value :
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 252 12 = 74186663227 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
