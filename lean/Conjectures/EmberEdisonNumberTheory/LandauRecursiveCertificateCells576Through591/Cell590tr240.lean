import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr240.value :
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 240 12 = 72106467305 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
