import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr192.value :
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 192 12 = 59836320923 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
