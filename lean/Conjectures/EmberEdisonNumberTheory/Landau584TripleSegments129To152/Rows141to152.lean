import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments129To152.Rows141to152.value :
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 140 12 = 42540337271 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
