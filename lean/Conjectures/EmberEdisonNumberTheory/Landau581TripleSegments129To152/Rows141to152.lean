import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments129To152.Rows141to152.value :
    Landau.weightedTripleChunk 1200 300 581 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 581 - 3) (72 * 1200 * 300)) 140 12 = 41602533565 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
