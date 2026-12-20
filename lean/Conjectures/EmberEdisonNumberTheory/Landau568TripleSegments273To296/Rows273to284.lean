import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau568TripleSegments273To296.Rows273to284.value :
    Landau.weightedTripleChunk 1200 300 568 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 568 - 3) (72 * 1200 * 300)) 272 12 = 68312929277 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
