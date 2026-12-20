import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments273To284.Rows273to284.value :
    Landau.weightedTripleChunk 1200 300 588 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 588 - 3) (72 * 1200 * 300)) 272 12 = 75231138870 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel
