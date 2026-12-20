import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

-- The compact sweep and kernel proof pattern are from https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/00750f4f11e4efe881f777ad30a1d7d9e5928514.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments1To128 : ((Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 0 32 = 5117177014) ∧
  (Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 32 32 = 27799953840) ∧
  (Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 64 32 = 61075785129) ∧
  (Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 96 32 = 92726963134)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← Landau.weightedTripleChunkCompact_eq] <;> decide +kernel
