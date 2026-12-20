import Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.FastEval

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S14.val :
    Landau511TripleR233to299Fast.tripleChunk 1200 300 511 (72 * 1200 * 300) (Landau511TripleR233to299Fast.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 274 3 = 12939858871 := by
  decide +kernel
