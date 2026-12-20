import Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.FastEval

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S11.val :
    Landau510TripleR233to299Fast.tripleChunk 1200 300 510 (72 * 1200 * 300) (Landau510TripleR233to299Fast.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 265 3 = 12637289647 := by
  decide +kernel
