import Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.FastEval

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S16.val :
    Landau511TripleR155to232Fast.tripleChunk 1200 300 511 (72 * 1200 * 300) (Landau511TripleR155to232Fast.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 218 4 = 14644381811 := by
  decide +kernel
