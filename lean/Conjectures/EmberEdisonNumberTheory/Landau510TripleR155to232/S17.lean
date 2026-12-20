import Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.FastEval

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S17.val :
    Landau510TripleR155to232Fast.tripleChunk 1200 300 510 (72 * 1200 * 300) (Landau510TripleR155to232Fast.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 222 4 = 14802509804 := by
  decide +kernel
