import Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.FastEval

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S11.val :
    Landau523TripleR155to232Fast.tripleChunk 1200 300 523 (72 * 1200 * 300) (Landau523TripleR155to232Fast.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 198 4 = 14251393163 := by
  decide +kernel
