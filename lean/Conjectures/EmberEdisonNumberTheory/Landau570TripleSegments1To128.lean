import Conjectures.EmberEdisonNumberTheory.Landau570TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau570TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau570TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau570TripleSegments1To128.Rows97to128

theorem Conjectures.EmberEdisonNumberTheory.Landau570TripleSegments1To128 : ((Landau.weightedTripleChunk 1200 300 570 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 570 - 3) (72 * 1200 * 300)) 0 32 = 4588970435) ∧
  (Landau.weightedTripleChunk 1200 300 570 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 570 - 3) (72 * 1200 * 300)) 32 32 = 25631478118) ∧
  (Landau.weightedTripleChunk 1200 300 570 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 570 - 3) (72 * 1200 * 300)) 64 32 = 56183750253) ∧
  (Landau.weightedTripleChunk 1200 300 570 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 570 - 3) (72 * 1200 * 300)) 96 32 = 84464784141)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau570TripleSegments1To128.Rows1to32.value, Conjectures.EmberEdisonNumberTheory.Landau570TripleSegments1To128.Rows33to64.value, Conjectures.EmberEdisonNumberTheory.Landau570TripleSegments1To128.Rows65to96.value, Conjectures.EmberEdisonNumberTheory.Landau570TripleSegments1To128.Rows97to128.value⟩
