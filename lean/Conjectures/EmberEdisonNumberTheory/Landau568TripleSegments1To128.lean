import Conjectures.EmberEdisonNumberTheory.Landau568TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau568TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau568TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau568TripleSegments1To128.Rows97to128

theorem Conjectures.EmberEdisonNumberTheory.Landau568TripleSegments1To128 : ((Landau.weightedTripleChunk 1200 300 568 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 568 - 3) (72 * 1200 * 300)) 0 32 = 4518650611) ∧
  (Landau.weightedTripleChunk 1200 300 568 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 568 - 3) (72 * 1200 * 300)) 32 32 = 25348997926) ∧
  (Landau.weightedTripleChunk 1200 300 568 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 568 - 3) (72 * 1200 * 300)) 64 32 = 55501795624) ∧
  (Landau.weightedTripleChunk 1200 300 568 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 568 - 3) (72 * 1200 * 300)) 96 32 = 83329268525)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau568TripleSegments1To128.Rows1to32.value, Conjectures.EmberEdisonNumberTheory.Landau568TripleSegments1To128.Rows33to64.value, Conjectures.EmberEdisonNumberTheory.Landau568TripleSegments1To128.Rows65to96.value, Conjectures.EmberEdisonNumberTheory.Landau568TripleSegments1To128.Rows97to128.value⟩
