import Conjectures.EmberEdisonNumberTheory.Landau582TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau582TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau582TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau582TripleSegments1To128.Rows97to128

theorem Conjectures.EmberEdisonNumberTheory.Landau582TripleSegments1To128 : ((Landau.weightedTripleChunk 1200 300 582 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 582 - 3) (72 * 1200 * 300)) 0 32 = 5037683712) ∧
  (Landau.weightedTripleChunk 1200 300 582 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 582 - 3) (72 * 1200 * 300)) 32 32 = 27466873104) ∧
  (Landau.weightedTripleChunk 1200 300 582 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 582 - 3) (72 * 1200 * 300)) 64 32 = 60363469249) ∧
  (Landau.weightedTripleChunk 1200 300 582 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 582 - 3) (72 * 1200 * 300)) 96 32 = 91514626162)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau582TripleSegments1To128.Rows1to32.value, Conjectures.EmberEdisonNumberTheory.Landau582TripleSegments1To128.Rows33to64.value, Conjectures.EmberEdisonNumberTheory.Landau582TripleSegments1To128.Rows65to96.value, Conjectures.EmberEdisonNumberTheory.Landau582TripleSegments1To128.Rows97to128.value⟩
