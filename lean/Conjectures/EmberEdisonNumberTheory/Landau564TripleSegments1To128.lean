import Conjectures.EmberEdisonNumberTheory.Landau564TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau564TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau564TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau564TripleSegments1To128.Rows97to128

theorem Conjectures.EmberEdisonNumberTheory.Landau564TripleSegments1To128 : ((Landau.weightedTripleChunk 1200 300 564 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 564 - 3) (72 * 1200 * 300)) 0 32 = 4381552731) ∧
  (Landau.weightedTripleChunk 1200 300 564 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 564 - 3) (72 * 1200 * 300)) 32 32 = 24800198921) ∧
  (Landau.weightedTripleChunk 1200 300 564 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 564 - 3) (72 * 1200 * 300)) 64 32 = 54148363826) ∧
  (Landau.weightedTripleChunk 1200 300 564 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 564 - 3) (72 * 1200 * 300)) 96 32 = 81092591338)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau564TripleSegments1To128.Rows1to32.value, Conjectures.EmberEdisonNumberTheory.Landau564TripleSegments1To128.Rows33to64.value, Conjectures.EmberEdisonNumberTheory.Landau564TripleSegments1To128.Rows65to96.value, Conjectures.EmberEdisonNumberTheory.Landau564TripleSegments1To128.Rows97to128.value⟩
