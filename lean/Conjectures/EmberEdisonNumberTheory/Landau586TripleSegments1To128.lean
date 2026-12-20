import Conjectures.EmberEdisonNumberTheory.Landau586TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau586TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau586TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau586TripleSegments1To128.Rows97to128

theorem Conjectures.EmberEdisonNumberTheory.Landau586TripleSegments1To128 : ((Landau.weightedTripleChunk 1200 300 586 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 586 - 3) (72 * 1200 * 300)) 0 32 = 5198063040) ∧
  (Landau.weightedTripleChunk 1200 300 586 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 586 - 3) (72 * 1200 * 300)) 32 32 = 28141766632) ∧
  (Landau.weightedTripleChunk 1200 300 586 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 586 - 3) (72 * 1200 * 300)) 64 32 = 61792657868) ∧
  (Landau.weightedTripleChunk 1200 300 586 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 586 - 3) (72 * 1200 * 300)) 96 32 = 93948946635)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau586TripleSegments1To128.Rows1to32.value, Conjectures.EmberEdisonNumberTheory.Landau586TripleSegments1To128.Rows33to64.value, Conjectures.EmberEdisonNumberTheory.Landau586TripleSegments1To128.Rows65to96.value, Conjectures.EmberEdisonNumberTheory.Landau586TripleSegments1To128.Rows97to128.value⟩
