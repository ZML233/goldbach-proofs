import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments1To128.Rows97to128

theorem Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments1To128 : ((Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 0 32 = 5239036942) ∧
  (Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 32 32 = 28316088175) ∧
  (Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 64 32 = 62152839173) ∧
  (Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 96 32 = 94563425426)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments1To128.Rows1to32.value, Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments1To128.Rows33to64.value, Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments1To128.Rows65to96.value, Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments1To128.Rows97to128.value⟩
