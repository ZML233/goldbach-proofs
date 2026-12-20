import Conjectures.EmberEdisonNumberTheory.Landau565TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau565TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau565TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau565TripleSegments1To128.Rows97to128

theorem Conjectures.EmberEdisonNumberTheory.Landau565TripleSegments1To128 : ((Landau.weightedTripleChunk 1200 300 565 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 565 - 3) (72 * 1200 * 300)) 0 32 = 4415366000) ∧
  (Landau.weightedTripleChunk 1200 300 565 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 565 - 3) (72 * 1200 * 300)) 32 32 = 24935355816) ∧
  (Landau.weightedTripleChunk 1200 300 565 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 565 - 3) (72 * 1200 * 300)) 64 32 = 54485070398) ∧
  (Landau.weightedTripleChunk 1200 300 565 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 565 - 3) (72 * 1200 * 300)) 96 32 = 81646940764)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau565TripleSegments1To128.Rows1to32.value, Conjectures.EmberEdisonNumberTheory.Landau565TripleSegments1To128.Rows33to64.value, Conjectures.EmberEdisonNumberTheory.Landau565TripleSegments1To128.Rows65to96.value, Conjectures.EmberEdisonNumberTheory.Landau565TripleSegments1To128.Rows97to128.value⟩
