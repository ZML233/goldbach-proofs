import Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments1To128.Rows97to128

theorem Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments1To128 : ((Landau.weightedTripleChunk 1200 300 580 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 580 - 3) (72 * 1200 * 300)) 0 32 = 4959612302) ∧
  (Landau.weightedTripleChunk 1200 300 580 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 580 - 3) (72 * 1200 * 300)) 32 32 = 27142407239) ∧
  (Landau.weightedTripleChunk 1200 300 580 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 580 - 3) (72 * 1200 * 300)) 64 32 = 59656274954) ∧
  (Landau.weightedTripleChunk 1200 300 580 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 580 - 3) (72 * 1200 * 300)) 96 32 = 90313275672)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments1To128.Rows1to32.value, Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments1To128.Rows33to64.value, Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments1To128.Rows65to96.value, Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments1To128.Rows97to128.value⟩
