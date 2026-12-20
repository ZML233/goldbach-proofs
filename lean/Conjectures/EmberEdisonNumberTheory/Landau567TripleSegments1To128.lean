import Conjectures.EmberEdisonNumberTheory.Landau567TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau567TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau567TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau567TripleSegments1To128.Rows97to128

theorem Conjectures.EmberEdisonNumberTheory.Landau567TripleSegments1To128 : ((Landau.weightedTripleChunk 1200 300 567 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 567 - 3) (72 * 1200 * 300)) 0 32 = 4483911815) ∧
  (Landau.weightedTripleChunk 1200 300 567 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 567 - 3) (72 * 1200 * 300)) 32 32 = 25209714979) ∧
  (Landau.weightedTripleChunk 1200 300 567 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 567 - 3) (72 * 1200 * 300)) 64 32 = 55161771789) ∧
  (Landau.weightedTripleChunk 1200 300 567 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 567 - 3) (72 * 1200 * 300)) 96 32 = 82765197178)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau567TripleSegments1To128.Rows1to32.value, Conjectures.EmberEdisonNumberTheory.Landau567TripleSegments1To128.Rows33to64.value, Conjectures.EmberEdisonNumberTheory.Landau567TripleSegments1To128.Rows65to96.value, Conjectures.EmberEdisonNumberTheory.Landau567TripleSegments1To128.Rows97to128.value⟩
