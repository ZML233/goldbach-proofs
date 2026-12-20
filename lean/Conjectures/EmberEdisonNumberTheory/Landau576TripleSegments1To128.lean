import Conjectures.EmberEdisonNumberTheory.Landau576TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau576TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau576TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau576TripleSegments1To128.Rows97to128

theorem Conjectures.EmberEdisonNumberTheory.Landau576TripleSegments1To128 : ((Landau.weightedTripleChunk 1200 300 576 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 576 - 3) (72 * 1200 * 300)) 0 32 = 4807456790) ∧
  (Landau.weightedTripleChunk 1200 300 576 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 576 - 3) (72 * 1200 * 300)) 32 32 = 26516806758) ∧
  (Landau.weightedTripleChunk 1200 300 576 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 576 - 3) (72 * 1200 * 300)) 64 32 = 58254419139) ∧
  (Landau.weightedTripleChunk 1200 300 576 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 576 - 3) (72 * 1200 * 300)) 96 32 = 87940804273)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau576TripleSegments1To128.Rows1to32.value, Conjectures.EmberEdisonNumberTheory.Landau576TripleSegments1To128.Rows33to64.value, Conjectures.EmberEdisonNumberTheory.Landau576TripleSegments1To128.Rows65to96.value, Conjectures.EmberEdisonNumberTheory.Landau576TripleSegments1To128.Rows97to128.value⟩
