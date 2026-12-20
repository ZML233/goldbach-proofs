import Conjectures.EmberEdisonNumberTheory.Landau562TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau562TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau562TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau562TripleSegments1To128.Rows97to128

theorem Conjectures.EmberEdisonNumberTheory.Landau562TripleSegments1To128 : ((Landau.weightedTripleChunk 1200 300 562 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 562 - 3) (72 * 1200 * 300)) 0 32 = 4314729923) ∧
  (Landau.weightedTripleChunk 1200 300 562 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 562 - 3) (72 * 1200 * 300)) 32 32 = 24533115820) ∧
  (Landau.weightedTripleChunk 1200 300 562 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 562 - 3) (72 * 1200 * 300)) 64 32 = 53476923319) ∧
  (Landau.weightedTripleChunk 1200 300 562 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 562 - 3) (72 * 1200 * 300)) 96 32 = 79992076212)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau562TripleSegments1To128.Rows1to32.value, Conjectures.EmberEdisonNumberTheory.Landau562TripleSegments1To128.Rows33to64.value, Conjectures.EmberEdisonNumberTheory.Landau562TripleSegments1To128.Rows65to96.value, Conjectures.EmberEdisonNumberTheory.Landau562TripleSegments1To128.Rows97to128.value⟩
