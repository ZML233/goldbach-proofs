import Conjectures.EmberEdisonNumberTheory.Landau583TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau583TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau583TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau583TripleSegments1To128.Rows97to128

theorem Conjectures.EmberEdisonNumberTheory.Landau583TripleSegments1To128 : ((Landau.weightedTripleChunk 1200 300 583 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 583 - 3) (72 * 1200 * 300)) 0 32 = 5077257977) ∧
  (Landau.weightedTripleChunk 1200 300 583 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 583 - 3) (72 * 1200 * 300)) 32 32 = 27632347797) ∧
  (Landau.weightedTripleChunk 1200 300 583 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 583 - 3) (72 * 1200 * 300)) 64 32 = 60719064485) ∧
  (Landau.weightedTripleChunk 1200 300 583 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 583 - 3) (72 * 1200 * 300)) 96 32 = 92119619504)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau583TripleSegments1To128.Rows1to32.value, Conjectures.EmberEdisonNumberTheory.Landau583TripleSegments1To128.Rows33to64.value, Conjectures.EmberEdisonNumberTheory.Landau583TripleSegments1To128.Rows65to96.value, Conjectures.EmberEdisonNumberTheory.Landau583TripleSegments1To128.Rows97to128.value⟩
