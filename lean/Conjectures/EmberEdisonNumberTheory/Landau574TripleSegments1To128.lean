import Conjectures.EmberEdisonNumberTheory.Landau574TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau574TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau574TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau574TripleSegments1To128.Rows97to128

theorem Conjectures.EmberEdisonNumberTheory.Landau574TripleSegments1To128 : ((Landau.weightedTripleChunk 1200 300 574 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 574 - 3) (72 * 1200 * 300)) 0 32 = 4733375631) ∧
  (Landau.weightedTripleChunk 1200 300 574 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 574 - 3) (72 * 1200 * 300)) 32 32 = 26215157388) ∧
  (Landau.weightedTripleChunk 1200 300 574 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 574 - 3) (72 * 1200 * 300)) 64 32 = 57560239322) ∧
  (Landau.weightedTripleChunk 1200 300 574 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 574 - 3) (72 * 1200 * 300)) 96 32 = 86771312773)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau574TripleSegments1To128.Rows1to32.value, Conjectures.EmberEdisonNumberTheory.Landau574TripleSegments1To128.Rows33to64.value, Conjectures.EmberEdisonNumberTheory.Landau574TripleSegments1To128.Rows65to96.value, Conjectures.EmberEdisonNumberTheory.Landau574TripleSegments1To128.Rows97to128.value⟩
