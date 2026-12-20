import Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments1To128.Rows97to128

theorem Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments1To128 : ((Landau.weightedTripleChunk 1200 300 588 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 588 - 3) (72 * 1200 * 300)) 0 32 = 5280369453) ∧
  (Landau.weightedTripleChunk 1200 300 588 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 588 - 3) (72 * 1200 * 300)) 32 32 = 28492733369) ∧
  (Landau.weightedTripleChunk 1200 300 588 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 588 - 3) (72 * 1200 * 300)) 64 32 = 62514201420) ∧
  (Landau.weightedTripleChunk 1200 300 588 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 588 - 3) (72 * 1200 * 300)) 96 32 = 95180235063)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments1To128.Rows1to32.value, Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments1To128.Rows33to64.value, Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments1To128.Rows65to96.value, Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments1To128.Rows97to128.value⟩
