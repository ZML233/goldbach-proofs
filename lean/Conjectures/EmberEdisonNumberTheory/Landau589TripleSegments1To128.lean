import Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments1To128.Rows97to128

theorem Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments1To128 : ((Landau.weightedTripleChunk 1200 300 589 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 589 - 3) (72 * 1200 * 300)) 0 32 = 5322064126) ∧
  (Landau.weightedTripleChunk 1200 300 589 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 589 - 3) (72 * 1200 * 300)) 32 32 = 28671778329) ∧
  (Landau.weightedTripleChunk 1200 300 589 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 589 - 3) (72 * 1200 * 300)) 64 32 = 62876761894) ∧
  (Landau.weightedTripleChunk 1200 300 589 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 589 - 3) (72 * 1200 * 300)) 96 32 = 95799478379)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments1To128.Rows1to32.value, Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments1To128.Rows33to64.value, Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments1To128.Rows65to96.value, Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments1To128.Rows97to128.value⟩
