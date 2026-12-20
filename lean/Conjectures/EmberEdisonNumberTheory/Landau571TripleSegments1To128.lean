import Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments1To128.Rows97to128

theorem Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments1To128 : ((Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 0 32 = 4624609629) ∧
  (Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 32 32 = 25775078532) ∧
  (Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 64 32 = 56526420946) ∧
  (Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 96 32 = 85037293820)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments1To128.Rows1to32.value, Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments1To128.Rows33to64.value, Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments1To128.Rows65to96.value, Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments1To128.Rows97to128.value⟩
