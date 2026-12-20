import Conjectures.EmberEdisonNumberTheory.Landau591TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau591TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau591TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau591TripleSegments1To128.Rows97to128

theorem Conjectures.EmberEdisonNumberTheory.Landau591TripleSegments1To128 : ((Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 0 32 = 5406614836) ∧
  (Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 32 32 = 29037672451) ∧
  (Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 64 32 = 63606077877) ∧
  (Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 96 32 = 97045347457)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau591TripleSegments1To128.Rows1to32.value, Conjectures.EmberEdisonNumberTheory.Landau591TripleSegments1To128.Rows33to64.value, Conjectures.EmberEdisonNumberTheory.Landau591TripleSegments1To128.Rows65to96.value, Conjectures.EmberEdisonNumberTheory.Landau591TripleSegments1To128.Rows97to128.value⟩
