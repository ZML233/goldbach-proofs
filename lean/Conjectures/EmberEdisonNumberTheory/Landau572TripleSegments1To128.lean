import Conjectures.EmberEdisonNumberTheory.Landau572TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau572TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau572TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau572TripleSegments1To128.Rows97to128

theorem Conjectures.EmberEdisonNumberTheory.Landau572TripleSegments1To128 : ((Landau.weightedTripleChunk 1200 300 572 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 572 - 3) (72 * 1200 * 300)) 0 32 = 4660554906) ∧
  (Landau.weightedTripleChunk 1200 300 572 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 572 - 3) (72 * 1200 * 300)) 32 32 = 25920176172) ∧
  (Landau.weightedTripleChunk 1200 300 572 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 572 - 3) (72 * 1200 * 300)) 64 32 = 56870050275) ∧
  (Landau.weightedTripleChunk 1200 300 572 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 572 - 3) (72 * 1200 * 300)) 96 32 = 85612574204)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau572TripleSegments1To128.Rows1to32.value, Conjectures.EmberEdisonNumberTheory.Landau572TripleSegments1To128.Rows33to64.value, Conjectures.EmberEdisonNumberTheory.Landau572TripleSegments1To128.Rows65to96.value, Conjectures.EmberEdisonNumberTheory.Landau572TripleSegments1To128.Rows97to128.value⟩
