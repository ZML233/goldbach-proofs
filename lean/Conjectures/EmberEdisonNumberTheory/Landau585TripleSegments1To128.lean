import Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments1To128.Rows97to128

theorem Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments1To128 : ((Landau.weightedTripleChunk 1200 300 585 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 585 - 3) (72 * 1200 * 300)) 0 32 = 5157444222) ∧
  (Landau.weightedTripleChunk 1200 300 585 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 585 - 3) (72 * 1200 * 300)) 32 32 = 27969756041) ∧
  (Landau.weightedTripleChunk 1200 300 585 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 585 - 3) (72 * 1200 * 300)) 64 32 = 61433645051) ∧
  (Landau.weightedTripleChunk 1200 300 585 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 585 - 3) (72 * 1200 * 300)) 96 32 = 93336695279)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments1To128.Rows1to32.value, Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments1To128.Rows33to64.value, Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments1To128.Rows65to96.value, Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments1To128.Rows97to128.value⟩
