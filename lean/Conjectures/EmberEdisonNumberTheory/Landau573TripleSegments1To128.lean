import Conjectures.EmberEdisonNumberTheory.Landau573TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau573TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau573TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau573TripleSegments1To128.Rows97to128

theorem Conjectures.EmberEdisonNumberTheory.Landau573TripleSegments1To128 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 573 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 573 - 3) (72 * 1200 * 300)) 0 32 = 4696809241) ∧
  (check 1200 300 573 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 573 - 3) (72 * 1200 * 300)) 32 32 = 26066850252) ∧
  (check 1200 300 573 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 573 - 3) (72 * 1200 * 300)) 64 32 = 57214652409) ∧
  (check 1200 300 573 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 573 - 3) (72 * 1200 * 300)) 96 32 = 86190534255))) := by
  intro check hcheck
  subst check
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau573TripleSegments1To128.Rows1to32.value, Conjectures.EmberEdisonNumberTheory.Landau573TripleSegments1To128.Rows33to64.value, Conjectures.EmberEdisonNumberTheory.Landau573TripleSegments1To128.Rows65to96.value, Conjectures.EmberEdisonNumberTheory.Landau573TripleSegments1To128.Rows97to128.value⟩
