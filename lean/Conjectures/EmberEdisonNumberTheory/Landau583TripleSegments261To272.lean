import Conjectures.EmberEdisonNumberTheory.Landau583TripleSegments261To272.Rows261to272

theorem Conjectures.EmberEdisonNumberTheory.Landau583TripleSegments261To272 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 583 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 583 - 3) (72 * 1200 * 300)) 260 12 = 71983426363))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau583TripleSegments261To272.Rows261to272.value
