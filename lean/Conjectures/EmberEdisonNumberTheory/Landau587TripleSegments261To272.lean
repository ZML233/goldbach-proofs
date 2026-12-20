import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments261To272.Rows261to272

theorem Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments261To272 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 260 12 = 73453824821))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments261To272.Rows261to272.value
