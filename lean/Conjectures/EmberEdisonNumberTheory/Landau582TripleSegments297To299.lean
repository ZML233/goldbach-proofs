import Conjectures.EmberEdisonNumberTheory.Landau582TripleSegments297To299.Rows297to299

theorem Conjectures.EmberEdisonNumberTheory.Landau582TripleSegments297To299 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 582 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 582 - 3) (72 * 1200 * 300)) 296 3 = 18972246223))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau582TripleSegments297To299.Rows297to299.value
