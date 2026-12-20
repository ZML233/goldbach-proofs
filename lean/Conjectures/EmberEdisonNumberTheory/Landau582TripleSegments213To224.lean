import Conjectures.EmberEdisonNumberTheory.Landau582TripleSegments213To224.Rows213to224

theorem Conjectures.EmberEdisonNumberTheory.Landau582TripleSegments213To224 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 582 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 582 - 3) (72 * 1200 * 300)) 212 12 = 62870902643))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau582TripleSegments213To224.Rows213to224.value
