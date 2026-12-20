import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments213To224.Rows213to224

theorem Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments213To224 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 212 12 = 64483891934))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments213To224.Rows213to224.value
