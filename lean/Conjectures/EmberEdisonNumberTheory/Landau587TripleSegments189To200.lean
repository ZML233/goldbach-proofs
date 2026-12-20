import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments189To200.Rows189to200

theorem Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments189To200 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 188 12 = 57683497656))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments189To200.Rows189to200.value
