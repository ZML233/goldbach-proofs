import Conjectures.EmberEdisonNumberTheory.Landau582TripleSegments285To296.Rows285to296

theorem Conjectures.EmberEdisonNumberTheory.Landau582TripleSegments285To296 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 582 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 582 - 3) (72 * 1200 * 300)) 284 12 = 74738103881))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau582TripleSegments285To296.Rows285to296.value
