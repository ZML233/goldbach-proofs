import Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments285To296.Rows285to296

theorem Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments285To296 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 589 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 589 - 3) (72 * 1200 * 300)) 284 12 = 77220484579))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments285To296.Rows285to296.value
