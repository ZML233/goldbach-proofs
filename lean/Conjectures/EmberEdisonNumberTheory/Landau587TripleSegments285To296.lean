import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments285To296.Rows285to296

theorem Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments285To296 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 284 12 = 76504056016))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments285To296.Rows285to296.value
