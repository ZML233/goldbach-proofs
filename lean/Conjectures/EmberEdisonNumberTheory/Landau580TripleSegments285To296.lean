import Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments285To296.Rows285to296

theorem Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments285To296 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 580 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 580 - 3) (72 * 1200 * 300)) 284 12 = 74052555967))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments285To296.Rows285to296.value
