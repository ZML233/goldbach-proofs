import Conjectures.EmberEdisonNumberTheory.Landau586TripleSegments285To296.Rows285to296

theorem Conjectures.EmberEdisonNumberTheory.Landau586TripleSegments285To296 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 586 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 586 - 3) (72 * 1200 * 300)) 284 12 = 76138860933))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau586TripleSegments285To296.Rows285to296.value
