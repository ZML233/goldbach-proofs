import Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments285To296.Rows285to296

theorem Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments285To296 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 588 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 588 - 3) (72 * 1200 * 300)) 284 12 = 76868801627))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments285To296.Rows285to296.value
