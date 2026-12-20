import Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments249To260.Rows249to260

theorem Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments249To260 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 589 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 589 - 3) (72 * 1200 * 300)) 248 12 = 73029118688))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments249To260.Rows249to260.value
