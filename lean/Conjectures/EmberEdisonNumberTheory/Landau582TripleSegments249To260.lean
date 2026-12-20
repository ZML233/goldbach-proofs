import Conjectures.EmberEdisonNumberTheory.Landau582TripleSegments249To260.Rows249to260

theorem Conjectures.EmberEdisonNumberTheory.Landau582TripleSegments249To260 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 582 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 582 - 3) (72 * 1200 * 300)) 248 12 = 70396460011))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau582TripleSegments249To260.Rows249to260.value
