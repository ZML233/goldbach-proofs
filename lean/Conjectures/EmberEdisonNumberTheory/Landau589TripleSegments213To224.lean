import Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments213To224.Rows213to224

theorem Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments213To224 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 589 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 589 - 3) (72 * 1200 * 300)) 212 12 = 65183951063))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments213To224.Rows213to224.value
