import Conjectures.EmberEdisonNumberTheory.Landau586TripleSegments213To224.Rows213to224

theorem Conjectures.EmberEdisonNumberTheory.Landau586TripleSegments213To224 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 586 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 586 - 3) (72 * 1200 * 300)) 212 12 = 64172344088))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau586TripleSegments213To224.Rows213to224.value
