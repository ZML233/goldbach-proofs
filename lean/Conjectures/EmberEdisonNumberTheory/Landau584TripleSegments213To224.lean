import Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments213To224.Rows213to224

theorem Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments213To224 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 212 12 = 63483819109))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments213To224.Rows213to224.value
