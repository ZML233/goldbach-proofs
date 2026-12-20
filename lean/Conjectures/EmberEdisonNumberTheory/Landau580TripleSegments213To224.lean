import Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments213To224.Rows213to224

theorem Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments213To224 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 580 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 580 - 3) (72 * 1200 * 300)) 212 12 = 62197720547))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments213To224.Rows213to224.value
