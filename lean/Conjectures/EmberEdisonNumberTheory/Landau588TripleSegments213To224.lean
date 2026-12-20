import Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments213To224.Rows213to224

theorem Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments213To224 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 588 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 588 - 3) (72 * 1200 * 300)) 212 12 = 64868985141))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments213To224.Rows213to224.value
