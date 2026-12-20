import Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments213To224.Rows213to224

theorem Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments213To224 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 585 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 585 - 3) (72 * 1200 * 300)) 212 12 = 63861954736))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments213To224.Rows213to224.value
