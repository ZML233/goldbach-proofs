import Conjectures.EmberEdisonNumberTheory.Landau575TripleSegments297To299.Rows297to299

theorem Conjectures.EmberEdisonNumberTheory.Landau575TripleSegments297To299 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 575 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 575 - 3) (72 * 1200 * 300)) 296 3 = 18386256902))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau575TripleSegments297To299.Rows297to299.value
