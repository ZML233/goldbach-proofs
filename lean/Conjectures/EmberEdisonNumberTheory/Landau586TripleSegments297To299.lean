import Conjectures.EmberEdisonNumberTheory.Landau586TripleSegments297To299.Rows297to299

theorem Conjectures.EmberEdisonNumberTheory.Landau586TripleSegments297To299 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 586 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 586 - 3) (72 * 1200 * 300)) 296 3 = 19318581695))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau586TripleSegments297To299.Rows297to299.value
