import Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments297To299.Rows297to299

theorem Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments297To299 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 585 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 585 - 3) (72 * 1200 * 300)) 296 3 = 19232485174))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments297To299.Rows297to299.value
