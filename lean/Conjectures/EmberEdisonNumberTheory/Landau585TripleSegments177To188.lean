import Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments177To188.Rows177to188

theorem Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments177To188 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 585 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 585 - 3) (72 * 1200 * 300)) 176 12 = 53306389379))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments177To188.Rows177to188.value
