import Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments225To236.Rows225to236

theorem Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments225To236 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 580 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 580 - 3) (72 * 1200 * 300)) 224 12 = 65057064577))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments225To236.Rows225to236.value
