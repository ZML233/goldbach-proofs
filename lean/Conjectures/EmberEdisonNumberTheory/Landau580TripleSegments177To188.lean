import Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments177To188.Rows177to188

theorem Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments177To188 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 580 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 580 - 3) (72 * 1200 * 300)) 176 12 = 51896768093))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments177To188.Rows177to188.value
