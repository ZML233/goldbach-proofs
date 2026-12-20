import Conjectures.EmberEdisonNumberTheory.Landau583TripleSegments177To188.Rows177to188

theorem Conjectures.EmberEdisonNumberTheory.Landau583TripleSegments177To188 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 583 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 583 - 3) (72 * 1200 * 300)) 176 12 = 52713620560))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau583TripleSegments177To188.Rows177to188.value
