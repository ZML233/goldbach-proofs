import Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments177To188.Rows177to188

theorem Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments177To188 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 176 12 = 52948655351))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments177To188.Rows177to188.value
