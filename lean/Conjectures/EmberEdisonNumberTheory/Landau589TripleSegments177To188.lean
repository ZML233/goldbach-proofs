import Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments177To188.Rows177to188

theorem Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments177To188 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 589 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 589 - 3) (72 * 1200 * 300)) 176 12 = 54388098252))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments177To188.Rows177to188.value
