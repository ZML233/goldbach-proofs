import Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments225To236.Rows225to236

theorem Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments225To236 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 589 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 589 - 3) (72 * 1200 * 300)) 224 12 = 68168455453))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments225To236.Rows225to236.value
