import Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments237To248.Rows237to248

theorem Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments237To248 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 589 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 589 - 3) (72 * 1200 * 300)) 236 12 = 70894548642))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments237To248.Rows237to248.value
