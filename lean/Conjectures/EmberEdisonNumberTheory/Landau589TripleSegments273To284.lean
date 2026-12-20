import Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments273To284.Rows273to284

theorem Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments273To284 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 589 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 589 - 3) (72 * 1200 * 300)) 272 12 = 75585063492))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments273To284.Rows273to284.value
