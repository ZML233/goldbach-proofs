import Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments261To272.Rows261to272

theorem Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments261To272 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 589 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 589 - 3) (72 * 1200 * 300)) 260 12 = 74194630353))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments261To272.Rows261to272.value
