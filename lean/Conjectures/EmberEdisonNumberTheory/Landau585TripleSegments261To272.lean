import Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments261To272.Rows261to272

theorem Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments261To272 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 585 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 585 - 3) (72 * 1200 * 300)) 260 12 = 72707182702))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments261To272.Rows261to272.value
