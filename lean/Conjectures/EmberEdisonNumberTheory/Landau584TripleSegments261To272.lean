import Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments261To272.Rows261to272

theorem Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments261To272 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 260 12 = 72330480842))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments261To272.Rows261to272.value
