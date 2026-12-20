import Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments261To272.Rows261to272

theorem Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments261To272 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 588 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 588 - 3) (72 * 1200 * 300)) 260 12 = 73837875285))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments261To272.Rows261to272.value
