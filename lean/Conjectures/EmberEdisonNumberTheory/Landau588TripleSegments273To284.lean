import Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments273To284.Rows273to284

theorem Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments273To284 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 588 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 588 - 3) (72 * 1200 * 300)) 272 12 = 75231138870))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments273To284.Rows273to284.value
