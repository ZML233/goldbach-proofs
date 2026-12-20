import Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments273To284.Rows273to284

theorem Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments273To284 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 580 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 580 - 3) (72 * 1200 * 300)) 272 12 = 72353402785))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments273To284.Rows273to284.value
