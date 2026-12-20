import Conjectures.EmberEdisonNumberTheory.Landau575TripleSegments273To284.Rows273to284

theorem Conjectures.EmberEdisonNumberTheory.Landau575TripleSegments273To284 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 575 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 575 - 3) (72 * 1200 * 300)) 272 12 = 70632137831))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau575TripleSegments273To284.Rows273to284.value
