import Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments273To284.Rows273to284

theorem Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments273To284 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 581 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 581 - 3) (72 * 1200 * 300)) 272 12 = 72691753472))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments273To284.Rows273to284.value
