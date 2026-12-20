import Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments201To212.Rows201to212

theorem Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments201To212 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 581 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 581 - 3) (72 * 1200 * 300)) 200 12 = 59352349233))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments201To212.Rows201to212.value
