import Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments201To212.Rows201to212

theorem Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments201To212 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 580 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 580 - 3) (72 * 1200 * 300)) 200 12 = 59070297064))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments201To212.Rows201to212.value
