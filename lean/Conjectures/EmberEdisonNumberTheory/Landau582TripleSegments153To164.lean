import Conjectures.EmberEdisonNumberTheory.Landau582TripleSegments153To164.Rows153to164

theorem Conjectures.EmberEdisonNumberTheory.Landau582TripleSegments153To164 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 582 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 582 - 3) (72 * 1200 * 300)) 152 12 = 43998776715))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau582TripleSegments153To164.Rows153to164.value
