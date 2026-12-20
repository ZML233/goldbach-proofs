import Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments153To164.Rows153to164

theorem Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments153To164 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 589 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 589 - 3) (72 * 1200 * 300)) 152 12 = 45897428745))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments153To164.Rows153to164.value
