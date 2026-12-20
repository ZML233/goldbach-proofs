import Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments153To164.Rows153to164

theorem Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments153To164 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 152 12 = 44458541277))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments153To164.Rows153to164.value
