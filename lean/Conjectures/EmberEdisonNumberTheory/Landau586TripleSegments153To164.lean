import Conjectures.EmberEdisonNumberTheory.Landau586TripleSegments153To164.Rows153to164

theorem Conjectures.EmberEdisonNumberTheory.Landau586TripleSegments153To164 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 586 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 586 - 3) (72 * 1200 * 300)) 152 12 = 45042054240))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau586TripleSegments153To164.Rows153to164.value
