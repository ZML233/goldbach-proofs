import Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments153To164.Rows153to164

theorem Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments153To164 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 581 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 581 - 3) (72 * 1200 * 300)) 152 12 = 43668608519))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments153To164.Rows153to164.value
