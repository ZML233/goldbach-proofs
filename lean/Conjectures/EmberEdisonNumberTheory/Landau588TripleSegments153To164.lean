import Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments153To164.Rows153to164

theorem Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments153To164 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 588 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 588 - 3) (72 * 1200 * 300)) 152 12 = 45632673174))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments153To164.Rows153to164.value
