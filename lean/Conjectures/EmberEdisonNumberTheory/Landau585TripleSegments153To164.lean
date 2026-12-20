import Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments153To164.Rows153to164

theorem Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments153To164 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 585 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 585 - 3) (72 * 1200 * 300)) 152 12 = 44795201066))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments153To164.Rows153to164.value
