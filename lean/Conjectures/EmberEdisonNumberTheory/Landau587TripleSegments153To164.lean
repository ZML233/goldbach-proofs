import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments153To164.Rows153to164

theorem Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments153To164 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 152 12 = 45289950487))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments153To164.Rows153to164.value
