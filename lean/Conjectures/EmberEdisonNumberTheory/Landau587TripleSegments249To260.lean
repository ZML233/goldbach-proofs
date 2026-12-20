import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments249To260.Rows249to260

theorem Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments249To260 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 248 12 = 72274701453))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments249To260.Rows249to260.value
