import Conjectures.EmberEdisonNumberTheory.Landau583TripleSegments249To260.Rows249to260

theorem Conjectures.EmberEdisonNumberTheory.Landau583TripleSegments249To260 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 583 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 583 - 3) (72 * 1200 * 300)) 248 12 = 70785226064))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau583TripleSegments249To260.Rows249to260.value
