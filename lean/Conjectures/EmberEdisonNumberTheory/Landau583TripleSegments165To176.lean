import Conjectures.EmberEdisonNumberTheory.Landau583TripleSegments165To176.Rows165to176

theorem Conjectures.EmberEdisonNumberTheory.Landau583TripleSegments165To176 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 583 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 583 - 3) (72 * 1200 * 300)) 164 12 = 48544569289))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau583TripleSegments165To176.Rows165to176.value
