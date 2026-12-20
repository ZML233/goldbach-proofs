import Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments165To176.Rows165to176

theorem Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments165To176 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 580 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 580 - 3) (72 * 1200 * 300)) 164 12 = 47795081104))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau580TripleSegments165To176.Rows165to176.value
