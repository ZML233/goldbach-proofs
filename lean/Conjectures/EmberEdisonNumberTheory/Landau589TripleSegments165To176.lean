import Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments165To176.Rows165to176

theorem Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments165To176 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 589 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 589 - 3) (72 * 1200 * 300)) 164 12 = 50082346052))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments165To176.Rows165to176.value
