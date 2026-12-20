import Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments189To200.Rows189to200

theorem Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments189To200 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 588 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 588 - 3) (72 * 1200 * 300)) 188 12 = 58055769858))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments189To200.Rows189to200.value
