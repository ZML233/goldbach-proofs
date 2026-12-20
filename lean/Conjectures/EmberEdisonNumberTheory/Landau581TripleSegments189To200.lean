import Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments189To200.Rows189to200

theorem Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments189To200 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 581 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 581 - 3) (72 * 1200 * 300)) 188 12 = 55905135623))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments189To200.Rows189to200.value
