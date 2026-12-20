import Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments237To248.Rows237to248

theorem Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments237To248 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 581 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 581 - 3) (72 * 1200 * 300)) 236 12 = 68010244414))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments237To248.Rows237to248.value
