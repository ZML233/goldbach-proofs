import Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments225To236.Rows225to236

theorem Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments225To236 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 581 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 581 - 3) (72 * 1200 * 300)) 224 12 = 65377427787))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments225To236.Rows225to236.value
