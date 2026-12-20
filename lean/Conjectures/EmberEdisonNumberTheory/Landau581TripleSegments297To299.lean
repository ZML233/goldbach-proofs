import Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments297To299.Rows297to299

theorem Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments297To299 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 581 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 581 - 3) (72 * 1200 * 300)) 296 3 = 18886211010))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments297To299.Rows297to299.value
