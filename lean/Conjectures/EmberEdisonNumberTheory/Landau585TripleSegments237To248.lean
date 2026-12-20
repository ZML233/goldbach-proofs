import Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments237To248.Rows237to248

theorem Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments237To248 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 585 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 585 - 3) (72 * 1200 * 300)) 236 12 = 69459249273))) := by
  intro check hcheck
  subst check
  exact Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments237To248.Rows237to248.value
