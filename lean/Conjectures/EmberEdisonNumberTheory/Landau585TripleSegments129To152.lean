import Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments129To152.Rows129to140
import Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments129To152.Rows141to152

theorem Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments129To152 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 585 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 585 - 3) (72 * 1200 * 300)) 128 12 = 40903141692) ∧
  (check 1200 300 585 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 585 - 3) (72 * 1200 * 300)) 140 12 = 42856524528))) := by
  intro check hcheck
  subst check
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments129To152.Rows129to140.value, Conjectures.EmberEdisonNumberTheory.Landau585TripleSegments129To152.Rows141to152.value⟩
