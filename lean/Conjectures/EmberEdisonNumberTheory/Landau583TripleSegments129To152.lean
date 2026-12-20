import Conjectures.EmberEdisonNumberTheory.Landau583TripleSegments129To152.Rows129to140
import Conjectures.EmberEdisonNumberTheory.Landau583TripleSegments129To152.Rows141to152

theorem Conjectures.EmberEdisonNumberTheory.Landau583TripleSegments129To152 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 583 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 583 - 3) (72 * 1200 * 300)) 128 12 = 40324806734) ∧
  (check 1200 300 583 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 583 - 3) (72 * 1200 * 300)) 140 12 = 42225865389))) := by
  intro check hcheck
  subst check
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau583TripleSegments129To152.Rows129to140.value, Conjectures.EmberEdisonNumberTheory.Landau583TripleSegments129To152.Rows141to152.value⟩
