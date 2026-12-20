import Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments129To152.Rows129to140
import Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments129To152.Rows141to152

theorem Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments129To152 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 581 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 581 - 3) (72 * 1200 * 300)) 128 12 = 39753343692) ∧
  (check 1200 300 581 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 581 - 3) (72 * 1200 * 300)) 140 12 = 41602533565))) := by
  intro check hcheck
  subst check
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments129To152.Rows129to140.value, Conjectures.EmberEdisonNumberTheory.Landau581TripleSegments129To152.Rows141to152.value⟩
