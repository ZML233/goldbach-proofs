import Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments129To152.Rows129to140
import Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments129To152.Rows141to152

theorem Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments129To152 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 588 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 588 - 3) (72 * 1200 * 300)) 128 12 = 41782916689) ∧
  (check 1200 300 588 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 588 - 3) (72 * 1200 * 300)) 140 12 = 43815620093))) := by
  intro check hcheck
  subst check
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments129To152.Rows129to140.value, Conjectures.EmberEdisonNumberTheory.Landau588TripleSegments129To152.Rows141to152.value⟩
