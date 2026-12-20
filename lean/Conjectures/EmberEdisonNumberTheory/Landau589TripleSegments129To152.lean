import Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments129To152.Rows129to140
import Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments129To152.Rows141to152

theorem Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments129To152 : (∀ (check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat), check = Landau.weightedTripleChunk →
  ((check 1200 300 589 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 589 - 3) (72 * 1200 * 300)) 128 12 = 42079538832) ∧
  (check 1200 300 589 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 589 - 3) (72 * 1200 * 300)) 140 12 = 44138901560))) := by
  intro check hcheck
  subst check
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments129To152.Rows129to140.value, Conjectures.EmberEdisonNumberTheory.Landau589TripleSegments129To152.Rows141to152.value⟩
