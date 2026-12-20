import Conjectures.EmberEdisonNumberTheory.Landau575TailSegments1To160.Rows1to40
import Conjectures.EmberEdisonNumberTheory.Landau575TailSegments1To160.Rows41to80
import Conjectures.EmberEdisonNumberTheory.Landau575TailSegments1To160.Rows81to120
import Conjectures.EmberEdisonNumberTheory.Landau575TailSegments1To160.Rows121to160

theorem Conjectures.EmberEdisonNumberTheory.Landau575TailSegments1To160 : (∀ (check : Landau.RecursiveAlphaBounds → Nat → Nat → Nat → Nat), check = Landau.recursiveTailChunk →
  ((check (Landau.recursiveAlphaBounds 575 1200) 160 0 40 = 336254276036) ∧
  (check (Landau.recursiveAlphaBounds 575 1200) 160 40 40 = 105209937169) ∧
  (check (Landau.recursiveAlphaBounds 575 1200) 160 80 40 = 0) ∧
  (check (Landau.recursiveAlphaBounds 575 1200) 160 120 40 = 0))) := by
  intro check hcheck
  subst check
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau575TailSegments1To160.Rows1to40.value, Conjectures.EmberEdisonNumberTheory.Landau575TailSegments1To160.Rows41to80.value, Conjectures.EmberEdisonNumberTheory.Landau575TailSegments1To160.Rows81to120.value, Conjectures.EmberEdisonNumberTheory.Landau575TailSegments1To160.Rows121to160.value⟩
