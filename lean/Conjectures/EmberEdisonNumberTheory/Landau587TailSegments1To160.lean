import Conjectures.EmberEdisonNumberTheory.Landau587TailSegments1To160.Rows1to40
import Conjectures.EmberEdisonNumberTheory.Landau587TailSegments1To160.Rows41to80
import Conjectures.EmberEdisonNumberTheory.Landau587TailSegments1To160.Rows81to120
import Conjectures.EmberEdisonNumberTheory.Landau587TailSegments1To160.Rows121to160

theorem Conjectures.EmberEdisonNumberTheory.Landau587TailSegments1To160 : ((Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 587 1200) 160 0 40 = 342412682023) ∧
  (Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 587 1200) 160 40 40 = 102445323283) ∧
  (Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 587 1200) 160 80 40 = 0) ∧
  (Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 587 1200) 160 120 40 = 0)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau587TailSegments1To160.Rows1to40.value, Conjectures.EmberEdisonNumberTheory.Landau587TailSegments1To160.Rows41to80.value, Conjectures.EmberEdisonNumberTheory.Landau587TailSegments1To160.Rows81to120.value, Conjectures.EmberEdisonNumberTheory.Landau587TailSegments1To160.Rows121to160.value⟩
