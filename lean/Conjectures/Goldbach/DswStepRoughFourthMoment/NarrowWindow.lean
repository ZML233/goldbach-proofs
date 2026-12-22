import Conjectures.Goldbach.DswStepRoughFourthMoment.CoreTransfer
import Conjectures.Goldbach.DswStepRoughFourthMoment.WindowRef

section
-- NarrowWindow
open Polynomial Finset
namespace Score5DSW
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
theorem actualWindow (ψ : K → ℂ)
    (ha : ∀ x y, ψ (x+y)=ψ x*ψ y) (hn : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x ≠ 1)
    (D x : Polynomial K) (hD : D ≠ 0) (hx : x ≠ 0) (hDx : IsCoprime D x)
    (L B : ℕ) (hL : 1≤L) (hLB : L≤B) (hdeg : x.natDegree=B+L-1) :
    ∑ r ∈ Finset.Icc L B, summed ψ D x r =
      ∑ i ∈ Finset.Icc 1 B, renorm D i * ∑ l ∈ Finset.Ico (L-i) (L+i),
        ∑ h ∈ Finset.range (l+1), undo D h * summed ψ D x (l-h) := by
  classical
  have hw := Score5Ref.DswCoprimeDivisorWindowInversion L B
    (fun i => ((divis x i).card : ℂ)) (renorm D) (undo D) hL hLB
    (fun k h => by
      have H := degreeComplement x hx k (by omega)
      rw [hdeg] at H
      exact congrArg (Nat.cast : ℕ → ℂ) H)
    (undo_convolution D)
  have hsum (r : ℕ) := normalizedRamanujan ψ ha hn hne D x hD hx hDx r
  dsimp only at hw
  simpa only [hsum,renorm] using hw

end
end Score5DSW
end
