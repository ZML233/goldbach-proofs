import Conjectures.TriangleLogSaving.Fb03.CutBase

noncomputable section
namespace Rect
open scoped Classical BigOperators
open Finset

variable {X : ℕ}
def mask (X : ℕ) (a : ℤ) (i : ℕ) : ℝ :=
  if 0 ≤ (i:ℤ)-a ∧ (i:ℤ)-a < Y X then 1 else 0
def slice (f : Z X → ℝ) (a b : ℤ) : ℝ :=
  𝔼 z : Z X, 𝔼 i ∈ range (Y X), 𝔼 j ∈ range (Y X),
    mask X a i * mask X b j * (f z * f (z + (a:Z X)*j) * f (z + (b:Z X)*i) *
      f (z + (a:Z X)*j + (b:Z X)*i - (a:Z X)*b))
def shifted (f : Z X → ℝ) (a b : ℤ) : ℝ :=
  𝔼 i ∈ range (Y X), 𝔼 u ∈ range (Y X), 𝔼 j ∈ range (Y X), 𝔼 v ∈ range (Y X),
    box f ((a:Z X)*((j:Z X)-v)) ((b:Z X)*((i:Z X)-u))
def diff (f : Z X → ℝ) (s z : Z X) := f z * f (z+s)
def Spectral (X : ℕ) : Prop :=
  (∀ f : Z X → ℝ, (∑ k, ‖tf f k‖^2) = 𝔼 z, (f z)^2) ∧
  (∀ h f : Z X → ℝ,
    (𝔼 s, h s * (𝔼 z, f z * f (z+s))) = ∑ k, (tf h k).re * ‖tf f k‖^2) ∧
  (∀ (f : Z X → ℝ) (k : Z X) (S : ℝ), (∀ j, ‖tf f j‖ ≤ S) →
    (𝔼 s, ‖tf (diff f s) k‖^2) ≤ S^2 * (𝔼 z, (f z)^2)) ∧
  (∀ (f : Z X → ℝ) (s k : Z X), ‖tf (diff f s) k‖ ≤ 𝔼 z, (f z)^2)

end Rect
end
