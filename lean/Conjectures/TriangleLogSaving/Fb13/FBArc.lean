import Conjectures.TriangleLogSaving.Fb13.FBBase
import Conjectures.TriangleLogSaving.Pf17.MajorArcs
import Conjectures.TriangleLogSaving.Pf17.MinorArcs

noncomputable section
namespace FB
open scoped Classical
open Finset Filter
open Real (log)

def source (C : ℕ) := C^3 - 1
def usable (X C : ℕ) : Prop := PF.cut X ≤ C ∧ 2*C^2 ≤ X
def MA : Prop := ∀ K D : ℕ, ∀ᶠ X : ℕ in atTop, ∀ C : ℕ, usable X C →
   ∀ (α : ℝ), PF.major X K α → ∀ a b : ℕ, PF.span X a b →
    ‖PF.arcSum α (PF.num (source C)) a b‖ ≤ PF.save X D
def MI : Prop := ∀ D : ℕ, ∀ᶠ X : ℕ in atTop, ∀ C : ℕ, usable X C →
   ∀ (α : ℝ), PF.minor X (PF.minorK (D+5)) α → ∀ a b : ℕ, PF.span X a b →
    ‖PF.arcSum α (PF.num (source C)) a b‖ ≤ PF.save X D
def SmoothRough : Prop := ∀ D : ℕ, ∀ᶠ X : ℕ in atTop, ∀ C : ℕ, usable X C →
   ∀ (α : ℝ) (a b : ℕ), PF.span X a b →
    ‖PF.arcSum α (FB.rem C) a b‖ ≤ PF.save X D

theorem source_ge {X C : ℕ} (hu : usable X C) : X ≤ source C := by
  have hm : Nat.nthRoot 3 X < C := hu.1
  have hs : X < C^3 := lt_of_not_ge fun h => hm.not_ge ((Nat.le_nthRoot_iff (by decide)).mpr h)
  unfold source
  omega

theorem source_cut {C : ℕ} (hc : 1 ≤ C) : PF.cut (source C) = C := by
  have h1 : Nat.nthRoot 3 (source C) < C := by
    have hp : 0 < C^3 := pow_pos hc _
    apply lt_of_not_ge
    intro h
    have h2 := (Nat.le_nthRoot_iff (show 3 ≠ 0 by decide)).mp h
    unfold source at h2
    omega
  have h2 : C-1 ≤ Nat.nthRoot 3 (source C) := by
    apply (Nat.le_nthRoot_iff (by decide)).mpr
    have hp := Nat.pow_lt_pow_left (show C-1 < C by omega) (show 3 ≠ 0 by decide)
    unfold source
    omega
  unfold PF.cut
  omega

def residual (n C a b : ℕ) : ℝ :=
  ∑ x ∈ Ioc a b, FB.rem C x * primeInd (n-x)
def FixedResidue : Prop := ∀ D : ℕ, ∀ᶠ X : ℕ in atTop,
    ∀ C a b : ℕ, usable X C → PF.span X a b →
     (∑ n ∈ ev X, |residual n C a b|) ≤ (X:ℝ)^2 / (log X)^D
def InMean (u : ℕ → ℝ) : Prop := ∀ᶠ X : ℕ in atTop,
    (∑ n ∈ ev X, |u n|) ≤ (X:ℝ)^2 / (log X)^5

end FB
end
