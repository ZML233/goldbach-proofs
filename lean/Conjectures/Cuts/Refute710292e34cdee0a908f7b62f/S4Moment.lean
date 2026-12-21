import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Tilt
noncomputable section
open MeasureTheory Filter Finset V17
open scoped Classical
namespace SM4
def ZetaEst : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (K : ℕ), 2 ≤ K → ∀ w : ℂ,
    2 ≤ w.re → ‖w‖ ≤ c * h K →
    |(∑ p ∈ Nat.primesLE K, (Complex.exp (-w * (y K p : ℂ))).re / (p : ℝ)) -
      (Real.log (h K) - Real.log ‖w‖)| ≤ C
def SingleEst : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ), 0 ≤ r → r ≤ 3/4 → ∀ a b : ℂ, ‖a‖ ≤ r → ‖b‖ ≤ r →
    (∫ u in Set.Icc (0:ℝ) 1, ‖(1-e (2*Real.pi*u)*a)/(1-e (2*Real.pi*u)*b)‖) ≤
      Real.exp (‖a-b‖^2 / 4 + C*r^3)
def distSq (K : ℕ) (z : ℂ) :=
  ∑ p ∈ Nat.primesLE K, ‖fac K p z - fac K p 1‖^2
def DistEst : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ K in atTop, ∀ z : ℂ,
    1 ≤ z.re → ‖z‖ ≤ c * h K → distSq K z ≤ C + 2*Real.log (1+‖z‖)
def ProductEst : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ K in atTop,
    (∫ x, ‖(D K x)⁻¹‖ ∂μ K) ≤ C*(h K)^(1/4:ℝ) ∧
    ∀ z : ℂ, 1 ≤ z.re →
      (∫ x, ‖prodL K x z / D K x‖ ∂μ K) ≤ C*Real.exp (distSq K z / 4) ∧
      (∫ x, ‖D K x / prodL K x z‖ ∂μ K) ≤ C*Real.exp (distSq K z / 4)
def KernelWeight (K : ℕ) (x : X K) (u : ℝ) :=
  ‖prodL K x (1+Complex.I*u) / D K x‖ / (1+u^2)
def KernelInt (K : ℕ) (x : X K) := ∫ u : ℝ, KernelWeight K x u
def LineEst : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ K in atTop, Integrable (KernelInt K) (μ K) ∧
    (∫ x, KernelInt K x ∂μ K) ≤ C
def TestEst : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ K in atTop, ∀ s : ℂ, 2 ≤ s.re →
    Integrable (fun x => ‖(s * test K x s - prodL K x s) / D K x‖) (μ K) ∧
    (∫ x, ‖(s * test K x s - prodL K x s) / D K x‖ ∂μ K) ≤
      C * (1+‖s‖)^2 * Real.exp (-s.re/4)
def BandEst : Prop :=
  ∀ᶠ l : ℕ in atTop, ∀ᶠ K in atTop,
    (l:ℝ)^4/2 ≤ ∑ p ∈ band K l, (q K l p)^2 ∧
    centerMass K l ≤ Real.exp (l:ℝ) * (N l:ℝ) ∧
    ∀ k ∈ modes l, cosCost K l k ≤ Real.log (A l / ‖zetaPt l k‖) + l
end SM4
end
