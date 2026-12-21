import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Goals
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Grid
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Moment
noncomputable section
open MeasureTheory Filter V17 Finset
open scoped Classical
namespace SM4

def Sampling : Prop :=
  (∀ᶠ K in atTop, ∃ m, Fine K m) ∧
  (∀ {K m l : ℕ}, 2 ≤ K → Fine K m → 0 < l → 2*N l+1 ≤ m → ∀ x : X K,
    ∑ k ∈ modes l, ‖sample K m x (zetaPt l k)‖^2 ≤ 100*(S K x)^2) ∧
  (∀ {K m : ℕ}, 2 ≤ K → Fine K m → ∀ (x : X K) (a : ℝ), 1 ≤ a →
    ‖sample K m x (a:ℂ)‖ ≤ 10*S K x) ∧
  ∀ {K m : ℕ} {s : ℂ}, 2 ≤ K → Fine K m → 2 ≤ s.re →
    Integrable (fun x => ‖test K x s - sample K m x s‖^2) (μ K) ∧
      (∫ x, ‖test K x s - sample K m x s‖^2 ∂μ K) ≤ 10^7 * (1+‖s‖)^2 / h K

def TailLogEst : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ l : ℕ in atTop, ∀ᶠ K in atTop,
    (μ K).real {x | ∃ k ∈ modes l, (l:ℝ) < |tailLog K l x k|} ≤ δ

def TiltEst : Prop :=
  ∀ l : ℕ, ∀ᶠ K in atTop,
    (μ K).real {x | ∑ k ∈ modes l, ‖Rtilt K l x k‖^2 <
      Real.exp (-(l:ℝ))*(N l:ℝ)*centerMass K l} ≤ Real.exp (-(l:ℝ))

def RootEst : Prop :=
  ∀ᶠ l : ℕ in atTop, ∀ᶠ K in atTop,
    1/100 ≤ (μ K).real {x | rootSum K l x ≤ -10*(l:ℝ)}

def RootCover : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, ∀ L : ℕ, ∃ E : Finset ℕ,
    E.card = m ∧ (∀ l ∈ E, L ≤ l) ∧
    ∀ K, (∀ l ∈ E, 1/100 ≤ (μ K).real {x | rootSum K l x ≤ -10*(l:ℝ)}) →
      (μ K).real {x | ∀ l ∈ E, -10*(l:ℝ) < rootSum K l x} ≤ δ

def RootBessel : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ l : ℕ in atTop, ∀ᶠ K in atTop,
    (μ K).real {x | rootSum K l x ≤ -10*(l:ℝ) ∧ besselValue K l x < Real.exp (l:ℝ)} ≤ δ

def SampleBessel : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ l : ℕ in atTop, ∀ᶠ K in atTop,
    (μ K).real {x | 400*(S K x / ‖D K x‖)^2 + 4 < besselValue K l x} ≤ δ

def SmallRatio : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ K in atTop, ∀ u : ℝ, 0 ≤ u →
    (μ K).real {x | Real.exp u ≤ Dratio K x} ≤ C*Real.exp (-c*u)
end SM4
end
