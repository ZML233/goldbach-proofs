import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Budget
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Cos
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Phase

noncomputable section
open MeasureTheory Filter V17 Finset
open scoped Classical
namespace SM4

def projected (K : ℕ) (x : X K) (u : ℝ) (z : ℂ) :=
  e (2*Real.pi*u)*H K x z

def crossings (K n : ℕ) (p : X K × ℝ) :=
  ∑ i ∈ range n, if (projected K p.1 p.2 (i / (4*n) : ℝ)).re *
    (projected K p.1 p.2 ((i+1) / (4*n) : ℝ)).re < 0 then (1:ℝ) else 0

def boxLaw (K : ℕ) := (μ K).prod U
def Xratio (K : ℕ) (x : X K) := S K x / ‖sumF K x‖
def Dratio (K : ℕ) (x : X K) := ‖D K x‖ / S K x
def Aratio (K : ℕ) (p : X K × ℝ) :=
  ‖sumF K p.1‖ / |(projected K p.1 p.2 0).re|

def Control (G : ℕ → Prop) : Prop := ∀ᶠ K in atTop, G K
def KernelGoal (K : ℕ) (C : ℝ) : Prop :=
  ∃ M : X K → ℝ, Integrable M (μ K) ∧ (∫ x, M x ∂μ K) ≤ C ∧
    ∀ x, 0 ≤ M x ∧ ∀ z : ℂ, ‖z‖ ≤ 1/2 →
      ‖H K x z - sumF K x‖ ≤ M x * ‖D K x‖
def RatioGoal (K : ℕ) (C : ℝ) : Prop :=
  (∀ x, 0 < S K x) ∧ (∀ᵐ x ∂μ K, sumF K x ≠ 0) ∧
    Integrable (fun x => lp (Xratio K x)^2) (μ K) ∧
    (∫ x, lp (Xratio K x)^2 ∂μ K) ≤ C
def TailGoal (K : ℕ) (C : ℝ) : Prop :=
  Measurable (Dratio K) ∧ Integrable (fun x => lp (Dratio K x)^2) (μ K) ∧
    (∫ x, lp (Dratio K x)^2 ∂μ K) ≤ C
def Divergence : Prop :=
  ∀ t : ℝ, 1 ≤ t → ∀ᶠ K in atTop,
    (μ K).real {x | Real.exp (-4*t) ≤ Dratio K x} ≤ 1/t^2

end SM4
end
