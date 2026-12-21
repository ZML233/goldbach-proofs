import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.A17Fit
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical
namespace V17

def tol : ℝ := 1/1000000000
def loss (K : ℕ) (ε : ℝ) := (200 * (M K ε : ℝ)^2) / (P K * h K)
def noiseRate (K : ℕ) := ((Real.log (h K))^8)⁻¹
def cellScale (K : ℕ) := (Real.log (h K))^2
def inZone (K : ℕ) (b : ℝ) := t K - 100 ≤ b ∧ b ≤ t K + K / 4
def loc (K j : ℕ) := a K (center K j)
def MidGoal (K : ℕ) (η : ℝ) : Prop :=
  ∀ H : ℝ, 1 ≤ H → H ≤ h K → ∀ b : ℝ,
    ∃ E : Set (X K), MeasurableSet E ∧ (μ K).real E ≤ ((Real.log (h K))^10)⁻¹ ∧
    ∀ x ∉ E, ∀ w : ℂ, ‖w‖ ≤ 6 →
      ‖pureSum K (headSet K H) x ((b:ℂ) + w / (h K:ℂ))‖ ≤ h K ^ η
def WaveGoal (G : ℂ → ℂ) (K : ℕ) (ε : ℝ) (j : ℕ) (r : ℤ) : Prop :=
  ∀ y ∈ bandEvent K ε (center K j), ∀ s : Finset ℂ, covers G K (draw K ε y) s →
  near G K (draw K ε y) (loc K j r) (bandValue K ε (center K j) r y) tol →
  ‖wave G K j (draw K ε y) s (loc K j r) -
    ideal G K (center K j) (bandValue K ε (center K j) r y)‖ ≤ 1/100000
def NearGoal (G : ℂ → ℂ) (K : ℕ) (ε : ℝ) (j : ℕ) (r : ℤ) : Prop :=
  ∃ E : Set (Ω K), MeasurableSet E ∧ (law K).real E ≤ noiseRate K ∧
  ∀ y ∈ bandEvent K ε (center K j), y ∉ E →
    near G K (draw K ε y) (loc K j r) (bandValue K ε (center K j) r y) tol
def CountGoal (G : ℂ → ℂ) (K : ℕ) (ε b : ℝ) : Prop :=
  ∃ J : Ω K → ℝ, Measurable J ∧ (∀ y, 1 ≤ J y) ∧
    Integrable (fun y => J y ^ 2) (law K) ∧
    (∫ y, J y ^ 2 ∂law K) ≤ (cellScale K)^2 ∧
    ∀ᵐ y ∂law K, ∀ s : Finset ℂ, covers G K (draw K ε y) s →
      countZ G K (draw K ε y) s b ≤ J y
def WholeGoal (G : ℂ → ℂ) (K : ℕ) (ε C b : ℝ) : Prop :=
  ∀ w : ℂ, ‖w‖ ≤ 7 →
    let z := (b:ℂ) + w / (h K:ℂ)
    Integrable (fun y => ‖F G K (draw K ε y) z‖ ^ 2) (law K) ∧
    (∫ y, ‖F G K (draw K ε y) z‖ ^ 2 ∂law K) ≤ C * h K
def SumGoal (K : ℕ) (ε : ℝ) (j : ℕ) (r : ℤ) : Prop :=
  ∃ E : Set (Ω K), MeasurableSet E ∧ (law K).real E ≤ noiseRate K ∧
    ∀ y ∉ E, ∀ w : ℂ, ‖w‖ ≤ 6 →
      ‖positiveSum K (Icc 1 K) (draw K ε y) ((loc K j r:ℂ) + w / (h K:ℂ)) -
        bandValue K ε (center K j) r y‖ ≤ 10 * R K ε
end V17
end
