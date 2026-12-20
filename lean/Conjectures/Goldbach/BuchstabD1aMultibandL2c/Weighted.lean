import Conjectures.Goldbach.BuchstabD1aMultibandL2c.CurvePrice

/- A distribution statement at one reduced level. The marked
   divisor sum is already expanded as T. -/
noncomputable section
namespace L2cCurve
open Finset Filter WangSieve Dyadic2k.RI
open scoped Topology

abbrev Weight := ArithmeticFunction ℝ

def tail (N : ℕ) (η z θ : ℝ) (u : Bool) : Weight :=
  rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^θ⌋₊ u

def weighted (X : ℕ → Finset ℕ) (T : ℕ → ℕ → ℝ)
    (N : ℕ) (a t : Weight) : ℝ :=
  ∑ p ∈ X N, Real.log p * T N (N-p) * (divisorSum a (N-p) * divisorSum t (N-p))

def mainValue (P : ℕ → ℝ) (V : ℝ) (N : ℕ) (θ : ℝ) (a t : Weight) : ℝ :=
  V * (N:ℝ) * P N * oddTotientMass (smallLevel N) a * oddTotientMass ⌊(N:ℝ)^θ⌋₊ t

def Dist (X : ℕ → Finset ℕ) (T : ℕ → ℕ → ℝ) (P : ℕ → ℝ)
    (V z θ : ℝ) (u : Bool) : Prop :=
  ∀ η : ℝ, 0 < η → η < min z (1/10^10) → ∀ e : ℝ, 0 < e →
    ∀ᶠ N : ℕ in atTop, Even N → ∀ a : Weight, Seed η N a →
      |weighted X T N a (tail N η z θ u) - mainValue P V N θ a (tail N η z θ u)| ≤ e * base N

def sifted (X : ℕ → Finset ℕ) (T : ℕ → ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ X N, Real.log p * T N (N-p) * sieveSetIndicator (primeSet (7/100) N) (N-p)

def Ready (X : ℕ → Finset ℕ) (T : ℕ → ℕ → ℝ) (P : ℕ → ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, Even N →
    0 ≤ P N ∧ ∀ p ∈ X N, p < N ∧ 0 ≤ T N (N-p)

def Estimate (X : ℕ → Finset ℕ) (T : ℕ → ℕ → ℝ)
    (V p₀ g : ℝ) (u : Bool) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop, Even N →
    Along u (sifted X T N / base N) (changed u (V * p₀ * feeR g u) e)

def Transfer : Prop :=
  ∀ {X : ℕ → Finset ℕ} {T : ℕ → ℕ → ℝ} {P : ℕ → ℝ} {V p₀ g θ : ℝ} {u : Bool},
    ValidR g u → g < θ → 0 ≤ V → Tendsto P atTop (𝓝 p₀) → 0 ≤ p₀ →
    Ready X T P → Dist X T P V (cutR g) θ u →
    (u = false → Dist X T P V (6/1000) (25/1000) true) → Estimate X T V p₀ g u

end L2cCurve
end
