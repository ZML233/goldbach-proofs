import Conjectures.Goldbach.DswStepRoughFourthMoment.FrozenZeroUniform
import Conjectures.Goldbach.DswStepRoughFourthMoment.ZeroDomains

section
-- ZeroToWeakPass
open Finset Polynomial Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem exact_split_zero_bound (κ δ : ℝ) (hκ : 0<κ) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (a H r : ℕ), H≤a → a≤n → ∀ ds : Multiset ℕ,
    (∀ d∈ds, κ*(n:ℝ)<(d:ℝ)) →
    ∀ (ψ : K→ℂ) (_hn : ∀ z, ‖ψ z‖=1) (f : K[X]→ℂ) (b : K→ℂ),
    (∀ p, ‖f p‖≤1) → (∀ s, ‖b s‖≤1) →
    let q : ℝ := Fintype.card K
    ‖∑ x ∈ passZeroSet K a H ds, wt4 (wtA f b H ds) x*kernel ψ r (prodD x) (num4 x)‖ /
       q^(4*(a+H)+r) ≤ q^(δ*n+(r:ℝ)-2*((a:ℝ)+H)) := by
  filter_upwards [actual_zero_uniform (K:=K) κ δ hκ hδ] with n h
  intro a H r hha han ds hd ψ hn f b hf hb
  rw [zero_domains]
  simpa only [pow_zero,mul_one,Nat.add_zero] using h a H r 0 hha han ds hd ψ hn f b hf hb
end DSWWeak
end
end
