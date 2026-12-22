import Conjectures.Goldbach.RoughHybridResidueEnergyOfCenteredInversePhases.Main
import Conjectures.Goldbach.RoughHybridResidueEnergyOfCenteredInversePhases.Row
import Conjectures.Goldbach.RoughHybridResidueEnergyOfCenteredInversePhases.Geo
import Conjectures.Goldbach.RoughHybridResidueEnergyOfCenteredInversePhases.Large
import Conjectures.Goldbach.RoughHybridResidueEnergyOfCenteredInversePhases.Norm

open Finset

-- Uses jinyouzhi's affine reduction and zhilizeng6648's completion bounds.
-- Developed with GPT-6.3 Astra (kernel and row estimates) and GPT-6.2 Sol
-- (geometric sums and the large-modulus case) in Codex.
theorem Conjectures.Goldbach.RoughHybridResidueEnergyOfCenteredInversePhases : (by
  classical
  exact
    ∀ (q k t L : ℕ) [NeZero q] (A b : ℤ) (w : ℕ → ℂ),
    2 ≤ q → k.Coprime q → 0 < t → t.Coprime q → L ≤ q →
    let E := fun z : ℤ =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) / (q : ℂ))
    let C := (∑ x : (ZMod q)ˣ, E (A * ((x : ZMod q).val : ℤ))) / (q : ℂ)
    let V := ‖w 0‖ + ∑ i ∈ Finset.range (L-1), ‖w (i+1) - w i‖
    let F := fun j : ℕ =>
      let z : ZMod q := (k : ZMod q) * (j : ZMod q) + (b : ZMod q)
      if IsUnit z then E (A * (z⁻¹.val : ℤ)) else 0
    (∑ r ∈ Finset.range t, ‖∑ j ∈ (Finset.range L).filter (fun j => j % t = r),
      w j * (F j - C)‖^2) ≤
      64 * ((q.divisors.card : ℝ)^4) * q * (1 + Real.log q)^2 * V^2) := by
  intro q k t L _ A b w hq hk ht hc hL E C V F
  let f := fun j => Phi.F q k A b j - Phi.C q A
  change Hybrid.energy t L (fun j => w j * f j) ≤
    64 * ((q.divisors.card:ℝ)^4) * q * (1+Real.log q)^2 * Hybrid.V L w^2
  rcases le_or_gt t q with h|h
  · obtain ⟨d,u,hf⟩ := Hybrid.expand q k A b hk
    exact Hybrid.main Hybrid.geo Hybrid.row q t L hq ht hc h hL w f d u hf
  · exact Hybrid.large q t L hq h hL w f (Hybrid.f_bound q k A b hk)
