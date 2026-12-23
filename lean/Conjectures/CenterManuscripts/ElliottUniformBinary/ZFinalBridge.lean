import Mathlib
import Conjectures.CenterManuscripts.ElliottUniformBinary.BridgeCore
import Conjectures.CenterManuscripts.ElliottUniformBinary.M_AllScalesEPSElliott__Community__MrtFullBridge
import Conjectures.CenterManuscripts.ElliottUniformBinary.M_AllScalesEPSElliott__Community__Oai007FullBridge
import Conjectures.CenterManuscripts.ElliottUniformBinary.M_AllScalesEPSElliott__Community__HarvestGlue
import Conjectures.Erdos.EpsModFiveTheta

namespace ElliottFinalBridge

theorem main_result :
    let ok := fun f : ℕ → ℂ => (∀ n, 0 < n → ‖f n‖ ≤ 1) ∧ ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m*n) = f m*f n
    let M := fun (f : ℕ → ℂ) (X : ℝ) => sInf {y : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ Real.log (2*X^2) ^ (1/125:ℝ) ∧ ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X^2 ∧ y = ∑ p ∈ (Finset.Icc 1 ⌊X/2⌋₊).filter Nat.Prime, (1 - (f p * star (χ (p : ZMod q) * (p:ℂ)^(Complex.I*t))).re) / p}
    let F := fun (f g : ℕ → ℂ) (X : ℝ) (h l : ℕ) (b : ℤ) => ‖∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => (l:ℤ) ∣ (n:ℤ)-b), f n * g (n+h)‖ / X
    ∃ A u C : ℝ, 1000 ≤ A ∧ 0 < u ∧ u ≤ 1/100 ∧ 0 < C ∧ let E := fun (f : ℕ → ℂ) (X y : ℝ) => Real.exp (-y*M f X/40) + Real.log X ^ (-y/A); ∀ X : ℝ, 3 ≤ X → ∀ f g : ℕ → ℂ, ok f → ok g → ∀ (h l : ℕ) (b : ℤ), 1 ≤ h → 1 ≤ l → let L := min (Real.log X ^ (1/A)) (Real.exp (M f X/40)); ((h:ℝ) ≤ L ^ (1/100:ℝ) → F f g X h l b ≤ C * E f X u ∧ ∀ σ : ℝ, 0 ≤ σ → σ ≤ u → (l:ℝ) ≤ L^σ → (l:ℝ) * F f g X h l b ≤ C * E f X (u-σ)) ∧ (l:ℝ) * F f g X h l b ≤ l * (C + h) * E f X (u/2) := by
  have hθ : AllScalesEPSElliott.ModFiveThetaInput :=
    AllScalesEPSElliott.Community.modFiveThetaInput_of_community Conjectures.Erdos.EpsModFiveTheta
  obtain ⟨A, hA, u, hu, C, hC, hule, rate⟩ :=
    AllScalesEPSElliott.stage2_unnormalized_rate hθ
      AllScalesEPSElliott.Community.proved_mrt_short_exp_input
      AllScalesEPSElliott.Community.proved_oai007_input
  exact ⟨A, u, C, hA, hu, hule, hC, master_proof hA hu hule hC rate⟩

end ElliottFinalBridge
