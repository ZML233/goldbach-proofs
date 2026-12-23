import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor052
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor035

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.ElementaryMean =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Stage2Elliott.ElementaryMean with local module paths and explicit expressions.

namespace AllScalesEPSElliott
open Finset Real
noncomputable section

theorem elementary_halberstam_richert_upper (hθ : ModFiveThetaInput) (hM : MertensInput) :
    ∃ C > (0:ℝ), ∀ X : ℝ, 2 ≤ X → ∀ g : ℕ → ℝ, g 1 = 1 →
    (∀ n, 0 < n → g n ∈ Set.Icc 0 1) →
    (∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → g (a*b) = g a*g b) →
    (1/X)*(∑ n ∈ Icc 1 ⌊X⌋₊, g n) ≤ C*exp (-(∑ p ∈ primesTo X, (1-g p)/p)) := by
  obtain ⟨A,hA,hlog⟩ := elementary_log_moment hθ
  obtain ⟨B,hB,hEuler⟩ := elementary_harmonic_moment hM
  refine ⟨(A+1)*B,by positivity,?_⟩
  intro X hX g hg1 hg hm
  have hXp : 0 < X := by linarith
  have hl : 0 < log X := log_pos (by linarith)
  let S := Icc 1 ⌊X⌋₊
  let Δ := ∑ p ∈ primesTo X, (1-g p)/p
  have h₁ := hlog g hg hm X (by linarith)
  change (∑ n ∈ S, g n*log n) ≤ A*X*(∑ n ∈ S, g n/n) at h₁
  have h₂ := hEuler g hg1 hg hm X hX
  change (∑ n ∈ S, g n / n) ≤ B*log X*exp (-Δ) at h₂
  have h₃ : (∑ n ∈ S, g n)*log X ≤
      (∑ n ∈ S, g n*log n) + X*(∑ n ∈ S, g n/n) := by
    rw [sum_mul,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro n hn
    have hnpos := (mem_Icc.mp hn).1
    have hnr : 0 < (n:ℝ) := by exact_mod_cast hnpos
    have ht := log_le_sub_one_of_pos (div_pos hXp hnr)
    rw [log_div hXp.ne' hnr.ne'] at ht
    have hineq : log X ≤ log n + X/n := by linarith only [ht]
    calc
      _ ≤ g n*(log n+X/n) := mul_le_mul_of_nonneg_left hineq (hg n hnpos).1
      _ = _ := by ring
  have h₄ : (∑ n ∈ S, g n)*log X ≤ ((A+1)*X)*(B*log X*exp (-Δ)) := by
    calc
      _ ≤ A*X*(∑ n ∈ S, g n/n) + X*(∑ n ∈ S, g n/n) := by linarith only [h₃,h₁]
      _ = ((A+1)*X)*(∑ n ∈ S, g n/n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)
  change (1/X)*(∑ n ∈ S, g n) ≤ (A+1)*B*exp (-Δ)
  rw [one_div,← div_eq_inv_mul,div_le_iff₀ hXp]
  apply le_of_mul_le_mul_right _ hl
  calc
    _ ≤ _ := h₄
    _ = _ := by ring

end
end AllScalesEPSElliott

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.CaseOne =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Stage2Elliott.CaseOne with local module paths and explicit expressions.

namespace AllScalesEPSElliott
open Real Finset
noncomputable section

theorem case1_large_defect_unnormalized (hθ : ModFiveThetaInput) (hM : MertensInput) :
    ∃ C > (0:ℝ), ∀ (X L lam : ℝ), 2 ≤ X → 0 < L →
    ∀ (f₁ f₂ : ℕ → ℂ), IsOneBoundedMultiplicative f₁ → IsOneBoundedMultiplicative f₂ →
    lam * log L ≤ max (amplitudeDefect f₁ X) (amplitudeDefect f₂ X) →
    ∀ (h l : ℕ) (b : ℤ), (1/X) * ‖elliottProgressionSum f₁ f₂ X h l b‖ ≤
      C*L^(-lam) + h/X := by
  obtain ⟨C,hC,hMean⟩ := elementary_halberstam_richert_upper hθ hM
  refine ⟨C,hC,?_⟩
  intro X L lam hX hL f₁ f₂ h₁ h₂ hdef h l b
  have hx : 0 < X := by linarith
  have hsingle (f : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f)
      (hδ : lam * log L ≤ amplitudeDefect f X) :
      (1/X)*(∑ n ∈ Icc 1 ⌊X⌋₊, ‖f n‖) ≤ C*L^(-lam) := by
    have he := hMean X hX (fun n => ‖f n‖) (by simp [hf.1])
      (fun n hn => ⟨norm_nonneg _,hf.2.1 _ hn⟩)
      (fun a b ha hb hc => by rw [hf.2.2 _ _ ha hb hc,norm_mul])
    refine he.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [rpow_def_of_pos hL,exp_le_exp]
    change -amplitudeDefect f X ≤ _
    linarith only [hδ]
  have hbnd := elliottProgressionSum_norm_bounds h₁ h₂ X h l b
  rcases le_max_iff.mp hdef with hd | hd
  · have hu := (mul_le_mul_of_nonneg_left hbnd.1 (by positivity : 0 ≤ 1/X)).trans (hsingle _ h₁ hd)
    exact hu.trans (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hx.le))
  · have hu := mul_le_mul_of_nonneg_left hbnd.2 (by positivity : 0 ≤ 1/X)
    rw [mul_add] at hu
    exact hu.trans (add_le_add (hsingle _ h₂ hd) (by rw [one_div,inv_mul_eq_div]))

theorem case1_large_defect_normalized (hθ : ModFiveThetaInput) (hM : MertensInput) :
    ∃ C > (0:ℝ), ∀ (X L lam ε β : ℝ), 2 ≤ X → 1 ≤ L → L ≤ X →
    lam + 1/100 ≤ 1 → ε + β ≤ lam →
    ∀ (f₁ f₂ : ℕ → ℂ), IsOneBoundedMultiplicative f₁ → IsOneBoundedMultiplicative f₂ →
    lam * log L ≤ max (amplitudeDefect f₁ X) (amplitudeDefect f₂ X) →
    ∀ (h l : ℕ) (b : ℤ), (h:ℝ) ≤ L^(1/100:ℝ) → (l:ℝ) ≤ L^ε →
    (l/X)*‖elliottProgressionSum f₁ f₂ X h l b‖ ≤ C*L^(-β) := by
  obtain ⟨C,hC,he⟩ := case1_large_defect_unnormalized hθ hM
  refine ⟨C+1,by positivity,?_⟩
  intro X L lam ε β hX hL hLX hlam hβε f₁ f₂ h₁ h₂ hd h l b hh hl
  have hx : 0 < X := by linarith
  have hLp : 0 < L := by linarith
  have hshift : (h:ℝ)/X ≤ L^(-lam) := by
    rw [rpow_neg hLp.le,← one_div,div_le_div_iff₀ hx (rpow_pos_of_pos hLp _),one_mul]
    calc
      _ ≤ L^(1/100:ℝ)*L^lam := mul_le_mul_of_nonneg_right hh (rpow_nonneg hLp.le _)
      _ = L^(lam+1/100) := by rw [rpow_add hLp,mul_comm]
      _ ≤ L^((1:ℝ)) := rpow_le_rpow_of_exponent_le hL hlam
      _ ≤ X := by simpa using hLX
  have hu := he X L lam hX hLp f₁ f₂ h₁ h₂ hd h l b
  calc
    _ = (l:ℝ)*((1/X)*‖elliottProgressionSum f₁ f₂ X h l b‖) := by ring
    _ ≤ L^ε*((C+1)*L^(-lam)) := by
      apply mul_le_mul hl _ (by positivity) (rpow_nonneg hLp.le _)
      linarith only [hu,hshift]
    _ = (C+1)*L^(ε-lam) := by rw [sub_eq_add_neg,rpow_add hLp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hL (by linarith)) (by positivity)

end
end AllScalesEPSElliott
