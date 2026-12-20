import Conjectures.Goldbach.BuchstabD1aMultibandL2c.RealRows
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.RosserEight
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MainTerm

noncomputable section
namespace L2cCurve
open Finset Filter WangSieve Dyadic2k.RI
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem amp_positive : 0 < suzukiLowerSieveAmplitude := by
  rw [rosserSieveAmplitude_eq]
  positivity

theorem plus_low (s : ℝ) (hs : 1 < s) (hu : s ≤ 3) :
    s * (1 + suzukiProposition118SourceTPlus s) = suzukiLowerSieveAmplitude := by
  have h := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub
    jr1965Section13HatSourceContract hs hu
  linarith only [h]

theorem density_eq (z : ℝ) :
    densityLimit z = 4 / (suzukiLowerSieveAmplitude * z) := by
  rw [densityLimit,rosserSieveAmplitude_eq,Real.exp_neg]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def actual : Engine where
  band := WangSieve.band
  proper := fun P => ∀ p ∈ P, p.Prime ∧ 2 < p
  density := rosserDensityProduct
  limit := densityLimit
  factor := fun u s => if u then suzukiContinuousUpperFactor s else suzukiContinuousLowerFactor s
  main := fun D P u => oddTotientMass D (rosserArithmeticWeight P D u)
  proper_band := fun _ _ _ _ hp => band_gt hp
  density_nonneg := density_band_nonneg
  limit_pos := by intro z hz; unfold densityLimit; positivity
  law := by
    intro u s hs hu e he
    cases u
    · exact rosser_lower_density hs he
    · exact rosser_upper_density8 (by linarith) hu he
  cutoff := fun ha hs hgap => band_cut ha hs hgap
  tendsto := fun ha => floor_power_tendsto ha
  prices := by
    intro n u hv
    rw [density_eq]
    cases u
    · exact table_low suzuki_delay amp_positive hv
    · exact table_high suzuki_delay amp_positive plus_low hv

def raw (N : ℕ) (η θ : ℝ) (n : ℕ) (u : Bool) :=
  oddTotientMass ⌊(N:ℝ)^θ⌋₊ (rosserArithmeticWeight (band η (cut n) N) ⌊(N:ℝ)^θ⌋₊ u)

theorem rows_eventually {δ e : ℝ} (hd : 0 < δ) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ n u, Valid n u → ∀ η θ : ℝ, gap n + δ ≤ θ →
      Along u (densityLimit (cut n) * raw N η θ n u)
        (changed u (fee n u) e * rosserDensityProduct (band η (cut n) N)) :=
  actual.rows hd he

def feeR (g : ℝ) (u : Bool) :=
  realFee g suzukiLowerSieveAmplitude suzukiProposition118SourceTMinus
    suzukiProposition118SourceTPlus u

def rawR (N : ℕ) (η θ g : ℝ) (u : Bool) :=
  oddTotientMass ⌊(N:ℝ)^θ⌋₊ (rosserArithmeticWeight (band η (cutR g) N) ⌊(N:ℝ)^θ⌋₊ u)

theorem feeR_nonneg {g : ℝ} {u : Bool} (hv : ValidR g u) : 0 ≤ feeR g u :=
  realFee_nonneg suzuki_delay amp_positive hv

theorem rowR_eventually {δ e g : ℝ} {u : Bool} (hd : 0 < δ) (he : 0 < e)
    (hv : ValidR g u) :
    ∀ᶠ N : ℕ in atTop, ∀ η θ : ℝ, g + δ ≤ θ →
      Along u (densityLimit (cutR g) * rawR N η θ g u)
        (changed u (feeR g u) e * rosserDensityProduct (band η (cutR g) N)) :=
  actual.rowR (tm := suzukiProposition118SourceTMinus) hd he density_eq
    (fun u _ => by cases u <;> rfl) amp_positive plus_low hv

theorem root_price :
    (16041645:ℝ)/1000000 <
      densityLimit (7/100) * suzukiContinuousLowerFactor (57/8) := by
  rw [density_eq]
  exact root_cost suzuki_delay amp_positive

end L2cCurve
end
