import Conjectures.EmberEdisonNumberTheory.LixiangPrimeDistribution.AnalyticNumberTheory.PrimeDistribution.PerronZeroWindows
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.PrimeDistribution.ZeroHeightSummation

-- Adapted from lixiang90, AnalyticNumberTheory, Apache-2.0.
-- Revision ee0c5f6412e1e6b564f60fda355415ff90173ee3, CharacterReciprocalOrdinates.lean.
-- Changed module paths, namespaces, comments and spacing for Goldbach.

noncomputable section
open Finset Real LixiangAnalyticNumberTheory.DirichletLFunctions
namespace LixiangAnalyticNumberTheory.PrimeDistribution

theorem sum_characterZeroMultiplicity_div_one_add_abs_im {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {T : ℝ} (hT : 1 ≤ T) :
    (∑ z ∈ characterStripZeros χ T, (characterZeroMultiplicity χ z : ℝ)/(1+|z.im|)) ≤
      36*jensenUnitZeroDensityConst*log ((q : ℝ)*(2*T+5))*(1+log (T+1)) := by
  classical
  let S := characterStripZeros χ T
  let m (z : ℂ) : ℝ := characterZeroMultiplicity χ z
  let J := jensenUnitZeroDensityConst
  let L := log ((q : ℝ)*(2*T+5))
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq₀ := zero_lt_one.trans_le hq
  have hJ : 0 < J := jensenUnitZeroDensityConst_pos
  have hL : 0 ≤ L := log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith))
  have hcount (u : ℝ) (hu : 2 ≤ u) (hut : u ≤ 2*(T+1)) :
      (∑ z ∈ S with |z.im| ≤ u, m z) ≤ (6*J*L)*u+0*sqrt u := by
    have hsub : S.filter (fun z => |z.im| ≤ u) ⊆ characterStripZeros χ u := by
      intro z hz
      obtain ⟨hz,ht⟩ := mem_filter.mp hz
      obtain ⟨h₀,h₁,_,_,he⟩ := (mem_characterStripZeros _).mp hz
      exact (mem_characterStripZeros _).mpr ⟨h₀,h₁,(abs_le.mp ht).1,(abs_le.mp ht).2,he⟩
    apply (sum_le_sum_of_subset_of_nonneg (f := m) hsub (fun _ _ _ => Nat.cast_nonneg _)).trans
    rw [show (∑ z ∈ characterStripZeros χ u, m z) = (zeroCountL χ u : ℝ) from sum_characterZeroMultiplicity_eq_zeroCountL χ u]
    apply (zeroCountL_le_mul_log hχ (by linarith)).trans
    have hl : log ((q : ℝ)*(u+3)) ≤ L := log_le_log (mul_pos hq₀ (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith only [hut]) hq₀.le)
    have hh := mul_le_mul_of_nonneg_left hl (by positivity [show 0 < u+2 by linarith] : 0 ≤ 3*J*(u+2))
    change 3*J*(u+2)*_ ≤ _
    nlinarith only [hh,mul_le_mul_of_nonneg_right hu (mul_nonneg hJ.le hL)]
  have hv (z : ℂ) (hz : z ∈ S) : 0 ≤ |z.im| ∧ |z.im| ≤ T := by
    obtain ⟨_,_,hl,hu,_⟩ := (mem_characterStripZeros _).mp hz
    exact ⟨abs_nonneg _,abs_le.mpr ⟨hl,hu⟩⟩
  have hh := reciprocal_height_sum_le S (fun z : ℂ => |z.im|) m
    (by positivity : 0 ≤ 6*J*L) (le_refl (0 : ℝ)) hT hv (fun _ _ => Nat.cast_nonneg _) hcount
  exact hh.trans_eq (by dsimp only [J,L]; ring)

end LixiangAnalyticNumberTheory.PrimeDistribution
