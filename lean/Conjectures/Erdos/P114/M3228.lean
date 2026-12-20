import Conjectures.Erdos.P114.M0710
import Conjectures.Erdos.P114.M0648
import Conjectures.Erdos.P114.M0663
noncomputable section
open Polynomial Metric
namespace EHP
private theorem six_seven_energy (n : ℕ) (hn : 6 ≤ n) (hn' : n ≤ 7) :
    mobiusUniversalBound n/(2*Real.pi)-1 ≤ (7/5:ℝ)^2 := by
  rcases (show n=6 ∨ n=7 by omega) with rfl | rfl
  · exact sextic_universal_bounds.1.trans (by norm_num)
  · exact septic_universal_bounds.1.trans (by norm_num)
private theorem six_seven_curved_tail (n : ℕ) (hn : 6 ≤ n) (hn' : n ≤ 7)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖≤1)
    (τ : ℝ) (hτ : 0<τ) (ht : τ≤1/1200) : curvedTailRelativeChange p τ 3 ≤ 17/50 := by
  have hnR : (n:ℝ) ≤ 7 := by exact_mod_cast hn'
  obtain ⟨hx,hx'⟩ := large_reciprocal_degree_bounds n hn
  obtain ⟨hs,hs'⟩ := octic_curved_start_bounds τ hτ (by linarith only [ht])
  have hb : realBetaIntegral ((n:ℝ)⁻¹/2) (1/2) ≤ 16 := by
    have hb := short_arc_beta_bound ((n:ℝ)⁻¹/2) (by positivity)
    rw [show 1 / ((n:ℝ)⁻¹/2) = 2*(n:ℝ) by field_simp] at hb
    linarith only [hb,hnR,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hpow : τ^(1-(n:ℝ)⁻¹) ≤ 1/360 := by
    apply (Real.rpow_le_rpow_of_exponent_ge hτ (by linarith only [ht])
      (show 5/6 ≤ 1-(n:ℝ)⁻¹ by linarith only [hx'])).trans
    apply (Real.rpow_le_rpow hτ.le ht (by norm_num : (0:ℝ)≤5/6)).trans
    apply le_of_pow_le_pow_left₀ (n:=6) (by decide) (by norm_num)
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by norm_num : (0:ℝ)≤1/1200)]
    norm_num [Real.rpow_natCast]
  have hs0 : 0≤curvedRayStart τ 3 := by linarith only [hs]
  have hfirst := mul_le_mul hb hpow (Real.rpow_nonneg hτ.le _) (by norm_num)
  have hsecond := mul_le_mul ht (large_curved_start_power _ _ hs0 hs' hx.le hx')
    (Real.rpow_nonneg hs0 _) (by norm_num)
  have hm := small_degree_curved_tail_of_energy n (by omega) (by omega)
    p hp hd hu τ (7/5) hτ (by linarith only [ht]) hs (by norm_num) (six_seven_energy n hn hn')
  linarith only [hm,hfirst,hsecond]
theorem six_seven_short_arc_from_line (n : ℕ) (hn : 6≤n) (hn' : n≤7)
    (L : ℝ) (hL : 73/100≤L) (hline : CollinearLineBound n L)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) (hs : diam (criticalValues p)/2≤1/601) :
    length p < length (model n) := by
  apply short_arc_strict_of_chord_family n (by omega) (1/601) (by norm_num) _ p hp hd hc hu hpos hs
  intro τ hτ hsmall hchord
  have hsq := pow_le_pow_left₀ hτ.le hsmall 2
  have hch := (div_le_iff₀ (by positivity : 0<1+τ^2)).mp hchord
  have ht : τ≤1/1200 := by linarith only [hsq,hch]
  have ht' : τ≤1/1000 := by linarith only [ht]
  have hnlo : (6:ℝ)≤n := by exact_mod_cast hn
  have hnhi : (n:ℝ)≤7 := by exact_mod_cast hn'
  have hf : 41*(n:ℝ)+(3*(n:ℝ)^2+4*(n:ℝ)) ≤ 462 := by
    linarith only [hnhi,pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) n) hnhi 2]
  apply short_arc_family_of_three_bounds n (by omega) τ L (41*(n:ℝ)*τ)
    ((3*(n:ℝ)^2+4*(n:ℝ))*τ) (17/50) hτ (by linarith only [ht])
    (by linarith only [(octic_curved_start_bounds τ hτ (by linarith only [ht])).1])
    hline _ (large_bounded_interval_error n hn τ hτ.le ht') _
    (fun q hq hdeg hunit => six_seven_curved_tail n hn hn' q hq hdeg hunit τ hτ ht)
  · linarith only [mul_le_mul_of_nonneg_right hf hτ.le,ht,hL]
  · exact short_arc_straight_error n hn τ _ hτ.le ht' (mobius_energy_bounds n (by omega)).1
      (by linarith only [six_seven_energy n hn hn',hnlo])
end EHP
