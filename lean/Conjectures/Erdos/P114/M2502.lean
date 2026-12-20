import Conjectures.Erdos.P114.M0636
import Conjectures.Erdos.P114.M1399
import Conjectures.Erdos.P114.M0499
import Conjectures.Erdos.P114.M0762
import Conjectures.Erdos.P114.M2499
import Conjectures.Erdos.P114.M1380
import Conjectures.Erdos.P114.M1373
noncomputable section
open Polynomial Complex Metric Set
open scoped Topology BigOperators
namespace EHP
theorem quartic_curved_tail_bound (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p) (τ : ℝ)
    (hτ : 0 < τ) (hsmall : τ ≤ 1/72)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r| ≤ 1 ∧
      p.eval ζ = mobius ((τ:ℂ)*I) (r:ℂ)) :
    curvedTailRelativeChange p τ (5/2) ≤ (29/50:ℝ) := by
  have hn : 2 ≤ p.natDegree := by omega
  let _ : NeZero p.natDegree := ⟨by omega⟩
  have hunit (ζ : ℂ) (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖ ≤ 1 := by
    obtain ⟨r, hr, he⟩ := hcv ζ hζ
    rw [he]
    exact (norm_mobius_imaginary_real_le τ r).trans hr
  obtain ⟨g, hg0, hga, hg⟩ := exists_exterior_multiplier_on_unitDisk p hp (by omega) hunit
  have hgp (t : ℂ) (ht : t ∈ ball 0 1) :=
    (hg t ht).1
  obtain ⟨H, hH0, hH1, hHa, hH⟩ :=
    exists_exterior_jacobian_square_root p (by omega) g hg0 hga hgp
  have hHp (t : ℂ) (ht : t ∈ ball 0 1) := (hH t ht).1
  obtain ⟨hsl, hsu⟩ := quartic_curved_start_bounds τ hτ hsmall
  obtain ⟨hrow, hT⟩ := quartic_high_pair_rows (curvedRayStart τ (5/2)) hsl
  obtain ⟨hw, hwA⟩ := quartic_linear_square_bound (curvedRayStart τ (5/2)) hsl
  have henergy : mobiusUniversalBound p.natDegree/(2*Real.pi)-1 ≤ (Real.sqrt (7/8:ℝ))^2 := by
    rw [hd, Real.sq_sqrt (by norm_num : (0:ℝ)≤7/8)]
    exact quartic_universal_energy_bound
  have hmain := exterior_curved_tail_bound p hp hn hunit g H hg0 hga hgp hH0 hH1 hHa hHp
    τ (5/2) 3 (Real.sqrt (7/8:ℝ)) (8/5) hτ (by norm_num)
    (lt_of_lt_of_le (by norm_num : (1:ℝ)<625/256) hsl)
    (by linarith) (by norm_num) (Real.sqrt_nonneg _) (by norm_num) henergy
    (by simpa only [hd, Nat.cast_ofNat, show (4:ℝ)⁻¹ = 1/4 by norm_num] using hrow)
    (by simpa only [hd, Nat.cast_ofNat, show (4:ℝ)⁻¹ = 1/4 by norm_num] using hT)
    (by simpa only [hd, Nat.cast_ofNat, show (4:ℝ)⁻¹ = 1/4 by norm_num] using hw)
    (by simpa only [hd, Nat.cast_ofNat, show (4:ℝ)⁻¹ = 1/4 by norm_num] using hwA)
  have hcoef := quartic_exterior_sqrt_coefficient p hp hd hc g H hg0 hga hgp hH0 hHa hHp
  have hcoefbound := quartic_curvature_coefficient_bound p hp hd hc τ hτ.le hcv
  rw [hd, hcoef] at hmain
  norm_num only [Nat.cast_ofNat, show (4:ℝ)⁻¹ = 1/4 by norm_num,
    show (1/4:ℝ)/2 = 1/8 by norm_num, show 1-(1/4:ℝ) = 3/4 by norm_num,
    show 1+(1/4:ℝ) = 5/4 by norm_num] at hmain
  apply hmain.trans
  exact quartic_curved_error_endpoint τ _ _ _ hτ hsmall (le_max_left _ _)
    hcoefbound (realBetaIntegral_pos _ _ (by norm_num) (by norm_num)).le
    quartic_curved_beta_bound
    (le_trans (by norm_num : (0:ℝ)≤625/256) hsl) hsu
end EHP
