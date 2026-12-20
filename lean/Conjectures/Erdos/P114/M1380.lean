import Conjectures.Erdos.P114.M1378
import Conjectures.Erdos.P114.M0101
noncomputable section
open Polynomial Complex Set Metric
namespace EHP
theorem quartic_curvature_coefficient_bound (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p) (τ : ℝ) (hτ : 0 ≤ τ)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r| ≤ 1 ∧
      p.eval ζ = mobius ((τ : ℂ) * I) (r : ℂ)) :
    max 0 (3 * p.coeff 0 / 8 - 7 * (p.coeff 2) ^ 2 / 128).im ≤
      3 / 32 + 3 * τ / 8 := by
  have hv (ζ : ℂ) (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖ ≤ 1 ∧ (p.eval ζ).im ≤ τ := by
    obtain ⟨r, hr, he⟩ := hcv ζ hζ
    rw [he]
    exact ⟨(norm_mobius_imaginary_real_le τ r).trans hr,
      mobius_imaginary_real_im_le τ r hτ hr⟩
  have hdiam : diam (criticalValues p) ≤ 2 := by
    apply diam_le_of_forall_dist_le (by norm_num)
    rintro v ⟨ζ, hζ, rfl⟩ w ⟨η, hη, rfl⟩
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [(hv ζ hζ).1, (hv η hη).1])
  have hA := quartic_quadratic_coefficient_diameter p hp hd hc
  have hA' : ‖p.coeff 2‖ ^ 2 ≤ 12 := by linarith
  obtain ⟨s, t, hroots, _hA, _hB⟩ := centered_quartic_critical_parameters p hp hd hc
  have hne : p.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hcrit (ζ : ℂ) (hζ : ζ ∈ ({s, t, -s - t} : Multiset ℂ)) : IsCriticalPoint p ζ :=
    (mem_roots hne).mp (by simpa only [hroots] using hζ)
  have hsum : ((p.derivative.roots.map p.eval).sum).im ≤ 3 * τ := by
    rw [hroots]
    simp
    linarith [(hv s (hcrit s (by simp))).2, (hv t (hcrit t (by simp))).2,
      (hv (-s - t) (hcrit (-s - t) (by simp))).2]
  have hid : 3 * p.coeff 0 / 8 - 7 * (p.coeff 2) ^ 2 / 128 =
      (p.derivative.roots.map p.eval).sum / 8 + (p.coeff 2) ^ 2 / 128 := by
    rw [quartic_sum_critical_values p hp hd hc]
    ring
  have herr : ((p.coeff 2) ^ 2 / 128).im ≤ (3 / 32 : ℝ) := by
    apply (Complex.im_le_norm _).trans
    rw [norm_div, norm_pow]
    norm_num only [norm_ofNat]
    linarith
  apply max_le (by positivity)
  rw [hid, add_im]
  have hdiv : ((p.derivative.roots.map p.eval).sum / 8).im =
      ((p.derivative.roots.map p.eval).sum).im / 8 := by
    simp
  rw [hdiv]
  linarith
end EHP
