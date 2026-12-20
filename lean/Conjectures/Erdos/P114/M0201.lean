import Conjectures.Erdos.P114.M0192
import Conjectures.Erdos.P114.M0104
noncomputable section
open Polynomial Complex Set Metric
open scoped Topology
namespace EHP
theorem criticalPoint_scaleRoots_iff (p : ℂ[X]) (t y : ℂ) (ht : t ≠ 0) :
    IsCriticalPoint (p.scaleRoots t) y ↔ IsCriticalPoint p (y/t) := by
  have he : t*(y/t) = y := by field_simp
  have H := scaleRoots_derivative_eval_mul p t (y/t)
  rw [he] at H
  constructor
  · intro h
    change (p.scaleRoots t).derivative.eval y = 0 at h
    rw [h, zero_mul] at H
    exact (mul_eq_zero.mp H.symm).resolve_left (pow_ne_zero _ ht)
  · intro h
    change p.derivative.eval (y/t) = 0 at h
    rw [h, mul_zero] at H
    exact (mul_eq_zero.mp H).resolve_right ht
theorem criticalValues_scaleRoots_bound (p : ℂ[X]) (t : ℂ) (ht : t ≠ 0) (M : ℝ)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ M) :
    ∀ ζ, IsCriticalPoint (p.scaleRoots t) ζ →
      ‖(p.scaleRoots t).eval ζ‖ ≤ ‖t‖^p.natDegree*M := by
  intro ζ hζ
  have hc := hcv (ζ/t) ((criticalPoint_scaleRoots_iff p t ζ ht).mp hζ)
  have he : t*(ζ/t) = ζ := by field_simp
  have hv := scaleRoots_eval_mul p (ζ/t) t
  rw [he] at hv
  rw [hv, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left hc (by positivity)
theorem centered_scaleRoots (p : ℂ[X]) (hp : IsCentered p) (t : ℂ) :
    IsCentered (p.scaleRoots t) := by
  change p.coeff (p.natDegree-1) = 0 at hp
  simp only [IsCentered, natDegree_scaleRoots, coeff_scaleRoots, hp, zero_mul]
theorem scaleRoots_family_coefficients_analytic (n : ℕ) (F : ℂ → ℂ[X]) (t : ℂ)
    (U : Set ℂ) (hU : IsOpen U)
    (hdeg : ∀ β ∈ U, (F β).natDegree = n)
    (ha : ∀ j, AnalyticOnNhd ℂ (fun β => (F β).coeff j) U) :
    ∀ j, AnalyticOnNhd ℂ (fun β => ((F β).scaleRoots t).coeff j) U := by
  intro j β hβ
  have h : AnalyticAt ℂ (fun b => (F b).coeff j * t^(n-j)) β :=
    (ha j β hβ).mul analyticAt_const
  apply h.congr
  filter_upwards [hU.mem_nhds hβ] with b hb
  simp only [coeff_scaleRoots, hdeg b hb]
end EHP
