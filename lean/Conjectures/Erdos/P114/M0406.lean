import Conjectures.Erdos.P114.M0399
import Conjectures.Erdos.P114.M0182
noncomputable section
open Polynomial Complex Set Metric Filter
open scoped Topology BigOperators ENNReal NNReal
namespace EHP
theorem root_direction_sum_congr (m k : ℕ) [NeZero m] [NeZero k]
    (hmk : m = k) (H : ℂ → ℂ) (w : ℂ) :
    (∑ ν : ZMod m, ‖H (w*ZMod.stdAddChar ν)‖^2) =
      ∑ ν : ZMod k, ‖H (w*ZMod.stdAddChar ν)‖^2 := by
  subst k
  rfl
theorem inverse_root_direction_sum (m : ℕ) [NeZero m] (H : ℂ → ℂ) (w : ℂ) :
    (∑ ν : ZMod m, ‖H ((w*ZMod.stdAddChar ν)⁻¹)‖^2) =
      ∑ ν : ZMod m, ‖H (w⁻¹*ZMod.stdAddChar ν)‖^2 := by
  classical
  apply Finset.sum_equiv (Equiv.neg (ZMod m)) (by simp)
  intro ν hν
  simp only [Equiv.neg_apply, AddChar.map_neg_eq_inv, mul_inv_rev, mul_comm]
theorem exterior_two_ray_speed (p : ℂ[X]) (hn : 0 < p.natDegree)
    [NeZero (2*p.natDegree)]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (hp : p.Monic) (s : ℝ) (hs : 1 < s) :
    inverseSpeed p ((s : ℂ)^p.natDegree) + inverseSpeed p (-((s : ℂ)^p.natDegree)) =
      ENNReal.ofReal ((∑ ν : ZMod (2*p.natDegree),
        ‖H ((s : ℂ)⁻¹*ZMod.stdAddChar ν)‖^2) /
          ((p.natDegree : ℝ)*s^(p.natDegree-1))) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hdeg : (p^2).natDegree = 2*p.natDegree := by rw [natDegree_pow]
  have hdeg0 : 0 < (p^2).natDegree := by rw [hdeg]; omega
  let : NeZero (p^2).natDegree := ⟨hdeg0.ne'⟩
  have hgs : ∀ t ∈ ball (0 : ℂ) 1,
      bivariateEval (homogenizedPolynomial (p^2)) t (g t) = 1 := by
    intro t ht
    rw [homogenized_square_eq, hg t ht, one_pow]
  have Hspeed := exterior_inverse_speed_root_sum (p^2) hdeg0
    (square_critical_values_bound p hcv) g H hg0 hga hgs hH (hp.pow 2) (s : ℂ)
    (by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0] using hs)
  rw [inverse_root_direction_sum,
    root_direction_sum_congr (p^2).natDegree (2*p.natDegree) hdeg H (s : ℂ)⁻¹] at Hspeed
  simp only [hdeg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hs0, Nat.cast_mul, Nat.cast_ofNat] at Hspeed
  have hpow : (s : ℂ)^(2*p.natDegree) = ((s : ℂ)^p.natDegree)^2 := by
    rw [← pow_mul]; congr 1; omega
  have hw0 : (s : ℂ)^p.natDegree ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs0.ne')
  rw [hpow, inverseSpeed_square p _ hw0, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hs0] at Hspeed
  have hfac0 : ENNReal.ofReal (2*s^p.natDegree) ≠ 0 := by positivity
  have hm := congrArg (fun v : ℝ≥0∞ => ENNReal.ofReal (2*s^p.natDegree)*v) Hspeed
  rw [← mul_assoc, ENNReal.mul_inv_cancel hfac0 ENNReal.ofReal_ne_top, one_mul,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*s^p.natDegree)] at hm
  rw [hm]
  congr 1
  have hnR : (p.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hspow : s^(2*p.natDegree-1) = s^p.natDegree*s^(p.natDegree-1) := by
    rw [← pow_add]; congr 1; omega
  rw [hspow]
  field_simp
end EHP
