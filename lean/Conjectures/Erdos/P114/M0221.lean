import Conjectures.Erdos.P114.M0213
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
noncomputable section
open Polynomial Complex Set
open scoped ENNReal NNReal
namespace EHP
theorem inverseSpeed_X_pow (n : ℕ) (hn : 2 ≤ n) (w : ℂ) (hw : w ≠ 0) :
    inverseSpeed (X ^ n : ℂ[X]) w = ENNReal.ofReal (‖w‖ ^ ((n : ℝ)⁻¹ - 1)) := by
  classical
  let p : ℂ[X] := X ^ n
  have hn0 : 0 < n := by omega
  have hnp : 0 < p.natDegree := by simpa [p] using hn0
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have hreg : w ∉ criticalValues p := by
    rintro ⟨ζ, hζ, he⟩
    have hz : (n : ℂ) * ζ ^ (n - 1) = 0 := by
      simpa [p, IsCriticalPoint, derivative_X_pow] using hζ
    have hz0 : ζ = 0 := (pow_eq_zero_iff (by omega : n - 1 ≠ 0)).mp
      ((mul_eq_zero.mp hz).resolve_left hnC)
    have he0 : w = 0 := by simpa [p, hz0, hn0.ne'] using he.symm
    exact hw he0
  let r : ℝ := ‖w‖ ^ (n : ℝ)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos (norm_pos_iff.mpr hw) _
  have hrpow : r ^ n = ‖w‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) hn0.ne'
  have hroot (z : ℂ) (hz : p.eval z = w) : ‖z‖ = r := by
    have H : ‖z‖ ^ n = r ^ n := by
      rw [hrpow, ← norm_pow]
      congr 1
      simpa [p] using hz
    exact le_antisymm (le_of_pow_le_pow_left₀ hn0.ne' hr.le H.le)
      (le_of_pow_le_pow_left₀ hn0.ne' (norm_nonneg _) H.ge)
  have hdnorm (z : ℂ) (hz : p.eval z = w) :
      ‖p.derivative.eval z‖ = (n : ℝ) * r ^ (n - 1) := by
    simp [p, derivative_X_pow, norm_pow, hroot z hz]
  have hI : (p.eval ⁻¹' {w}).Finite := fiber_finite p hnp w
  let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
  have hcard : Fintype.card (p.eval ⁻¹' {w}) = n := by
    rw [Set.fintypeCard_eq_ncard]
    change {z : ℂ | p.eval z = w}.ncard = n
    simpa only [p, natDegree_X_pow] using regular_fiber_ncard p hnp w hreg
  have hterm (z : p.eval ⁻¹' {w}) :
      ((‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹) ≠ ⊤ := by
    apply ENNReal.inv_ne_top.mpr
    have hd : ‖p.derivative.eval z.1‖ ≠ 0 := by rw [hdnorm z.1 z.2]; positivity
    simpa using (norm_ne_zero_iff.mp hd)
  have hfinite : inverseSpeed p w < ⊤ := by
    rw [inverseSpeed, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr (fun z _ => (hterm z).lt_top)
  have hs : (inverseSpeed p w).toReal = 1 / r ^ (n - 1) := by
    rw [inverseSpeed, tsum_fintype, ENNReal.toReal_sum (fun z _ => hterm z)]
    simp only [ENNReal.toReal_inv, ENNReal.coe_toReal, coe_nnNorm]
    have hzval (z : p.eval ⁻¹' {w}) : ‖p.derivative.eval z.1‖ =
        (n : ℝ) * r ^ (n - 1) := hdnorm z.1 z.2
    simp_rw [hzval]
    simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    field_simp
  have he : 1 / r ^ (n - 1) = ‖w‖ ^ ((n : ℝ)⁻¹ - 1) := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hr.le]
    dsimp only [r]
    rw [← Real.rpow_mul (norm_nonneg w)]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp
    ring
  rw [← ENNReal.ofReal_toReal hfinite.ne, hs, he]
end EHP
