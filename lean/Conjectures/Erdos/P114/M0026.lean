import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
noncomputable section
open Complex Finset
open scoped ComplexConjugate
namespace EHP
theorem collinear_bilinear_norm_eq {m : ℕ} (ζ w : Fin m → ℂ)
    (hcent : ∑ i, ζ i = 0) (a b : ℂ) (x : Fin m → ℝ)
    (hw : ∀ i, w i = a + b * (x i : ℂ)) :
    ‖∑ i, conj (ζ i) * w i‖ = ‖∑ i, ζ i * w i‖ := by
  have hsum (y : Fin m → ℂ) :
      (∑ i, y i * w i) = a * (∑ i, y i) + b * (∑ i, y i * (x i : ℂ)) := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [hw]
    ring
  have hconj : (∑ i, conj (ζ i)) = 0 := by rw [←map_sum,hcent,map_zero]
  have hcx : (∑ i, conj (ζ i) * (x i : ℂ)) = conj (∑ i, ζ i * (x i : ℂ)) := by
    simp only [map_sum,map_mul,conj_ofReal]
  rw [hsum,hsum,hconj,hcent,hcx]
  simp only [mul_zero,zero_add,norm_mul,norm_conj]
private theorem weighted_value_expansion {m : ℕ} (ζ w y : Fin m → ℂ)
    (a : ℂ) (s : Finset ℕ) (b : ℕ → ℂ)
    (hw : ∀ i, w i = a * ζ i + ∑ j ∈ s, b j * ζ i ^ j) :
    (∑ i, y i * w i) = a * (∑ i, y i * ζ i) +
      ∑ j ∈ s, b j * ∑ i, y i * ζ i ^ j := by
  simp only [hw,mul_add,Finset.mul_sum,sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  · rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem collinear_linear_coefficient_bound {m : ℕ} (ζ w : Fin m → ℂ)
    (hcent : ∑ i, ζ i = 0) (w₀ u : ℂ) (x : Fin m → ℝ)
    (hline : ∀ i, w i = w₀ + u * (x i : ℂ))
    (a : ℂ) (s : Finset ℕ) (b : ℕ → ℂ)
    (hw : ∀ i, w i = a * ζ i + ∑ j ∈ s, b j * ζ i ^ j) :
    ‖a‖ * ((∑ i, ‖ζ i‖^2) - ‖∑ i, ζ i^2‖) ≤
      ∑ j ∈ s, ‖b j‖ * (‖∑ i, conj (ζ i) * ζ i^j‖ + ‖∑ i, ζ i^(j+1)‖) := by
  let y : ℕ → ℂ := fun j => ∑ i, conj (ζ i) * ζ i^j
  let z : ℕ → ℂ := fun j => ∑ i, ζ i^(j+1)
  let U : ℂ := ∑ i, conj (ζ i) * w i
  let V : ℂ := ∑ i, ζ i * w i
  have hUV : ‖U‖ = ‖V‖ := collinear_bilinear_norm_eq ζ w hcent w₀ u x hline
  have hy : (∑ i, conj (ζ i) * ζ i) = ((∑ i, ‖ζ i‖^2 : ℝ) : ℂ) := by
    simp only [Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow]
  have hU : U = a * ((∑ i, ‖ζ i‖^2 : ℝ) : ℂ) + ∑ j ∈ s, b j * y j := by
    simpa only [U,y,hy] using weighted_value_expansion ζ w (fun i => conj (ζ i)) a s b hw
  have hV : V = a * (∑ i, ζ i^2) + ∑ j ∈ s, b j * z j := by
    simpa only [V,z,pow_succ',pow_zero,mul_one] using weighted_value_expansion ζ w ζ a s b hw
  have hEn : 0 ≤ ∑ i, ‖ζ i‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  have major (f : ℕ → ℂ) :
      ‖∑ j ∈ s, b j * f j‖ ≤ ∑ j ∈ s, ‖b j‖ * ‖f j‖ := by
    simpa only [norm_mul] using norm_sum_le s (fun j => b j * f j)
  have ha : ‖a‖ * (∑ i, ‖ζ i‖^2) ≤ ‖U‖ + ∑ j ∈ s, ‖b j‖ * ‖y j‖ := by
    have he : a * ((∑ i, ‖ζ i‖^2 : ℝ) : ℂ) = U - ∑ j ∈ s, b j * y j := by rw [hU,add_sub_cancel_right]
    have hh := (norm_sub_le U (∑ j ∈ s, b j * y j)).trans (add_le_add le_rfl (major y))
    rwa [←he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hEn] at hh
  have hb : ‖V‖ ≤ ‖a‖ * ‖∑ i, ζ i^2‖ + ∑ j ∈ s, ‖b j‖ * ‖z j‖ := by
    rw [hV,←norm_mul]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (major z))
  change _ ≤ ∑ j ∈ s, ‖b j‖ * (‖y j‖ + ‖z j‖)
  simp only [mul_add,sum_add_distrib,mul_sub]
  linarith only [ha,hUV,hb]
end EHP
