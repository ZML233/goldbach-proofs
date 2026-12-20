import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
noncomputable section
namespace EHP
def quarticR (t : ℝ) : ℝ := Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2)
def quarticU (t : ℝ) : ℝ := Real.sqrt (2 * quarticR t + 3 - t ^ 2)
def quarticV (t : ℝ) : ℝ := Real.sqrt 3 * (1 - t ^ 2) / quarticU t
def quarticNu (t : ℝ) : ℝ := (1 - t * quarticR t) / 2
theorem quartic_chart_square_identities (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    quarticR t ^ 2 = t ^ 4 - 3 * t ^ 2 + 3 ∧
    0 < quarticU t ∧
    quarticU t ^ 2 = 2 * quarticR t + 3 - t ^ 2 ∧
    quarticV t ^ 2 = 2 * quarticR t - 3 + t ^ 2 := by
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have hs : 0 ≤ 1 - t ^ 2 := by linarith
  have hr0 : 0 ≤ quarticR t := Real.sqrt_nonneg _
  have hr2 : quarticR t ^ 2 = t ^ 4 - 3 * t ^ 2 + 3 := by
    rw [quarticR, Real.sq_sqrt (by positivity)]
    ring
  have hu0 : 0 < quarticU t := Real.sqrt_pos.mpr (by nlinarith)
  have hu2 : quarticU t ^ 2 = 2 * quarticR t + 3 - t ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  refine ⟨hr2, hu0, hu2, ?_⟩
  have hv2 : quarticV t ^ 2 * quarticU t ^ 2 = 3 * (1 - t ^ 2) ^ 2 := by
    rw [quarticV, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hu0.ne'), mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  apply mul_right_cancel₀ (pow_ne_zero 2 hu0.ne')
  rw [hv2, hu2]
  nlinarith [hr2]
theorem quarticNu_continuous : Continuous quarticNu := by
  unfold quarticNu quarticR
  fun_prop
theorem quarticNu_zero : quarticNu 0 = 1 / 2 := by norm_num [quarticNu]
theorem quarticNu_one : quarticNu 1 = 0 := by norm_num [quarticNu, quarticR]
theorem quarticNu_surjective_interval (ν : ℝ) (hν : ν ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, quarticNu t = ν := by
  have H := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
    quarticNu_continuous.continuousOn
  rw [quarticNu_zero, quarticNu_one] at H
  exact H hν
theorem quartic_chart_factorization (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) :
    ((z - (t : ℂ)) ^ 2 - (quarticU t : ℂ) ^ 2) *
      ((z + (t : ℂ)) ^ 2 + (quarticV t : ℂ) ^ 2) =
        z ^ 4 - 6 * z ^ 2 + 8 * (2 * (quarticNu t : ℂ) - 1) * z - 3 := by
  obtain ⟨hr, _, hu, hv⟩ := quartic_chart_square_identities t ht
  have hr' := congrArg Complex.ofReal hr
  have hu' := congrArg Complex.ofReal hu
  have hv' := congrArg Complex.ofReal hv
  push_cast at hr' hu' hv'
  rw [hu', hv']
  dsimp [quarticNu]
  push_cast
  linear_combination -4 * hr'
theorem quartic_chart_roots (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) :
    z ^ 4 - 6 * z ^ 2 + 8 * (2 * (quarticNu t : ℂ) - 1) * z - 3 = 0 ↔
      z = (t : ℂ) + quarticU t ∨ z = (t : ℂ) - quarticU t ∨
      z = -(t : ℂ) + Complex.I * (quarticV t : ℂ) ∨
      z = -(t : ℂ) - Complex.I * (quarticV t : ℂ) := by
  rw [← quartic_chart_factorization t ht z, mul_eq_zero]
  have h₁ : (z - (t : ℂ)) ^ 2 - (quarticU t : ℂ) ^ 2 = 0 ↔
      z = (t : ℂ) + quarticU t ∨ z = (t : ℂ) - quarticU t := by
    rw [sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro (h | h)
      · left; linear_combination h
      · right; linear_combination h
    · rintro (rfl | rfl) <;> simp
  have h₂ : (z + (t : ℂ)) ^ 2 + (quarticV t : ℂ) ^ 2 = 0 ↔
      z = -(t : ℂ) + Complex.I * (quarticV t : ℂ) ∨
      z = -(t : ℂ) - Complex.I * (quarticV t : ℂ) := by
    have he : (z + (t : ℂ)) ^ 2 + (quarticV t : ℂ) ^ 2 =
        (z + (t : ℂ)) ^ 2 - (Complex.I * (quarticV t : ℂ)) ^ 2 := by
      rw [mul_pow, Complex.I_sq]
      ring
    rw [he, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro (h | h)
      · left; linear_combination h
      · right; linear_combination h
    · rintro (rfl | rfl)
      · left; ring
      · right; ring
  rw [h₁, h₂, or_assoc]
theorem quartic_parameter_equation_cover (ν : ℝ)
    (hν : ν ∈ Set.Icc (0 : ℝ) (1 / 2)) (ζ : ℂ)
    (hζ : ζ ^ 4 - 6 * ζ ^ 2 + 8 * (2 * (ν : ℂ) - 1) * ζ - 3 = 0) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, quarticNu t = ν ∧
      (ζ = (t : ℂ) + quarticU t ∨ ζ = (t : ℂ) - quarticU t ∨
      ζ = -(t : ℂ) + Complex.I * (quarticV t : ℂ) ∨
      ζ = -(t : ℂ) - Complex.I * (quarticV t : ℂ)) := by
  obtain ⟨t, ht, hνt⟩ := quarticNu_surjective_interval ν hν
  refine ⟨t, ht, hνt, (quartic_chart_roots t ht ζ).mp ?_⟩
  simpa only [hνt] using hζ
theorem quartic_parameter_root_ne_zero (ν : ℝ) (ζ : ℂ)
    (hζ : ζ ^ 4 - 6 * ζ ^ 2 + 8 * (2 * (ν : ℂ) - 1) * ζ - 3 = 0) : ζ ≠ 0 := by
  intro hz
  subst ζ
  norm_num at hζ
end EHP
