import Conjectures.Erdos.P114.M1432
import Conjectures.Erdos.P114.M2576
import Conjectures.Erdos.P114.M1420
import Conjectures.Erdos.P114.M1437
import Conjectures.Erdos.P114.M2145
noncomputable section
open Polynomial Set
open scoped ENNReal
namespace EHP
theorem quintic_phase_area_sqrt_minimum (α β f g : ℝ) (hf : 0 < f) :
    ENNReal.ofReal (Real.sqrt f * (17623/10000)) < quinticPhaseArea α β f g := by
  let s := Real.sqrt f
  have hs : 0 < s := Real.sqrt_pos.mpr hf
  have hs₂ : s ^ 2 = f := Real.sq_sqrt hf.le
  have hs₃ : s ^ 3 ≠ 0 := pow_ne_zero _ hs.ne'
  have he := quintic_phase_area_scale α β 1 (g / s ^ 3) s hs
  have hg : s ^ 3 * (g / s ^ 3) = g := by field_simp
  rw [mul_one, hs₂, hg] at he
  rw [he, ENNReal.ofReal_mul (Real.sqrt_nonneg f)]
  exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top
    (Certificates.QuinticPaired.area_unit_first_strict α β (g / s ^ 3))
theorem quintic_phase_area_sqrt_lower (α β f g : ℝ) (hf : 0 < f) :
    ENNReal.ofReal (Real.sqrt f * (7/4)) < quinticPhaseArea α β f g := by
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (by norm_num : (7/4:ℝ) ≤ 17623/10000) (Real.sqrt_nonneg f))).trans_lt
    (quintic_phase_area_sqrt_minimum α β f g hf)
theorem quintic_phase_area_from_161_over_80 (α β f : ℝ) (hf : 161/80 ≤ f) :
    ENNReal.ofReal (5/2) < quinticPhaseArea α β f 1 := by
  have hs : 25000/17623 ≤ Real.sqrt f := Real.le_sqrt_of_sq_le (by linarith only [hf])
  have hl : (5/2:ℝ) ≤ Real.sqrt f * (17623/10000) := by linarith only [hs]
  exact (ENNReal.ofReal_le_ofReal hl).trans_lt
    (quintic_phase_area_sqrt_minimum α β f 1 (by linarith only [hf]))
theorem quintic_phase_area_large_first (α β f : ℝ) (hf : 100/49 ≤ f) :
    ENNReal.ofReal (5/2) < quinticPhaseArea α β f 1 := by
  have hs : 10/7 ≤ Real.sqrt f := Real.le_sqrt_of_sq_le (by linarith only [hf])
  have hscale : (5/2 : ℝ) ≤ Real.sqrt f * (7/4) := by linarith only [hs]
  exact (ENNReal.ofReal_le_ofReal hscale).trans_lt
    (quintic_phase_area_sqrt_lower α β f 1 (by linarith only [hf]))
theorem quintic_comparison_and_equality_of_remaining_area
    (hB : ∀ α ∈ Icc (0 : ℝ) (Real.pi/2), ∀ β ∈ Icc (0 : ℝ) Real.pi,
      ∀ f ∈ Ioo (1/676 : ℝ) (100/49),
        ENNReal.ofReal (5/2) < quinticPhaseArea α β f 1)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 5) :
    length p ≤ length (model 5) ∧ (length p = length (model 5) ↔ IsExtremalForm 5 p) := by
  apply quintic_comparison_and_equality_of_phase_areas (fun α β q _ =>
    Certificates.QuinticPaired.area_unit_first α β q) _ p hp hd
  intro α β f hf
  by_cases hlo : f ≤ 1/676
  · exact quintic_phase_area_to_one_over_676 α β f ⟨hf.1, hlo⟩
  by_cases hhi : 100/49 ≤ f
  · exact quintic_phase_area_large_first α β f hhi
  obtain ⟨a, ha, b, hb, hrep⟩ := quintic_phase_representative α β
  rw [hrep]
  exact hB a ha b hb f ⟨lt_of_not_ge hlo, lt_of_not_ge hhi⟩
theorem quintic_comparison_and_equality_of_middle_area
    (hB : ∀ α ∈ Icc (0 : ℝ) (Real.pi/2), ∀ β ∈ Icc (0 : ℝ) Real.pi,
      ∀ q ∈ Ioo (1/4 : ℝ) (100/49), ENNReal.ofReal (5/2) < quinticPhaseArea α β q 1)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 5) :
    length p ≤ length (model 5) ∧ (length p = length (model 5) ↔ IsExtremalForm 5 p) := by
  apply quintic_comparison_and_equality_of_remaining_area _ p hp hd
  intro α ha β hb q hq
  by_cases h : q ≤ 1/4
  · exact Certificates.QuinticQuarter.area_small_quarter α β q ⟨by linarith only [hq.1],h⟩
  · exact hB α ha β hb q ⟨lt_of_not_ge h,hq.2⟩
theorem quintic_comparison_and_equality_of_reduced_interval
    (hB : ∀ α ∈ Icc (0:ℝ) (Real.pi/2), ∀ β ∈ Icc (0:ℝ) Real.pi,
      ∀ q ∈ Ioo (1/4:ℝ) (161/80), ENNReal.ofReal (5/2) < quinticPhaseArea α β q 1)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 5) :
    length p ≤ length (model 5) ∧ (length p = length (model 5) ↔ IsExtremalForm 5 p) := by
  apply quintic_comparison_and_equality_of_middle_area _ p hp hd
  intro α ha β hb q hq
  by_cases h : 161/80 ≤ q
  · exact quintic_phase_area_from_161_over_80 α β q h
  · exact hB α ha β hb q ⟨hq.1,lt_of_not_ge h⟩
theorem quintic_comparison_and_equality_of_half_interval
    (hB : ∀ α ∈ Icc (0:ℝ) (Real.pi/2), ∀ β ∈ Icc (0:ℝ) Real.pi,
      ∀ q ∈ Ioo (1/2:ℝ) (161/80), ENNReal.ofReal (5/2) < quinticPhaseArea α β q 1)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 5) :
    length p ≤ length (model 5) ∧ (length p = length (model 5) ↔ IsExtremalForm 5 p) := by
  apply quintic_comparison_and_equality_of_reduced_interval _ p hp hd
  intro α ha β hb q hq
  rcases le_or_gt q (1/2) with hlo | hlo
  · exact Certificates.QuinticHalf.area_small_half α β q ⟨by linarith only [hq.1],hlo⟩
  · exact hB α ha β hb q ⟨hlo,hq.2⟩
end EHP
