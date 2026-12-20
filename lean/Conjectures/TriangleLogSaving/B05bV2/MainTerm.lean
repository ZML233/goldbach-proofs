import Conjectures.TriangleLogSaving.B05bV2.Orthogonal
import Conjectures.TriangleLogSaving.B05bV2.Decay

/-! The main term from an interval of length L⁻⁶. -/

noncomputable section
namespace TLSJoin
open Real

def mainTerm (n : ℕ) := 2 * (∫ u in (0:ℝ)..width n, interaction n u) - shape n 0 ^ 2

theorem short_interaction {n : ℕ} (hn : narrow n) :
    |mainTerm n - 2*L n * harmonic n| ≤ 1 + 4*L n := by
  have hw : width n ≤ L n/2 := by linarith [width_le n,L_ge n]
  have ht : |∫ u in width n..L n/2, interaction n u| ≤ 2*L n := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4) ?_).trans ?_
    · rw [Set.uIoc_of_le hw]
      intro u hu
      rw [Real.norm_eq_abs]
      exact interaction_off hn hu.1.le hu.2

    · rw [abs_of_nonneg (sub_nonneg.mpr hw)]
      linarith [width_pos n]
  have he := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    ((interaction_cont n).intervalIntegrable 0 (width n))
    ((interaction_cont n).intervalIntegrable (width n) (L n/2))
  have hh := full_interaction n
  unfold mainTerm
  rw [← he] at hh
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2,
    (abs_le.mp (flux_small hn)).1,(abs_le.mp (flux_small hn)).2]

theorem mainTerm_bound {n : ℕ} (h : Good n) (hn : narrow n) :
    |mainTerm n - L n^3/(4*π)| ≤ 4*L n^2 := by
  have he : 2*L n * (L n^2/(8*π)) = L n^3/(4*π) := by ring
  rw [← he]
  refine (abs_sub_le _ (2*L n*harmonic n) _).trans ?_
  rw [← mul_sub,abs_mul,abs_of_pos (mul_pos (by norm_num) (L_pos n))]
  refine (add_le_add (short_interaction hn)
    (mul_le_mul_of_nonneg_left (harmonic_main h) (by linarith [L_pos n]))).trans ?_
  nlinarith [L_ge n]

end TLSJoin
