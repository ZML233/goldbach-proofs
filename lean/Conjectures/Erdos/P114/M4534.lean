import Conjectures.Erdos.P114.M4531
import Conjectures.Erdos.P114.M4329
import Conjectures.Erdos.P114.M4416
noncomputable section
open Polynomial Complex
namespace EHP
open Certificates PeeledDescent
theorem collinear_line_bound_fifteen : CollinearLineBound 15 (2047/2500) := by
  simpa only [Rat.cast_div,Rat.cast_ofNat] using
    collinear_line_of_descent_at (2047/2500) (by norm_num) row15 15 checked15.1 steps15 checked15.2
theorem collinear_line_bound_sixteen : CollinearLineBound 16 (21/25) := by
  simpa only [Rat.cast_div,Rat.cast_ofNat] using
    collinear_line_of_descent_at (21/25) (by norm_num) row16 16 checked16.1 steps16 checked16.2
theorem collinear_line_bound_15_19 (n : ℕ) (hl : 15≤n) (hh : n≤19) :
    CollinearLineBound n (49/60) := by
  interval_cases n
  · intro p hp hd hc hD v u hu hcol
    exact (by norm_num : (49/60:ℝ)<2047/2500).trans
      (collinear_line_bound_fifteen p hp hd hc hD v u hu hcol)
  · intro p hp hd hc hD v u hu hcol
    exact (by norm_num : (49/60:ℝ)<21/25).trans
      (collinear_line_bound_sixteen p hp hd hc hD v u hu hcol)
  · exact collinear_line_of_descent row17 17 checked17.1 steps17 checked17.2
  · exact collinear_line_of_descent row18 18 checked18.1 steps18 checked18.2
  · exact collinear_line_of_descent row19 19 checked19.1 steps19 checked19.2
theorem degree_sixteen_comparison_and_equality (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=16) :
    length p≤length (model 16) ∧ (length p=length (model 16) ↔ IsExtremalForm 16 p) := by
  have hL : (FiniteCircle.row16.line:ℝ)=21/25 := by
    change ((21/25:ℚ):ℝ)=21/25
    norm_num
  exact comparison_and_equality_of_circle_row 16 (by decide) FiniteCircle.row16
    FiniteCircle.checked16.1 FiniteCircle.checked16.2 rfl (by decide +kernel)
    (by rw [hL]; norm_num) (by rw [hL]; exact collinear_line_bound_sixteen) p hp hd
theorem comparison_and_equality_of_degree_ge_16 (n : ℕ) (hn : 16≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p≤length (model n) ∧ (length p=length (model n) ↔ IsExtremalForm n p) := by
  by_cases h₁₆ : n=16
  · rw [h₁₆]
    exact degree_sixteen_comparison_and_equality p hp (hd.trans h₁₆)
  by_cases hh : n≤19
  · exact finite_circle_comparison_of_collinear_bound n (by omega) (by omega)
      (collinear_line_bound_15_19 n (by omega) hh) p hp hd
  · exact comparison_and_equality_of_degree_ge_20 n (by omega) p hp hd
end EHP
