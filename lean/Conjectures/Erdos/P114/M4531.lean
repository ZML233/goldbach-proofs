import Conjectures.Erdos.P114.M4515
import Conjectures.Erdos.P114.M4525
import Conjectures.Erdos.P114.M4528
import Conjectures.Erdos.P114.M4408
noncomputable section
open Polynomial Complex
namespace EHP
open Certificates DerivativeDescent
theorem collinear_line_bound_20_27 (n : ℕ) (hl : 20≤n) (hh : n≤27) :
    CollinearLineBound n (49/60) := by
  interval_cases n
  · exact collinear_line_of_descent row20 20 checked20.1 steps20 checked20.2
  · exact collinear_line_of_descent row21 21 checked21.1 steps21 checked21.2
  · exact collinear_line_of_descent row22 22 checked22.1 steps22 checked22.2
  · exact collinear_line_of_descent row23 23 checked23.1 steps23 checked23.2
  · exact collinear_line_of_descent row24 24 checked24.1 steps24 checked24.2
  · exact collinear_line_of_descent row25 25 checked25.1 steps25 checked25.2
  · exact collinear_line_of_descent row26 26 checked26.1 steps26 checked26.2
  · exact collinear_line_of_descent row27 27 checked27.1 steps27 checked27.2
theorem comparison_and_equality_of_degree_ge_20 (n : ℕ) (hn : 20≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p≤length (model n) ∧ (length p=length (model n) ↔ IsExtremalForm n p) := by
  by_cases hh : n≤27
  · exact finite_circle_comparison_of_collinear_bound n (by omega) hh
      (collinear_line_bound_20_27 n hn hh) p hp hd
  · exact comparison_and_equality_of_degree_ge_28 n (by omega) p hp hd
end EHP
