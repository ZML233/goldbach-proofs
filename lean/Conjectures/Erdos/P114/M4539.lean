import Conjectures.Erdos.P114.M4536
import Conjectures.Erdos.P114.M4516
import Conjectures.Erdos.P114.M4500
import Conjectures.Erdos.P114.M4461
import Conjectures.Erdos.P114.M4329
import Conjectures.Erdos.P114.M0313
section
noncomputable section
open Polynomial Complex
namespace EHP
open Certificates
theorem collinear_line_bound_thirteen : CollinearLineBound 13 (827/1000:ℝ) := by
  simpa only [Rat.cast_div,Rat.cast_ofNat] using collinear_line_of_conditional_descent
    (827/1000) (by norm_num) ConditionalDescent.row13 13 ConditionalDescent.checked13.1
    ConditionalDescent.steps13 ConditionalDescent.checked13.2
theorem degree_thirteen_comparison_and_equality (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=13) :
    length p≤length (model 13) ∧ (length p=length (model 13) ↔ IsExtremalForm 13 p) := by
  let w := FiniteCircle.row13
  have hline : (1+1/(93/25:ℝ))*(w.line:ℝ)=827/1000 := by
    change (1+1/(93/25:ℝ))*((76911/118000:ℚ):ℝ)=827/1000
    norm_num
  have hgap : (1+1/(93/25:ℝ))*(w.gap:ℝ)=7367/10000 := by
    change (1+1/(93/25:ℝ))*((685131/1180000:ℚ):ℝ)=7367/10000
    norm_num
  have hslope := (Rat.cast_le (K:=ℝ)).mpr FiniteCircle.checked13.2
  push_cast at hslope
  apply comparison_and_equality_of_stationary_circle_row 13 (by decide) w FiniteCircle.checked13.1
    (93/25) (by norm_num) thirteen_universal_energy hslope
    (by rw [hgap]; exact thirteen_universal_gap)
    _ (by rw [hline]; norm_num) (by rw [hline]; exact collinear_line_bound_thirteen) p hp hd
  change ((1/21632:ℚ):ℝ)≤1/(128*(13:ℝ)^2)
  norm_num
theorem collinear_line_bound_fourteen : CollinearLineBound 14 (33/40:ℝ) := by
  simpa only [Rat.cast_div,Rat.cast_ofNat] using collinear_line_of_conditional_descent
    (33/40) (by norm_num) ConditionalDescent.row14 14 ConditionalDescent.checked14.1
    ConditionalDescent.steps14 ConditionalDescent.checked14.2
theorem degree_fourteen_comparison_and_equality (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=14) :
    length p≤length (model 14) ∧ (length p=length (model 14) ↔ IsExtremalForm 14 p) := by
  let w := FiniteCircle.row14
  have hline : (1+1/(81/20:ℝ))*(w.line:ℝ)=33/40 := by
    change (1+1/(81/20:ℝ))*((2673/4040:ℚ):ℝ)=33/40
    norm_num
  have hgap : (1+1/(81/20:ℝ))*(w.gap:ℝ)=737/1000 := by
    change (1+1/(81/20:ℝ))*((59697/101000:ℚ):ℝ)=737/1000
    norm_num
  have hslope := (Rat.cast_le (K:=ℝ)).mpr FiniteCircle.checked14.2
  push_cast at hslope
  apply comparison_and_equality_of_stationary_circle_row 14 (by decide) w FiniteCircle.checked14.1
    (81/20) (by norm_num) fourteen_universal_energy hslope
    (by rw [hgap]; exact fourteen_universal_gap)
    _ (by rw [hline]; norm_num) (by rw [hline]; exact collinear_line_bound_fourteen) p hp hd
  change ((1/25088:ℚ):ℝ)≤1/(128*(14:ℝ)^2)
  norm_num
theorem comparison_and_equality_of_degree_ge_13 (n : ℕ) (hn : 13≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p≤length (model n) ∧ (length p=length (model n) ↔ IsExtremalForm n p) := by
  rcases eq_or_lt_of_le hn with h|h
  · rw [←h]
    exact degree_thirteen_comparison_and_equality p hp (hd.trans h.symm)
  rcases eq_or_lt_of_le (by omega : 14≤n) with h|h
  · rw [←h]
    exact degree_fourteen_comparison_and_equality p hp (hd.trans h.symm)
  exact comparison_and_equality_of_degree_ge_15 n (by omega) p hp hd
end EHP
end
end
section
noncomputable section
open Polynomial
namespace EHP
open Certificates
theorem collinear_line_bound_twelve : CollinearLineBound 12 (43/50:ℝ) := by
  simpa only [Rat.cast_div,Rat.cast_ofNat] using collinear_line_of_conditional_descent
    (43/50) (by norm_num) ConditionalDescent.row12 12 ConditionalDescent.checked12.1
    ConditionalDescent.steps12 ConditionalDescent.checked12.2
theorem degree_twelve_comparison_and_equality (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=12) :
    length p≤length (model 12) ∧ (length p=length (model 12) ↔ IsExtremalForm 12 p) := by
  let w := FiniteCircle.row12
  have hline : (1+1/(17/5:ℝ))*(w.line:ℝ)=43/50 := by
    change (1+1/(17/5:ℝ))*((731/1100:ℚ):ℝ)=43/50
    norm_num
  have hgap : (1+1/(17/5:ℝ))*(w.gap:ℝ)=1473/2000 := by
    change (1+1/(17/5:ℝ))*((25041/44000:ℚ):ℝ)=1473/2000
    norm_num
  have hslope := (Rat.cast_le (K:=ℝ)).mpr FiniteCircle.checked12.2
  push_cast at hslope
  apply comparison_and_equality_of_stationary_circle_row 12 (by decide) w FiniteCircle.checked12.1
    (17/5) (by norm_num) twelve_universal_energy hslope
    (by rw [hgap]; exact twelve_universal_gap)
    _ (by rw [hline]; norm_num) (by rw [hline]; exact collinear_line_bound_twelve) p hp hd
  change ((1/18432:ℚ):ℝ)≤1/(128*(12:ℝ)^2)
  norm_num
theorem comparison_and_equality_of_degree_ge_12 (n : ℕ) (hn : 12≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p≤length (model n) ∧ (length p=length (model n) ↔ IsExtremalForm n p) := by
  rcases eq_or_lt_of_le hn with h|h
  · rw [←h]
    exact degree_twelve_comparison_and_equality p hp (hd.trans h.symm)
  exact comparison_and_equality_of_degree_ge_13 n (by omega) p hp hd
end EHP
end
end
section
noncomputable section
open Polynomial
namespace EHP
open Certificates
theorem collinear_line_bound_eleven : CollinearLineBound 11 (431/500:ℝ) := by
  simpa only [Rat.cast_div,Rat.cast_ofNat] using collinear_line_of_conditional_descent
    (431/500) (by norm_num) ConditionalDescent.row11 11 ConditionalDescent.checked11.1
    ConditionalDescent.steps11 ConditionalDescent.checked11.2
theorem degree_eleven_comparison_and_equality (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=11) :
    length p≤length (model 11) ∧ (length p=length (model 11) ↔ IsExtremalForm 11 p) := by
  let w := FiniteCircle.row11
  have hline : (1+1/(77/25:ℝ))*(w.line:ℝ)=431/500 := by
    change (1+1/(77/25:ℝ))*((33187/51000:ℚ):ℝ)=431/500
    norm_num
  have hgap : (1+1/(77/25:ℝ))*(w.gap:ℝ)=3681/5000 := by
    change (1+1/(77/25:ℝ))*((94479/170000:ℚ):ℝ)=3681/5000
    norm_num
  have hslope := (Rat.cast_le (K:=ℝ)).mpr FiniteCircle.checked11.2
  push_cast at hslope
  apply comparison_and_equality_of_stationary_arc_row 11 (by decide) w FiniteCircle.checked11.1
    (77/25) (by norm_num) eleven_universal_energy hslope
    (by rw [hgap]; exact eleven_universal_gap)
    _ (by rw [hline]; norm_num) (by rw [hline]; exact collinear_line_bound_eleven) p hp hd
  apply shortArcCutoff_of_chord 11 (by decide) _ _ _ (by rw [hline]; norm_num)
  change ((2/15609:ℚ):ℝ)≤2/(129*(11:ℝ)^2)
  norm_num
theorem comparison_and_equality_of_degree_ge_11 (n : ℕ) (hn : 11≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p≤length (model n) ∧ (length p=length (model n) ↔ IsExtremalForm n p) := by
  rcases eq_or_lt_of_le hn with h|h
  · rw [←h]
    exact degree_eleven_comparison_and_equality p hp (hd.trans h.symm)
  exact comparison_and_equality_of_degree_ge_12 n (by omega) p hp hd
end EHP
end
end
