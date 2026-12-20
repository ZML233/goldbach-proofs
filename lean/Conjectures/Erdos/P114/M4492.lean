import Conjectures.Erdos.P114.M4484
import Conjectures.Erdos.P114.M4488
import Conjectures.Erdos.P114.M4317
import Conjectures.Erdos.P114.M4404
import Conjectures.Erdos.P114.M0456
noncomputable section
open Polynomial Complex Set
namespace EHP
theorem large_low_part_derivative_on_disk (F : ℂ[X]) (hF : F.Monic)
    (hn : 256≤F.natDegree) (k : ℕ) (hk : 0<k) (hkn : 256*k≤33*F.natDegree)
    (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (hS : (∑ i,‖ξ i‖)<(229/100:ℝ)) (hD : lineDeficit F≤(4/5:ℝ))
    (z : ℂ) (hz : ‖z‖≤(19/20:ℝ)) :
    ‖(F-polynomialHighPart F k).derivative.eval z‖ <
      (F.natDegree:ℝ)*(19/20:ℝ)^(F.natDegree-1)*Real.exp (-(46/5:ℝ))/4 := by
  let T := polynomialHighPart F k
  let Q := F-T
  have hdegree : Q.natDegree≤k := natDegree_le_of_degree_le
    (polynomialHighPart_remainder_degree F k (by omega)).le
  obtain ⟨θ,_,_,E,_,hEs,hvol,hroots⟩ :=
    large_parallel_slices_many_roots F hF hn k hkn ξ hξ hS hD
  let u := Complex.exp ((θ:ℂ)*I)
  have hu : ‖u‖=1 := Complex.norm_exp_ofReal_mul_I θ
  have hsum : F=Q+T := (sub_add_cancel F T).symm
  have hT (w : ℂ) (hw : ‖w‖≤23/48) : ‖T.eval w‖≤500*(23/48:ℝ)^F.natDegree :=
    (polynomialHighPart_large_growth F hF hn k hkn ξ hξ hS _ le_rfl w hw).le
  have hslice (h : ℝ) (hh : h∈E) := large_slice_absorption F Q T hsum F.natDegree
    k hn hkn hdegree u hu h (by rw [abs_of_pos (hEs hh).1]; exact (hEs hh).2.le)
    (hroots h hh).le hT
  obtain ⟨a,ha,b,hb,hlo,hhi⟩ := exists_two_large_degree_heights E k hk hEs hvol
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hab : 0<b-a := lt_trans (by positivity) hlo
  let M : ℝ := 1000*(23/48:ℝ)^F.natDegree
  have hM : 0≤M := by dsimp [M]; positivity
  have hrec := two_height_global_derivative_bound Q u hu k hk hdegree a (1/6) (b-a)
    M (1/16) (19/20) (by norm_num) hab hhi hM (by
      rw [abs_of_pos (hEs ha).1]; exact (hEs ha).2.le) (by norm_num)
    (hslice a ha) (by rw [add_sub_cancel]; exact hslice b hb) z hz
  have hcoef : 4*M/(b-a) ≤ 36864000*(k:ℝ)*(23/48:ℝ)^F.natDegree := by
    calc
      _ ≤ 4*M/(1/(6144*(k:ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hlo.le
      _ = 24576000*(k:ℝ)*(23/48:ℝ)^F.natDegree := by
        dsimp only [M]
        rw [div_div_eq_mul_div,div_one]
        ring
      _ ≤ _ := by gcongr; norm_num
  have hr : 2*((19/20:ℝ)+1/16)/(1/6)=243/20 := by norm_num
  rw [hr] at hrec
  exact (hrec.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))).trans_lt
    (large_low_part_scalar_bound F.natDegree k hn hkn)
end EHP
