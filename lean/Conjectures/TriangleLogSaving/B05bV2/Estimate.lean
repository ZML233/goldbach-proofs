import Conjectures.TriangleLogSaving.B05bV2.Integrated
import Conjectures.TriangleLogSaving.B05bV2.MainTerm

/-! A uniform remainder estimate at the chosen scales. -/

noncomputable section
namespace TLSJoin
open Real

theorem square_error {n : ℕ} (h : Active n) :
    |prim (halfX n)^2 - halfX n * shape n 0 ^ 2| ≤
    (allowance+8)*allowance * (halfX n * budget n) := by
  have ht := T_pos n
  have hb := budget_pos n
  have hc := allowance_pos
  have he := prim_center h (halfX_pos n) (w := 0)
    (by rw [halfX,log_exp,add_zero]) (by norm_num) (by norm_num)
  rw [half_sqrt] at he
  have hs : |T n * shape n 0| ≤ T n * (4*budget n) := by
    rw [abs_mul,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left
      ((shape_abs (good h.pick.1) _).trans (by linarith [budget_large n])) ht.le
  have hu : |prim (halfX n) + T n*shape n 0| ≤ T n * ((allowance+8) * budget n) := by
    have hi := abs_sub_le (prim (halfX n)) (T n * shape n 0) 0
    rw [sub_zero,sub_zero] at hi
    have hw := le_mul_of_one_le_right (mul_nonneg ht.le hc.le) (budget_one n)
    linarith [abs_add_le (prim (halfX n)) (T n * shape n 0)]
  rw [show halfX n * shape n 0 ^ 2 = (T n*shape n 0)^2 by rw [mul_pow,T_sq],
    sq_sub_sq,abs_mul]
  refine (mul_le_mul hu he (abs_nonneg _) (by positivity)).trans ?_
  rw [← T_sq]
  exact le_of_eq (by ring)

def errorConstant := 2*(220*(allowance+2)+2) + (allowance+8)*allowance + 4

theorem triangle_error {n : ℕ} (h : Active n) :
    |triangle (X n) - halfX n * (L n^3/(4*π))| ≤
    errorConstant * (halfX n * budget n) := by
  have hh := halfX_pos n
  have he : |halfX n * (mainTerm n - L n^3/(4*π))| ≤ 4 * (halfX n * budget n) := by
    rw [abs_mul,abs_of_pos hh]
    refine (mul_le_mul_of_nonneg_left (mainTerm_bound (good h.pick.1) h.small) hh.le).trans ?_
    linarith [mul_le_mul_of_nonneg_left (budget_large n) hh.le]
  have hc := abs_le.mp (cross_error h)
  have hs := abs_le.mp (square_error h)
  rw [X_eq,triangle_eq (half_ge h),errorConstant]
  unfold mainTerm at he
  rw [abs_le] at he ⊢
  constructor <;> linarith only [hc.1,hc.2,hs.1,hs.2,he.1,he.2]

theorem relative_error {n : ℕ} (h : Active n) :
    |triangle (X n) / (halfX n * L n^3) - 1/(4*π)| ≤
      errorConstant * (budget n / L n^3) := by
  have ha := halfX_pos n
  have hl := L_pos n
  have hd : 0 < halfX n * L n^3 := by positivity
  rw [show triangle (X n) / (halfX n * L n^3) - 1/(4*π) =
      (triangle (X n) - halfX n * (L n^3/(4*π))) / (halfX n * L n^3) by
        field_simp,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  exact (triangle_error h).trans (le_of_eq (by field_simp))

end TLSJoin
