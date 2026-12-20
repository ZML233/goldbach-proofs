import Conjectures.TriangleLogSaving.B05bV2.Geometry
import Conjectures.TriangleLogSaving.B05bV2.Remainder
import Conjectures.TriangleLogSaving.B05bV2.Triangle

/-! Pointwise comparison at the center and away from it. -/

noncomputable section
namespace TLSJoin
open Real

theorem distant_prim {n : ℕ} (h : Active n) {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ endpoint n) :
    |prim (2*halfX n-x)| ≤ 2*(allowance+2)*T n := by
  let y := 2*halfX n-x
  let w := log y - L n
  have ha := halfX_pos n
  have hy : 0 < y := by unfold y; linarith [endpoint_le n]
  have hl : width n/4 ≤ w := by
    have hp : 0 < 2*halfX n - leftPoint n (width n) := by
      change 0 < 2*halfX n - endpoint n
      linarith [endpoint_le n]
    have he := log_le_log hp (show 2*halfX n - leftPoint n (width n) ≤ y from
      sub_le_sub_left hx' _)
    rw [reflected_log n (width_pos n).le] at he
    unfold w
    linarith [(reflection_estimate (width_pos n).le (width_le n)).1]
  have hu : w ≤ 1 := by
    have he := log_le_log hy (show y ≤ 2*halfX n by unfold y; linarith)
    rw [log_mul (by norm_num) ha.ne',halfX,log_exp] at he
    unfold w
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : log y = L n + w := by unfold w; ring
  have hp := prim_center h hy he (by linarith [width_pos n]) hu
  have hs := shape_off h.small hl (by linarith [L_ge n])
  have ht : √y ≤ 2*T n := by
    rw [sqrt_le_iff,mul_pow,T_sq]
    unfold y
    constructor <;> linarith [T_pos n]
  have hc : |prim y| ≤ √y*allowance + √y*1 := by
    have hi := abs_sub_le (prim y) (√y * shape n w) 0
    rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg (sqrt_nonneg _)] at hi
    exact hi.trans (add_le_add hp (mul_le_mul_of_nonneg_left hs (sqrt_nonneg _)))
  have hn := allowance_pos
  refine hc.trans ?_
  linarith [mul_le_mul_of_nonneg_right ht hn.le,T_pos n]

theorem near_prim {n : ℕ} (h : Active n) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ width n) :
    |√(leftPoint n u)*prim (2*halfX n-leftPoint n u) - halfX n*shape n u| ≤
      halfX n*(allowance+2) := by
  let a := halfX n
  let x := leftPoint n u
  let y := 2*a-x
  let w := reflected u
  have hx : 0 < x := left_pos _ _
  have ha : 0 < a := halfX_pos _
  have hy : 0 < y := by
    have hh : x ≤ a := left_le n hu
    unfold y
    linarith
  have hu₁ := hu'.trans (width_le n)
  obtain ⟨hw,hw',he⟩ := reflection_estimate hu hu₁
  have hp := prim_center h hy (reflected_log n hu) (by linarith) (hw'.trans hu₁)
  have hc : |shape n w - shape n u| ≤ 1 := by
    rw [abs_sub_comm]
    exact shape_close hu hu' hw hw' he
  have hj : √x*√y ≤ a ∧ |√x*√y-a| ≤ a*u := joint_bounds n hu
  have h₁ : |√x*(prim y-√y*shape n w)| ≤ a*allowance := by
    rw [abs_mul,abs_of_pos (sqrt_pos.mpr hx)]
    refine (mul_le_mul_of_nonneg_left hp (sqrt_nonneg x)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hj.1 allowance_pos.le
  have h₂ : |√x*√y*(shape n w-shape n u)| ≤ a := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))]
    exact (mul_le_of_le_one_right (by positivity) hc).trans hj.1
  have h₃ : |(√x*√y-a)*shape n u| ≤ a := by
    rw [abs_mul]
    refine (mul_le_mul hj.2 (shape_abs (good h.pick.1) u) (abs_nonneg _)
      (mul_nonneg ha.le hu)).trans ?_
    rw [mul_assoc]
    apply mul_le_of_le_one_right ha.le
    linarith [mul_le_mul_of_nonneg_right hu' (sq_nonneg (L n)),width_small n]
  change |√x*prim y - a*shape n u| ≤ a*(allowance+2)
  rw [show √x*prim y - a*shape n u =
    √x*(prim y-√y*shape n w) + √x*√y*(shape n w-shape n u) +
    (√x*√y-a)*shape n u by ring]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans (le_of_eq (by ring)))

def rate (n : ℕ) := 2*(allowance+2)*T n
def localError (n : ℕ) := 184 * halfX n * budget n * L n^2

theorem rate_pos (n : ℕ) : 0 < rate n := by
  have := allowance_pos
  have ht := T_pos n
  unfold rate
  positivity

theorem near_error {n : ℕ} (h : Active n) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ width n) :
    let x := leftPoint n u
    |crossTerm (halfX n) x * x - halfX n * interaction n u| ≤
      rate n * (|g x| * x) + localError n := by
  let a := halfX n
  let x := leftPoint n u
  let y := 2*a-x
  have hx : 0 < x := left_pos _ _
  have ha : 0 < a := halfX_pos _
  have ht := T_pos n
  have hc := allowance_pos
  have hb := budget_pos n
  have hu₁ := hu'.trans (width_le n)
  have hs : √x * a ≤ 2*T n*x := by
    have he := mul_le_mul_of_nonneg_left (left_sqrt n hu₁)
      (mul_nonneg ht.le (sqrt_nonneg x))
    have id₁ : T n*√x*T n = √x*a := by rw [mul_comm (T n),mul_assoc,← sq,T_sq]
    have id₂ : T n*√x*(2*√x) = 2*T n*x := by
      calc
        _ = 2*T n*(√x*√x) := by ring
        _ = _ := by rw [mul_self_sqrt hx.le]
    exact id₁ ▸ id₂ ▸ he
  have h₁ : |√x*g x*(√x*prim y - a*shape n u)| ≤ rate n * (|g x| * x) := by
    rw [abs_mul,abs_mul,abs_of_pos (sqrt_pos.mpr hx)]
    refine (mul_le_mul_of_nonneg_left (near_prim h hu hu')
      (mul_nonneg (sqrt_nonneg _) (abs_nonneg _))).trans ?_
    change √x * |g x| * (a*(allowance+2)) ≤ _
    calc
      _ = √x*a*((allowance+2)*|g x|) := by ring
      _ ≤ 2*T n*x*((allowance+2)*|g x|) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by unfold rate; ring
  have hd := g_center h hx (left_log n u) (by linarith) (by linarith)
  have h₂ : |a*(√x*g x-pulse n (-u))*shape n u| ≤ localError n := by
    rw [abs_mul,abs_mul,abs_of_pos ha]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hd ha.le)
      (shape_abs (good h.pick.1) u) (abs_nonneg _) (by positivity)).trans ?_
    exact le_of_eq (by unfold a localError; ring)
  change |g x * prim y * x - a * (pulse n (-u)*shape n u)| ≤ _
  rw [show g x * prim y * x - a * (pulse n (-u)*shape n u) =
    √x*g x*(√x*prim y - a*shape n u) + a*(√x*g x-pulse n (-u))*shape n u by
      linear_combination -(g x*prim y) * (sq_sqrt hx.le)]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

end TLSJoin
