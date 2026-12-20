import Conjectures.TriangleLogSaving.B05bV2.Center

/-! Logarithmic coordinates for the two reflected arguments. -/

noncomputable section
namespace TLSJoin
open Real

def leftPoint (n : ℕ) (u : ℝ) := exp (L n-u)
def endpoint (n : ℕ) := leftPoint n (width n)
def reflected (u : ℝ) := log (2-exp (-u))

theorem reflection_estimate {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    u/4 ≤ reflected u ∧ reflected u ≤ u ∧ u-reflected u ≤ 2*u^2 := by
  let d := 1 - exp (-u)
  have hd : 0 ≤ d := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have he : d ≤ u := by unfold d; linarith [add_one_le_exp (-u)]
  have hd' : u ≤ (1+u)*d := by
    have ht := mul_le_mul_of_nonneg_right (add_one_le_exp u) (exp_pos (-u)).le
    rw [← exp_add,add_neg_cancel,exp_zero] at ht
    unfold d
    nlinarith
  have h₁ : 0 < 1+d := by linarith
  have hr : reflected u = log (1+d) := by
    rw [reflected,show 2-exp (-u) = 1+d by unfold d; ring]
  have hp : 0 ≤ reflected u := hr.symm ▸ log_nonneg (by linarith : 1 ≤ 1+d)
  have hw : reflected u ≤ d := by rw [hr]; linarith [log_le_sub_one_of_pos h₁]
  have hw' : d ≤ (1+d)*reflected u := by
    have ht := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos h₁) h₁.le
    rw [mul_sub,mul_one,mul_inv_cancel₀ h₁.ne'] at ht
    rw [hr]
    linarith
  have hv := hw.trans he
  refine ⟨?_,hv,?_⟩
  · have ha := mul_le_mul_of_nonneg_right hu' hd
    have hb := mul_le_mul_of_nonneg_right (he.trans hu') hp
    linarith
  · have ha := mul_le_mul_of_nonneg_left he hu
    have hb := mul_le_mul he hv hp hu
    nlinarith

theorem left_pos (n : ℕ) (u : ℝ) : 0 < leftPoint n u := exp_pos _

theorem left_le (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : leftPoint n u ≤ halfX n :=
  exp_le_exp.mpr (sub_le_self _ hu)

theorem left_log (n : ℕ) (u : ℝ) : log (leftPoint n u) = L n + -u :=
  (log_exp _).trans (sub_eq_add_neg _ _)

theorem left_ge {n : ℕ} (h : Active n) {u : ℝ} (hu : u ≤ 1) : x₀ ≤ leftPoint n u :=
  exp_le_exp.mpr (h.past.trans (by linarith))

theorem half_ge {n : ℕ} (h : Active n) : x₀ ≤ halfX n :=
  exp_le_exp.mpr (by linarith [h.past])

theorem endpoint_ge {n : ℕ} (h : Active n) : 1 ≤ endpoint n :=
  le_trans (by linarith [x₀_ge] : 1 ≤ x₀) (left_ge h (width_le n))

theorem endpoint_le (n : ℕ) : endpoint n ≤ halfX n := left_le n (width_pos n).le

theorem reflected_log (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    log (2*halfX n - leftPoint n u) = L n + reflected u := by
  have he : 0 < 2-exp (-u) := by linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hu)]
  have hh : 2*halfX n - leftPoint n u = exp (L n) * (2-exp (-u)) := by
    unfold halfX leftPoint
    rw [sub_eq_add_neg (L n) u,exp_add]
    ring
  rw [hh,log_mul (exp_pos _).ne' he.ne',log_exp,reflected]

theorem left_sqrt (n : ℕ) {u : ℝ} (hu : u ≤ 1) : T n ≤ 2*√(leftPoint n u) := by
  have hl := left_pos n u
  have hp : exp u ≤ 4 := by linarith [exp_le_exp.mpr hu,exp_one_lt_d9]
  have he : halfX n = leftPoint n u * exp u := by
    rw [leftPoint,← exp_add,sub_add_cancel,halfX]
  have ht := mul_le_mul_of_nonneg_left hp hl.le
  have hx : (T n/2)^2 ≤ leftPoint n u := by rw [div_pow,T_sq,he]; linarith
  linarith [(le_sqrt (half_pos (T_pos n)).le hl.le).mpr hx]

theorem half_sqrt (n : ℕ) : √(halfX n) = T n := by
  rw [← T_sq,sqrt_sq (T_pos n).le]

theorem joint_bounds (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    let p := √(leftPoint n u)*√(2*halfX n - leftPoint n u)
    p ≤ halfX n ∧ |p-halfX n| ≤ halfX n*u := by
  let x := leftPoint n u
  let a := halfX n
  have hx : 0 < x := left_pos _ _
  have ha : 0 < a := halfX_pos _
  have hxa : x ≤ a := left_le n hu
  have hy : x ≤ 2*a-x := by linarith
  have hup : √x*√(2*a-x) ≤ a := by
    rw [← sqrt_mul hx.le,sqrt_le_iff]
    exact ⟨ha.le,by nlinarith [sq_nonneg (a-x)]⟩
  have hlo : x ≤ √x*√(2*a-x) := by
    have hb := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hy) (sqrt_nonneg x)
    rwa [mul_self_sqrt hx.le] at hb
  have he : x = a*exp (-u) := by unfold x a leftPoint halfX; rw [sub_eq_add_neg,exp_add]
  exact ⟨hup,by
    change |√x*√(2*a-x)-a| ≤ a*u
    rw [abs_of_nonpos (sub_nonpos.mpr hup)]
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-u)) ha.le]⟩

end TLSJoin
