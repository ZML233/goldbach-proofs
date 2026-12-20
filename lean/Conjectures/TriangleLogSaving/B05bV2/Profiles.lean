import Conjectures.TriangleLogSaving.B05bV2.Harmonic

/-! Trigonometric profiles of a grid at the center of a triangle. -/

noncomputable section
namespace TLSJoin
open Real Finset

def Cn (n : ℕ) (u : ℝ) := ∑ k ∈ range (M n), cos (yg n k*u)
def Sn (n : ℕ) (u : ℝ) := ∑ k ∈ range (M n), sin (yg n k*u)
def Un (n : ℕ) (u : ℝ) := ∑ k ∈ range (M n), cos (yg n k*u) / yg n k
def Vn (n : ℕ) (u : ℝ) := ∑ k ∈ range (M n), sin (yg n k*u) / yg n k
def pulse (n : ℕ) (u : ℝ) := -√2 * (Cn n u - Sn n u)
def shape (n : ℕ) (u : ℝ) := -√2 * (Un n u + Vn n u)
def flux (n : ℕ) (u : ℝ) := 2 * (Vn n u ^ 2 - Un n u ^ 2)
def diagonal (n : ℕ) (u : ℝ) := Cn n u * Un n u + Sn n u * Vn n u
def interaction (n : ℕ) (u : ℝ) := pulse n (-u) * shape n u

theorem Un_deriv (n : ℕ) (u : ℝ) : HasDerivAt (Un n) (-Sn n u) u := by
  rw [Sn,← sum_neg_distrib]
  apply HasDerivAt.fun_sum (A := fun k x => cos (yg n k*x)/yg n k)
  intro k _
  have hy := yg_pos n k
  convert (((hasDerivAt_id' u).const_mul (yg n k)).cos.div_const (yg n k)) using 1
  field_simp

theorem Vn_deriv (n : ℕ) (u : ℝ) : HasDerivAt (Vn n) (Cn n u) u := by
  apply HasDerivAt.fun_sum (A := fun k x => sin (yg n k*x)/yg n k)
    (A' := fun k => cos (yg n k*u))
  intro k _
  have hy := yg_pos n k
  convert (((hasDerivAt_id' u).const_mul (yg n k)).sin.div_const (yg n k)) using 1
  field_simp

theorem shape_deriv (n : ℕ) (u : ℝ) : HasDerivAt (shape n) (pulse n u) u := by
  rw [pulse,sub_eq_neg_add]
  exact ((Un_deriv n u).fun_add (Vn_deriv n u)).const_mul _

theorem pulse_neg (n : ℕ) (u : ℝ) : pulse n (-u) = -√2 * (Cn n u + Sn n u) := by
  simp [pulse,Cn,Sn,sub_eq_add_neg]

theorem flux_deriv (n : ℕ) (u : ℝ) :
    HasDerivAt (flux n) (2*interaction n u - 4*diagonal n u) u := by
  have h := (((Vn_deriv n u).fun_pow 2).fun_sub ((Un_deriv n u).fun_pow 2)).const_mul 2
  convert h using 1 <;> try rfl
  rw [interaction,pulse_neg,shape,diagonal]
  ring_nf
  rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem flux_zero (n : ℕ) : flux n 0 = -(shape n 0)^2 := by
  have hv : Vn n 0 = 0 := by simp [Vn]
  rw [flux,shape,hv,mul_pow,neg_sq,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem shape_cont (n : ℕ) : Continuous (shape n) :=
  continuous_iff_continuousAt.mpr fun u => (shape_deriv n u).continuousAt

theorem pulse_cont (n : ℕ) : Continuous (pulse n) := by
  unfold pulse Cn Sn
  fun_prop

theorem diagonal_cont (n : ℕ) : Continuous (diagonal n) := by
  unfold diagonal Cn Sn Un Vn
  fun_prop

theorem interaction_cont (n : ℕ) : Continuous (interaction n) :=
  ((pulse_cont n).comp continuous_neg).mul (shape_cont n)

theorem shape_abs {n : ℕ} (h : Good n) (u : ℝ) : |shape n u| ≤ 4*L n^2 := by
  have hu : |Un n u| ≤ harmonic n := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    rw [abs_div,abs_of_pos (yg_pos n k)]
    exact div_le_div_of_nonneg_right (abs_cos_le_one _) (yg_pos n k).le
  have hv : |Vn n u| ≤ harmonic n := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    rw [abs_div,abs_of_pos (yg_pos n k)]
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) (yg_pos n k).le
  rw [shape,abs_mul,abs_neg,abs_of_nonneg (sqrt_nonneg _)]
  have ht : √2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  refine (mul_le_mul ht (abs_add_le _ _) (abs_nonneg _) (by norm_num)).trans ?_
  linarith [harmonic_le h]

end TLSJoin
