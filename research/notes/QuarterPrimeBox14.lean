import QuarterBoxes14
namespace QuarterFifth.Dyadic11
open Finset Chebyshev
open scoped Classical
noncomputable section

private def atom14 (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

private theorem theta14 (n : ℕ) :
    theta (n:ℝ) = ∑ i ∈ Icc 0 n, atom14 i := by
  rw [theta_eq_sum_Icc,Nat.floor_natCast,sum_filter]
  rfl

private theorem partial14 {a b : ℕ} (ha : 0 < a) (hb : a ≤ b) :
    ∑ p ∈ Icc a b, atom14 p / p ≤
      theta b / b + Real.log 4 * (Real.log b - Real.log a) := by
  induction b, hb using Nat.le_induction with
  | base =>
    rw [Icc_self,sum_singleton,sub_self,mul_zero,add_zero,theta14]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply single_le_sum _ (mem_Icc.mpr ⟨Nat.zero_le a, le_rfl⟩)
    intro i _
    unfold atom14
    split
    next h => exact Real.log_nonneg (by exact_mod_cast h.one_le)
    next => exact le_rfl
  | succ b hab ih =>
    have hp : (0:ℝ) < b := by exact_mod_cast ha.trans_le hab
    have hh : theta ((b+1:ℕ):ℝ) = theta b + atom14 (b+1) := by
      rw [theta14,theta14,sum_Icc_succ_top (Nat.zero_le (b+1))]
    have hl : 1/((b:ℝ)+1) ≤ Real.log ((b:ℝ)+1) - Real.log b := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (b:ℝ)/(b+1))
      rw [Real.log_div hp.ne' (by positivity)] at h
      have eq : (b:ℝ)/(b+1)-1 = -(1/(b+1)) := by field_simp; ring
      linarith
    have d : theta b / b - theta b / ((b:ℝ)+1) ≤
        Real.log 4 * (Real.log ((b:ℝ)+1)-Real.log b) := by
      calc
        _ = (theta b / b) * (1/((b:ℝ)+1)) := by field_simp; ring
        _ ≤ _ := mul_le_mul ((div_le_iff₀ hp).mpr (theta_le_log4_mul_x hp.le)) hl
          (by positivity) (Real.log_nonneg (by norm_num))
    rw [sum_Icc_succ_top (Nat.le_succ_of_le hab),hh,add_div,Nat.cast_add,Nat.cast_one]
    linarith only [ih,d]

theorem primeBox14 {a b : ℕ} (ha : 0 < a) (hb : a ≤ b) :
    Real.log a * invSum14 ((Icc a b).filter Nat.Prime) ≤
      Real.log 4 * (1 + Real.log b - Real.log a) := by
  have hp : (0:ℝ) < b := by exact_mod_cast ha.trans_le hb
  unfold invSum14
  rw [sum_filter,mul_sum]
  refine le_trans ?_ ((partial14 ha hb).trans ?_)
  · apply sum_le_sum
    intro p hm
    unfold atom14
    split
    next h =>
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (Real.log_le_log (by positivity)
        (by exact_mod_cast (mem_Icc.mp hm).1)) (by positivity)
    next => simp
  · linarith only [(div_le_iff₀ hp).mpr (theta_le_log4_mul_x hp.le)]
end
end QuarterFifth.Dyadic11
