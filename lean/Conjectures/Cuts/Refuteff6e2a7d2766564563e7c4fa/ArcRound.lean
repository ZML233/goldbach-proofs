import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Periodic

/-!
Periodic rounding against a slowly varying additive character.
The first estimate uses the sum of norms over one period, so it
also applies when most entries in a period are zero.
-/

namespace GN06.Arc
open Finset
noncomputable section

variable {A C : ℕ → ℂ} {q lo hi : ℕ} {B W : ℝ}

/-- One discrete phase increment, in the normalization of ArcBase. -/
theorem phase_step (x β : ℝ) : ‖phase x - phase (x+β)‖ ≤ 8*|β| := by
  have he : phase x - phase (x+β) = phase x * (1-phase β) := by
    rw [phase_add,mul_sub,mul_one]
  have hq : phase β = Complex.exp (Complex.I * ((2*Real.pi*β : ℝ) : ℂ)) := by
    unfold phase
    push_cast
    rw [mul_comm Complex.I]
  rw [he,norm_mul,phase_norm,one_mul,norm_sub_rev,hq]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (abs_nonneg _)

/-- Exact summation by parts, valid also at J = 0. -/
theorem round_abel (C : ℕ → ℂ) (J : ℕ) (β : ℝ) :
    (∑ n ∈ range J, C n * phase (n*β)) =
      (∑ n ∈ range J, C n) * phase (J*β) +
      ∑ n ∈ range J, (∑ i ∈ range (n+1), C i) *
        (phase (n*β) - phase (((n:ℝ)+1)*β)) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ,ih,sum_range_succ,sum_range_succ,sum_range_succ,Nat.cast_succ]
    ring

theorem zero_partial_norm (hq : 0 < q) (hc : Function.Periodic C q)
    (hz : ∑ n ∈ range q, C n = 0) (hw : ∑ n ∈ range q, ‖C n‖ ≤ W)
    (J : ℕ) : ‖∑ n ∈ range J, C n‖ ≤ W := by
  have hper : Function.Periodic (fun j => ∑ n ∈ range j, C n) q := by
    intro j
    change (∑ n ∈ range (j+q), C n) = ∑ n ∈ range j, C n
    rw [Nat.add_comm j q,sum_range_add,hz,zero_add]
    exact sum_congr rfl (fun i _ => by rw [Nat.add_comm q i,hc i])
  have he : (∑ n ∈ range (J % q), C n) = ∑ n ∈ range J, C n := hper.map_mod_nat J
  rw [← he]
  exact (norm_sum_le ..).trans ((sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.mod_lt J hq).le) (fun _ _ _ => norm_nonneg _)).trans hw)

theorem round_zero (hq : 0 < q) (hc : Function.Periodic C q)
    (hz : ∑ n ∈ range q, C n = 0) (hw : ∑ n ∈ range q, ‖C n‖ ≤ W)
    (J : ℕ) (β : ℝ) :
    ‖∑ n ∈ range J, C n * phase (n*β)‖ ≤ W*(1+8*(J:ℝ)*|β|) := by
  have hp := zero_partial_norm hq hc hz hw
  have hW : 0 ≤ W := (norm_nonneg _).trans (hp 0)
  rw [round_abel]
  apply (norm_add_le ..).trans
  rw [norm_mul,phase_norm,mul_one]
  have hs (n : ℕ) (_ : n ∈ range J) :
      ‖(∑ i ∈ range (n+1), C i) * (phase (n*β) - phase (((n:ℝ)+1)*β))‖ ≤
        W*(8*|β|) := by
    rw [norm_mul,add_mul,one_mul]
    exact mul_le_mul (hp _) (phase_step _ _) (norm_nonneg _) hW
  apply (add_le_add (hp _) ((norm_sum_le ..).trans (sum_le_sum hs))).trans_eq
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

theorem mean_norm_bound (hq : 0 < q) (hb : ∀ n, ‖A n‖ ≤ B) :
    ‖mean q A‖ ≤ B := by
  have hq' : (0:ℝ)<q := Nat.cast_pos.mpr hq
  rw [mean,norm_div,Complex.norm_natCast,div_le_iff₀ hq',mul_comm B]
  exact (norm_sum_le ..).trans ((sum_le_sum (s := range q) (fun n _ => hb n)).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul]))

theorem round_range (hq : 0 < q) (ha : Function.Periodic A q)
    (hb : ∀ n, ‖A n‖ ≤ B) (hB : 0 ≤ B) (J : ℕ) (β : ℝ) :
    ‖(∑ n ∈ range J, A n * phase (n*β)) -
      mean q A * (∑ n ∈ range J, phase (n*β))‖ ≤
      16*B*q*(1+(J:ℝ)*|β|) := by
  let C := fun n => A n - mean q A
  have hc : Function.Periodic C q := fun n => by simp only [C,ha n]
  have hz : ∑ n ∈ range q, C n = 0 := by
    unfold C
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mean,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne'),sub_self]
  have hw : ∑ n ∈ range q, ‖C n‖ ≤ 2*B*q := by
    have h (n : ℕ) (_ : n ∈ range q) : ‖C n‖ ≤ 2*B :=
      (norm_sub_le ..).trans ((add_le_add (hb n) (mean_norm_bound hq hb)).trans_eq
        (two_mul _).symm)
    rw [mul_comm (2*B)]
    exact (sum_le_sum h).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])
  rw [mul_sum,← sum_sub_distrib]
  simp_rw [← sub_mul]
  apply (round_zero hq hc hz hw J β).trans
  linarith [mul_nonneg hB (Nat.cast_nonneg q : (0:ℝ) ≤ q)]

/-- Rounding on an inclusive interval, with no congruence hypothesis
on either endpoint. -/
theorem round_icc (hq : 0 < q) (ha : Function.Periodic A q)
    (hb : ∀ n, ‖A n‖ ≤ B) (hB : 0 ≤ B) (hl : lo ≤ hi) (β : ℝ) :
    ‖(∑ n ∈ Icc lo hi, A n * phase (n*β)) -
      mean q A * (∑ n ∈ Icc lo hi, phase (n*β))‖ ≤
      64*B*q*(1+((hi:ℝ)+1)*|β|) := by
  have hl' : lo ≤ hi+1 := Nat.le_succ_of_le hl
  have hu := round_range hq ha hb hB (hi+1) β
  have hv := round_range hq ha hb hB lo β
  have he : ∀ x y a (u v : ℂ), x-y-a*(u-v) = (x-a*u)-(y-a*v) := by intros; ring
  rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sub _ hl',sum_Ico_eq_sub _ hl',he]
  apply (norm_sub_le ..).trans
  apply (add_le_add hu hv).trans
  have h1 : (lo:ℝ) ≤ hi+1 := by exact_mod_cast hl'
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h1 (abs_nonneg β)) (by positivity : (0:ℝ) ≤ B*q)
  rw [Nat.cast_add,Nat.cast_one]
  linarith [show (0:ℝ) ≤ B*q*(1+((hi:ℝ)+1)*|β|) by positivity]

end
end GN06.Arc
