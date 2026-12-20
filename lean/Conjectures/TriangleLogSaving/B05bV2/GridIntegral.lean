import Conjectures.TriangleLogSaving.B05bV2.Shift

/-! Integrating the geometric sum, including its narrow peaks at multiples of L. -/

noncomputable section
namespace TLSJoin
open Real Finset MeasureTheory

theorem grid_periodic (n : ℕ) : Function.Periodic (fun u => ‖gridSum n u‖) (L n) := by
  intro u
  change ‖gridSum n (u+L n)‖ = ‖gridSum n u‖
  rw [add_comm,grid_shift,norm_mul,norm_wave,one_mul]

theorem grid_even (n : ℕ) (u : ℝ) : ‖gridSum n (-u)‖ = ‖gridSum n u‖ := by
  have he : gridSum n (-u) = star (gridSum n u) := by
    simp [gridSum,kernel,star_sum,wave_neg]
  rw [he,norm_star]

theorem grid_int (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun u => ‖gridSum n u‖) volume a b :=
  (kernel_continuous _ _ _).norm.intervalIntegrable _ _

theorem grid_peak (n : ℕ) :
    (∫ u in (0:ℝ)..(T n)⁻¹, ‖gridSum n u‖) ≤ 2 := by
  have ht := T_pos n
  have hm : (M n:ℝ) ≤ 2*T n := by
    have he : M n ≤ H n := Nat.sub_le _ _
    have hp : (pn n:ℝ) ≤ T n := by unfold T; linarith [(L_bounds n).1,add_one_le_exp (L n/2)]
    linarith [Nat.cast_le (α := ℝ) |>.mpr he,(H_bounds n).2]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2*T n) ?_).trans ?_
  · intro u _
    rw [norm_norm]
    exact (kernel_abs _ _ _ _).trans hm
  · rw [sub_zero,abs_of_pos (inv_pos.mpr ht),mul_inv_cancel_right₀ ht.ne']

theorem grid_wing (n : ℕ) :
    (∫ u in (T n)⁻¹..L n/2, ‖gridSum n u‖) ≤ 2*L n^2 := by
  have hl := L_pos n
  have ht := T_pos n
  have hb := inv_pos.mpr ht
  have h₁ : (T n)⁻¹ ≤ L n/2 := by
    have hh : 1 ≤ T n := by rw [T,one_le_exp_iff]; linarith
    linarith [inv_le_one_of_one_le₀ hh,L_ge n]
  have hi : IntervalIntegrable (fun u : ℝ => 1/u) volume (T n)⁻¹ (L n/2) := by
    refine ContinuousOn.intervalIntegrable (continuousOn_const.div continuousOn_id ?_)
    rw [Set.uIcc_of_le h₁]
    exact fun _ hu => (hb.trans_le hu.1).ne'
  calc
    _ ≤ ∫ u in (T n)⁻¹..L n/2, (2*L n)*(1/u) := by
      apply intervalIntegral.integral_mono_on h₁ (grid_int _ _ _) (hi.const_mul _)
      intro u hu
      have hp := hb.trans_le hu.1
      have hc := chord_half hl (abs_pos.mpr hp.ne') (by rw [abs_of_pos hp]; exact hu.2)
      rw [abs_of_pos hp] at hc
      exact (kernel_bound _ _ hc).trans (le_of_eq (by ring))
    _ = 2*L n*(log (L n/2) + L n/2) := by
      rw [intervalIntegral.integral_const_mul,integral_one_div_of_pos hb (half_pos hl),
        log_div (half_pos hl).ne' hb.ne',log_inv,T,log_exp,sub_neg_eq_add]
    _ ≤ _ := by
      have he : log (L n/2) + L n/2 ≤ L n := by linarith [log_le_sub_one_of_pos (half_pos hl)]
      exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*L n)).trans (le_of_eq (by ring))

theorem grid_period_int (n : ℕ) :
    (∫ u in (0:ℝ)..L n, ‖gridSum n u‖) ≤ 6*L n^2 := by
  have h₁ : (∫ u in (0:ℝ)..L n/2, ‖gridSum n u‖) ≤ 3*L n^2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (grid_int n 0 (T n)⁻¹) (grid_int n _ (L n/2))]
    nlinarith [grid_peak n,grid_wing n,L_ge n]
  have hp := (grid_periodic n).intervalIntegral_add_eq 0 (-(L n/2))
  rw [zero_add,show -(L n/2)+L n = L n/2 by ring] at hp
  have he := intervalIntegral.integral_comp_neg (a := 0) (b := L n/2) (fun u => ‖gridSum n u‖)
  simp_rw [grid_even,neg_zero] at he
  rw [hp,← intervalIntegral.integral_add_adjacent_intervals
    (grid_int n _ 0) (grid_int n _ _),← he]
  linarith

theorem grid_interval {n i : ℕ} (hi : i ≤ n) :
    (∫ u in (0:ℝ)..L n, ‖gridSum i u‖) ≤ 12*L n^2 := by
  let k := ⌈L n / L i⌉₊
  have hn := L_pos n
  have hd := L_pos i
  have hk : L n ≤ k*L i := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have hu : (k:ℝ)*L i ≤ 2*L n := by
    have he := Nat.ceil_lt_add_one (div_nonneg hn.le hd.le)
    have hh := (lt_div_iff₀ hd).mp (show (k:ℝ)-1 < L n/L i by unfold k; linarith)
    linarith [L_mono.monotone hi]
  have hp := (grid_periodic i).intervalIntegral_add_zsmul_eq k 0 (grid_int i)
  simp only [zero_add,zsmul_eq_mul,Int.cast_natCast] at hp
  calc
    _ ≤ ∫ u in (0:ℝ)..k*L i, ‖gridSum i u‖ :=
      intervalIntegral.integral_mono_interval le_rfl hn.le hk
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) (grid_int i _ _)
    _ = k * ∫ u in (0:ℝ)..L i, ‖gridSum i u‖ := hp
    _ ≤ k * (6*L i^2) := mul_le_mul_of_nonneg_left (grid_period_int _) (by positivity)
    _ = 6*(k*L i)*L i := by ring
    _ ≤ 6*(2*L n)*L n := by
      have hh := L_mono.monotone hi
      gcongr
    _ = _ := by ring

end TLSJoin
