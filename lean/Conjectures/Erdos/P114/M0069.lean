import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Conjectures.Erdos.P114.M0019
import Mathlib.Tactic
namespace EHP.Certificates
theorem stripSineLower_nonneg (N d : ℕ) : 0 ≤ stripSineLower N d :=
  (by positivity : 0 ≤ 2*((d:ℚ)/N)).trans (le_max_left ..)
private theorem sine_margin {x t : ℝ} (ht : 0 ≤ t)
    (hlo : Real.pi*t ≤ x) (hhi : x ≤ Real.pi-Real.pi*t) :
    max (2*t) (3*t-(3*t)^3/6) ≤ |Real.sin x| := by
  let y := min x (Real.pi-x)
  have hmin : Real.pi*t ≤ y := le_min hlo (by linarith)
  have hy0 : 0 ≤ y := (mul_nonneg Real.pi_pos.le ht).trans hmin
  have hyπ : y ≤ Real.pi/2 := by
    rcases le_total x (Real.pi/2) with h|h
    · exact (min_le_left ..).trans h
    · exact (min_le_right ..).trans (by linarith)
  have hsin : Real.sin y = Real.sin x := by
    rcases le_total x (Real.pi-x) with h|h
    · simp only [y,min_eq_left h]
    · simp only [y,min_eq_right h,Real.sin_pi_sub]
  rw [←hsin, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith only [hyπ,Real.pi_pos]))]
  refine max_le ?_ ?_
  · apply le_trans _ (Real.mul_le_sin hy0 hyπ)
    have := mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ 2/Real.pi)
    convert this using 1; field_simp
  · have h3 : 3*t ≤ y := (mul_le_mul_of_nonneg_right Real.pi_gt_three.le ht).trans hmin
    exact (Real.sin_ge_sub_cube (mul_nonneg (by norm_num) ht)).trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ht,Real.pi_pos]) hyπ h3)
theorem stripSineLower_le {N start width d : ℕ} (hN : 0 < N)
    (hd : d ≤ stripAngleMargin N start width) (θ : ℝ)
    (hlo : start*(Real.pi/(N:ℝ)) ≤ θ)
    (hhi : θ ≤ (start+width:ℕ)*(Real.pi/(N:ℝ))) :
    (stripSineLower N d : ℝ) ≤ |Real.sin θ| := by
  by_cases hd0 : d=0
  · simp [hd0,stripSineLower, abs_nonneg]
  have hNat := Nat.mod_add_div start N
  have hr := Nat.mod_lt start hN
  have h₁ := hd.trans (min_le_left (start % N) (N-start % N-width))
  have h₂ := hd.trans (min_le_right (start % N) (N-start % N-width))
  have hsum : d + start % N + width ≤ N := by omega
  have hlowNat : N*(start/N)+d ≤ start := by omega
  have hhighNat : start+width+d ≤ N*(start/N)+N := by omega
  let a := Real.pi/(N:ℝ)
  let k := start/N
  have ha : 0 < a := div_pos Real.pi_pos (by exact_mod_cast hN)
  have hNa : (N:ℝ)*a = Real.pi := by dsimp only [a]; field_simp
  have hk : (N*k:ℕ)*a = (k:ℝ)*Real.pi := by push_cast; rw [←hNa]; ring
  have h₃ := mul_le_mul_of_nonneg_right (show ((N*k+d:ℕ):ℝ) ≤ start by exact_mod_cast hlowNat) ha.le
  have h₄ := mul_le_mul_of_nonneg_right (show ((start+width+d:ℕ):ℝ) ≤ (N*k+N:ℕ) by exact_mod_cast hhighNat) ha.le
  simp only [Nat.cast_add, add_mul, hk, hNa] at h₃ h₄
  change (start:ℝ)*a ≤ θ at hlo
  change θ ≤ (start+width:ℕ)*a at hhi
  push_cast at hhi
  have he : Real.pi*((d:ℝ)/N) = d*a := by dsimp only [a]; ring
  have h := sine_margin (x := θ-(k:ℝ)*Real.pi) (t := (d:ℝ)/N) (by positivity)
    (by rw [he]; linarith only [h₃,hlo]) (by rw [he]; linarith only [h₄,hhi])
  have hperiod : |Real.sin θ| = |Real.sin (θ-(k:ℝ)*Real.pi)| := by
    have hx := Real.sin_add_nat_mul_pi (θ-(k:ℝ)*Real.pi) k
    rw [sub_add_cancel] at hx
    rw [hx,abs_mul,abs_pow]; norm_num
  rw [hperiod]
  simpa only [stripSineLower,Rat.cast_max,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_pow,
    Rat.cast_ofNat,Rat.cast_natCast] using h
end EHP.Certificates
