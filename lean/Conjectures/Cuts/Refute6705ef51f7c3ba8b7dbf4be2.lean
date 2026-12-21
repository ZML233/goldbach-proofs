import Mathlib
import Conjectures.Cuts.Refute7e056058e0767656293a7779

/- The verified refutation of Erdős 564 is due to the R3 development
   in goldbach-proofs, commit 9602e0af49e5bf665d0cad3ab91a8bcb4ddd3337.
   We use its conclusion only. The transfer below treats small natural
   values explicitly because the real logarithm is total. -/

open Filter Asymptotics

private theorem erdos562DoubleExp (R : ℕ → ℕ)
    (h : (fun n : ℕ => (n : ℝ)) =O[atTop]
      (fun n => Real.log (Real.log (R n : ℝ)))) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (2 : ℝ) ^ (c * n) ≤ (R n : ℝ) := by
  obtain ⟨C, hC, hO⟩ := h.exists_pos
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hO.bound, ht.eventually (eventually_gt_atTop (0 : ℝ)),
    ht.eventually (eventually_gt_atTop (-(C * Real.log (Real.log 2))))] with n hb hn hcut
  change ‖(n : ℝ)‖ ≤ C * ‖Real.log (Real.log (R n : ℝ))‖ at hb
  change 0 < (n : ℝ) at hn
  change -(C * Real.log (Real.log 2)) < (n : ℝ) at hcut
  rw [Real.norm_eq_abs, abs_of_pos hn, Real.norm_eq_abs] at hb
  have hr : 2 ≤ R n := by
    by_contra! hsmall
    have hor : R n = 0 ∨ R n = 1 := by omega
    rcases hor with hz | ho
    · rw [hz, Nat.cast_zero, Real.log_zero, Real.log_zero, abs_zero, mul_zero] at hb
      exact hn.not_ge hb
    · rw [ho, Nat.cast_one, Real.log_one, Real.log_zero, abs_zero, mul_zero] at hb
      exact hn.not_ge hb
  have hr' : (2 : ℝ) ≤ (R n : ℝ) := by exact_mod_cast hr
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hl : 0 < Real.log (R n : ℝ) := Real.log_pos (htwo.trans_le hr')
  have hll : Real.log (Real.log 2) ≤ Real.log (Real.log (R n : ℝ)) :=
    Real.log_le_log (Real.log_pos htwo) (Real.log_le_log (by norm_num) hr')
  have hsign : 0 ≤ Real.log (Real.log (R n : ℝ)) := by
    by_contra! hneg
    rw [abs_of_neg hneg, mul_neg] at hb
    exact hcut.not_ge (hb.trans (neg_le_neg (mul_le_mul_of_nonneg_left hll hC.le)))
  rw [abs_of_nonneg hsign] at hb
  have hscaled : C⁻¹ * (n : ℝ) ≤ Real.log (Real.log (R n : ℝ)) :=
    (inv_mul_le_iff₀ hC).mpr hb
  have twoExp (x : ℝ) (hx : 0 ≤ x) : (2 : ℝ)^x ≤ Real.exp x := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    apply mul_le_of_le_one_left hx
    exact (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
  have inner : (2 : ℝ)^(C⁻¹ * (n : ℝ)) ≤ Real.log (R n : ℝ) := by
    refine (twoExp _ (mul_nonneg (inv_pos.mpr hC).le hn.le)).trans ?_
    exact (Real.exp_le_exp.mpr hscaled).trans_eq (Real.exp_log hl)
  refine (twoExp _ (by positivity)).trans ?_
  exact (Real.exp_le_exp.mpr inner).trans_eq (Real.exp_log (by positivity))

theorem Conjectures.Cuts.Refute6705ef51f7c3ba8b7dbf4be2 : ¬ ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let hr (r n : ℕ) := sInf {m : ℕ | ∀ c : Finset (Fin m) → Bool,
  ∃ S : Finset (Fin m), S.card = n ∧ ∃ color, ∀ e : Finset (Fin m), e ⊆ S → e.card = r → c e = color};
open Filter Real in
open scoped Asymptotics in
∀ r ≥ 3, (fun n ↦ log^[r - 1] (hr r n)) =Θ[atTop] (fun n ↦ (n : ℝ))
)) := by
  intro h
  apply Conjectures.Cuts.Refute7e056058e0767656293a7779
  exact erdos562DoubleExp _ (h 3 (by decide)).isBigO_symm
