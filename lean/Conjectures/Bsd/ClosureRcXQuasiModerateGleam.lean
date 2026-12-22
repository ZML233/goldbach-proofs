import Mathlib

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
Pure-Mathlib adaptation of XL.Quasi.Spectrum.moderate_gleam and Moderate.expansion
for Goldbach L-bsd-closure-rc-x-quasi-moderate-gleam.
-/

private lemma term_bound_aux (s : PowerSeries ℂ) (d : ℕ) (z : UpperHalfPlane) (Y : ℝ)
    (h : 1 ≤ Y) (k : z.im⁻¹ ≤ Y) (n : ℕ) (hs : ‖PowerSeries.coeff n s‖ ≤ ((n : ℝ) + 2) ^ d) :
    ‖PowerSeries.coeff n s * (Function.Periodic.qParam 1 (z : ℂ)) ^ n‖ ≤
      ((d + 2).factorial * Real.exp 2 * Y ^ (d + 2)) * (1 / ((n : ℝ) + 2) ^ 2) := by
  rw [norm_mul, norm_pow, Function.Periodic.norm_qParam, div_one, neg_mul, neg_mul,
    ← Real.exp_nat_mul, mul_neg, Real.exp_neg]
  let t : ℝ := (n : ℝ) * (2 * Real.pi * z.im)
  have zpos : 0 < z.im := z.im_pos
  have tpos : 0 ≤ t := by unfold t; positivity
  rw [← div_eq_mul_inv, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
  rw [← pow_add]
  have fac : (t + 2) ^ (d + 2) ≤ Real.exp (t + 2) * (d + 2).factorial :=
    (div_le_iff₀ (by positivity)).mp
      (Real.pow_div_factorial_le_exp (t + 2) (by positivity) (d + 2))
  have nle : (n : ℝ) + 2 ≤ (t + 2) * Y := by
    rw [add_mul]
    have y : 1 ≤ Y * z.im := (inv_le_iff_one_le_mul₀ zpos).mp k
    unfold t
    rw [mul_assoc, mul_assoc (2 * Real.pi)]
    exact add_le_add (le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (by linarith [Real.two_le_pi]) (by nlinarith))) (by linarith)
  refine (pow_le_pow_left₀ (by positivity) nle _).trans ?_
  rw [mul_pow]
  have hexp : Real.exp (t + 2) = Real.exp t * Real.exp 2 := Real.exp_add t 2
  have hmul := mul_le_mul_of_nonneg_right fac (pow_nonneg (by linarith : 0 ≤ Y) (d + 2))
  refine hmul.trans ?_
  rw [hexp]
  have ht_eq : Real.exp ((n : ℝ) * (2 * Real.pi * (↑z : ℂ).im)) = Real.exp t := by
    change Real.exp ((n : ℝ) * (2 * Real.pi * z.im)) = Real.exp t
    rfl
  rw [ht_eq]
  exact le_of_eq (by ring)

theorem Conjectures.Bsd.ClosureRcXQuasiModerateGleam : (
by
  classical
  exact
    ∀ {N : ℕ} [NeZero N] {s b : ZMod N} (i : ℕ), s ≠ 0 →
      let matchesN : ℕ → Finset (ℤ × ℤ) := fun n =>
        ((Finset.Icc (-(n : ℤ)) (n : ℤ)) ×ˢ (Finset.Icc (-(n : ℤ)) (n : ℤ))).filter
          (fun p : ℤ × ℤ => 0 < (n : ℤ) ∧ p.1 * p.2 = (n : ℤ))
      let spark : ℤ × ℤ → ℂ := fun p =>
        if 0 < p.1 * p.2 ∧ ((p.2 : ℤ) : ZMod N) = s then
          (Int.sign p.1 : ℂ) * (p.1 : ℂ) ^ i * ZMod.stdAddChar (((p.1 : ℤ) : ZMod N) * b)
        else 0
      let spectrum : PowerSeries ℂ :=
        PowerSeries.C (if i = 0 then ((1 / 2 : ℂ) - (s.val : ℂ) / (N : ℂ)) else 0) +
          PowerSeries.mk (fun n : ℕ => ∑ p ∈ matchesN n, spark p)
      let f : UpperHalfPlane → ℂ := fun z =>
        ∑' n : ℕ, PowerSeries.coeff n spectrum * (Function.Periodic.qParam 1 (z : ℂ)) ^ n
      ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧
        ∀ (z : UpperHalfPlane) (Y : ℝ), 1 ≤ Y → z.im⁻¹ ≤ Y → ‖f z‖ ≤ C * Y ^ d
) := by
  classical
  intro N hN s b i hs matchesN spark spectrum f
  have hbd : ∀ n : ℕ, ‖PowerSeries.coeff n spectrum‖ ≤ ((n : ℝ) + 2) ^ (4 + i) := by
    intro n
    dsimp only [spectrum]
    rw [map_add, PowerSeries.coeff_C, PowerSeries.coeff_mk]
    by_cases hz : n = 0
    · subst n
      have hm0 : matchesN 0 = ∅ := by
        ext p
        simp [matchesN]
      simp only [↓reduceIte, hm0, Finset.sum_empty, add_zero, Nat.cast_zero, zero_add]
      split
      · refine (norm_sub_le ..).trans ?_
        have t : (s.val : ℝ) / (N : ℝ) ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast (ZMod.val_lt s).le) (by positivity)
        rw [norm_div, norm_one, Complex.norm_ofNat, norm_div, Complex.norm_natCast, Complex.norm_natCast]
        exact (show (1 : ℝ) / 2 + (s.val : ℝ) / (N : ℝ) ≤ 2 by linarith).trans
          (le_self_pow₀ (n := 4 + i) (by norm_num) (by omega))
      · rw [norm_zero]
        positivity
    · rw [ite_eq_right hz, zero_add]
      refine (norm_sum_le_of_le (s := matchesN n) (n := fun _ => ((n : ℝ) + 2) ^ i) ?_).trans ?_
      · intro p hp
        simp only [matchesN, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        have hmul : p.1 * p.2 = (n : ℤ) := hp.2.2
        have hp1_ne : p.1 ≠ 0 := by intro h0; rw [h0, zero_mul] at hmul; omega
        have hp1_abs : p.1.natAbs ≤ n :=
          Int.natAbs_le_of_dvd_ne_zero (by exact ⟨p.2, hmul.symm⟩) (by omega)
        dsimp only [spark]
        split
        · rw [norm_mul, AddChar.norm_apply, mul_one, norm_mul, norm_pow]
          refine (mul_le_of_le_one_left (by positivity) ?_).trans
            (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
          · rw [Complex.norm_intCast]
            exact_mod_cast show |Int.sign p.1| ≤ 1 by
              rcases lt_or_gt_of_ne hp1_ne with h | h
              · simp [Int.sign_eq_neg_one_of_neg h]
              · simp [Int.sign_eq_one_of_pos h]
          · rw [Complex.norm_intCast]
            exact_mod_cast show |p.1| ≤ (n : ℤ) + 2 by
              rw [abs_le]
              omega
        · rw [norm_zero]
          positivity
      · rw [Finset.sum_const, nsmul_eq_mul, pow_add]
        gcongr
        norm_cast
        dsimp only [matchesN]
        refine (Finset.card_filter_le ..).trans ?_
        rw [Finset.card_product, Int.card_Icc, show ((n : ℤ) + 1 - -n).toNat = n + n + 1 by omega,
          show (n + 2) ^ 4 = (n + 2) ^ 2 * (n + 2) ^ 2 by ring]
        gcongr <;> nlinarith
  let c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) ^ 2
  have hc : Summable c := by
    simpa [c] using (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  let d : ℕ := 4 + i
  let B : ℝ := (d + 2).factorial * Real.exp 2
  refine ⟨d + 2, B * ∑' n, c n,
    mul_nonneg (by unfold B; positivity) (tsum_nonneg fun _ => by unfold c; positivity),
    fun z Y h k => ?_⟩
  change ‖∑' n : ℕ, PowerSeries.coeff n spectrum * (Function.Periodic.qParam 1 (z : ℂ)) ^ n‖ ≤ _
  rw [mul_right_comm]
  have hnorm_bd : ∀ n : ℕ, ‖‖PowerSeries.coeff n spectrum * (Function.Periodic.qParam 1 (z : ℂ)) ^ n‖‖ ≤
      (B * Y ^ (d + 2)) * c n := fun n => by
    rw [norm_norm]
    exact term_bound_aux spectrum d z Y h k n (hbd n)
  exact (norm_tsum_le_tsum_norm ((hc.mul_left _).of_norm_bounded hnorm_bd)).trans <|
    (Summable.tsum_le_tsum (fun n => term_bound_aux spectrum d z Y h k n (hbd n))
      ((hc.mul_left _).of_norm_bounded hnorm_bd)
      (hc.mul_left _)).trans_eq (tsum_mul_left)
