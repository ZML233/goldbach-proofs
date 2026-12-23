import Mathlib

namespace RefuteHowardQuarter

open Finset Filter Topology

/-- Chebyshev polynomial of the first kind, defined directly by recurrence. -/
noncomputable def cheb : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 => Polynomial.C 2 * Polynomial.X * cheb (n + 1) - cheb n

lemma cheb_natDegree_le : ∀ n : ℕ, (cheb n).natDegree ≤ n
  | 0 => by simp [cheb]
  | 1 => by simp [cheb]
  | n + 2 => by
    have h1 := cheb_natDegree_le (n + 1)
    have h0 := cheb_natDegree_le n
    unfold cheb
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (h0.trans (by omega)))
    have h2 : (Polynomial.C (2 : ℝ) * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      simp
    exact (Polynomial.natDegree_mul_le).trans (by omega)

lemma cheb_eval_cos : ∀ (n : ℕ) (θ : ℝ), (cheb n).eval (Real.cos θ) = Real.cos (n * θ)
  | 0, θ => by simp [cheb]
  | 1, θ => by simp [cheb]
  | n + 2, θ => by
    simp only [cheb, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [cheb_eval_cos (n + 1) θ, cheb_eval_cos n θ]
    have h1 : ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have h2 : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring

lemma abs_cheb_eval_le_one (n : ℕ) {u : ℝ} (hu : |u| ≤ 1) : |(cheb n).eval u| ≤ 1 := by
  have hu1 : -1 ≤ u ∧ u ≤ 1 := abs_le.mp hu
  have hcos : Real.cos (Real.arccos u) = u := Real.cos_arccos hu1.1 hu1.2
  rw [← hcos, cheb_eval_cos]
  exact Real.abs_cos_le_one _

lemma cheb_eval_neg : ∀ (n : ℕ) (x : ℝ), (cheb n).eval (-x) = (-1 : ℝ) ^ n * (cheb n).eval x
  | 0, x => by simp [cheb]
  | 1, x => by simp [cheb]
  | n + 2, x => by
    simp only [cheb, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [cheb_eval_neg (n + 1) x, cheb_eval_neg n x]
    ring

lemma cheb_eval_half_add_inv :
    ∀ (n : ℕ) {s : ℝ}, s ≠ 0 → (cheb n).eval ((s + s⁻¹) / 2) = (s ^ n + (s⁻¹) ^ n) / 2
  | 0, s, _ => by simp [cheb]
  | 1, s, _ => by simp [cheb]
  | n + 2, s, hs => by
    simp only [cheb, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [cheb_eval_half_add_inv (n + 1) hs, cheb_eval_half_add_inv n hs]
    simp only [inv_pow]
    field_simp [hs]
    ring

/-- Falling factorial polynomial X * (X - 1) * ... * (X - k + 1). -/
noncomputable def fallPoly (k : ℕ) : Polynomial ℝ :=
  ∏ t ∈ Finset.range k, (Polynomial.X - Polynomial.C (t : ℝ))

lemma fallPoly_monic (k : ℕ) : (fallPoly k).Monic := by
  unfold fallPoly
  exact Polynomial.monic_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C (t : ℝ))

lemma fallPoly_natDegree (k : ℕ) : (fallPoly k).natDegree = k := by
  unfold fallPoly
  rw [Polynomial.natDegree_prod_of_monic (Finset.range k)
    (fun t : ℕ => Polynomial.X - Polynomial.C (t : ℝ))
    (fun t _ => Polynomial.monic_X_sub_C (t : ℝ))]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

lemma fallPoly_eval_nat (k j : ℕ) :
    (fallPoly k).eval (j : ℝ) = (k.factorial : ℝ) * (j.choose k : ℝ) := by
  have hdesc : ∀ m : ℕ, (fallPoly m).eval (j : ℝ) = (Nat.descFactorial j m : ℝ) := by
    intro m
    induction m with
    | zero => simp [fallPoly]
    | succ m ih =>
      unfold fallPoly
      rw [Finset.prod_range_succ, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      change (fallPoly m).eval (j : ℝ) * ((j : ℝ) - (m : ℝ)) = _
      rw [ih, Nat.descFactorial_succ]
      by_cases hjm : m ≤ j
      · rw [Nat.cast_mul, Nat.cast_sub hjm]
        ring
      · have hzero : j - m = 0 := Nat.sub_eq_zero_of_le (by omega)
        have hdzero : Nat.descFactorial j m = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        simp [hzero, hdzero]
  rw [hdesc k, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

lemma sum_poly_eq_zero_of_choose_eq_zero {D R : ℕ} {a : ℕ → ℤ}
    (hvan : ∀ k < R, ∑ j ∈ Finset.range (D + 1), (a j : ℝ) * (j.choose k : ℝ) = 0)
    (P : Polynomial ℝ) (hdeg : P.natDegree < R) :
    ∑ j ∈ Finset.range (D + 1), (a j : ℝ) * P.eval (j : ℝ) = 0 := by
  suffices h : ∀ n : ℕ, n < R → ∀ Q : Polynomial ℝ, Q.natDegree ≤ n →
      ∑ j ∈ Finset.range (D + 1), (a j : ℝ) * Q.eval (j : ℝ) = 0 by
    exact h P.natDegree hdeg P le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn Q hQdeg
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · set k := Q.natDegree
      have hk : k < R := lt_of_le_of_lt hQdeg hn
      set c := Q.leadingCoeff
      set S := Q - Polynomial.C c * fallPoly k
      have hfall_sum : ∑ j ∈ Finset.range (D + 1), (a j : ℝ) * (fallPoly k).eval (j : ℝ) = 0 := by
        have h1 : ∀ j, (a j : ℝ) * (fallPoly k).eval (j : ℝ) =
            (k.factorial : ℝ) * ((a j : ℝ) * (j.choose k : ℝ)) := by
          intro j
          rw [fallPoly_eval_nat]
          ring
        simp_rw [h1, ← Finset.mul_sum, hvan k hk, mul_zero]
      have hdecomp : ∑ j ∈ Finset.range (D + 1), (a j : ℝ) * Q.eval (j : ℝ) =
          (∑ j ∈ Finset.range (D + 1), (a j : ℝ) * S.eval (j : ℝ)) +
          c * (∑ j ∈ Finset.range (D + 1), (a j : ℝ) * (fallPoly k).eval (j : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [S, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
        ring
      rw [hdecomp, hfall_sum, mul_zero, add_zero]
      by_cases hS0 : S = 0
      · simp [hS0]
      · have hSdeg : S.natDegree < k := by
          have hc0 : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
          have hmon : (fallPoly k).Monic := fallPoly_monic k
          have hdeg_rhs : (Polynomial.C c * fallPoly k).natDegree = k := by
            rw [Polynomial.natDegree_C_mul hc0, fallPoly_natDegree]
          have hlc_rhs : (Polynomial.C c * fallPoly k).leadingCoeff = c := by
            rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmon.leadingCoeff, mul_one]
          have hlt : S.degree < Q.degree := by
            apply Polynomial.degree_sub_lt_left
            · rw [Polynomial.degree_eq_natDegree hQ0,
                Polynomial.degree_eq_natDegree (mul_ne_zero (Polynomial.C_ne_zero.mpr hc0) hmon.ne_zero),
                hdeg_rhs]
            · exact hQ0
            · exact hlc_rhs.symm
          rw [Polynomial.degree_eq_natDegree hS0, Polynomial.degree_eq_natDegree hQ0] at hlt
          exact WithBot.coe_lt_coe.mp hlt
        exact ih S.natDegree (lt_of_lt_of_le hSdeg hQdeg) (lt_trans hSdeg hk) S le_rfl

lemma chebyshev_multiplicity_bound_a0 {D R : ℕ} (hD : 2 ≤ D) (a : ℕ → ℤ)
    (ha0 : a 0 = 1 ∨ a 0 = -1)
    (hab : ∀ j ≤ D, |a j| ≤ 1)
    (hvan : ∀ k < R, ∑ j ∈ Finset.range (D + 1), (a j : ℝ) * (j.choose k : ℝ) = 0) :
    R ≤ (Nat.sqrt D + 1) * Nat.clog 2 (2 * D + 1) := by
  by_contra hlt
  push Not at hlt
  set q := Nat.sqrt D + 1
  set b := Nat.clog 2 (2 * D + 1)
  have hRpos : 1 ≤ R := by
    have hq : 1 ≤ q := by omega
    have hb : 1 ≤ b := by
      have : 1 < 2 * D + 1 := by omega
      exact Nat.clog_pos (by omega) this
    have : 1 ≤ q * b := Nat.mul_pos hq hb
    omega
  set m := R - 1
  have hm_ge : q * b ≤ m := by omega
  have hm_lt : m < R := by omega
  set dR : ℝ := (D : ℝ)
  have hd_gt : (1 : ℝ) < dR := by dsimp [dR]; exact_mod_cast (by omega : 1 < D)
  have hd_sub_pos : (0 : ℝ) < dR - 1 := sub_pos.mpr hd_gt
  set lin : Polynomial ℝ :=
    Polynomial.C (2 / (dR - 1)) * Polynomial.X - Polynomial.C ((dR + 1) / (dR - 1))
  set P : Polynomial ℝ := (cheb m).comp lin
  have hlin_deg : lin.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact (Polynomial.natDegree_mul_le).trans (by simp)
  have hPdeg : P.natDegree < R := by
    have h1 : P.natDegree ≤ (cheb m).natDegree * lin.natDegree := Polynomial.natDegree_comp_le
    have h2 : (cheb m).natDegree ≤ m := cheb_natDegree_le m
    have h3 : (cheb m).natDegree * lin.natDegree ≤ m * 1 := Nat.mul_le_mul h2 hlin_deg
    omega
  have hsum0 : ∑ j ∈ Finset.range (D + 1), (a j : ℝ) * P.eval (j : ℝ) = 0 :=
    sum_poly_eq_zero_of_choose_eq_zero hvan P hPdeg
  rw [Finset.sum_range_succ'] at hsum0
  have ha0_abs : |(a 0 : ℝ)| = 1 := by
    rcases ha0 with h | h <;> simp [h]
  have hP0_eq : (a 0 : ℝ) * P.eval (0 : ℝ) =
      -∑ j ∈ Finset.range D, (a (j + 1) : ℝ) * P.eval ((j + 1 : ℕ) : ℝ) := by
    simp only [Nat.cast_zero] at hsum0
    linarith
  have hP0_le : |P.eval (0 : ℝ)| ≤ dR := by
    have h1 : |P.eval (0 : ℝ)| = |(a 0 : ℝ) * P.eval (0 : ℝ)| := by
      rw [abs_mul, ha0_abs, one_mul]
    rw [h1, hP0_eq, abs_neg]
    calc |∑ j ∈ Finset.range D, (a (j + 1) : ℝ) * P.eval ((j + 1 : ℕ) : ℝ)|
        ≤ ∑ j ∈ Finset.range D, |(a (j + 1) : ℝ) * P.eval ((j + 1 : ℕ) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range D, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hjlt : j < D := Finset.mem_range.mp hj
          have hab1 : |(a (j + 1) : ℝ)| ≤ 1 := by exact_mod_cast hab (j + 1) (by omega)
          have hu : |lin.eval ((j + 1 : ℕ) : ℝ)| ≤ 1 := by
            simp only [lin, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X]
            have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
            have hjD : ((j + 1 : ℕ) : ℝ) ≤ dR := by dsimp [dR]; exact_mod_cast (by omega : j + 1 ≤ D)
            rw [abs_le]
            constructor
            · rw [mul_comm (2 / (dR - 1)), ← mul_div_assoc, ← sub_div, le_div_iff₀ hd_sub_pos]; linarith
            · rw [mul_comm (2 / (dR - 1)), ← mul_div_assoc, ← sub_div, div_le_iff₀ hd_sub_pos]; linarith
          have hPev : |P.eval ((j + 1 : ℕ) : ℝ)| ≤ 1 := by
            rw [Polynomial.eval_comp]
            exact abs_cheb_eval_le_one m hu
          rw [abs_mul]
          calc |(a (j + 1) : ℝ)| * |P.eval ((j + 1 : ℕ) : ℝ)|
              ≤ 1 * 1 := mul_le_mul hab1 hPev (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = dR := by simp [dR]
  -- Lower bound |P.eval 0| > dR
  have hsqrt_gt : (1 : ℝ) < Real.sqrt dR := by
    rw [Real.lt_sqrt zero_le_one]
    linarith
  have hsqrt_sub_pos : (0 : ℝ) < Real.sqrt dR - 1 := sub_pos.mpr hsqrt_gt
  set s : ℝ := (Real.sqrt dR + 1) / (Real.sqrt dR - 1)
  have hs_gt_one : 1 < s := by
    rw [one_lt_div hsqrt_sub_pos]
    linarith
  have hs_ne : s ≠ 0 := ne_of_gt (lt_trans zero_lt_one hs_gt_one)
  have hsq : Real.sqrt dR ^ 2 = dR := Real.sq_sqrt (by linarith)
  have hlin0 : lin.eval (0 : ℝ) = -((s + s⁻¹) / 2) := by
    simp only [lin, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_zero, zero_sub]
    have hsp : Real.sqrt dR + 1 ≠ 0 := by linarith
    have hsm : Real.sqrt dR - 1 ≠ 0 := ne_of_gt hsqrt_sub_pos
    have hdm : dR - 1 ≠ 0 := ne_of_gt hd_sub_pos
    have hfac : (Real.sqrt dR - 1) * (Real.sqrt dR + 1) = dR - 1 := by nlinarith [hsq]
    dsimp [s]
    field_simp [hsp, hsm, hdm]
    nlinarith [hsq]
  have hP0_val : |P.eval (0 : ℝ)| = (s ^ m + (s⁻¹) ^ m) / 2 := by
    rw [Polynomial.eval_comp, hlin0, cheb_eval_neg, cheb_eval_half_add_inv m hs_ne, abs_mul]
    have h1 : |(-1 : ℝ) ^ m| = 1 := by simp
    have h2 : 0 ≤ (s ^ m + (s⁻¹) ^ m) / 2 := by positivity
    rw [h1, one_mul, abs_of_nonneg h2]
  have hq_gt : Real.sqrt dR < (q : ℝ) := by
    have hsqlt : D < q ^ 2 := by
      rw [sq]
      exact Nat.lt_succ_sqrt D
    rw [Real.sqrt_lt' (by positivity)]
    dsimp [dR]
    exact_mod_cast hsqlt
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hs_ge_step : 1 + 2 / (q : ℝ) ≤ s := by
    have h1 : s = 1 + 2 / (Real.sqrt dR - 1) := by
      dsimp [s]; field_simp [ne_of_gt hsqrt_sub_pos]; ring
    rw [h1]
    have h2 : Real.sqrt dR - 1 ≤ (q : ℝ) := by linarith
    have h3 : 2 / (q : ℝ) ≤ 2 / (Real.sqrt dR - 1) :=
      div_le_div_of_nonneg_left (by norm_num) hsqrt_sub_pos h2
    linarith
  have hstep_pow : (2 : ℝ) ≤ s ^ q := by
    have hbern : 1 + (q : ℝ) * (2 / (q : ℝ)) ≤ (1 + 2 / (q : ℝ)) ^ q := by
      have hge : (-2 : ℝ) ≤ 2 / (q : ℝ) := by
        have : (0 : ℝ) ≤ 2 / (q : ℝ) := by positivity
        linarith
      exact one_add_mul_le_pow hge q
    have hmul : (q : ℝ) * (2 / (q : ℝ)) = 2 := by field_simp [ne_of_gt hq_pos]
    have hpow : (1 + 2 / (q : ℝ)) ^ q ≤ s ^ q := pow_le_pow_left₀ (by positivity) hs_ge_step q
    linarith
  have hsm_gt : 2 * dR < s ^ m := by
    have h2b : 2 * D + 1 ≤ 2 ^ b := Nat.le_pow_clog (by omega) (2 * D + 1)
    have h2bR : 2 * dR < (2 : ℝ) ^ b := by
      have : (2 * D + 1 : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast h2b
      linarith
    have hpow1 : (2 : ℝ) ^ b ≤ (s ^ q) ^ b := pow_le_pow_left₀ (by positivity) hstep_pow b
    have hpow2 : (s ^ q) ^ b = s ^ (q * b) := (pow_mul s q b).symm
    have hpow3 : s ^ (q * b) ≤ s ^ m := pow_le_pow_right₀ hs_gt_one.le hm_ge
    linarith
  have hP0_gt : dR < |P.eval (0 : ℝ)| := by
    rw [hP0_val]
    have hinv_pos : 0 < (s⁻¹) ^ m := by positivity
    linarith
  linarith

lemma vanishing_shift_min {D R : ℕ} {a : ℕ → ℤ} (j0 : ℕ)
    (hmin : ∀ j < j0, a j = 0)
    (hvan : ∀ k < R, ∑ j ∈ Finset.range (D + 1), a j * (j.choose k : ℤ) = 0) :
    ∀ k < R, ∑ j ∈ Finset.range (D + 1),
      (if j + j0 ≤ D then a (j + j0) else 0) * (j.choose k : ℤ) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    set b : ℕ → ℤ := fun j => if j + j0 ≤ D then a (j + j0) else 0
    have hsplit : ∑ j ∈ Finset.range (D + 1), a j * (j.choose k : ℤ) =
        ∑ j ∈ Finset.range (D + 1), b j * ((j + j0).choose k : ℤ) := by
      by_cases hj0 : j0 ≤ D
      · have h1 : ∑ j ∈ Finset.range (D + 1), a j * (j.choose k : ℤ) =
            ∑ j ∈ Finset.range (D + 1 - j0), a (j + j0) * ((j + j0).choose k : ℤ) := by
          have hlen : D + 1 = j0 + (D + 1 - j0) := by omega
          conv_lhs => rw [hlen, Finset.sum_range_add]
          have hfirst : ∑ x ∈ Finset.range j0, a x * (x.choose k : ℤ) = 0 := by
            refine Finset.sum_eq_zero (fun x hx => ?_)
            rw [hmin x (Finset.mem_range.mp hx), zero_mul]
          rw [hfirst, zero_add]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          ring_nf
        have h2 : ∑ j ∈ Finset.range (D + 1), b j * ((j + j0).choose k : ℤ) =
            ∑ j ∈ Finset.range (D + 1 - j0), a (j + j0) * ((j + j0).choose k : ℤ) := by
          have hlen : D + 1 = (D + 1 - j0) + j0 := by omega
          conv_lhs => rw [hlen, Finset.sum_range_add]
          have hsecond : ∑ x ∈ Finset.range j0,
              b (D + 1 - j0 + x) * ((D + 1 - j0 + x + j0).choose k : ℤ) = 0 := by
            refine Finset.sum_eq_zero (fun x _ => ?_)
            have hgt : ¬ (D + 1 - j0 + x + j0 ≤ D) := by omega
            simp [b, hgt]
          rw [hsecond, add_zero]
          refine Finset.sum_congr rfl (fun x hx => ?_)
          have hle : x + j0 ≤ D := by have := Finset.mem_range.mp hx; omega
          simp [b, hle]
        rw [h1, h2]
      · have h1 : ∑ j ∈ Finset.range (D + 1), a j * (j.choose k : ℤ) = 0 := by
          refine Finset.sum_eq_zero (fun x hx => ?_)
          rw [hmin x (by have := Finset.mem_range.mp hx; omega), zero_mul]
        have h2 : ∑ j ∈ Finset.range (D + 1), b j * ((j + j0).choose k : ℤ) = 0 := by
          refine Finset.sum_eq_zero (fun x _ => ?_)
          have hgt : ¬ (x + j0 ≤ D) := by omega
          simp [b, hgt]
        rw [h1, h2]
    have h0 := hvan k hk
    rw [hsplit] at h0
    have hvand : ∀ j : ℕ, ((j + j0).choose k : ℤ) =
        ∑ m ∈ Finset.range (k + 1), (j.choose m : ℤ) * (j0.choose (k - m) : ℤ) := by
      intro j
      have := Nat.add_choose_eq j j0 k
      rw [this]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => j.choose u * j0.choose v)]
      push_cast
      rfl
    simp_rw [hvand, Finset.mul_sum] at h0
    rw [Finset.sum_comm] at h0
    rw [Finset.sum_range_succ] at h0
    have hrest : ∑ x ∈ Finset.range k,
        ∑ y ∈ Finset.range (D + 1), b y * ((y.choose x : ℤ) * (j0.choose (k - x) : ℤ)) = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      have hxk : x < k := Finset.mem_range.mp hx
      have hfactor : ∑ y ∈ Finset.range (D + 1),
          b y * ((y.choose x : ℤ) * (j0.choose (k - x) : ℤ)) =
          (∑ y ∈ Finset.range (D + 1), b y * (y.choose x : ℤ)) * (j0.choose (k - x) : ℤ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun y _ => by ring)
      rw [hfactor, ih x hxk (lt_trans hxk hk), zero_mul]
    rw [hrest, zero_add] at h0
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one] at h0
    exact h0

/-- Upper bound on vanishing order at x = 1 for any nonzero {-1, 0, 1} polynomial of degree <= D. -/
def multBound (D : ℕ) : ℕ := (Nat.sqrt D + 1) * Nat.clog 2 (2 * D + 1) + 1

lemma chebyshev_multiplicity_bound {D : ℕ} (hD : 2 ≤ D) {a : ℕ → ℤ}
    (hsupp : ∃ j ≤ D, a j ≠ 0)
    (hab : ∀ j ≤ D, |a j| ≤ 1)
    (hvan : ∀ k < multBound D, ∑ j ∈ Finset.range (D + 1), a j * (j.choose k : ℤ) = 0) :
    False := by
  classical
  set j0 := Nat.find hsupp
  have hj0_spec : j0 ≤ D ∧ a j0 ≠ 0 := Nat.find_spec hsupp
  have hj0_min : ∀ j < j0, a j = 0 := by
    intro j hj
    by_contra hne
    have : j ≤ D ∧ a j ≠ 0 := ⟨by omega, hne⟩
    exact Nat.find_min hsupp hj this
  set b : ℕ → ℤ := fun j => if j + j0 ≤ D then a (j + j0) else 0
  have hb0 : b 0 = 1 ∨ b 0 = -1 := by
    have hle : |a j0| ≤ 1 := hab j0 hj0_spec.1
    rw [abs_le] at hle
    have hne : a j0 ≠ 0 := hj0_spec.2
    have hbv : b 0 = a j0 := by simp [b, hj0_spec.1]
    rw [hbv]
    omega
  have hbb : ∀ j ≤ D, |b j| ≤ 1 := by
    intro j _
    dsimp [b]
    split_ifs with h
    · exact hab (j + j0) h
    · simp
  have hbvan_int := vanishing_shift_min j0 hj0_min hvan
  have hbvan_real : ∀ k < multBound D,
      ∑ j ∈ Finset.range (D + 1), (b j : ℝ) * (j.choose k : ℝ) = 0 := by
    intro k hk
    have := hbvan_int k hk
    exact_mod_cast this
  have hle := chebyshev_multiplicity_bound_a0 hD b hb0 hbb hbvan_real
  unfold multBound at hle
  omega

/-- Binomial-moment map of order r on {0,1}^{D+1}. -/
def momentVal (D : ℕ) (p : Fin (D + 1) → Bool) (k : ℕ) : ℤ :=
  ∑ j : Fin (D + 1), (if p j then (1 : ℤ) else 0) * (j.1.choose k : ℤ)

def momentPrefix (D r : ℕ) (p : Fin (D + 1) → Bool) : Fin r → ℤ :=
  fun k => momentVal D p k.1

lemma momentPrefix_injective {D : ℕ} (hD : 2 ≤ D) :
    Function.Injective (momentPrefix D (multBound D)) := by
  intro p q hpq
  by_contra hne
  have hex : ∃ j : Fin (D + 1), p j ≠ q j := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  set a : ℕ → ℤ := fun j =>
    if h : j < D + 1 then
      (if p ⟨j, h⟩ then (1 : ℤ) else 0) - (if q ⟨j, h⟩ then (1 : ℤ) else 0)
    else 0
  have hsupp : ∃ j ≤ D, a j ≠ 0 := by
    obtain ⟨j, hj⟩ := hex
    refine ⟨j.1, by omega, ?_⟩
    simp only [a, j.2, dite_true]
    cases hp : p j <;> cases hq : q j <;> simp_all
  have hab : ∀ j ≤ D, |a j| ≤ 1 := by
    intro j hj
    have hlt : j < D + 1 := by omega
    simp only [a, hlt, dite_true]
    cases p ⟨j, hlt⟩ <;> cases q ⟨j, hlt⟩ <;> decide
  have hvan : ∀ k < multBound D, ∑ j ∈ Finset.range (D + 1), a j * (j.choose k : ℤ) = 0 := by
    intro k hk
    have h1 := congrFun hpq ⟨k, hk⟩
    simp only [momentPrefix, momentVal] at h1
    have hsum : ∑ j ∈ Finset.range (D + 1), a j * (j.choose k : ℤ) =
        ∑ j : Fin (D + 1), a j.1 * (j.1.choose k : ℤ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => a j * (j.choose k : ℤ)) (D + 1)]
    rw [hsum]
    have hsub : ∑ j : Fin (D + 1), a j.1 * (j.1.choose k : ℤ) =
        (∑ j : Fin (D + 1), (if p j then (1 : ℤ) else 0) * (j.1.choose k : ℤ)) -
        (∑ j : Fin (D + 1), (if q j then (1 : ℤ) else 0) * (j.1.choose k : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [a, j.2, dite_true]
      ring
    rw [hsub, h1, sub_self]
  exact chebyshev_multiplicity_bound hD hsupp hab hvan

/-- Pigeonhole on fibers: if (2^s)^(multBound D) < 2^(D+1), some order r < multBound D
    has a momentPrefix fiber whose next momentVal takes at least 2^s + 1 distinct values. -/
lemma exists_large_moment_fiber {D s : ℕ} (hD : 2 ≤ D)
    (hbound : s * multBound D < D + 1) :
    ∃ r < multBound D, ∃ F : Finset (Fin (D + 1) → Bool),
      (∀ p ∈ F, ∀ q ∈ F, momentPrefix D r p = momentPrefix D r q) ∧
      2 ^ s + 1 ≤ (F.image (fun p => momentVal D p r)).card := by
  classical
  let R := multBound D
  let S := Fin (D + 1) → Bool
  let fib (r : ℕ) (p : S) : Finset S :=
    Finset.univ.filter (fun q => momentPrefix D r q = momentPrefix D r p)
  have hS_ne : (Finset.univ : Finset S).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  let M (r : ℕ) : ℕ :=
    (Finset.image (fun p : S => (fib r p).card) (Finset.univ : Finset S)).max'
      (Finset.image_nonempty.mpr hS_ne)
  have hM_ge : ∀ r (p : S), (fib r p).card ≤ M r := by
    intro r p
    exact Finset.le_max' (Finset.image (fun q : S => (fib r q).card) (Finset.univ : Finset S))
      (fib r p).card (Finset.mem_image_of_mem (fun q : S => (fib r q).card) (Finset.mem_univ p))
  have hM_exists : ∀ r, ∃ p : S, (fib r p).card = M r := by
    intro r
    have hmem := Finset.max'_mem
      (Finset.image (fun p : S => (fib r p).card) (Finset.univ : Finset S))
      (Finset.image_nonempty.mpr hS_ne)
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hmem
    exact ⟨p, hp⟩
  have hM0 : M 0 = 2 ^ (D + 1) := by
    have hfib0 : ∀ p : S, fib 0 p = Finset.univ := by
      intro p
      ext q
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      funext k
      exact Fin.elim0 k
    have hcard : ∀ p : S, (fib 0 p).card = 2 ^ (D + 1) := by
      intro p
      rw [hfib0 p, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    obtain ⟨p, hp⟩ := hM_exists 0
    rw [← hp, hcard p]
  have hMR : M R = 1 := by
    obtain ⟨p, hp⟩ := hM_exists R
    rw [← hp]
    have hfibR : fib R p = {p} := by
      ext q
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => momentPrefix_injective hD h, fun h => by rw [h]⟩
    rw [hfibR, Finset.card_singleton]
  by_contra hno
  push Not at hno
  have hstep : ∀ r < R, M r ≤ 2 ^ s * M (r + 1) := by
    intro r hr
    obtain ⟨p0, hp0⟩ := hM_exists r
    let F := fib r p0
    have hFpref : ∀ p ∈ F, ∀ q ∈ F, momentPrefix D r p = momentPrefix D r q := by
      intro p hp q hq
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      exact hp'.trans hq'.symm
    have hVcard : (F.image (fun p => momentVal D p r)).card ≤ 2 ^ s := by
      have := hno r hr F hFpref
      omega
    have hpart : F.card =
        ∑ v ∈ F.image (fun p => momentVal D p r),
          (F.filter (fun p => momentVal D p r = v)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        constructor
        · intro hp
          exact ⟨momentVal D p r, ⟨p, hp, rfl⟩, hp, rfl⟩
        · rintro ⟨_, _, hp, _⟩
          exact hp
      · intro v1 _ v2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 := (Finset.mem_filter.mp hp1).2
        have h2 := (Finset.mem_filter.mp hp2).2
        exact hne (h1.symm.trans h2)
    have hsub_le : ∀ v ∈ F.image (fun p => momentVal D p r),
        (F.filter (fun p => momentVal D p r = v)).card ≤ M (r + 1) := by
      intro v hv
      obtain ⟨pv, hpvF, hpvv⟩ := Finset.mem_image.mp hv
      have hsub : F.filter (fun p => momentVal D p r = v) ⊆ fib (r + 1) pv := by
        intro q hq
        have hqF := (Finset.mem_filter.mp hq).1
        have hqv := (Finset.mem_filter.mp hq).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        funext k
        by_cases hk : k.1 < r
        · exact congrFun (hFpref q hqF pv hpvF) ⟨k.1, hk⟩
        · have hkr : k.1 = r := by omega
          simp only [momentPrefix, hkr]
          exact hqv.trans hpvv.symm
      exact (Finset.card_le_card hsub).trans (hM_ge (r + 1) pv)
    calc M r = F.card := hp0.symm
      _ = ∑ v ∈ F.image (fun p => momentVal D p r),
            (F.filter (fun p => momentVal D p r = v)).card := hpart
      _ ≤ ∑ _v ∈ F.image (fun p => momentVal D p r), M (r + 1) := Finset.sum_le_sum hsub_le
      _ = (F.image (fun p => momentVal D p r)).card * M (r + 1) := by simp
      _ ≤ 2 ^ s * M (r + 1) := Nat.mul_le_mul_right _ hVcard
  have hind : ∀ t ≤ R, M 0 ≤ (2 ^ s) ^ t * M t := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := hstep t (by omega)
      calc M 0 ≤ (2 ^ s) ^ t * M t := h1
        _ ≤ (2 ^ s) ^ t * (2 ^ s * M (t + 1)) := Nat.mul_le_mul_left _ h2
        _ = (2 ^ s) ^ (t + 1) * M (t + 1) := by ring
  have hfinal := hind R le_rfl
  rw [hM0, hMR, mul_one, ← pow_mul] at hfinal
  have hlt_pow : 2 ^ (s * R) < 2 ^ (D + 1) := Nat.pow_lt_pow_right (by omega) hbound
  omega

/-- Interval halving on finite sets of integers: any set of size >= 2^K + 1 yields
    K + 1 pairs (p_t, q_t) with positive differences doubling at each step. -/
lemma exists_geom_chain :
    ∀ (K : ℕ) (V : Finset ℤ), 2 ^ K + 1 ≤ V.card →
      ∃ p q : Fin (K + 1) → ℤ,
        (∀ t, p t ∈ V ∧ q t ∈ V) ∧
        0 < p 0 - q 0 ∧
        ∀ t : Fin K, 2 * (p t.castSucc - q t.castSucc) ≤ p t.succ - q t.succ
  | 0, V, hV => by
    have hne : V.Nonempty := Finset.card_pos.mp (by omega)
    let a := V.min' hne
    let b := V.max' hne
    have ha : a ∈ V := Finset.min'_mem V hne
    have hb : b ∈ V := Finset.max'_mem V hne
    have hab : a < b := by
      by_contra hle
      push Not at hle
      have hsub : V ⊆ {a} := by
        intro x hx
        rw [Finset.mem_singleton]
        have h1 : a ≤ x := Finset.min'_le V x hx
        have h2 : x ≤ b := Finset.le_max' V x hx
        omega
      have hc := Finset.card_le_card hsub
      simp at hc
      omega
    refine ⟨fun _ => b, fun _ => a, fun _ => ⟨hb, ha⟩, by dsimp only; omega, fun t => Fin.elim0 t⟩
  | K + 1, V, hV => by
    have hne : V.Nonempty := Finset.card_pos.mp (by
      have : 1 ≤ 2 ^ (K + 1) := Nat.one_le_two_pow
      omega)
    let a := V.min' hne
    let b := V.max' hne
    have ha : a ∈ V := Finset.min'_mem V hne
    have hb : b ∈ V := Finset.max'_mem V hne
    let m : ℤ := (a + b) / 2
    let VL := V.filter (fun x => x ≤ m)
    let VR := V.filter (fun x => m < x)
    have hdisj : Disjoint VL VR := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      omega
    have hunion : VL ∪ VR = V := by
      ext x
      simp only [VL, VR, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases hxm : x ≤ m
        · exact Or.inl ⟨hx, hxm⟩
        · exact Or.inr ⟨hx, by omega⟩
    have hcards : VL.card + VR.card = V.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hchoice : (∃ W : Finset ℤ, W ⊆ V ∧ 2 ^ K + 1 ≤ W.card ∧
        ∀ x ∈ W, ∀ y ∈ W, 2 * (x - y) ≤ b - a) := by
      by_cases hL : 2 ^ K + 1 ≤ VL.card
      · refine ⟨VL, Finset.filter_subset _ _, hL, fun x hx y hy => ?_⟩
        have hxV := (Finset.mem_filter.mp hx).1
        have hxm := (Finset.mem_filter.mp hx).2
        have hyV := (Finset.mem_filter.mp hy).1
        have hya : a ≤ y := Finset.min'_le V y hyV
        omega
      · have hR : 2 ^ K + 1 ≤ VR.card := by
          have : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
          omega
        refine ⟨VR, Finset.filter_subset _ _, hR, fun x hx y hy => ?_⟩
        have hxV := (Finset.mem_filter.mp hx).1
        have hyV := (Finset.mem_filter.mp hy).1
        have hym := (Finset.mem_filter.mp hy).2
        have hxb : x ≤ b := Finset.le_max' V x hxV
        omega
    obtain ⟨W, hWV, hWcard, hWdiam⟩ := hchoice
    obtain ⟨p', q', hmem', hpos', hstep'⟩ := exists_geom_chain K W hWcard
    refine ⟨Fin.snoc p' b, Fin.snoc q' a, ?_, ?_, ?_⟩
    · intro t
      refine Fin.lastCases ?_ ?_ t
      · simp [Fin.snoc_last, hb, ha]
      · intro i
        simp only [Fin.snoc_castSucc]
        exact ⟨hWV (hmem' i).1, hWV (hmem' i).2⟩
    · have h0 : (0 : Fin (K + 2)) = (0 : Fin (K + 1)).castSucc := rfl
      rw [h0, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hpos'
    · intro t
      refine Fin.lastCases ?_ ?_ t
      · rw [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]
        exact hWdiam _ (hmem' (Fin.last K)).1 _ (hmem' (Fin.last K)).2
      · intro i
        simp only [Fin.snoc_castSucc, Fin.succ_castSucc]
        exact hstep' i

/-- Limit of (sum_{j=0}^D c_j x^j) / (1 - x)^r as x -> 1^- when binomial moments vanish below r. -/
lemma tendsto_poly_div_one_sub_pow {D r : ℕ} (c : Fin (D + 1) → ℤ) (Lval : ℤ)
    (hvan : ∀ k < r, ∑ j : Fin (D + 1), c j * (j.1.choose k : ℤ) = 0)
    (hlead : (-1 : ℤ) ^ r * (∑ j : Fin (D + 1), c j * (j.1.choose r : ℤ)) = Lval) :
    Tendsto
      (fun x : ℝ => (∑ j : Fin (D + 1), (c j : ℝ) * x ^ j.1) / (1 - x) ^ r)
      (𝓝[<] (1 : ℝ)) (𝓝 (Lval : ℝ)) := by
  let coeff (k : ℕ) : ℝ :=
    (-1 : ℝ) ^ k * ∑ j : Fin (D + 1), (c j : ℝ) * (j.1.choose k : ℝ)
  have hpoly : ∀ x : ℝ, ∑ j : Fin (D + 1), (c j : ℝ) * x ^ j.1 =
      ∑ k ∈ Finset.range (D + 1), coeff k * (1 - x) ^ k := by
    intro x
    have hterm : ∀ j : Fin (D + 1), (c j : ℝ) * x ^ j.1 =
        ∑ k ∈ Finset.range (D + 1),
          (c j : ℝ) * ((-1 : ℝ) ^ k * (j.1.choose k : ℝ) * (1 - x) ^ k) := by
      intro j
      have hxb : x = 1 - (1 - x) := by ring
      conv_lhs => rw [hxb]
      rw [sub_eq_add_neg, add_comm, add_pow]
      have hsum_eq : ∑ m ∈ Finset.range (j.1 + 1), (-(1 - x)) ^ m * 1 ^ (j.1 - m) * (j.1.choose m) =
          ∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * (j.1.choose k : ℝ) * (1 - x) ^ k := by
        symm
        rw [← Finset.sum_subset (Finset.range_mono (by omega : j.1 + 1 ≤ D + 1))]
        · refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [show -(1 - x) = (-1 : ℝ) * (1 - x) by ring, mul_pow, one_pow, mul_one]
          ring
        · intro k _ hk
          have hgt : j.1 < k := by
            simp only [Finset.mem_range] at hk
            omega
          simp [Nat.choose_eq_zero_of_lt hgt]
      rw [hsum_eq, Finset.mul_sum]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    dsimp [coeff]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  have hcoeff_zero : ∀ k < r, coeff k = 0 := by
    intro k hk
    dsimp [coeff]
    have hzk : ∑ j : Fin (D + 1), (c j : ℝ) * (j.1.choose k : ℝ) = 0 := by
      exact_mod_cast hvan k hk
    rw [hzk, mul_zero]
  have hcoeff_r : coeff r = (Lval : ℝ) := by
    dsimp [coeff]
    exact_mod_cast hlead
  let Rpoly (x : ℝ) : ℝ :=
    ∑ k ∈ Finset.range (D + 1),
      if r ≤ k then coeff k * (1 - x) ^ (k - r) else 0
  have hEq : ∀ x : ℝ, x < 1 →
      (∑ j : Fin (D + 1), (c j : ℝ) * x ^ j.1) / (1 - x) ^ r = Rpoly x := by
    intro x hx
    have hpos : (1 - x) ^ r ≠ 0 := pow_ne_zero r (sub_ne_zero.mpr (ne_of_gt hx))
    rw [hpoly x, div_eq_iff hpos]
    dsimp [Rpoly]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs with hkr
    · rw [show coeff k * (1 - x) ^ (k - r) * (1 - x) ^ r =
          coeff k * ((1 - x) ^ (k - r) * (1 - x) ^ r) by ring,
        ← pow_add, Nat.sub_add_cancel hkr]
    · rw [hcoeff_zero k (by omega), zero_mul, zero_mul]
  have hRlim : Tendsto Rpoly (𝓝[<] (1 : ℝ)) (𝓝 (Lval : ℝ)) := by
    have hcont : Continuous Rpoly := by
      dsimp [Rpoly]
      have hgen : ∀ S : Finset ℕ, Continuous (fun x : ℝ =>
          ∑ k ∈ S, if r ≤ k then coeff k * (1 - x) ^ (k - r) else 0) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          have hfn : (fun x : ℝ => ∑ k ∈ insert a s, if r ≤ k then coeff k * (1 - x) ^ (k - r) else 0) =
              (fun x : ℝ => (if r ≤ a then coeff a * (1 - x) ^ (a - r) else 0) +
                ∑ k ∈ s, if r ≤ k then coeff k * (1 - x) ^ (k - r) else 0) := by
            funext x
            exact Finset.sum_insert ha
          rw [hfn]
          have hterm : Continuous (fun x : ℝ => if r ≤ a then coeff a * (1 - x) ^ (a - r) else 0) := by
            by_cases hra : r ≤ a
            · have h1 : (fun x : ℝ => if r ≤ a then coeff a * (1 - x) ^ (a - r) else 0) =
                  (fun x : ℝ => coeff a * (1 - x) ^ (a - r)) := by funext x; exact if_pos hra
              rw [h1]
              exact continuous_const.mul ((continuous_const.sub continuous_id).pow _)
            · have h1 : (fun x : ℝ => if r ≤ a then coeff a * (1 - x) ^ (a - r) else 0) =
                  (fun _ : ℝ => (0 : ℝ)) := by funext x; exact if_neg hra
              rw [h1]
              exact continuous_const
          exact hterm.add ih
      exact hgen (Finset.range (D + 1))
    have hval : Rpoly 1 = (Lval : ℝ) := by
      dsimp [Rpoly]
      by_cases hrD : r < D + 1
      · rw [Finset.sum_eq_single r]
        · simp [hcoeff_r]
        · intro k _ hkr
          split_ifs with hle
          · have hpos : 0 < k - r := by omega
            simp [zero_pow (by omega : k - r ≠ 0)]
          · rfl
        · intro hrn; exact absurd (Finset.mem_range.mpr hrD) hrn
      · have hzero : coeff r = 0 := by
          dsimp [coeff]
          have : ∑ j : Fin (D + 1), (c j : ℝ) * (j.1.choose r : ℝ) = 0 := by
            refine Finset.sum_eq_zero (fun j _ => ?_)
            have hlt : j.1 < r := by omega
            simp [Nat.choose_eq_zero_of_lt hlt]
          rw [this, mul_zero]
        have hL0 : (Lval : ℝ) = 0 := hcoeff_r.symm.trans hzero
        rw [hL0]
        refine Finset.sum_eq_zero (fun k hk => ?_)
        have hklt : k < D + 1 := Finset.mem_range.mp hk
        have hnot : ¬ (r ≤ k) := by omega
        simp [hnot]
    rw [← hval]
    exact (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  refine hRlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (hEq x hx).symm

/-- Degree parameter D(d) = (200 * d * (Nat.clog 2 (d + 2) + 1))^2 = O(d^2 (log d)^2). -/
def polyDeg (d : ℕ) : ℕ :=
  let b := Nat.clog 2 (d + 2) + 1
  (200 * d * b) ^ 2

lemma polyDeg_ge_two {d : ℕ} (hd : 3 ≤ d) : 2 ≤ polyDeg d := by
  unfold polyDeg
  have hb : 1 ≤ Nat.clog 2 (d + 2) + 1 := by omega
  have h1 : 200 * d * (Nat.clog 2 (d + 2) + 1) ≥ 600 := by nlinarith
  nlinarith

lemma polyDeg_satisfies_bound {d : ℕ} (hd : 3 ≤ d) :
    (3 * d) * multBound (polyDeg d) < polyDeg d + 1 := by
  set b := Nat.clog 2 (d + 2) + 1
  have hb3 : 3 ≤ b := by
    have : 2 ≤ Nat.clog 2 (d + 2) := by
      by_contra hlt
      have hle1 : Nat.clog 2 (d + 2) ≤ 1 := by omega
      have hpow : d + 2 ≤ 2 ^ 1 :=
        (Nat.le_pow_clog (by omega : 1 < 2) (d + 2)).trans (Nat.pow_le_pow_right (by omega) hle1)
      omega
    omega
  have hd_le : d + 2 ≤ 2 ^ (b - 1) := by
    have := Nat.le_pow_clog (by omega : 1 < 2) (d + 2)
    simpa [b] using this
  have hd_pow : d ≤ 2 ^ b := by
    have : 2 ^ (b - 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hb_pow : b ≤ 2 ^ b := le_of_lt (Nat.lt_two_pow_self)
  have hD_eq : polyDeg d = (200 * d * b) ^ 2 := rfl
  have hsqrt : Nat.sqrt (polyDeg d) = 200 * d * b := by
    rw [hD_eq, Nat.sqrt_eq']
  have hclog_le : Nat.clog 2 (2 * polyDeg d + 1) ≤ 10 * b := by
    refine Nat.clog_le_iff_le_pow (by omega : 1 < 2) |>.mpr ?_
    rw [hD_eq]
    have hdb : 1 ≤ d ^ 2 * b ^ 2 :=
      Nat.mul_pos (pow_pos (by omega : 0 < d) 2) (pow_pos (by omega : 0 < b) 2)
    have h2 : 2 * (200 * d * b) ^ 2 + 1 ≤ 2 ^ 17 * (d ^ 2 * b ^ 2) := by
      have hexp : 2 * (200 * d * b) ^ 2 = 80000 * (d ^ 2 * b ^ 2) := by ring
      have h17 : 2 ^ 17 = 131072 := by norm_num
      linarith
    have h3 : d ^ 2 * b ^ 2 ≤ (2 ^ b) ^ 2 * (2 ^ b) ^ 2 := by
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hd_pow 2) (Nat.pow_le_pow_left hb_pow 2)
    have h4 : 2 ^ 17 * ((2 ^ b) ^ 2 * (2 ^ b) ^ 2) = 2 ^ (4 * b + 17) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1; ring
    have h5 : 2 ^ (4 * b + 17) ≤ 2 ^ (10 * b) := Nat.pow_le_pow_right (by omega) (by omega)
    calc 2 * (200 * d * b) ^ 2 + 1
        ≤ 2 ^ 17 * (d ^ 2 * b ^ 2) := h2
      _ ≤ 2 ^ 17 * ((2 ^ b) ^ 2 * (2 ^ b) ^ 2) := Nat.mul_le_mul_left _ h3
      _ = 2 ^ (4 * b + 17) := h4
      _ ≤ 2 ^ (10 * b) := h5
  have hR_le : multBound (polyDeg d) ≤ 2020 * d * b ^ 2 := by
    unfold multBound
    rw [hsqrt]
    have h1 : (200 * d * b + 1) * Nat.clog 2 (2 * polyDeg d + 1) + 1
        ≤ (200 * d * b + 1) * (10 * b) + 1 := by
      gcongr
    have h2 : (200 * d * b + 1) * (10 * b) + 1 = 2000 * d * b ^ 2 + 10 * b + 1 := by ring
    have h3 : 10 * b + 1 ≤ 20 * d * b ^ 2 := by nlinarith
    linarith
  have h4 : (3 * d) * multBound (polyDeg d) ≤ (3 * d) * (2020 * d * b ^ 2) :=
    Nat.mul_le_mul_left _ hR_le
  have h5 : (3 * d) * (2020 * d * b ^ 2) = 6060 * (d ^ 2 * b ^ 2) := by ring
  have h6 : polyDeg d = 40000 * (d ^ 2 * b ^ 2) := by rw [hD_eq]; ring
  have hpos : 1 ≤ d ^ 2 * b ^ 2 :=
    Nat.mul_pos (pow_pos (by omega : 0 < d) 2) (pow_pos (by omega : 0 < b) 2)
  linarith

/-- Packaged family of 2d polynomials of degree <= polyDeg d with coefficients in {-1, 0, 1},
    common vanishing order rStar at x = 1, and geometrically growing leading coefficients. -/
structure PolyFamily (d : ℕ) where
  rStar : ℕ
  HF : Fin d → Fin (polyDeg d + 1) → ℤ
  HG : Fin d → Fin (polyDeg d + 1) → ℤ
  cF : Fin d → ℕ
  cG : Fin d → ℕ
  hF_bound : ∀ i j, |HF i j| ≤ 1
  hG_bound : ∀ i j, |HG i j| ≤ 1
  hcF0 : (hd : 0 < d) → 0 < cF ⟨0, hd⟩
  hcF_step : ∀ (i : ℕ) (hi : i + 1 < d), 2 * cF ⟨i, by omega⟩ ≤ cF ⟨i + 1, hi⟩
  hcG_step : ∀ (i : ℕ) (hi : i + 1 < d), 2 * cG ⟨i, by omega⟩ ≤ cG ⟨i + 1, hi⟩
  hcG0 : (hd : 0 < d) → 4 * (96 * d + 16) * cF ⟨d - 1, by omega⟩ ≤ cG ⟨0, hd⟩
  hF_lim : ∀ i : Fin d,
    Tendsto (fun x : ℝ => (∑ j : Fin (polyDeg d + 1), (HF i j : ℝ) * x ^ j.1) / (1 - x) ^ rStar)
      (𝓝[<] (1 : ℝ)) (𝓝 (cF i : ℝ))
  hG_lim : ∀ i : Fin d,
    Tendsto (fun x : ℝ => (∑ j : Fin (polyDeg d + 1), (HG i j : ℝ) * x ^ j.1) / (1 - x) ^ rStar)
      (𝓝[<] (1 : ℝ)) (𝓝 (cG i : ℝ))

lemma pow_two_ge_linear {d : ℕ} (hd : 20 ≤ d) : 4 * (96 * d + 16) ≤ 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

/-- Main existence theorem: for every d >= 20, there exists a PolyFamily d. -/
theorem exists_poly_family {d : ℕ} (hd : 20 ≤ d) : Nonempty (PolyFamily d) := by
  classical
  have hd3 : 3 ≤ d := by omega
  have hD2 : 2 ≤ polyDeg d := polyDeg_ge_two hd3
  obtain ⟨r, _, F, hFpref, hVcard⟩ :=
    exists_large_moment_fiber hD2 (polyDeg_satisfies_bound hd3)
  let V := F.image (fun p => momentVal (polyDeg d) p r)
  obtain ⟨pv, qv, hmem, hpos0, hstep⟩ := exists_geom_chain (3 * d) V hVcard
  have hpick : ∀ t : Fin (3 * d + 1),
      ∃ p q : Fin (polyDeg d + 1) → Bool,
        p ∈ F ∧ q ∈ F ∧
        momentVal (polyDeg d) p r = pv t ∧
        momentVal (polyDeg d) q r = qv t := by
    intro t
    obtain ⟨p, hpF, hpv⟩ := Finset.mem_image.mp (hmem t).1
    obtain ⟨q, hqF, hqv⟩ := Finset.mem_image.mp (hmem t).2
    exact ⟨p, q, hpF, hqF, hpv, hqv⟩
  choose pf qf hpfF hqfF hpfv hqfv using hpick
  let diffPoly (t : Fin (3 * d + 1)) (j : Fin (polyDeg d + 1)) : ℤ :=
    if Even r then
      (if pf t j then 1 else 0) - (if qf t j then 1 else 0)
    else
      (if qf t j then 1 else 0) - (if pf t j then 1 else 0)
  let leadNat (t : Fin (3 * d + 1)) : ℕ := (pv t - qv t).toNat
  have hdiff_pos : ∀ t : Fin (3 * d + 1), 0 < pv t - qv t := by
    intro t
    have hind : ∀ k (hk : k < 3 * d + 1), 0 < pv ⟨k, hk⟩ - qv ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact hpos0
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hstep ⟨k, by omega⟩
        change 2 * (pv ⟨k, by omega⟩ - qv ⟨k, by omega⟩) ≤ pv ⟨k + 1, hk⟩ - qv ⟨k + 1, hk⟩ at h2
        omega
    exact hind t.1 t.2
  have hlead_cast : ∀ t : Fin (3 * d + 1), (leadNat t : ℤ) = pv t - qv t := by
    intro t
    exact Int.toNat_of_nonneg (le_of_lt (hdiff_pos t))
  have hlead_step : ∀ (k : ℕ) (hk : k + 1 < 3 * d + 1),
      2 * leadNat ⟨k, by omega⟩ ≤ leadNat ⟨k + 1, hk⟩ := by
    intro k hk
    have h1 := hstep ⟨k, by omega⟩
    change 2 * (pv ⟨k, by omega⟩ - qv ⟨k, by omega⟩) ≤ pv ⟨k + 1, hk⟩ - qv ⟨k + 1, hk⟩ at h1
    have hc1 := hlead_cast ⟨k, by omega⟩
    have hc2 := hlead_cast ⟨k + 1, hk⟩
    omega
  have hlead_pow : ∀ (a s : ℕ) (has : a + s < 3 * d + 1),
      2 ^ s * leadNat ⟨a, by omega⟩ ≤ leadNat ⟨a + s, has⟩ := by
    intro a s
    induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro has
      have h1 := ih (by omega)
      have h2 := hlead_step (a + s) has
      calc 2 ^ (s + 1) * leadNat ⟨a, by omega⟩
          = 2 * (2 ^ s * leadNat ⟨a, by omega⟩) := by ring
        _ ≤ 2 * leadNat ⟨a + s, by omega⟩ := Nat.mul_le_mul_left 2 h1
        _ ≤ leadNat ⟨a + s + 1, has⟩ := h2
  have hdiff_bound : ∀ t j, |diffPoly t j| ≤ 1 := by
    intro t j
    dsimp [diffPoly]
    split_ifs <;> cases pf t j <;> cases qf t j <;> decide
  have hdiff_lim : ∀ t : Fin (3 * d + 1),
      Tendsto
        (fun x : ℝ => (∑ j : Fin (polyDeg d + 1), (diffPoly t j : ℝ) * x ^ j.1) / (1 - x) ^ r)
        (𝓝[<] (1 : ℝ)) (𝓝 (leadNat t : ℝ)) := by
    intro t
    have hvan : ∀ k < r, ∑ j : Fin (polyDeg d + 1), diffPoly t j * (j.1.choose k : ℤ) = 0 := by
      intro k hk
      have heq := congrFun (hFpref (pf t) (hpfF t) (qf t) (hqfF t)) ⟨k, hk⟩
      simp only [momentPrefix, momentVal] at heq
      dsimp [diffPoly]
      split_ifs
      · have : ∑ j : Fin (polyDeg d + 1),
            ((if pf t j then (1 : ℤ) else 0) - (if qf t j then 1 else 0)) * (j.1.choose k : ℤ) =
            (∑ j : Fin (polyDeg d + 1), (if pf t j then (1 : ℤ) else 0) * (j.1.choose k : ℤ)) -
            (∑ j : Fin (polyDeg d + 1), (if qf t j then (1 : ℤ) else 0) * (j.1.choose k : ℤ)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [this, heq, sub_self]
      · have : ∑ j : Fin (polyDeg d + 1),
            ((if qf t j then (1 : ℤ) else 0) - (if pf t j then 1 else 0)) * (j.1.choose k : ℤ) =
            (∑ j : Fin (polyDeg d + 1), (if qf t j then (1 : ℤ) else 0) * (j.1.choose k : ℤ)) -
            (∑ j : Fin (polyDeg d + 1), (if pf t j then (1 : ℤ) else 0) * (j.1.choose k : ℤ)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [this, heq, sub_self]
    have hlead : (-1 : ℤ) ^ r *
        (∑ j : Fin (polyDeg d + 1), diffPoly t j * (j.1.choose r : ℤ)) = (leadNat t : ℤ) := by
      rw [hlead_cast t]
      dsimp [diffPoly]
      split_ifs with hev
      · have hsign : (-1 : ℤ) ^ r = 1 := Even.neg_one_pow hev
        have hsub : ∑ j : Fin (polyDeg d + 1),
            ((if pf t j then (1 : ℤ) else 0) - (if qf t j then 1 else 0)) * (j.1.choose r : ℤ) =
            momentVal (polyDeg d) (pf t) r - momentVal (polyDeg d) (qf t) r := by
          simp only [momentVal, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [hsign, one_mul, hsub, hpfv t, hqfv t]
      · have hodd : Odd r := Nat.not_even_iff_odd.mp hev
        have hsign : (-1 : ℤ) ^ r = -1 := Odd.neg_one_pow hodd
        have hsub : ∑ j : Fin (polyDeg d + 1),
            ((if qf t j then (1 : ℤ) else 0) - (if pf t j then 1 else 0)) * (j.1.choose r : ℤ) =
            momentVal (polyDeg d) (qf t) r - momentVal (polyDeg d) (pf t) r := by
          simp only [momentVal, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [hsign, hsub, hpfv t, hqfv t]
        ring
    have hlim := tendsto_poly_div_one_sub_pow (diffPoly t) (leadNat t : ℤ) hvan hlead
    simpa using hlim
  refine ⟨{
    rStar := r
    HF := fun i => diffPoly ⟨i.1, by omega⟩
    HG := fun i => diffPoly ⟨2 * d - 1 + i.1, by omega⟩
    cF := fun i => leadNat ⟨i.1, by omega⟩
    cG := fun i => leadNat ⟨2 * d - 1 + i.1, by omega⟩
    hF_bound := fun i j => hdiff_bound ⟨i.1, by omega⟩ j
    hG_bound := fun i j => hdiff_bound ⟨2 * d - 1 + i.1, by omega⟩ j
    hcF0 := fun _ => by
      have h1 := hdiff_pos ⟨0, by omega⟩
      have h2 := hlead_cast ⟨0, by omega⟩
      dsimp only
      omega
    hcF_step := fun i hi => hlead_step i (by omega)
    hcG_step := fun i hi => by
      have h1 := hlead_step (2 * d - 1 + i) (by omega)
      have heq : (⟨2 * d - 1 + i + 1, by omega⟩ : Fin (3 * d + 1)) =
          ⟨2 * d - 1 + (i + 1), by omega⟩ := by
        ext; dsimp only; omega
      simpa [heq] using h1
    hcG0 := fun _ => by
      have h1 := hlead_pow (d - 1) d (by omega)
      have heq : (⟨d - 1 + d, by omega⟩ : Fin (3 * d + 1)) = ⟨2 * d - 1 + 0, by omega⟩ := by
        ext; dsimp only; omega
      rw [heq] at h1
      have h2 := pow_two_ge_linear hd
      exact le_trans (Nat.mul_le_mul_right _ h2) h1
    hF_lim := fun i => hdiff_lim ⟨i.1, by omega⟩
    hG_lim := fun i => hdiff_lim ⟨2 * d - 1 + i.1, by omega⟩
  }⟩

end RefuteHowardQuarter
