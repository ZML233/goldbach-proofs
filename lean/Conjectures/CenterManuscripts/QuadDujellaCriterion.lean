import Mathlib

/-!
The row reduction is adapted from the community's
`Conjectures.CenterManuscripts.QuadOrdinaryClassification`.
The congruence extraction and templates follow Taoyu Zhu,
*Linear Diophantine quadruples for an arithmetic progression*, revision
cb90d9b7bb90740d582bab6a845a22676956af96, Sections 4 and 7.
-/

namespace Conjectures.CenterManuscripts.QuadDujellaCriterionAux

private theorem int_dvd_of_sq_dvd_sq {a b : ℤ} (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  rw [← Int.natAbs_dvd_natAbs] at h ⊢
  rw [Int.natAbs_pow, Int.natAbs_pow] at h
  exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).1 h

private theorem dvd_two_mul_of_dvd_mul_gcd_dvd_two {a b N : ℤ}
    (ha : 0 < a) (h : a ∣ b * N) (hg : (Int.gcd a b : ℤ) ∣ 2) : a ∣ 2 * N := by
  set g : ℕ := Int.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.2 (ne_of_gt ha))
  have hga : (g : ℤ) ∣ a := Int.gcd_dvd_left a b
  have hgb : (g : ℤ) ∣ b := Int.gcd_dvd_right a b
  rcases hga with ⟨a', ha'⟩
  rcases hgb with ⟨b', hb'⟩
  have hcop_nat : Nat.Coprime a'.natAbs b'.natAbs := by
    have h1 : a.natAbs = g * a'.natAbs := by rw [ha', Int.natAbs_mul, Int.natAbs_natCast]
    have h2 : b.natAbs = g * b'.natAbs := by rw [hb', Int.natAbs_mul, Int.natAbs_natCast]
    have hgcd : g = g * Nat.gcd a'.natAbs b'.natAbs := by
      calc g = Nat.gcd a.natAbs b.natAbs := rfl
        _ = Nat.gcd (g * a'.natAbs) (g * b'.natAbs) := by rw [h1, h2]
        _ = g * Nat.gcd a'.natAbs b'.natAbs := Nat.gcd_mul_left g a'.natAbs b'.natAbs
    have : Nat.gcd a'.natAbs b'.natAbs = 1 := by
      nlinarith
    exact this
  have hcop : IsCoprime a' b' := Int.isCoprime_iff_nat_coprime.2 hcop_nat
  have ha'dvd : a' ∣ b' * N := by
    rw [ha', hb', mul_assoc] at h
    exact (mul_dvd_mul_iff_left (by positivity : (g : ℤ) ≠ 0)).1 h
  have ha'N : a' ∣ N := hcop.dvd_of_dvd_mul_left ha'dvd
  rw [ha']
  exact mul_dvd_mul hg ha'N

private theorem quad_eq_sq_coeffs {a1 b1 a2 b2 c d : ℤ} (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0)
    (R : Polynomial ℤ)
    (hR : (Polynomial.C a1 * Polynomial.X + Polynomial.C b1) *
          (Polynomial.C a2 * Polynomial.X + Polynomial.C b2) +
          (Polynomial.C c * Polynomial.X + Polynomial.C d) = R ^ 2) :
    ∃ r s : ℤ, a1 * a2 = r ^ 2 ∧ a1 * b2 + a2 * b1 + c = 2 * r * s ∧ b1 * b2 + d = s ^ 2 := by
  let P : Polynomial ℤ :=
    Polynomial.C (a1 * a2) * Polynomial.X ^ 2 +
    Polynomial.C (a1 * b2 + a2 * b1 + c) * Polynomial.X +
    Polynomial.C (b1 * b2 + d)
  have hP_eq : (Polynomial.C a1 * Polynomial.X + Polynomial.C b1) *
      (Polynomial.C a2 * Polynomial.X + Polynomial.C b2) +
      (Polynomial.C c * Polynomial.X + Polynomial.C d) = P := by
    simp only [P, map_add, map_mul]
    ring
  rw [hP_eq] at hR
  have hcoeff_quad : ∀ (u v w : ℤ) (n : ℕ),
      (Polynomial.C u * Polynomial.X ^ 2 + Polynomial.C v * Polynomial.X + Polynomial.C w).coeff n =
      match n with
      | 0 => w
      | 1 => v
      | 2 => u
      | _ + 3 => 0 := by
    intro u v w n
    match n with
    | 0 => simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    | 1 => simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    | 2 => simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    | k + 3 =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      have h1 : (k + 3 : ℕ) ≠ 2 := by omega
      simp [h1]
  have hcoeffP : ∀ n, P.coeff n =
      match n with
      | 0 => b1 * b2 + d
      | 1 => a1 * b2 + a2 * b1 + c
      | 2 => a1 * a2
      | _ + 3 => 0 := hcoeff_quad _ _ _
  have hPdeg_le : P.natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    match n with
    | 0 | 1 | 2 => omega
    | k + 3 => exact hcoeffP (k + 3)
  have hPdeg_ge : 2 ≤ P.natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero
    rw [hcoeffP 2]
    exact mul_ne_zero ha1 ha2
  have hPdeg : P.natDegree = 2 := le_antisymm hPdeg_le hPdeg_ge
  have hRdeg : R.natDegree = 1 := by
    have hsq : (R ^ 2).natDegree = 2 * R.natDegree := Polynomial.natDegree_pow R 2
    rw [← hR, hPdeg] at hsq
    omega
  let r : ℤ := R.coeff 1
  let s : ℤ := R.coeff 0
  have hR_form : R = Polynomial.C r * Polynomial.X + Polynomial.C s := by
    ext n
    match n with
    | 0 =>
      simp only [r, s, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_C]
      norm_num
    | 1 =>
      simp only [r, s, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_C]
      norm_num
    | k + 2 =>
      have hlt : R.natDegree < k + 2 := by omega
      have h1 : (1 : ℕ) ≠ k + 2 := by omega
      have h2 : (k + 2 : ℕ) ≠ 0 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_C, h1, h2, ↓reduceIte, mul_zero, add_zero]
  rw [hR_form] at hR
  have hsq_expand : (Polynomial.C r * Polynomial.X + Polynomial.C s) ^ 2 =
      Polynomial.C (r ^ 2) * Polynomial.X ^ 2 + Polynomial.C (2 * r * s) * Polynomial.X +
      Polynomial.C (s ^ 2) := by
    simp only [map_pow, map_mul, map_ofNat]
    ring
  rw [hsq_expand] at hR
  refine ⟨r, s, ?_, ?_, ?_⟩
  · have h2 := congr_arg (fun p => p.coeff 2) hR
    rw [hcoeffP 2, hcoeff_quad _ _ _ 2] at h2
    exact h2
  · have h1 := congr_arg (fun p => p.coeff 1) hR
    rw [hcoeffP 1, hcoeff_quad _ _ _ 1] at h1
    exact h1
  · have h0 := congr_arg (fun p => p.coeff 0) hR
    rw [hcoeffP 0, hcoeff_quad _ _ _ 0] at h0
    exact h0

private theorem coeffs_to_quad_eq_sq {a1 b1 a2 b2 c d r s : ℤ}
    (h2 : a1 * a2 = r ^ 2)
    (h1 : a1 * b2 + a2 * b1 + c = 2 * r * s)
    (h0 : b1 * b2 + d = s ^ 2) :
    (Polynomial.C a1 * Polynomial.X + Polynomial.C b1) *
    (Polynomial.C a2 * Polynomial.X + Polynomial.C b2) +
    (Polynomial.C c * Polynomial.X + Polynomial.C d) =
    (Polynomial.C r * Polynomial.X + Polynomial.C s) ^ 2 := by
  have hL : (Polynomial.C a1 * Polynomial.X + Polynomial.C b1) *
      (Polynomial.C a2 * Polynomial.X + Polynomial.C b2) +
      (Polynomial.C c * Polynomial.X + Polynomial.C d) =
      Polynomial.C (a1 * a2) * Polynomial.X ^ 2 +
      Polynomial.C (a1 * b2 + a2 * b1 + c) * Polynomial.X +
      Polynomial.C (b1 * b2 + d) := by
    simp only [map_add, map_mul]
    ring
  have hR : (Polynomial.C r * Polynomial.X + Polynomial.C s) ^ 2 =
      Polynomial.C (r ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (2 * r * s) * Polynomial.X +
      Polynomial.C (s ^ 2) := by
    simp only [map_pow, map_mul, map_ofNat]
    ring
  rw [hL, hR, h2, h1, h0]

private theorem quad_to_row {m : ℕ} (hm : 0 < m) {b : ℤ}
    {A B : Fin 4 → ℤ}
    (hA0 : ∀ i, A i ≠ 0)
    (hAB_inj : Function.Injective (fun i => (A i, B i)))
    (hsq : ∀ i j, i ≠ j → ∃ R : Polynomial ℤ,
      (Polynomial.C (A i) * Polynomial.X + Polynomial.C (B i)) *
      (Polynomial.C (A j) * Polynomial.X + Polynomial.C (B j)) +
      (Polynomial.C (2 * (m : ℤ)) * Polynomial.X + Polynomial.C b) = R ^ 2) :
    ∃ (q : ℤ) (a k : Fin 4 → ℤ),
      0 < q ∧ q ∣ 2 * (m : ℤ) ∧
      (∀ i, 0 < a i) ∧
      (∀ i, 0 ≤ k i) ∧
      (∀ p : ℕ, p.Prime → (∀ i, (p : ℤ) ∣ a i) → False) ∧
      (∀ i, q ∣ a i ^ 2 * b - k i ^ 2) ∧
      (∀ i j, i ≠ j → (a i, k i ^ 2) ≠ (a j, k j ^ 2)) ∧
      (∀ i j, i ≠ j → (a i * k j - a j * k i) ^ 2 = q ^ 2 ∨ (a i * k j + a j * k i) ^ 2 = q ^ 2) := by
  have hcoeffs : ∀ i j, i ≠ j → ∃ r s : ℤ,
      A i * A j = r ^ 2 ∧ A i * B j + A j * B i + 2 * (m : ℤ) = 2 * r * s ∧ B i * B j + b = s ^ 2 := by
    intro i j hij
    obtain ⟨R, hR⟩ := hsq i j hij
    exact quad_eq_sq_coeffs (hA0 i) (hA0 j) R hR
  have hpos_sign : ∃ (A' B' : Fin 4 → ℤ),
      (∀ i, 0 < A' i) ∧
      Function.Injective (fun i => (A' i, B' i)) ∧
      (∀ i j, i ≠ j → ∃ r s : ℤ,
        A' i * A' j = r ^ 2 ∧ A' i * B' j + A' j * B' i + 2 * (m : ℤ) = 2 * r * s ∧
        B' i * B' j + b = s ^ 2) := by
    by_cases h0 : 0 < A 0
    · refine ⟨A, B, ?_, hAB_inj, hcoeffs⟩
      intro i
      by_cases hi : i = 0
      · simpa [hi] using h0
      · obtain ⟨r, _, hr, _⟩ := hcoeffs 0 i (Ne.symm hi)
        have hmul : 0 < A 0 * A i := by
          have hne : A 0 * A i ≠ 0 := mul_ne_zero (hA0 0) (hA0 i)
          have hnn : 0 ≤ A 0 * A i := by rw [hr]; exact sq_nonneg r
          exact lt_of_le_of_ne hnn hne.symm
        nlinarith
    · have h0neg : A 0 < 0 := lt_of_le_of_ne (le_of_not_gt h0) (hA0 0)
      refine ⟨fun i => -A i, fun i => -B i, ?_, ?_, ?_⟩
      · intro i
        by_cases hi : i = 0
        · simp [hi]; linarith
        · obtain ⟨r, _, hr, _⟩ := hcoeffs 0 i (Ne.symm hi)
          have hmul : 0 < A 0 * A i := by
            have hne : A 0 * A i ≠ 0 := mul_ne_zero (hA0 0) (hA0 i)
            have hnn : 0 ≤ A 0 * A i := by rw [hr]; exact sq_nonneg r
            exact lt_of_le_of_ne hnn hne.symm
          nlinarith
      · intro i j hij
        apply hAB_inj
        simp only [Prod.mk.injEq, neg_inj] at hij ⊢
        exact hij
      · intro i j hij
        obtain ⟨r, s, h1, h2, h3⟩ := hcoeffs i j hij
        exact ⟨r, s, by linarith, by linarith, by linarith⟩
  clear hA0 hAB_inj hsq hcoeffs A B
  rcases hpos_sign with ⟨A, B, hA_pos, hAB_inj, hcoeffs⟩
  have hu_ex : ∀ i : Fin 4, ∃ u : ℤ, 0 < u ∧ A 0 * A i = u ^ 2 := by
    intro i
    by_cases hi : i = 0
    · exact ⟨A 0, hA_pos 0, by rw [hi]; ring⟩
    · obtain ⟨r, _, hr, _⟩ := hcoeffs 0 i (Ne.symm hi)
      have hr0 : r ≠ 0 := by
        intro h
        rw [h] at hr
        have := hA_pos 0
        have := hA_pos i
        nlinarith
      exact ⟨|r|, abs_pos.2 hr0, by rw [sq_abs]; exact hr⟩
  choose u hu_pos hu_sq using hu_ex
  let g : ℕ := Nat.gcd (Nat.gcd (u 0).natAbs (u 1).natAbs) (Nat.gcd (u 2).natAbs (u 3).natAbs)
  have hg_pos : 0 < g := by
    have h0 : 0 < (u 0).natAbs := Int.natAbs_pos.2 (ne_of_gt (hu_pos 0))
    have h1 : 0 < (u 1).natAbs := Int.natAbs_pos.2 (ne_of_gt (hu_pos 1))
    have h2 : 0 < (u 2).natAbs := Int.natAbs_pos.2 (ne_of_gt (hu_pos 2))
    have h3 : 0 < (u 3).natAbs := Int.natAbs_pos.2 (ne_of_gt (hu_pos 3))
    exact Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ h0)
  have hg_dvd : ∀ i : Fin 4, (g : ℤ) ∣ u i := by
    intro i
    have hnat : g ∣ (u i).natAbs := by
      fin_cases i
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    exact Int.natCast_dvd.2 hnat
  let a : Fin 4 → ℤ := fun i => u i / (g : ℤ)
  have hga : ∀ i, (g : ℤ) * a i = u i := fun i => Int.mul_ediv_cancel' (hg_dvd i)
  have ha_pos : ∀ i, 0 < a i := by
    intro i
    have h1 := hga i
    have h2 := hu_pos i
    have h3 : (0 : ℤ) < g := Nat.cast_pos.2 hg_pos
    nlinarith
  have ha_cop : ∀ p : ℕ, p.Prime → (∀ i, (p : ℤ) ∣ a i) → False := by
    intro p hp hpa
    have hpu : ∀ i, p * g ∣ (u i).natAbs := by
      intro i
      have h1 : (p : ℤ) * (g : ℤ) ∣ u i := by
        rw [← hga i, mul_comm (p : ℤ) (g : ℤ)]
        exact mul_dvd_mul_left (g : ℤ) (hpa i)
      exact Int.natCast_dvd.1 (by simpa [Nat.cast_mul] using h1)
    have hpg : p * g ∣ g := by
      apply Nat.dvd_gcd
      · exact Nat.dvd_gcd (hpu 0) (hpu 1)
      · exact Nat.dvd_gcd (hpu 2) (hpu 3)
    rcases hpg with ⟨c, hc⟩
    have hp1 : p * c = 1 := by nlinarith
    have : p = 1 := Nat.eq_one_of_mul_eq_one_right hp1
    exact hp.ne_one this
  have hA0_dvd_g2 : A 0 ∣ (g : ℤ) ^ 2 := by
    have hdiv_all : ∀ i : Fin 4, A 0 ∣ (g : ℤ) ^ 2 * a i ^ 2 := by
      intro i
      refine ⟨A i, ?_⟩
      calc (g : ℤ) ^ 2 * a i ^ 2 = ((g : ℤ) * a i) ^ 2 := by ring
        _ = u i ^ 2 := by rw [hga i]
        _ = A 0 * A i := (hu_sq i).symm
    have hnat_div : ∀ i : Fin 4, (A 0).natAbs ∣ g ^ 2 * (a i).natAbs ^ 2 := by
      intro i
      have := Int.natAbs_dvd_natAbs.2 (hdiv_all i)
      simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
    have hgcd_sq : Nat.gcd (Nat.gcd ((a 0).natAbs ^ 2) ((a 1).natAbs ^ 2))
        (Nat.gcd ((a 2).natAbs ^ 2) ((a 3).natAbs ^ 2)) = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
      apply ha_cop p hp
      intro i
      have hpi2 : p ∣ (a i).natAbs ^ 2 := by
        fin_cases i
        · exact dvd_trans hpdvd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        · exact dvd_trans hpdvd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
        · exact dvd_trans hpdvd (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
        · exact dvd_trans hpdvd (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
      exact Int.natCast_dvd.2 (hp.dvd_of_dvd_pow hpi2)
    have hA0_nat : (A 0).natAbs ∣ g ^ 2 := by
      have h1 : (A 0).natAbs ∣ Nat.gcd (Nat.gcd (g ^ 2 * (a 0).natAbs ^ 2) (g ^ 2 * (a 1).natAbs ^ 2))
          (Nat.gcd (g ^ 2 * (a 2).natAbs ^ 2) (g ^ 2 * (a 3).natAbs ^ 2)) :=
        Nat.dvd_gcd (Nat.dvd_gcd (hnat_div 0) (hnat_div 1)) (Nat.dvd_gcd (hnat_div 2) (hnat_div 3))
      rw [Nat.gcd_mul_left, Nat.gcd_mul_left, Nat.gcd_mul_left, hgcd_sq, mul_one] at h1
      exact h1
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
    exact hA0_nat
  let d : ℤ := (g : ℤ) ^ 2 / A 0
  have hA0d : A 0 * d = (g : ℤ) ^ 2 := Int.mul_ediv_cancel' hA0_dvd_g2
  have hd_pos : 0 < d := by
    have h1 := hA_pos 0
    have h2 : (0 : ℤ) < (g : ℤ) ^ 2 := pow_pos (Nat.cast_pos.2 hg_pos) 2
    nlinarith
  have hAi_eq : ∀ i, A i = d * a i ^ 2 := by
    intro i
    apply mul_left_cancel₀ (ne_of_gt (hA_pos 0))
    calc A 0 * A i = u i ^ 2 := hu_sq i
      _ = ((g : ℤ) * a i) ^ 2 := by rw [hga i]
      _ = (g : ℤ) ^ 2 * a i ^ 2 := by ring
      _ = (A 0 * d) * a i ^ 2 := by rw [← hA0d]
      _ = A 0 * (d * a i ^ 2) := by ring
  have hpair_s : ∀ i j, i ≠ j → ∃ s : ℤ,
      d * a i ^ 2 * B j + d * a j ^ 2 * B i + 2 * (m : ℤ) = 2 * d * a i * a j * s ∧
      B i * B j + b = s ^ 2 := by
    intro i j hij
    obtain ⟨r, s, hr, hmid, hconst⟩ := hcoeffs i j hij
    rw [hAi_eq i, hAi_eq j] at hr hmid
    have hr_sq : r ^ 2 = (d * a i * a j) ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hr_sq with rfl | rfl
    · exact ⟨s, by linarith, hconst⟩
    · exact ⟨-s, by linarith, by linarith⟩
  have hd_dvd_2m : d ∣ 2 * (m : ℤ) := by
    obtain ⟨s, hmid, _⟩ := hpair_s 0 1 (by decide)
    refine ⟨2 * a 0 * a 1 * s - a 0 ^ 2 * B 1 - a 1 ^ 2 * B 0, ?_⟩
    linarith
  let q : ℤ := 2 * (m : ℤ) / d
  have hdq : d * q = 2 * (m : ℤ) := Int.mul_ediv_cancel' hd_dvd_2m
  have hq_pos : 0 < q := by
    have : (0 : ℤ) < 2 * (m : ℤ) := by omega
    nlinarith
  have hdisc : ∀ i j, i ≠ j →
      (a i ^ 2 * B j - a j ^ 2 * B i + q) ^ 2 = (2 * a j) ^ 2 * (a i ^ 2 * b - q * B i) := by
    intro i j hij
    obtain ⟨s, hmid, hconst⟩ := hpair_s i j hij
    have hmid' : a i ^ 2 * B j + a j ^ 2 * B i + q = 2 * a i * a j * s := by
      apply mul_left_cancel₀ (ne_of_gt hd_pos)
      linarith
    have hsq1 : (a i ^ 2 * B j + a j ^ 2 * B i + q) ^ 2 = 4 * a i ^ 2 * a j ^ 2 * (B i * B j + b) := by
      rw [hmid', hconst]; ring
    linarith
  have hk_ex : ∀ i : Fin 4, ∃ k : ℤ, 0 ≤ k ∧ k ^ 2 = a i ^ 2 * b - q * B i := by
    intro i
    let j : Fin 4 := if i = 0 then 1 else 0
    have hij : i ≠ j := by
      by_cases h : i = 0
      · simp [j, h]
      · simp [j, h]
    have hd := hdisc i j hij
    have hdvd2 : (2 * a j) ∣ (a i ^ 2 * B j - a j ^ 2 * B i + q) := by
      apply int_dvd_of_sq_dvd_sq
      exact ⟨a i ^ 2 * b - q * B i, hd⟩
    rcases hdvd2 with ⟨t, ht⟩
    refine ⟨|t|, abs_nonneg t, ?_⟩
    rw [sq_abs]
    have h2aj : (2 * a j) ^ 2 ≠ 0 := by
      have := ha_pos j
      positivity
    apply mul_left_cancel₀ h2aj
    calc (2 * a j) ^ 2 * t ^ 2 = (2 * a j * t) ^ 2 := by ring
      _ = (a i ^ 2 * B j - a j ^ 2 * B i + q) ^ 2 := by rw [← ht]
      _ = (2 * a j) ^ 2 * (a i ^ 2 * b - q * B i) := hd
  choose k hk_nn hk_sq using hk_ex
  refine ⟨q, a, k, hq_pos, ⟨d, by linarith⟩, ha_pos, hk_nn, ha_cop, ?_, ?_, ?_⟩
  · intro i
    exact ⟨B i, by linarith [hk_sq i]⟩
  · intro i j hij heq
    have haeq : a i = a j := congr_arg Prod.fst heq
    have hkeq : k i ^ 2 = k j ^ 2 := congr_arg Prod.snd heq
    have hAeq : A i = A j := by rw [hAi_eq i, hAi_eq j, haeq]
    have hBeq : B i = B j := by
      apply mul_left_cancel₀ (ne_of_gt hq_pos)
      have h1 := hk_sq i
      have h2 := hk_sq j
      rw [haeq, hkeq] at h1
      linarith
    exact hij (hAB_inj (Prod.ext hAeq hBeq))
  · intro i j hij
    have hd := hdisc i j hij
    have hqBi : q * B i = a i ^ 2 * b - k i ^ 2 := by linarith [hk_sq i]
    have hqBj : q * B j = a j ^ 2 * b - k j ^ 2 := by linarith [hk_sq j]
    have hmulq2 : (-a i ^ 2 * k j ^ 2 + a j ^ 2 * k i ^ 2 + q ^ 2) ^ 2 =
        4 * a j ^ 2 * q ^ 2 * k i ^ 2 := by
      calc (-a i ^ 2 * k j ^ 2 + a j ^ 2 * k i ^ 2 + q ^ 2) ^ 2
          = (a i ^ 2 * (a j ^ 2 * b - k j ^ 2) - a j ^ 2 * (a i ^ 2 * b - k i ^ 2) + q ^ 2) ^ 2 := by ring
        _ = (a i ^ 2 * (q * B j) - a j ^ 2 * (q * B i) + q ^ 2) ^ 2 := by rw [hqBi, hqBj]
        _ = q ^ 2 * (a i ^ 2 * B j - a j ^ 2 * B i + q) ^ 2 := by ring
        _ = q ^ 2 * ((2 * a j) ^ 2 * (a i ^ 2 * b - q * B i)) := by rw [hd]
        _ = q ^ 2 * ((2 * a j) ^ 2 * k i ^ 2) := by rw [← hk_sq i]
        _ = 4 * a j ^ 2 * q ^ 2 * k i ^ 2 := by ring
    have hfac : ((a i * k j - a j * k i) ^ 2 - q ^ 2) * ((a i * k j + a j * k i) ^ 2 - q ^ 2) = 0 := by
      have hid : ((a i * k j - a j * k i) ^ 2 - q ^ 2) * ((a i * k j + a j * k i) ^ 2 - q ^ 2) =
          (-a i ^ 2 * k j ^ 2 + a j ^ 2 * k i ^ 2 + q ^ 2) ^ 2 - 4 * a j ^ 2 * q ^ 2 * k i ^ 2 := by ring
      rw [hid, hmulq2, sub_self]
    rcases mul_eq_zero.1 hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.1 h1)
    · exact Or.inr (sub_eq_zero.1 h2)

private theorem case1_impossible {q a0 a1 a2 a3 c0 c1 c2 c3 e01 e02 e03 e12 e13 e23 : ℤ}
    (hq : 0 < q) (ha0 : 0 < a0)
    (he01 : e01 = 1 ∨ e01 = -1) (he02 : e02 = 1 ∨ e02 = -1) (he03 : e03 = 1 ∨ e03 = -1)
    (he12 : e12 = 1 ∨ e12 = -1) (he13 : e13 = 1 ∨ e13 = -1) (he23 : e23 = 1 ∨ e23 = -1)
    (h01 : a0 * c1 - a1 * c0 = e01 * q)
    (h02 : a0 * c2 - a2 * c0 = e02 * q)
    (h03 : a0 * c3 - a3 * c0 = e03 * q)
    (h12 : a1 * c2 - a2 * c1 = e12 * q)
    (h13 : a1 * c3 - a3 * c1 = e13 * q)
    (h23 : a2 * c3 - a3 * c2 = e23 * q) : False := by
  have hA : e12 * a0 = e02 * a1 - e01 * a2 := by
    apply mul_left_cancel₀ (ne_of_gt hq)
    calc q * (e12 * a0) = a0 * (e12 * q) := by ring
      _ = a0 * (a1 * c2 - a2 * c1) := by rw [← h12]
      _ = a1 * (a0 * c2 - a2 * c0) - a2 * (a0 * c1 - a1 * c0) := by ring
      _ = a1 * (e02 * q) - a2 * (e01 * q) := by rw [h02, h01]
      _ = q * (e02 * a1 - e01 * a2) := by ring
  have hB : e13 * a0 = e03 * a1 - e01 * a3 := by
    apply mul_left_cancel₀ (ne_of_gt hq)
    calc q * (e13 * a0) = a0 * (e13 * q) := by ring
      _ = a0 * (a1 * c3 - a3 * c1) := by rw [← h13]
      _ = a1 * (a0 * c3 - a3 * c0) - a3 * (a0 * c1 - a1 * c0) := by ring
      _ = a1 * (e03 * q) - a3 * (e01 * q) := by rw [h03, h01]
      _ = q * (e03 * a1 - e01 * a3) := by ring
  have hC : e23 * a0 = e03 * a2 - e02 * a3 := by
    apply mul_left_cancel₀ (ne_of_gt hq)
    calc q * (e23 * a0) = a0 * (e23 * q) := by ring
      _ = a0 * (a2 * c3 - a3 * c2) := by rw [← h23]
      _ = a2 * (a0 * c3 - a3 * c0) - a3 * (a0 * c2 - a2 * c0) := by ring
      _ = a2 * (e03 * q) - a3 * (e02 * q) := by rw [h03, h02]
      _ = q * (e03 * a2 - e02 * a3) := by ring
  have hsum : (e03 * e12 - e02 * e13 + e01 * e23) * a0 = 0 := by
    calc (e03 * e12 - e02 * e13 + e01 * e23) * a0
        = e03 * (e12 * a0) - e02 * (e13 * a0) + e01 * (e23 * a0) := by ring
      _ = e03 * (e02 * a1 - e01 * a2) - e02 * (e03 * a1 - e01 * a3) +
          e01 * (e03 * a2 - e02 * a3) := by rw [hA, hB, hC]
      _ = 0 := by ring
  have hzero : e03 * e12 - e02 * e13 + e01 * e23 = 0 :=
    (mul_eq_zero.1 hsum).resolve_right (ne_of_gt ha0)
  rcases he01 with rfl | rfl <;> rcases he02 with rfl | rfl <;> rcases he03 with rfl | rfl <;>
    rcases he12 with rfl | rfl <;> rcases he13 with rfl | rfl <;> rcases he23 with rfl | rfl <;>
    omega

private theorem case3_eq_impossible {q a0 a1 a2 a3 c0 c1 c2 c3 e01 e02 e03 e12 e13 : ℤ}
    (_hq : 0 < q) (ha0 : 0 < a0) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (_he01 : e01 = 1 ∨ e01 = -1) (he02 : e02 = 1 ∨ e02 = -1) (he03 : e03 = 1 ∨ e03 = -1)
    (he12 : e12 = 1 ∨ e12 = -1) (he13 : e13 = 1 ∨ e13 = -1)
    (heq : a0 = a1)
    (hneq01 : (a0, c0 ^ 2) ≠ (a1, c1 ^ 2))
    (hneq23 : (a2, c2 ^ 2) ≠ (a3, c3 ^ 2))
    (h01 : a0 * c1 + a1 * c0 = e01 * q)
    (h02 : a0 * c2 + a2 * c0 = e02 * q)
    (h03 : a0 * c3 + a3 * c0 = e03 * q)
    (h12 : a1 * c2 + a2 * c1 = e12 * q)
    (h13 : a1 * c3 + a3 * c1 = e13 * q) : False := by
  subst heq
  have hc01 : c0 ≠ c1 := by
    intro h; exact hneq01 (by rw [h])
  have hsub2 : a2 * (c0 - c1) = (e02 - e12) * q := by linarith
  have hsub3 : a3 * (c0 - c1) = (e03 - e13) * q := by linarith
  have he2 : e12 = -e02 := by
    rcases he02 with rfl | rfl <;> rcases he12 with rfl | rfl
    · exfalso
      have h0 : a2 * (c0 - c1) = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h | h <;> omega
    · rfl
    · rfl
    · exfalso
      have h0 : a2 * (c0 - c1) = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h | h <;> omega
  have he3 : e13 = -e03 := by
    rcases he03 with rfl | rfl <;> rcases he13 with rfl | rfl
    · exfalso
      have h0 : a3 * (c0 - c1) = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h | h <;> omega
    · rfl
    · rfl
    · exfalso
      have h0 : a3 * (c0 - c1) = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h | h <;> omega
  have hsq2 : a2 ^ 2 * (c0 - c1) ^ 2 = 4 * q ^ 2 := by
    have : (e02 - e12) ^ 2 = 4 := by subst he2; rcases he02 with rfl | rfl <;> norm_num
    calc a2 ^ 2 * (c0 - c1) ^ 2 = (a2 * (c0 - c1)) ^ 2 := by ring
      _ = ((e02 - e12) * q) ^ 2 := by rw [hsub2]
      _ = (e02 - e12) ^ 2 * q ^ 2 := by ring
      _ = 4 * q ^ 2 := by rw [this]
  have hsq3 : a3 ^ 2 * (c0 - c1) ^ 2 = 4 * q ^ 2 := by
    have : (e03 - e13) ^ 2 = 4 := by subst he3; rcases he03 with rfl | rfl <;> norm_num
    calc a3 ^ 2 * (c0 - c1) ^ 2 = (a3 * (c0 - c1)) ^ 2 := by ring
      _ = ((e03 - e13) * q) ^ 2 := by rw [hsub3]
      _ = (e03 - e13) ^ 2 * q ^ 2 := by ring
      _ = 4 * q ^ 2 := by rw [this]
  have ha23 : a2 = a3 := by
    have hcpos : 0 < (c0 - c1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hc01)
    have hsq_eq : a2 ^ 2 = a3 ^ 2 := by nlinarith
    nlinarith
  have hadd2 : 2 * a0 * c2 + a2 * (c0 + c1) = 0 := by rw [he2] at h12; linarith
  have hadd3 : 2 * a0 * c3 + a3 * (c0 + c1) = 0 := by rw [he3] at h13; linarith
  have hc23 : c2 = c3 := by
    rw [ha23] at hadd2
    nlinarith
  exact hneq23 (Prod.ext ha23 (by rw [hc23]))

private theorem case3_impossible {q a0 a1 a2 a3 c0 c1 c2 c3 e01 e02 e03 e12 e13 e23 : ℤ}
    (hq : 0 < q) (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (he01 : e01 = 1 ∨ e01 = -1) (he02 : e02 = 1 ∨ e02 = -1) (he03 : e03 = 1 ∨ e03 = -1)
    (he12 : e12 = 1 ∨ e12 = -1) (he13 : e13 = 1 ∨ e13 = -1) (he23 : e23 = 1 ∨ e23 = -1)
    (hneq01 : (a0, c0 ^ 2) ≠ (a1, c1 ^ 2)) (hneq02 : (a0, c0 ^ 2) ≠ (a2, c2 ^ 2))
    (hneq03 : (a0, c0 ^ 2) ≠ (a3, c3 ^ 2)) (hneq12 : (a1, c1 ^ 2) ≠ (a2, c2 ^ 2))
    (hneq13 : (a1, c1 ^ 2) ≠ (a3, c3 ^ 2)) (hneq23 : (a2, c2 ^ 2) ≠ (a3, c3 ^ 2))
    (h01 : a0 * c1 + a1 * c0 = e01 * q)
    (h02 : a0 * c2 + a2 * c0 = e02 * q)
    (h03 : a0 * c3 + a3 * c0 = e03 * q)
    (h12 : a1 * c2 + a2 * c1 = e12 * q)
    (h13 : a1 * c3 + a3 * c1 = e13 * q)
    (h23 : a2 * c3 + a3 * c2 = e23 * q) : False := by
  have hS12 : e01 * a2 * a3 + e23 * a0 * a1 = e02 * a1 * a3 + e13 * a0 * a2 := by
    apply mul_left_cancel₀ (ne_of_gt hq)
    calc q * (e01 * a2 * a3 + e23 * a0 * a1)
        = a2 * a3 * (e01 * q) + a0 * a1 * (e23 * q) := by ring
      _ = a2 * a3 * (a0 * c1 + a1 * c0) + a0 * a1 * (a2 * c3 + a3 * c2) := by rw [← h01, ← h23]
      _ = a1 * a3 * (a0 * c2 + a2 * c0) + a0 * a2 * (a1 * c3 + a3 * c1) := by ring
      _ = a1 * a3 * (e02 * q) + a0 * a2 * (e13 * q) := by rw [h02, h13]
      _ = q * (e02 * a1 * a3 + e13 * a0 * a2) := by ring
  have hS13 : e01 * a2 * a3 + e23 * a0 * a1 = e03 * a1 * a2 + e12 * a0 * a3 := by
    apply mul_left_cancel₀ (ne_of_gt hq)
    calc q * (e01 * a2 * a3 + e23 * a0 * a1)
        = a2 * a3 * (e01 * q) + a0 * a1 * (e23 * q) := by ring
      _ = a2 * a3 * (a0 * c1 + a1 * c0) + a0 * a1 * (a2 * c3 + a3 * c2) := by rw [← h01, ← h23]
      _ = a1 * a2 * (a0 * c3 + a3 * c0) + a0 * a3 * (a1 * c2 + a2 * c1) := by ring
      _ = a1 * a2 * (e03 * q) + a0 * a3 * (e12 * q) := by rw [h03, h12]
      _ = q * (e03 * a1 * a2 + e12 * a0 * a3) := by ring
  have hS23 : e02 * a1 * a3 + e13 * a0 * a2 = e03 * a1 * a2 + e12 * a0 * a3 :=
    hS12.symm.trans hS13
  have hex_eq : a0 = a1 ∨ a0 = a2 ∨ a0 = a3 ∨ a1 = a2 ∨ a1 = a3 ∨ a2 = a3 := by
    have hmul_pm : ∀ x y : ℤ, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → (x * y = 1 ∨ x * y = -1) := by
      intro x y hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
    have hp1 := hmul_pm _ _ he01 he23
    have hp2 := hmul_pm _ _ he02 he13
    have hp3 := hmul_pm _ _ he03 he12
    have hpig : e01 * e23 = e02 * e13 ∨ e01 * e23 = e03 * e12 ∨ e02 * e13 = e03 * e12 := by
      rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2 <;> rcases hp3 with h3 | h3 <;> omega
    have hfac_eq : ∀ {x y z w p1 p2 p3 p4 : ℤ},
        0 < x → 0 < y → 0 < z → 0 < w →
        (p1 = 1 ∨ p1 = -1) → (p2 = 1 ∨ p2 = -1) → (p3 = 1 ∨ p3 = -1) → (p4 = 1 ∨ p4 = -1) →
        p1 * p2 = p3 * p4 →
        p1 * x * y + p2 * z * w = p3 * z * y + p4 * x * w →
        x = z ∨ y = w := by
      intro x y z w p1 p2 p3 p4 hx hy hz hw h1 h2 h3 h4 hprod heq
      have h1sq : p1 ^ 2 = 1 := by rcases h1 with rfl | rfl <;> norm_num
      have hzero : (x - p1 * p3 * z) * (y - p1 * p4 * w) = 0 := by
        calc (x - p1 * p3 * z) * (y - p1 * p4 * w)
            = x * y - p1 * p4 * x * w - p1 * p3 * z * y + p1 ^ 2 * (p3 * p4) * z * w := by ring
          _ = p1 ^ 2 * x * y - p1 * p4 * x * w - p1 * p3 * z * y + p1 ^ 2 * (p1 * p2) * z * w := by
                rw [h1sq, ← hprod]; ring
          _ = p1 * (p1 * x * y + p2 * z * w - (p3 * z * y + p4 * x * w)) := by
                linear_combination (p1 * p2 * z * w) * h1sq
          _ = 0 := by rw [heq, sub_self, mul_zero]
      rcases mul_eq_zero.1 hzero with hL | hR
      · left
        rcases h1 with rfl | rfl <;> rcases h3 with rfl | rfl <;> linarith
      · right
        rcases h1 with rfl | rfl <;> rcases h4 with rfl | rfl <;> linarith
    rcases hpig with h | h | h
    · rcases hfac_eq ha2 ha3 ha1 ha0 he01 he23 he02 he13 h (by linarith) with h1 | h2
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1.symm)))
      · exact Or.inr (Or.inr (Or.inl h2.symm))
    · rcases hfac_eq ha3 ha2 ha1 ha0 he01 he23 he03 he12 h (by linarith) with h1 | h2
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1.symm))))
      · exact Or.inr (Or.inl h2.symm)
    · rcases hfac_eq ha3 ha1 ha2 ha0 he02 he13 he03 he12 h (by linarith) with h1 | h2
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1.symm))))
      · exact Or.inl h2.symm
  rcases hex_eq with h | h | h | h | h | h
  · exact case3_eq_impossible hq ha0 ha2 ha3 he01 he02 he03 he12 he13 h hneq01 hneq23 h01 h02 h03 h12 h13
  · exact case3_eq_impossible hq ha0 ha1 ha3 he02 he01 he03 he12 he23 h hneq02 hneq13
      h02 h01 h03 (by linarith) h23
  · exact case3_eq_impossible hq ha0 ha1 ha2 he03 he01 he02 he13 he23 h hneq03 hneq12
      h03 h01 h02 (by linarith) (by linarith)
  · exact case3_eq_impossible hq ha1 ha0 ha3 he12 he01 he13 he02 he23 h hneq12 hneq03
      h12 (by linarith) h13 (by linarith) h23
  · exact case3_eq_impossible hq ha1 ha0 ha2 he13 he01 he12 he03 he23 h hneq13 hneq02
      h13 (by linarith) h12 (by linarith) (by linarith)
  · exact case3_eq_impossible hq ha2 ha0 ha1 he23 he02 he12 he03 he13 h hneq23 hneq01
      h23 (by linarith) (by linarith) (by linarith) (by linarith)

private theorem case2_classify_ordered {q b a0 a1 a2 a3 c0 c1 c2 c3 e02 e03 e12 e13 e23 : ℤ}
    (hq : 0 < q) (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (ha01 : a0 ≤ a1) (ha23 : a2 ≤ a3)
    (hcop : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a0 → (p : ℤ) ∣ a1 → (p : ℤ) ∣ a2 → (p : ℤ) ∣ a3 → False)
    (he02 : e02 = 1 ∨ e02 = -1) (he03 : e03 = 1 ∨ e03 = -1)
    (he12 : e12 = 1 ∨ e12 = -1) (he13 : e13 = 1 ∨ e13 = -1) (he23 : e23 = 1 ∨ e23 = -1)
    (hneq02 : (a0, c0 ^ 2) ≠ (a2, c2 ^ 2))
    (hneq23 : (a2, c2 ^ 2) ≠ (a3, c3 ^ 2))
    (hmod0 : q ∣ a0 ^ 2 * b - c0 ^ 2) (hmod1 : q ∣ a1 ^ 2 * b - c1 ^ 2)
    (hmod2 : q ∣ a2 ^ 2 * b - c2 ^ 2) (hmod3 : q ∣ a3 ^ 2 * b - c3 ^ 2)
    (h01 : a0 * c1 - a1 * c0 = q)
    (h02 : a0 * c2 - a2 * c0 = e02 * q)
    (h03 : a0 * c3 - a3 * c0 = e03 * q)
    (h12 : a1 * c2 - a2 * c1 = e12 * q)
    (h13 : a1 * c3 - a3 * c1 = e13 * q)
    (h23 : a2 * c3 + a3 * c2 = e23 * q) :
    ∃ (u v k0 k1 k2 k3 e : ℤ),
      0 < u ∧ u < v ∧ Int.gcd u v = 1 ∧ (e = 1 ∨ e = -1) ∧ (e = 1 → v ≠ 2 * u) ∧
      q ∣ u ^ 2 * b - k0 ^ 2 ∧ q ∣ v ^ 2 * b - k1 ^ 2 ∧
      q ∣ (v - u) ^ 2 * b - k2 ^ 2 ∧ q ∣ (v + u) ^ 2 * b - k3 ^ 2 ∧
      2 * (v ^ 2 - u ^ 2) * k0 = (e * u - 2 * v) * q ∧
      2 * (v ^ 2 - u ^ 2) * k1 = (e * v - 2 * u) * q ∧
      2 * (v + u) * k2 = (e + 2) * q ∧
      2 * (v - u) * k3 = (e - 2) * q := by
  have ha2_eq : a2 = e02 * a1 - e12 * a0 := by
    apply mul_left_cancel₀ (ne_of_gt hq)
    calc q * a2 = a2 * (a0 * c1 - a1 * c0) := by rw [h01]; ring
      _ = a1 * (a0 * c2 - a2 * c0) - a0 * (a1 * c2 - a2 * c1) := by ring
      _ = a1 * (e02 * q) - a0 * (e12 * q) := by rw [h02, h12]
      _ = q * (e02 * a1 - e12 * a0) := by ring
  have ha3_eq : a3 = e03 * a1 - e13 * a0 := by
    apply mul_left_cancel₀ (ne_of_gt hq)
    calc q * a3 = a3 * (a0 * c1 - a1 * c0) := by rw [h01]; ring
      _ = a1 * (a0 * c3 - a3 * c0) - a0 * (a1 * c3 - a3 * c1) := by ring
      _ = a1 * (e03 * q) - a0 * (e13 * q) := by rw [h03, h13]
      _ = q * (e03 * a1 - e13 * a0) := by ring
  have ha2_ne_a3 : a2 ≠ a3 := by
    intro h
    by_cases he : e02 = e03
    · have hc23 : c2 = c3 := by
        have : a0 * c2 = a0 * c3 := by rw [h, he] at h02; linarith
        exact mul_left_cancel₀ (ne_of_gt ha0) this
      exact hneq23 (Prod.ext h (by rw [hc23]))
    · rcases he02 with rfl | rfl <;> rcases he03 with rfl | rfl <;>
        rcases he12 with rfl | rfl <;> rcases he13 with rfl | rfl <;>
        first | exact he rfl | omega
  have hsigns : a0 < a1 ∧ e02 = 1 ∧ e12 = 1 ∧ e03 = 1 ∧ e13 = -1 := by
    rcases he02 with rfl | rfl <;> rcases he03 with rfl | rfl <;>
      rcases he12 with rfl | rfl <;> rcases he13 with rfl | rfl <;>
      omega
  rcases hsigns with ⟨hlt, rfl, rfl, rfl, rfl⟩
  have ha2_v : a2 = a1 - a0 := by linarith
  have ha3_v : a3 = a1 + a0 := by linarith
  have hgcd_uv : Int.gcd a0 a1 = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hp0 : (p : ℤ) ∣ a0 := dvd_trans (Int.natCast_dvd_natCast.2 hpdvd) (Int.gcd_dvd_left a0 a1)
    have hp1 : (p : ℤ) ∣ a1 := dvd_trans (Int.natCast_dvd_natCast.2 hpdvd) (Int.gcd_dvd_right a0 a1)
    have hp2 : (p : ℤ) ∣ a2 := by rw [ha2_v]; exact dvd_sub hp1 hp0
    have hp3 : (p : ℤ) ∣ a3 := by rw [ha3_v]; exact dvd_add hp1 hp0
    exact hcop p hp hp0 hp1 hp2 hp3
  have hc0_eq : 2 * (a1 ^ 2 - a0 ^ 2) * c0 = (e23 * a0 - 2 * a1) * q := by
    have hmul : (a1 - a0) * (a0 * c3) + (a1 + a0) * (a0 * c2) = a0 * (e23 * q) := by
      rw [← h23, ha2_v, ha3_v]; ring
    have hc2_e : a0 * c2 = (a1 - a0) * c0 + q := by rw [ha2_v] at h02; linarith
    have hc3_e : a0 * c3 = (a1 + a0) * c0 + q := by rw [ha3_v] at h03; linarith
    rw [hc2_e, hc3_e] at hmul
    linarith
  have hc1_eq : 2 * (a1 ^ 2 - a0 ^ 2) * c1 = (e23 * a1 - 2 * a0) * q := by
    apply mul_left_cancel₀ (ne_of_gt ha0)
    have h1 : a0 * c1 = a1 * c0 + q := by linarith
    calc a0 * (2 * (a1 ^ 2 - a0 ^ 2) * c1)
        = 2 * (a1 ^ 2 - a0 ^ 2) * (a0 * c1) := by ring
      _ = 2 * (a1 ^ 2 - a0 ^ 2) * (a1 * c0 + q) := by rw [h1]
      _ = a1 * (2 * (a1 ^ 2 - a0 ^ 2) * c0) + 2 * (a1 ^ 2 - a0 ^ 2) * q := by ring
      _ = a1 * ((e23 * a0 - 2 * a1) * q) + 2 * (a1 ^ 2 - a0 ^ 2) * q := by rw [hc0_eq]
      _ = a0 * ((e23 * a1 - 2 * a0) * q) := by ring
  have hc2_eq : 2 * (a1 + a0) * c2 = (e23 + 2) * q := by
    apply mul_left_cancel₀ (ne_of_gt (mul_pos ha0 (sub_pos.2 hlt)))
    have h1 : a0 * c2 = (a1 - a0) * c0 + q := by rw [ha2_v] at h02; linarith
    calc a0 * (a1 - a0) * (2 * (a1 + a0) * c2)
        = 2 * (a1 ^ 2 - a0 ^ 2) * (a0 * c2) := by ring
      _ = 2 * (a1 ^ 2 - a0 ^ 2) * ((a1 - a0) * c0 + q) := by rw [h1]
      _ = (a1 - a0) * (2 * (a1 ^ 2 - a0 ^ 2) * c0) + 2 * (a1 ^ 2 - a0 ^ 2) * q := by ring
      _ = (a1 - a0) * ((e23 * a0 - 2 * a1) * q) + 2 * (a1 ^ 2 - a0 ^ 2) * q := by rw [hc0_eq]
      _ = a0 * (a1 - a0) * ((e23 + 2) * q) := by ring
  have hc3_eq : 2 * (a1 - a0) * c3 = (e23 - 2) * q := by
    apply mul_left_cancel₀ (ne_of_gt (mul_pos ha0 (add_pos ha1 ha0)))
    have h1 : a0 * c3 = (a1 + a0) * c0 + q := by rw [ha3_v] at h03; linarith
    calc a0 * (a1 + a0) * (2 * (a1 - a0) * c3)
        = 2 * (a1 ^ 2 - a0 ^ 2) * (a0 * c3) := by ring
      _ = 2 * (a1 ^ 2 - a0 ^ 2) * ((a1 + a0) * c0 + q) := by rw [h1]
      _ = (a1 + a0) * (2 * (a1 ^ 2 - a0 ^ 2) * c0) + 2 * (a1 ^ 2 - a0 ^ 2) * q := by ring
      _ = (a1 + a0) * ((e23 * a0 - 2 * a1) * q) + 2 * (a1 ^ 2 - a0 ^ 2) * q := by rw [hc0_eq]
      _ = a0 * (a1 + a0) * ((e23 - 2) * q) := by ring
  have hv_ne : e23 = 1 → a1 ≠ 2 * a0 := by
    intro he1 hv2
    rw [he1, hv2] at hc0_eq hc2_eq
    have h1 : 2 * a0 * c0 = -q := by nlinarith
    have h2 : 2 * a0 * c2 = q := by nlinarith
    have hc_neg : c0 = -c2 := by nlinarith
    have ha02 : a0 = a2 := by linarith
    exact hneq02 (Prod.ext ha02 (by rw [hc_neg]; ring))
  exact ⟨a0, a1, c0, c1, c2, c3, e23, ha0, hlt, hgcd_uv, he23, hv_ne,
    hmod0, hmod1, ha2_v ▸ hmod2, ha3_v ▸ hmod3, hc0_eq, hc1_eq, hc2_eq, hc3_eq⟩

private theorem case2_classify {q b a0 a1 a2 a3 c0 c1 c2 c3 e01 e02 e03 e12 e13 e23 : ℤ}
    (hq : 0 < q) (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hcop : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a0 → (p : ℤ) ∣ a1 → (p : ℤ) ∣ a2 → (p : ℤ) ∣ a3 → False)
    (he01 : e01 = 1 ∨ e01 = -1) (he02 : e02 = 1 ∨ e02 = -1) (he03 : e03 = 1 ∨ e03 = -1)
    (he12 : e12 = 1 ∨ e12 = -1) (he13 : e13 = 1 ∨ e13 = -1) (he23 : e23 = 1 ∨ e23 = -1)
    (hneq02 : (a0, c0 ^ 2) ≠ (a2, c2 ^ 2)) (hneq03 : (a0, c0 ^ 2) ≠ (a3, c3 ^ 2))
    (hneq12 : (a1, c1 ^ 2) ≠ (a2, c2 ^ 2)) (hneq13 : (a1, c1 ^ 2) ≠ (a3, c3 ^ 2))
    (hneq23 : (a2, c2 ^ 2) ≠ (a3, c3 ^ 2))
    (hmod0 : q ∣ a0 ^ 2 * b - c0 ^ 2) (hmod1 : q ∣ a1 ^ 2 * b - c1 ^ 2)
    (hmod2 : q ∣ a2 ^ 2 * b - c2 ^ 2) (hmod3 : q ∣ a3 ^ 2 * b - c3 ^ 2)
    (h01 : a0 * c1 - a1 * c0 = e01 * q)
    (h02 : a0 * c2 - a2 * c0 = e02 * q)
    (h03 : a0 * c3 - a3 * c0 = e03 * q)
    (h12 : a1 * c2 - a2 * c1 = e12 * q)
    (h13 : a1 * c3 - a3 * c1 = e13 * q)
    (h23 : a2 * c3 + a3 * c2 = e23 * q) :
    ∃ (u v k0 k1 k2 k3 e : ℤ),
      0 < u ∧ u < v ∧ Int.gcd u v = 1 ∧ (e = 1 ∨ e = -1) ∧ (e = 1 → v ≠ 2 * u) ∧
      q ∣ u ^ 2 * b - k0 ^ 2 ∧ q ∣ v ^ 2 * b - k1 ^ 2 ∧
      q ∣ (v - u) ^ 2 * b - k2 ^ 2 ∧ q ∣ (v + u) ^ 2 * b - k3 ^ 2 ∧
      2 * (v ^ 2 - u ^ 2) * k0 = (e * u - 2 * v) * q ∧
      2 * (v ^ 2 - u ^ 2) * k1 = (e * v - 2 * u) * q ∧
      2 * (v + u) * k2 = (e + 2) * q ∧
      2 * (v - u) * k3 = (e - 2) * q := by
  have hneg : ∀ (e : ℤ), (e = 1 ∨ e = -1) → (-e = 1 ∨ -e = -1) := by
    intro e h; rcases h with rfl | rfl <;> omega
  -- First normalize e01 = 1 by multiplying all c by e01
  let c0' := e01 * c0; let c1' := e01 * c1; let c2' := e01 * c2; let c3' := e01 * c3
  have he01_sq : e01 ^ 2 = 1 := by rcases he01 with rfl | rfl <;> norm_num
  have hcsq : ∀ x : ℤ, (e01 * x) ^ 2 = x ^ 2 := fun x => by
    calc (e01 * x) ^ 2 = e01 ^ 2 * x ^ 2 := by ring
      _ = x ^ 2 := by rw [he01_sq, one_mul]
  have hmul_sign : ∀ x : ℤ, (x = 1 ∨ x = -1) → (e01 * x = 1 ∨ e01 * x = -1) := by
    intro x hx; rcases he01 with rfl | rfl <;> rcases hx with rfl | rfl <;> norm_num
  have h01' : a0 * c1' - a1 * c0' = q := by
    calc a0 * c1' - a1 * c0' = e01 * (a0 * c1 - a1 * c0) := by simp only [c0', c1']; ring
      _ = e01 * (e01 * q) := by rw [h01]
      _ = e01 ^ 2 * q := by ring
      _ = q := by rw [he01_sq, one_mul]
  have h02' : a0 * c2' - a2 * c0' = (e01 * e02) * q := by
    calc a0 * c2' - a2 * c0' = e01 * (a0 * c2 - a2 * c0) := by simp only [c0', c2']; ring
      _ = (e01 * e02) * q := by rw [h02]; ring
  have h03' : a0 * c3' - a3 * c0' = (e01 * e03) * q := by
    calc a0 * c3' - a3 * c0' = e01 * (a0 * c3 - a3 * c0) := by simp only [c0', c3']; ring
      _ = (e01 * e03) * q := by rw [h03]; ring
  have h12' : a1 * c2' - a2 * c1' = (e01 * e12) * q := by
    calc a1 * c2' - a2 * c1' = e01 * (a1 * c2 - a2 * c1) := by simp only [c1', c2']; ring
      _ = (e01 * e12) * q := by rw [h12]; ring
  have h13' : a1 * c3' - a3 * c1' = (e01 * e13) * q := by
    calc a1 * c3' - a3 * c1' = e01 * (a1 * c3 - a3 * c1) := by simp only [c1', c3']; ring
      _ = (e01 * e13) * q := by rw [h13]; ring
  have h23' : a2 * c3' + a3 * c2' = (e01 * e23) * q := by
    calc a2 * c3' + a3 * c2' = e01 * (a2 * c3 + a3 * c2) := by simp only [c2', c3']; ring
      _ = (e01 * e23) * q := by rw [h23]; ring
  have hm0 : q ∣ a0 ^ 2 * b - c0' ^ 2 := by simpa [c0', hcsq] using hmod0
  have hm1 : q ∣ a1 ^ 2 * b - c1' ^ 2 := by simpa [c1', hcsq] using hmod1
  have hm2 : q ∣ a2 ^ 2 * b - c2' ^ 2 := by simpa [c2', hcsq] using hmod2
  have hm3 : q ∣ a3 ^ 2 * b - c3' ^ 2 := by simpa [c3', hcsq] using hmod3
  have hn02 : (a0, c0' ^ 2) ≠ (a2, c2' ^ 2) := by simpa [c0', c2', hcsq] using hneq02
  have hn03 : (a0, c0' ^ 2) ≠ (a3, c3' ^ 2) := by simpa [c0', c3', hcsq] using hneq03
  have hn12 : (a1, c1' ^ 2) ≠ (a2, c2' ^ 2) := by simpa [c1', c2', hcsq] using hneq12
  have hn13 : (a1, c1' ^ 2) ≠ (a3, c3' ^ 2) := by simpa [c1', c3', hcsq] using hneq13
  have hn23 : (a2, c2' ^ 2) ≠ (a3, c3' ^ 2) := by simpa [c2', c3', hcsq] using hneq23
  rcases le_total a0 a1 with h01_le | h10_le <;> rcases le_total a2 a3 with h23_le | h32_le
  · exact case2_classify_ordered hq ha0 ha1 ha2 ha3 h01_le h23_le hcop
      (hmul_sign _ he02) (hmul_sign _ he03) (hmul_sign _ he12) (hmul_sign _ he13)
      (hmul_sign _ he23) hn02 hn23 hm0 hm1 hm2 hm3 h01' h02' h03' h12' h13' h23'
  · exact case2_classify_ordered hq ha0 ha1 ha3 ha2 h01_le h32_le
      (fun p hp p0 p1 p3 p2 => hcop p hp p0 p1 p2 p3)
      (hmul_sign _ he03) (hmul_sign _ he02) (hmul_sign _ he13) (hmul_sign _ he12)
      (hmul_sign _ he23) hn03 hn23.symm hm0 hm1 hm3 hm2 h01' h03' h02' h13' h12' (by linarith)
  · exact case2_classify_ordered (c0 := -c1') (c1 := -c0') (c2 := -c2') (c3 := -c3')
      hq ha1 ha0 ha2 ha3 h10_le h23_le
      (fun p hp p1 p0 p2 p3 => hcop p hp p0 p1 p2 p3)
      (hneg _ (hmul_sign _ he12)) (hneg _ (hmul_sign _ he13))
      (hneg _ (hmul_sign _ he02)) (hneg _ (hmul_sign _ he03))
      (hneg _ (hmul_sign _ he23))
      (by simpa [neg_sq] using hn12) (by simpa [neg_sq] using hn23)
      (by simpa [neg_sq] using hm1) (by simpa [neg_sq] using hm0)
      (by simpa [neg_sq] using hm2) (by simpa [neg_sq] using hm3)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · exact case2_classify_ordered (c0 := -c1') (c1 := -c0') (c2 := -c3') (c3 := -c2')
      hq ha1 ha0 ha3 ha2 h10_le h32_le
      (fun p hp p1 p0 p3 p2 => hcop p hp p0 p1 p2 p3)
      (hneg _ (hmul_sign _ he13)) (hneg _ (hmul_sign _ he12))
      (hneg _ (hmul_sign _ he03)) (hneg _ (hmul_sign _ he02))
      (hneg _ (hmul_sign _ he23))
      (by simpa [neg_sq] using hn13) (by simpa [neg_sq] using hn23.symm)
      (by simpa [neg_sq] using hm1) (by simpa [neg_sq] using hm0)
      (by simpa [neg_sq] using hm3) (by simpa [neg_sq] using hm2)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

private theorem row_criterion {q b : ℤ} {a k : Fin 4 → ℤ}
    (hq : 0 < q)
    (ha_pos : ∀ i, 0 < a i)
    (ha_cop : ∀ p : ℕ, p.Prime → (∀ i, (p : ℤ) ∣ a i) → False)
    (hmod : ∀ i, q ∣ a i ^ 2 * b - k i ^ 2)
    (hneq : ∀ i j, i ≠ j → (a i, k i ^ 2) ≠ (a j, k j ^ 2))
    (hdet : ∀ i j, i ≠ j → (a i * k j - a j * k i) ^ 2 = q ^ 2 ∨ (a i * k j + a j * k i) ^ 2 = q ^ 2) :
    ∃ (u v k0 k1 k2 k3 e : ℤ),
      0 < u ∧ u < v ∧ Int.gcd u v = 1 ∧ (e = 1 ∨ e = -1) ∧ (e = 1 → v ≠ 2 * u) ∧
      q ∣ u ^ 2 * b - k0 ^ 2 ∧ q ∣ v ^ 2 * b - k1 ^ 2 ∧
      q ∣ (v - u) ^ 2 * b - k2 ^ 2 ∧ q ∣ (v + u) ^ 2 * b - k3 ^ 2 ∧
      2 * (v ^ 2 - u ^ 2) * k0 = (e * u - 2 * v) * q ∧
      2 * (v ^ 2 - u ^ 2) * k1 = (e * v - 2 * u) * q ∧
      2 * (v + u) * k2 = (e + 2) * q ∧
      2 * (v - u) * k3 = (e - 2) * q := by
  have hex_se : ∀ i j : Fin 4, i ≠ j → ∃ s e : ℤ,
      (s = 1 ∨ s = -1) ∧ (e = 1 ∨ e = -1) ∧ a i * k j - s * a j * k i = e * q := by
    intro i j hij
    rcases hdet i j hij with h | h
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h1 | h1
      · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by linarith⟩
      · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, by linarith⟩
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h1 | h1
      · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, by linarith⟩
      · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, by linarith⟩
  obtain ⟨s01, e01, hs01, he01, h01⟩ := hex_se 0 1 (by decide)
  obtain ⟨s02, e02, hs02, he02, h02⟩ := hex_se 0 2 (by decide)
  obtain ⟨s03, e03, hs03, he03, h03⟩ := hex_se 0 3 (by decide)
  obtain ⟨s12, e12, hs12, he12, h12⟩ := hex_se 1 2 (by decide)
  obtain ⟨s13, e13, hs13, he13, h13⟩ := hex_se 1 3 (by decide)
  obtain ⟨s23, e23, hs23, he23, h23⟩ := hex_se 2 3 (by decide)
  let c0 : ℤ := k 0
  let c1 : ℤ := s01 * k 1
  let c2 : ℤ := s02 * k 2
  let c3 : ℤ := s03 * k 3
  have hs01_sq : s01 ^ 2 = 1 := by rcases hs01 with rfl | rfl <;> norm_num
  have hs02_sq : s02 ^ 2 = 1 := by rcases hs02 with rfl | rfl <;> norm_num
  have hs03_sq : s03 ^ 2 = 1 := by rcases hs03 with rfl | rfl <;> norm_num
  have hc1_sq : c1 ^ 2 = k 1 ^ 2 := by simp only [c1]; rw [mul_pow, hs01_sq, one_mul]
  have hc2_sq : c2 ^ 2 = k 2 ^ 2 := by simp only [c2]; rw [mul_pow, hs02_sq, one_mul]
  have hc3_sq : c3 ^ 2 = k 3 ^ 2 := by simp only [c3]; rw [mul_pow, hs03_sq, one_mul]
  have hmul_s : ∀ x y : ℤ, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → (x * y = 1 ∨ x * y = -1) := by
    intro x y hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
  have hneg_s : ∀ x : ℤ, (x = 1 ∨ x = -1) → (-x = 1 ∨ -x = -1) := by
    intro x hx; rcases hx with rfl | rfl <;> norm_num
  let f01 := s01 * e01; let f02 := s02 * e02; let f03 := s03 * e03
  let f12 := s02 * e12; let f13 := s03 * e13; let f23 := s03 * e23
  have hf01 : f01 = 1 ∨ f01 = -1 := hmul_s _ _ hs01 he01
  have hf02 : f02 = 1 ∨ f02 = -1 := hmul_s _ _ hs02 he02
  have hf03 : f03 = 1 ∨ f03 = -1 := hmul_s _ _ hs03 he03
  have hf12 : f12 = 1 ∨ f12 = -1 := hmul_s _ _ hs02 he12
  have hf13 : f13 = 1 ∨ f13 = -1 := hmul_s _ _ hs03 he13
  have hf23 : f23 = 1 ∨ f23 = -1 := hmul_s _ _ hs03 he23
  let t12 := s01 * s02 * s12
  let t13 := s01 * s03 * s13
  let t23 := s02 * s03 * s23
  have ht12 : t12 = 1 ∨ t12 = -1 := hmul_s _ _ (hmul_s _ _ hs01 hs02) hs12
  have ht13 : t13 = 1 ∨ t13 = -1 := hmul_s _ _ (hmul_s _ _ hs01 hs03) hs13
  have ht23 : t23 = 1 ∨ t23 = -1 := hmul_s _ _ (hmul_s _ _ hs02 hs03) hs23
  have g01 : a 0 * c1 - a 1 * c0 = f01 * q := by
    calc a 0 * c1 - a 1 * c0 = s01 * (a 0 * k 1 - s01 * a 1 * k 0) := by
          simp only [c0, c1]; rcases hs01 with rfl | rfl <;> ring
      _ = f01 * q := by rw [h01]; simp only [f01]; ring
  have g02 : a 0 * c2 - a 2 * c0 = f02 * q := by
    calc a 0 * c2 - a 2 * c0 = s02 * (a 0 * k 2 - s02 * a 2 * k 0) := by
          simp only [c0, c2]; rcases hs02 with rfl | rfl <;> ring
      _ = f02 * q := by rw [h02]; simp only [f02]; ring
  have g03 : a 0 * c3 - a 3 * c0 = f03 * q := by
    calc a 0 * c3 - a 3 * c0 = s03 * (a 0 * k 3 - s03 * a 3 * k 0) := by
          simp only [c0, c3]; rcases hs03 with rfl | rfl <;> ring
      _ = f03 * q := by rw [h03]; simp only [f03]; ring
  have g12 : a 1 * c2 - t12 * a 2 * c1 = f12 * q := by
    calc a 1 * c2 - t12 * a 2 * c1 = s02 * (a 1 * k 2 - s12 * a 2 * k 1) := by
          simp only [c1, c2, t12]; rcases hs01 with rfl | rfl <;> ring
      _ = f12 * q := by rw [h12]; simp only [f12]; ring
  have g13 : a 1 * c3 - t13 * a 3 * c1 = f13 * q := by
    calc a 1 * c3 - t13 * a 3 * c1 = s03 * (a 1 * k 3 - s13 * a 3 * k 1) := by
          simp only [c1, c3, t13]; rcases hs01 with rfl | rfl <;> ring
      _ = f13 * q := by rw [h13]; simp only [f13]; ring
  have g23 : a 2 * c3 - t23 * a 3 * c2 = f23 * q := by
    calc a 2 * c3 - t23 * a 3 * c2 = s03 * (a 2 * k 3 - s23 * a 3 * k 2) := by
          simp only [c2, c3, t23]; rcases hs02 with rfl | rfl <;> ring
      _ = f23 * q := by rw [h23]; simp only [f23]; ring
  have hcop4 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a 0 → (p : ℤ) ∣ a 1 → (p : ℤ) ∣ a 2 → (p : ℤ) ∣ a 3 → False := by
    intro p hp p0 p1 p2 p3
    apply ha_cop p hp
    intro i; fin_cases i <;> assumption
  have hm0 : q ∣ a 0 ^ 2 * b - c0 ^ 2 := hmod 0
  have hm1 : q ∣ a 1 ^ 2 * b - c1 ^ 2 := by rw [hc1_sq]; exact hmod 1
  have hm2 : q ∣ a 2 ^ 2 * b - c2 ^ 2 := by rw [hc2_sq]; exact hmod 2
  have hm3 : q ∣ a 3 ^ 2 * b - c3 ^ 2 := by rw [hc3_sq]; exact hmod 3
  have hn01 : (a 0, c0 ^ 2) ≠ (a 1, c1 ^ 2) := by rw [hc1_sq]; exact hneq 0 1 (by decide)
  have hn02 : (a 0, c0 ^ 2) ≠ (a 2, c2 ^ 2) := by rw [hc2_sq]; exact hneq 0 2 (by decide)
  have hn03 : (a 0, c0 ^ 2) ≠ (a 3, c3 ^ 2) := by rw [hc3_sq]; exact hneq 0 3 (by decide)
  have hn12 : (a 1, c1 ^ 2) ≠ (a 2, c2 ^ 2) := by rw [hc1_sq, hc2_sq]; exact hneq 1 2 (by decide)
  have hn13 : (a 1, c1 ^ 2) ≠ (a 3, c3 ^ 2) := by rw [hc1_sq, hc3_sq]; exact hneq 1 3 (by decide)
  have hn23 : (a 2, c2 ^ 2) ≠ (a 3, c3 ^ 2) := by rw [hc2_sq, hc3_sq]; exact hneq 2 3 (by decide)
  rcases ht12 with ht12 | ht12 <;> rcases ht13 with ht13 | ht13 <;> rcases ht23 with ht23 | ht23
  · rw [ht12] at g12; rw [ht13] at g13; rw [ht23] at g23
    exact False.elim (case1_impossible hq (ha_pos 0) hf01 hf02 hf03 hf12 hf13 hf23
      g01 g02 g03 (by linarith) (by linarith) (by linarith))
  · rw [ht12] at g12; rw [ht13] at g13; rw [ht23] at g23
    exact case2_classify hq (ha_pos 0) (ha_pos 1) (ha_pos 2) (ha_pos 3) hcop4
      hf01 hf02 hf03 hf12 hf13 hf23 hn02 hn03 hn12 hn13 hn23 hm0 hm1 hm2 hm3
      g01 g02 g03 (by linarith) (by linarith) (by linarith)
  · rw [ht12] at g12; rw [ht13] at g13; rw [ht23] at g23
    exact case2_classify hq (ha_pos 0) (ha_pos 2) (ha_pos 1) (ha_pos 3)
      (fun p hp p0 p2 p1 p3 => hcop4 p hp p0 p1 p2 p3)
      hf02 hf01 hf03 (hneg_s _ hf12) hf23 hf13 hn01 hn03 hn12.symm hn23 hn13 hm0 hm2 hm1 hm3
      g02 g01 g03 (by linarith) (by linarith) (by linarith)
  · rw [ht12] at g12; rw [ht13] at g13; rw [ht23] at g23
    exact case2_classify (c0 := c1) (c1 := c2) (c2 := c0) (c3 := -c3)
      hq (ha_pos 1) (ha_pos 2) (ha_pos 0) (ha_pos 3)
      (fun p hp p1 p2 p0 p3 => hcop4 p hp p0 p1 p2 p3)
      hf12 (hneg_s _ hf01) (hneg_s _ hf13) (hneg_s _ hf02) (hneg_s _ hf23) (hneg_s _ hf03)
      hn01.symm (by simpa [neg_sq] using hn13) hn02.symm (by simpa [neg_sq] using hn23)
      (by simpa [neg_sq] using hn03)
      hm1 hm2 hm0 (by simpa [neg_sq] using hm3)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · rw [ht12] at g12; rw [ht13] at g13; rw [ht23] at g23
    exact case2_classify (c0 := c0) (c1 := c3) (c2 := c1) (c3 := c2)
      hq (ha_pos 0) (ha_pos 3) (ha_pos 1) (ha_pos 2)
      (fun p hp p0 p3 p1 p2 => hcop4 p hp p0 p1 p2 p3)
      hf03 hf01 hf02 (hneg_s _ hf13) (hneg_s _ hf23) hf12 hn01 hn02 hn13.symm hn23.symm hn12
      hm0 hm3 hm1 hm2
      g03 g01 g02 (by linarith) (by linarith) (by linarith)
  · rw [ht12] at g12; rw [ht13] at g13; rw [ht23] at g23
    exact case2_classify (c0 := c1) (c1 := c3) (c2 := c0) (c3 := -c2)
      hq (ha_pos 1) (ha_pos 3) (ha_pos 0) (ha_pos 2)
      (fun p hp p1 p3 p0 p2 => hcop4 p hp p0 p1 p2 p3)
      hf13 (hneg_s _ hf01) (hneg_s _ hf12) (hneg_s _ hf03) (hneg_s _ hf23) (hneg_s _ hf02)
      hn01.symm (by simpa [neg_sq] using hn12) hn03.symm (by simpa [neg_sq] using hn23.symm)
      (by simpa [neg_sq] using hn02)
      hm1 hm3 hm0 (by simpa [neg_sq] using hm2)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · rw [ht12] at g12; rw [ht13] at g13; rw [ht23] at g23
    exact case2_classify (c0 := c2) (c1 := c3) (c2 := c0) (c3 := -c1)
      hq (ha_pos 2) (ha_pos 3) (ha_pos 0) (ha_pos 1)
      (fun p hp p2 p3 p0 p1 => hcop4 p hp p0 p1 p2 p3)
      hf23 (hneg_s _ hf02) (hneg_s _ hf12) (hneg_s _ hf03) (hneg_s _ hf13) (hneg_s _ hf01)
      hn02.symm (by simpa [neg_sq] using hn12.symm) hn03.symm (by simpa [neg_sq] using hn13.symm)
      (by simpa [neg_sq] using hn01)
      hm2 hm3 hm0 (by simpa [neg_sq] using hm1)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · rw [ht12] at g12; rw [ht13] at g13; rw [ht23] at g23
    exact False.elim (case3_impossible (c0 := -c0) (c1 := c1) (c2 := c2) (c3 := c3)
      hq (ha_pos 0) (ha_pos 1) (ha_pos 2) (ha_pos 3)
      hf01 hf02 hf03 hf12 hf13 hf23
      (by simpa [neg_sq] using hn01) (by simpa [neg_sq] using hn02) (by simpa [neg_sq] using hn03)
      hn12 hn13 hn23
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))


private def HasQuad (m : ℕ) (b : ℤ) : Prop :=
  ∃ A B : Fin 4 → ℤ, (∀ i, A i ≠ 0) ∧ Function.Injective (fun i => (A i, B i)) ∧
    (∀ i j, i ≠ j → ∃ R : Polynomial ℤ,
      (Polynomial.C (A i) * Polynomial.X + Polynomial.C (B i)) *
      (Polynomial.C (A j) * Polynomial.X + Polynomial.C (B j)) +
      (Polynomial.C (2 * (m : ℤ)) * Polynomial.X + Polynomial.C b) = R ^ 2)

private def Cover (l : ℕ) (h g : ℤ) : Prop :=
  (2 : ℤ) ∣ h - g ∧
  ((8 ∣ l ∧ ((16 : ℤ) ∣ h - g ∨ (16 : ℤ) ∣ h - 9 * g)) ∨
    (3 ∣ l ∧ (3 : ℤ) ∣ h - g) ∨ (9 ∣ l ∧ (9 : ℤ) ∣ h) ∨
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ l ∧
      (p : ℤ) ∣ (h - g) * (h - 9 * g) * (9 * h - g))

private def Template (a c : ℤ) : Prop :=
  ∃ U B : Fin 4 → ℤ, (∀ i, U i ≠ 0) ∧ Function.Injective (fun i => U i ^ 2) ∧
    ∀ i j, i ≠ j → ∃ k : ℤ,
      U i ^ 2 * B j + U j ^ 2 * B i + a = 2 * (U i * U j) * k ∧
      B i * B j + c = k ^ 2

private theorem transfer {m : ℕ} {b g a c d w : ℤ}
    (hm : 0 < m) (ha : 2 * (m : ℤ) = g * a * d) (hb : b = g * a * w + g ^ 2 * c)
    (ht : Template a c) : HasQuad m b := by
  rcases ht with ⟨U, B, hn, hi, he⟩
  have hd : d ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at ha
    omega
  refine ⟨fun i => d * U i ^ 2, fun i => w * U i ^ 2 + g * B i, ?_, ?_, ?_⟩
  · intro i
    exact mul_ne_zero hd (pow_ne_zero _ (hn i))
  · intro i j hij
    apply hi
    exact mul_left_cancel₀ hd (congrArg Prod.fst hij)
  · intro i j hij
    obtain ⟨k, hk1, hk0⟩ := he i j hij
    let r := d * (U i * U j)
    let s := w * (U i * U j) + g * k
    refine ⟨Polynomial.C r * Polynomial.X + Polynomial.C s, coeffs_to_quad_eq_sq ?_ ?_ ?_⟩
    · dsimp [r]
      ring
    · dsimp [r, s]
      rw [ha]
      linear_combination (d * g) * hk1
    · dsimp [s]
      rw [hb]
      linear_combination (w * g) * hk1 + (g ^ 2) * hk0

private theorem transfer_dvd {m l : ℕ} {b h g a c : ℤ} (hm : 0 < m)
    (hmul : (m : ℤ) = g * (l : ℤ)) (hb : b = g * h)
    (ha : a ∣ 2 * (l : ℤ)) (hc : a ∣ h - g * c) (ht : Template a c) :
    HasQuad m b := by
  obtain ⟨d, hd⟩ := ha
  obtain ⟨w, hw⟩ := hc
  refine transfer hm (g := g) (d := d) (w := w) ?_ ?_ ht
  · rw [hmul]
    linear_combination g * hd
  · rw [hb]
    linear_combination g * hw

private theorem template16one : Template (16) (1) := by
  let U : Fin 4 → ℤ := ![2, 5, 7, 12]
  let B : Fin 4 → ℤ := ![0, 1, 3, 8]
  let K : Fin 4 → Fin 4 → ℤ :=
    ![![0, 1, 1, 1], ![1, 0, 2, 3], ![1, 2, 0, 5], ![1, 3, 5, 0]]
  refine ⟨U, B, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [U] <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> (first | rfl | norm_num [U] at hij)
  · intro i j hij
    refine ⟨K i j, ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | skip
    all_goals constructor <;> simp [U, B, K] <;> ring

private theorem template16nine : Template (16) (9) := by
  let U : Fin 4 → ℤ := ![1, 4, 5, 6]
  let B : Fin 4 → ℤ := ![0, 8, 14, 20]
  let K : Fin 4 → Fin 4 → ℤ :=
    ![![0, 3, 3, 3], ![3, 0, 11, 13], ![3, 11, 0, 17], ![3, 13, 17, 0]]
  refine ⟨U, B, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [U] <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> (first | rfl | norm_num [U] at hij)
  · intro i j hij
    refine ⟨K i j, ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | skip
    all_goals constructor <;> simp [U, B, K] <;> ring

private theorem templateNine (t : ℤ) (ht : 2 ≤ t) : Template (2 * (2 * t + 1)) (9) := by
  let U : Fin 4 → ℤ := ![1, t, t + 1, 2 * t + 1]
  let B : Fin 4 → ℤ := ![0, 2 * t - 2, 2 * t + 4, 8 * t + 4]
  let K : Fin 4 → Fin 4 → ℤ :=
    ![![0, 3, 3, 3], ![3, 0, 2 * t + 1, 4 * t - 1], ![3, 2 * t + 1, 0, 4 * t + 5], ![3, 4 * t - 1, 4 * t + 5, 0]]
  refine ⟨U, B, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [U] <;> omega
  · intro i j hij
    have hroot := sq_eq_sq_iff_eq_or_eq_neg.1 hij
    fin_cases i <;> fin_cases j <;> (first | rfl | (norm_num [U] at hroot <;> omega))
  · intro i j hij
    refine ⟨K i j, ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | skip
    all_goals constructor <;> simp [U, B, K] <;> ring

private theorem templateTen (t : ℤ) (ht : 1 ≤ t) : Template (2 * (2 * t + 1)) (1) := by
  let U : Fin 4 → ℤ := ![1, 3 * t + 1, 3 * t + 2, 3 * (2 * t + 1)]
  let B : Fin 4 → ℤ := ![0, 2 * t, 2 * t + 2, 8 * t + 4]
  let K : Fin 4 → Fin 4 → ℤ :=
    ![![0, 1, 1, 1], ![1, 0, 2 * t + 1, 4 * t + 1], ![1, 2 * t + 1, 0, 4 * t + 3], ![1, 4 * t + 1, 4 * t + 3, 0]]
  refine ⟨U, B, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [U] <;> omega
  · intro i j hij
    have hroot := sq_eq_sq_iff_eq_or_eq_neg.1 hij
    fin_cases i <;> fin_cases j <;> (first | rfl | (norm_num [U] at hroot <;> omega))
  · intro i j hij
    refine ⟨K i j, ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | skip
    all_goals constructor <;> simp [U, B, K] <;> ring

private theorem templateEleven (t : ℤ) (ht : t ≠ 0) : Template (2 * (6 * t - 1)) ((4 * t - 1) ^ 2) := by
  let U : Fin 4 → ℤ := ![3, 3 * t - 2, 3 * t + 1, 6 * t - 1]
  let B : Fin 4 → ℤ := ![4 * (3 * t - 1), 2 * (t - 1) * (6 * t^2 - 4 * t + 1), 2 * t * (6 * t^2 + 2 * t - 1), 4 * t * (2 * t - 1) * (6 * t - 1)]
  let K : Fin 4 → Fin 4 → ℤ :=
    ![![0, 12 * t^2 - 12 * t + 3, 12 * t^2 - 1, 24 * t^2 - 12 * t + 1], ![12 * t^2 - 12 * t + 3, 0, 12 * t^3 - 8 * t^2 - 2 * t + 1, 24 * t^3 - 28 * t^2 + 8 * t - 1], ![12 * t^2 - 1, 12 * t^3 - 8 * t^2 - 2 * t + 1, 0, 24 * t^3 - 4 * t^2 - 4 * t + 1], ![24 * t^2 - 12 * t + 1, 24 * t^3 - 28 * t^2 + 8 * t - 1, 24 * t^3 - 4 * t^2 - 4 * t + 1, 0]]
  refine ⟨U, B, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [U] <;> omega
  · intro i j hij
    have hroot := sq_eq_sq_iff_eq_or_eq_neg.1 hij
    fin_cases i <;> fin_cases j <;> (first | rfl | (norm_num [U] at hroot <;> omega))
  · intro i j hij
    refine ⟨K i j, ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | skip
    all_goals constructor <;> simp [U, B, K] <;> ring

private theorem cancel_dvd {d a b : ℤ} (hd : d ≠ 0) (h : d * a ∣ d * b) : a ∣ b := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, mul_left_cancel₀ hd (by simpa only [mul_assoc] using hk)⟩

private theorem dvd_both_squares {d z u v : ℤ} (hc : IsCoprime u v)
    (hu : d ∣ z * u ^ 2) (hv : d ∣ z * v ^ 2) : d ∣ z := by
  have hc2 : IsCoprime (u ^ 2) (v ^ 2) := hc.pow_left.pow_right
  obtain ⟨a, b, hab⟩ := hc2
  have h := dvd_add (dvd_mul_of_dvd_left hu a) (dvd_mul_of_dvd_left hv b)
  have heq : z * u ^ 2 * a + z * v ^ 2 * b = z := by
    linear_combination z * hab
  rwa [heq] at h

private theorem dvd_twice_of_odd {p z : ℤ} (hp : ¬ (2 : ℤ) ∣ p)
    (hz : (2 : ℤ) ∣ z) (h : p ∣ z) : 2 * p ∣ z := by
  obtain ⟨k, hk⟩ := h
  have hko : (2 : ℤ) ∣ k := by
    have hpk : (2 : ℤ) ∣ p * k := hk ▸ hz
    rcases Int.Prime.dvd_mul' Nat.prime_two hpk with h' | h'
    · exact (hp h').elim
    · exact h'
  obtain ⟨r, hr⟩ := hko
  exact ⟨r, by rw [hk, hr]; ring⟩

private theorem prime_not_dvd_const {p n : ℕ} (hn : 0 < n) (hlt : n < p) :
    ¬ (p : ℤ) ∣ (n : ℤ) := by
  intro h
  exact (Nat.not_le.mpr hlt) (Nat.le_of_dvd hn (Int.natCast_dvd_natCast.mp h))

private theorem sufficient {m g : ℕ} {b : ℤ} (hm : 0 < m) (hg : 0 < g) (hgm : g ∣ m)
    (hgb : (g : ℤ) ∣ b) (hcov : Cover (m / g) (b / (g : ℤ)) (g : ℤ)) :
    HasQuad m b := by
  let l := m / g
  let h := b / (g : ℤ)
  have hml : (m : ℤ) = (g : ℤ) * (l : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hgm).symm
  have hbh : b = (g : ℤ) * h := by
    simpa only [h, mul_comm] using (Int.ediv_mul_cancel hgb).symm
  change Cover l h (g : ℤ) at hcov
  obtain ⟨hpar, hcase⟩ := hcov
  rcases hcase with ⟨hl8, hb16 | hb16⟩ | ⟨hl3, hb3⟩ | ⟨hl9, hb9⟩ |
    ⟨p, hp, hp5, hpl, hpb⟩
  · have hstep : (16 : ℤ) ∣ 2 * (l : ℤ) := by
      simpa using mul_dvd_mul_left (2 : ℤ) (Int.natCast_dvd_natCast.mpr hl8)
    exact transfer_dvd hm hml hbh hstep (by simpa using hb16) template16one
  · have hstep : (16 : ℤ) ∣ 2 * (l : ℤ) := by
      simpa using mul_dvd_mul_left (2 : ℤ) (Int.natCast_dvd_natCast.mpr hl8)
    exact transfer_dvd hm hml hbh hstep (by simpa [mul_comm] using hb16) template16nine
  · have hstep : (6 : ℤ) ∣ 2 * (l : ℤ) := by
      simpa using mul_dvd_mul_left (2 : ℤ) (Int.natCast_dvd_natCast.mpr hl3)
    have hb6 : (6 : ℤ) ∣ h - (g : ℤ) := by
      exact dvd_twice_of_odd (by norm_num : ¬ (2 : ℤ) ∣ 3) hpar hb3
    exact transfer_dvd (c := 1) hm hml hbh hstep (by simpa using hb6)
      (by simpa using templateTen 1 (by norm_num))
  · have hstep : (18 : ℤ) ∣ 2 * (l : ℤ) := by
      simpa using mul_dvd_mul_left (2 : ℤ) (Int.natCast_dvd_natCast.mpr hl9)
    have hb18 : (18 : ℤ) ∣ h - 9 * (g : ℤ) := by
      apply dvd_twice_of_odd (by norm_num : ¬ (2 : ℤ) ∣ 9)
      · omega
      · exact dvd_sub hb9 (dvd_mul_right _ _)
    exact transfer_dvd (c := 9) hm hml hbh hstep (by simpa [mul_comm] using hb18)
      (by simpa using templateNine 4 (by norm_num))
  · let P : ℤ := p
    have hP5 : 5 ≤ P := by
      change (5 : ℤ) ≤ (p : ℤ)
      exact_mod_cast hp5
    have hodd : ¬ (2 : ℤ) ∣ P := by
      intro hd
      have hd' : 2 ∣ p := Int.natCast_dvd_natCast.mp (by exact hd)
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd'
      omega
    have hnot3 : ¬ (3 : ℤ) ∣ P := by
      intro hd
      have hd' : 3 ∣ p := Int.natCast_dvd_natCast.mp (by exact hd)
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd'
      omega
    have hstep : 2 * P ∣ 2 * (l : ℤ) :=
      mul_dvd_mul_left 2 (Int.natCast_dvd_natCast.mpr hpl)
    have htemplate (t : ℤ) (ht : 2 * t + 1 = P) (c : ℤ)
        (hs : Template (2 * (2 * t + 1)) c) (hc : 2 ∣ h - (g : ℤ) * c)
        (hpdiv : P ∣ h - (g : ℤ) * c) : HasQuad m b := by
      rw [ht] at hs
      exact transfer_dvd hm hml hbh hstep (dvd_twice_of_odd hodd hc hpdiv) hs
    have hsplit := Int.Prime.dvd_mul' hp hpb
    rcases hsplit with hab | hc
    · let t := (P - 1) / 2
      have ht : 2 * t + 1 = P := by dsimp [t]; omega
      have htp : 2 ≤ t := by omega
      rcases Int.Prime.dvd_mul' hp hab with ha | hb'
      · apply htemplate t ht 1 (templateTen t (by omega : 1 ≤ t))
        · simpa using hpar
        · simpa using ha
      · apply htemplate t ht 9 (templateNine t htp)
        · rw [mul_comm (g : ℤ) 9]
          omega
        · simpa [mul_comm] using hb'
    · have hr2 : (P % 6) % 2 ≠ 0 := by
        rw [Int.emod_emod_of_dvd _ (by norm_num : (2 : ℤ) ∣ 6)]
        exact fun hz => hodd (Int.dvd_iff_emod_eq_zero.mpr hz)
      have hr3 : (P % 6) % 3 ≠ 0 := by
        rw [Int.emod_emod_of_dvd _ (by norm_num : (3 : ℤ) ∣ 6)]
        exact fun hz => hnot3 (Int.dvd_iff_emod_eq_zero.mpr hz)
      have hr : P % 6 = 1 ∨ P % 6 = 5 := by
        have hlow : 0 ≤ P % 6 := Int.emod_nonneg _ (by norm_num)
        have hhigh : P % 6 < 6 := Int.emod_lt_of_pos _ (by norm_num)
        generalize P % 6 = r at hr2 hr3 hlow hhigh ⊢
        interval_cases r <;> omega
      have hex : ∃ t : ℤ, 6 * t - 1 = P ∨ 6 * t - 1 = -P := by
        rcases hr with hr | hr
        · exact ⟨(1 - P) / 6, Or.inr (by omega)⟩
        · exact ⟨(P + 1) / 6, Or.inl (by omega)⟩
      obtain ⟨t, ht⟩ := hex
      have ht0 : t ≠ 0 := by
        intro hz
        subst t
        rcases ht with ht | ht <;> omega
      have hd : P ∣ 6 * t - 1 := by
        rcases ht with ht | ht
        · rw [ht]
        · rw [ht]
          exact dvd_neg.mpr dvd_rfl
      have hd' : (6 * t - 1) ∣ P := by
        rcases ht with ht | ht
        · rw [ht]
        · rw [ht]
          exact neg_dvd.mpr dvd_rfl
      let c : ℤ := (4 * t - 1) ^ 2
      have hfactor : P ∣ 9 * c - 1 := by
        have heq : 9 * c - 1 = (6 * t - 1) * (8 * (3 * t - 1)) := by
          dsimp [c]
          ring
        exact heq ▸ dvd_mul_of_dvd_left hd _
      have hpc : P ∣ 9 * (h - (g : ℤ) * c) := by
        have heq : 9 * (h - (g : ℤ) * c) = (9 * h - (g : ℤ)) -
            (9 * c - 1) * (g : ℤ) := by ring
        rw [heq]
        exact dvd_sub hc (dvd_mul_of_dvd_left hfactor _)
      have hPnot9 : ¬ P ∣ 9 := by
        intro h
        have h' := Int.Prime.dvd_mul' hp (show (p : ℤ) ∣ 3 * 3 by simpa using h)
        have hPnot3 : ¬ P ∣ 3 := prime_not_dvd_const (by norm_num) (by omega : 3 < p)
        exact h'.elim hPnot3 hPnot3
      have hpc' : P ∣ h - (g : ℤ) * c :=
        (Int.Prime.dvd_mul' hp hpc).resolve_left hPnot9
      have hpar' : (2 : ℤ) ∣ h - (g : ℤ) * c := by
        obtain ⟨r, hr⟩ := hpar
        refine ⟨r - (g : ℤ) * (8 * t ^ 2 - 4 * t), ?_⟩
        dsimp [c]
        linear_combination hr
      have hstep' : 2 * (6 * t - 1) ∣ 2 * (l : ℤ) :=
        dvd_trans (mul_dvd_mul_left 2 hd') hstep
      have hb' : 2 * (6 * t - 1) ∣ h - (g : ℤ) * c :=
        dvd_trans (mul_dvd_mul_left 2 hd') (dvd_twice_of_odd hodd hpar' hpc')
      exact transfer_dvd hm hml hbh hstep' hb' (templateEleven t ht0)

private theorem dvd_of_coeff_pair {d a u v x : ℤ} (hc : IsCoprime u v)
    (hu : d ∣ (a * u - 2 * v) * x) (hv : d ∣ (a * v - 2 * u) * x)
    (ha : a = 1 ∨ a = -1) : d ∣ 3 * x := by
  have hleft := dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left hu a) (dvd_mul_of_dvd_left hv 2))
  have hright := dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left hv a) (dvd_mul_of_dvd_left hu 2))
  have hle : -((a * u - 2 * v) * x * a + (a * v - 2 * u) * x * 2) =
      3 * x * u := by rcases ha with rfl | rfl <;> ring
  have hre : -((a * v - 2 * u) * x * a + (a * u - 2 * v) * x * 2) =
      3 * x * v := by rcases ha with rfl | rfl <;> ring
  rw [hle] at hleft
  rw [hre] at hright
  obtain ⟨r, s, hrs⟩ := hc
  have h := dvd_add (dvd_mul_of_dvd_left hleft r) (dvd_mul_of_dvd_left hright s)
  have heq : 3 * x * u * r + 3 * x * v * s = 3 * x := by linear_combination 3 * x * hrs
  rwa [heq] at h

private theorem extract_row {m : ℕ} {b q u v k0 k1 k2 e : ℤ}
    (hq : 0 < q) (hqm : q ∣ 2 * (m : ℤ))
    (hu : 0 < u) (huv : u < v) (hcop : Int.gcd u v = 1)
    (he : e = 1 ∨ e = -1) (hne : e = 1 → v ≠ 2 * u)
    (hm0 : q ∣ u ^ 2 * b - k0 ^ 2) (hm1 : q ∣ v ^ 2 * b - k1 ^ 2)
    (hk0 : 2 * (v ^ 2 - u ^ 2) * k0 = (e * u - 2 * v) * q)
    (hk1 : 2 * (v ^ 2 - u ^ 2) * k1 = (e * v - 2 * u) * q)
    (hk2 : 2 * (v + u) * k2 = (e + 2) * q) :
    ∃ g : ℕ, 0 < g ∧ g ∣ m ∧ (g : ℤ) ∣ b ∧
      ∃ U V f S T : ℤ,
        0 < S ∧ 0 < T ∧ IsCoprime U V ∧
        (f = 1 ∨ f = 3) ∧ IsCoprime f (g : ℤ) ∧
        U - V = S ∧ U + V = f * T ∧ S ≠ f * T ∧ f * T ≠ 3 * S ∧
        S * T ∣ ((m / g : ℕ) : ℤ) ∧
        (∀ d : ℤ, d ∣ 2 * (S * T) → d ∣ 4 * S →
          d ∣ f ^ 2 * (b / (g : ℤ)) - (g : ℤ)) ∧
        (∀ d : ℤ, d ∣ 2 * (S * T) → d ∣ 4 * T →
          d ∣ b / (g : ℤ) - (4 - f) ^ 2 * (g : ℤ)) := by
  have htwoq : (2 : ℤ) ∣ q := by
    rcases he with rfl | rfl
    · have hh : 2 * ((v + u) * k2) = 3 * q := by linear_combination hk2
      omega
    · exact ⟨(v + u) * k2, by linear_combination -hk2⟩
  obtain ⟨n, hn⟩ := htwoq
  have hnpos : 0 < n := by omega
  have hnm : n ∣ (m : ℤ) :=
    cancel_dvd (by norm_num : (2 : ℤ) ≠ 0) (by simpa only [hn] using hqm)
  let D : ℤ := v ^ 2 - u ^ 2
  have hDpos : 0 < D := by
    have hp := mul_pos (show 0 < v - u by omega) (show 0 < v + u by omega)
    dsimp [D]
    nlinarith
  have h0 : D * k0 = (e * u - 2 * v) * n := by
    rw [hn] at hk0
    dsimp [D]
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
    linear_combination hk0
  have h1 : D * k1 = (e * v - 2 * u) * n := by
    rw [hn] at hk1
    dsimp [D]
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
    linear_combination hk1
  have hcop' := Int.isCoprime_iff_nat_coprime.2 hcop
  have hDdvd : D ∣ 3 * n :=
    dvd_of_coeff_pair hcop' ⟨k0, h0.symm⟩ ⟨k1, h1.symm⟩ he
  obtain ⟨M, f, G, hMnat, hc, hfM, hGM⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left n (ne_of_gt hDpos))
  -- The orientation is fixed by the equations for the positive difference of slopes.
  have hD : D = f * (M : ℤ) := hfM
  have hN : n = G * (M : ℤ) := hGM
  have hM : 0 < (M : ℤ) := by exact_mod_cast hMnat
  have hfpos : 0 < f := by
    by_contra! hf
    have hh := mul_nonpos_of_nonpos_of_nonneg hf (le_of_lt hM)
    omega
  have hGpos : 0 < G := by
    by_contra! hg
    have hh := mul_nonpos_of_nonpos_of_nonneg hg (le_of_lt hM)
    omega
  have hfc : IsCoprime f G := Int.isCoprime_iff_nat_coprime.2 hc
  have hf3 : f ∣ 3 := by
    have h' : (M : ℤ) * f ∣ (M : ℤ) * (3 * G) := by
      convert hDdvd using 1
      · rw [hD]; ring
      · rw [hN]; ring
    exact hfc.dvd_of_dvd_mul_right (cancel_dvd (ne_of_gt hM) h')
  have hfcases : f = 1 ∨ f = 3 := by
    obtain ⟨w, hw⟩ := hf3
    have hwpos : 0 < w := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hfpos) h
      omega
    have hbound : f ≤ 3 := by
      have hh := mul_nonneg (le_of_lt hfpos) (show 0 ≤ w - 1 by omega)
      nlinarith
    interval_cases f <;> omega
  let U := v
  let V := e * u
  have hUVcop : IsCoprime U V := by
    rcases he with he' | he'
    · simpa [U, V, he'] using hcop'.symm
    · simpa [U, V, he'] using hcop'.symm.neg_right
  have hV0 : V ≠ 0 := by
    rcases he with he' | he' <;> simp [V, he', ne_of_gt hu]
  have hUne : U ≠ 2 * V := by
    rcases he with he' | he'
    · simpa [U, V, he'] using hne he'
    · dsimp [U, V]
      rw [he']
      omega
  have hSpos : 0 < U - V := by dsimp [U, V]; rcases he with rfl | rfl <;> omega
  have hTpos' : 0 < U + V := by dsimp [U, V]; rcases he with rfl | rfl <;> omega
  have hDT : D = (U - V) * (U + V) := by
    dsimp [D, U, V]
    rcases he with rfl | rfl <;> ring
  have hwu : f * (e * k1) = (U - 2 * V) * G := by
    rw [hD, hN] at h1
    dsimp [U, V]
    have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
    apply mul_right_cancel₀ (ne_of_gt hM)
    linear_combination e * h1 + v * G * (M : ℤ) * he2
  have hwv : f * k0 = (V - 2 * U) * G := by
    rw [hD, hN] at h0
    dsimp [U, V]
    apply mul_right_cancel₀ (ne_of_gt hM)
    linear_combination h0
  have hfuv : f ∣ U + V := by
    have hd : f ∣ (U - 2 * V) * G := ⟨e * k1, hwu.symm⟩
    have hfU : f ∣ U - 2 * V := hfc.dvd_of_dvd_mul_right hd
    rcases hfcases with hf | hf
    · simp [hf]
    · rw [hf] at hfU ⊢
      omega
  obtain ⟨T, hT⟩ := hfuv
  let S := U - V
  have hTpos : 0 < T := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hfpos) h
    omega
  have hMT : (M : ℤ) = S * T := by
    rw [hT] at hDT
    apply mul_left_cancel₀ (ne_of_gt hfpos)
    dsimp [S]
    calc f * (M : ℤ) = D := hD.symm
      _ = (U - V) * (f * T) := hDT
      _ = f * ((U - V) * T) := by ring
  obtain ⟨wu, hwue⟩ := hfc.dvd_of_dvd_mul_right (show f ∣ (U - 2 * V) * G from
    ⟨e * k1, hwu.symm⟩)
  obtain ⟨wv, hwve⟩ := hfc.dvd_of_dvd_mul_right (show f ∣ (V - 2 * U) * G from
    ⟨k0, hwv.symm⟩)
  have hku : e * k1 = G * wu := by
    rw [hwue] at hwu
    apply mul_left_cancel₀ (ne_of_gt hfpos)
    linear_combination hwu
  have hkv : k0 = G * wv := by
    rw [hwve] at hwv
    apply mul_left_cancel₀ (ne_of_gt hfpos)
    linear_combination hwv
  have heu : (e * k1) ^ 2 = k1 ^ 2 := by rcases he with rfl | rfl <;> ring
  have hev : V ^ 2 = u ^ 2 := by dsimp [V]; rcases he with rfl | rfl <;> ring
  have hdu : q ∣ U ^ 2 * b - (G * wu) ^ 2 := by rwa [← hku, heu]
  have hdv : q ∣ V ^ 2 * b - (G * wv) ^ 2 := by rwa [← hkv, hev]
  have hGq : G ∣ q := ⟨2 * (M : ℤ), by rw [hn, hN]; ring⟩
  have hbG : G ∣ b := by
    apply dvd_both_squares hUVcop
    · have hd := dvd_add (dvd_trans hGq hdu)
        (dvd_pow (dvd_mul_right G wu) (by norm_num : 2 ≠ 0))
      simpa only [sub_add_cancel, mul_comm b] using hd
    · have hd := dvd_add (dvd_trans hGq hdv)
        (dvd_pow (dvd_mul_right G wv) (by norm_num : 2 ≠ 0))
      simpa only [sub_add_cancel, mul_comm b] using hd
  let g := G.toNat
  have hgG : (g : ℤ) = G := Int.toNat_of_nonneg (le_of_lt hGpos)
  have hgpos : 0 < g := by omega
  have hGm : G ∣ (m : ℤ) := dvd_trans ⟨(M : ℤ), hN⟩ hnm
  have hgm : g ∣ m := Int.natCast_dvd_natCast.mp (hgG.symm ▸ hGm)
  let h := b / (g : ℤ)
  have hbh : b = G * h := by
    dsimp [h]
    rw [hgG]
    simpa [mul_comm] using (Int.ediv_mul_cancel hbG).symm
  have hml : (m : ℤ) = G * ((m / g : ℕ) : ℤ) := by
    rw [← hgG]
    exact_mod_cast (Nat.mul_div_cancel' hgm).symm
  have hMl : (M : ℤ) ∣ ((m / g : ℕ) : ℤ) := by
    apply cancel_dvd (ne_of_gt hGpos)
    rwa [← hml, ← hN]
  have hmodu : 2 * (M : ℤ) ∣ h * U ^ 2 - G * wu ^ 2 := by
    apply cancel_dvd (ne_of_gt hGpos)
    convert hdu using 1
    · rw [hn, hN]; ring
    · rw [hbh]; ring
  have hmodv : 2 * (M : ℤ) ∣ h * V ^ 2 - G * wv ^ 2 := by
    apply cancel_dvd (ne_of_gt hGpos)
    convert hdv using 1
    · rw [hn, hN]; ring
    · rw [hbh]; ring
  have hwu' : wu = (4 - f) * U - 2 * T := by
    rcases hfcases with hf | hf <;> rw [hf] at hwue hT ⊢ <;> omega
  have hwv' : wv = (4 - f) * V - 2 * T := by
    rcases hfcases with hf | hf <;> rw [hf] at hwve hT ⊢ <;> omega
  refine ⟨g, hgpos, hgm, (hgG.symm ▸ hbG), U, V, f, S, T, hSpos, hTpos,
    hUVcop, hfcases, (hgG.symm ▸ hfc), rfl, hT, ?_, ?_, hMT ▸ hMl, ?_, ?_⟩
  · dsimp [S]
    omega
  · dsimp [S]
    omega
  · intro d hdm hds
    rw [← hMT] at hdm
    change d ∣ f ^ 2 * h - (g : ℤ)
    rw [hgG]
    apply dvd_both_squares hUVcop
    · have hdiv := dvd_mul_of_dvd_right (dvd_trans hdm hmodu) (f ^ 2)
      have hs := dvd_mul_of_dvd_left hds (G * V)
      have heq : (f ^ 2 * h - G) * U ^ 2 =
          f ^ 2 * (h * U ^ 2 - G * wu ^ 2) - 4 * S * (G * V) := by
        dsimp [S]
        linear_combination -G * (f * wu + (U - 2 * V)) * hwue
      rw [heq]
      exact dvd_sub hdiv hs
    · have hdiv := dvd_mul_of_dvd_right (dvd_trans hdm hmodv) (f ^ 2)
      have hs := dvd_mul_of_dvd_left hds (G * U)
      have heq : (f ^ 2 * h - G) * V ^ 2 =
          f ^ 2 * (h * V ^ 2 - G * wv ^ 2) + 4 * S * (G * U) := by
        dsimp [S]
        linear_combination -G * (f * wv + (V - 2 * U)) * hwve
      rw [heq]
      exact dvd_add hdiv hs
  · intro d hdm hdt
    rw [← hMT] at hdm
    change d ∣ h - (4 - f) ^ 2 * (g : ℤ)
    rw [hgG]
    apply dvd_both_squares hUVcop
    · have hs := dvd_mul_of_dvd_left hdt (G * ((4 - f) * U - T))
      have heq : (h - (4 - f) ^ 2 * G) * U ^ 2 =
          (h * U ^ 2 - G * wu ^ 2) - 4 * T * (G * ((4 - f) * U - T)) := by
        rw [hwu']
        ring
      rw [heq]
      exact dvd_sub (dvd_trans hdm hmodu) hs
    · have hs := dvd_mul_of_dvd_left hdt (G * ((4 - f) * V - T))
      have heq : (h - (4 - f) ^ 2 * G) * V ^ 2 =
          (h * V ^ 2 - G * wv ^ 2) - 4 * T * (G * ((4 - f) * V - T)) := by
        rw [hwv']
        ring
      rw [heq]
      exact dvd_sub (dvd_trans hdm hmodv) hs
private theorem three_dvd_or_one {z : ℤ} (hz : 0 < z) (hodd : ¬ (2 : ℤ) ∣ z)
    (hlarge : ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ (p : ℤ) ∣ z) : z = 1 ∨ (3 : ℤ) ∣ z := by
  by_cases heq : z = 1
  · exact Or.inl heq
  · have hcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (le_of_lt hz)
    have hne : z.toNat ≠ 1 := by omega
    obtain ⟨p, hp, hpz⟩ := Nat.exists_prime_and_dvd hne
    have hd : (p : ℤ) ∣ z := hcast ▸ Int.natCast_dvd_natCast.mpr hpz
    have hp2 := hp.two_le
    have hp5 : p < 5 := by
      by_contra! hge
      exact hlarge p hp hge hd
    interval_cases p
    · exact (hodd hd).elim
    · exact Or.inr hd
    · norm_num at hp

private theorem row_cover {l : ℕ} {h g U V f S T : ℤ}
    (hS : 0 < S) (hT : 0 < T) (hcop : IsCoprime U V) (hf : f = 1 ∨ f = 3)
    (hfg : IsCoprime f g) (hsub : U - V = S) (hadd : U + V = f * T)
    (hneq : S ≠ f * T) (hneq3 : f * T ≠ 3 * S) (hl : S * T ∣ (l : ℤ))
    (hs : ∀ d : ℤ, d ∣ 2 * (S * T) → d ∣ 4 * S → d ∣ f ^ 2 * h - g)
    (ht : ∀ d : ℤ, d ∣ 2 * (S * T) → d ∣ 4 * T → d ∣ h - (4 - f) ^ 2 * g) :
    Cover l h g := by
  have hSl : S ∣ (l : ℤ) := dvd_trans (dvd_mul_right S T) hl
  have hTl : T ∣ (l : ℤ) := dvd_trans (dvd_mul_left T S) hl
  have hpar : (2 : ℤ) ∣ h - g := by
    have h := hs 2 (dvd_mul_right _ _) ⟨2 * S, by ring⟩
    rcases hf with hf | hf <;> rw [hf] at h <;> norm_num at h <;> omega
  refine ⟨hpar, ?_⟩
  by_cases hSe : (2 : ℤ) ∣ S
  · have hTe : (2 : ℤ) ∣ T := by rcases hf with h | h <;> rw [h] at hadd <;> omega
    have huv : ¬ (2 : ℤ) ∣ U ∨ ¬ (2 : ℤ) ∣ V := by
      by_contra! hh
      obtain ⟨a, b, hab⟩ := hcop
      have h1 := dvd_add (dvd_mul_of_dvd_right hh.1 a) (dvd_mul_of_dvd_right hh.2 b)
      rw [hab] at h1
      norm_num at h1
    have hfour : (4 : ℤ) ∣ S ∨ (4 : ℤ) ∣ T := by
      rcases hf with h | h <;> rw [h] at hadd <;> omega
    have h8M : (8 : ℤ) ∣ S * T := by
      rcases hfour with ⟨a, ha⟩ | ⟨b, hb⟩
      · obtain ⟨b, hb⟩ := hTe
        exact ⟨a * b, by rw [ha, hb]; ring⟩
      · obtain ⟨a, ha⟩ := hSe
        exact ⟨a * b, by rw [ha, hb]; ring⟩
    have h16M : (16 : ℤ) ∣ 2 * (S * T) := by
      simpa using mul_dvd_mul_left (2 : ℤ) h8M
    have h8l : 8 ∣ l := Int.natCast_dvd_natCast.mp (by simpa using dvd_trans h8M hl)
    refine Or.inl ⟨h8l, ?_⟩
    rcases hfour with hS4 | hT4
    · have h16S : (16 : ℤ) ∣ 4 * S := by simpa using mul_dvd_mul_left (4 : ℤ) hS4
      have hc := hs 16 h16M h16S
      rcases hf with hh | hh
      · left
        simpa [hh] using hc
      · right
        rw [hh] at hc
        norm_num at hc
        omega
    · have h16T : (16 : ℤ) ∣ 4 * T := by simpa using mul_dvd_mul_left (4 : ℤ) hT4
      have hc := ht 16 h16M h16T
      rcases hf with hh | hh
      · right
        norm_num [hh] at hc
        exact hc
      · left
        norm_num [hh] at hc
        exact hc
  · have hTe : ¬ (2 : ℤ) ∣ T := by rcases hf with h | h <;> rw [h] at hadd <;> omega
    have hsl (d : ℤ) (hd : d ∣ S) : d ∣ f ^ 2 * h - g := by
      apply hs d
      · exact dvd_trans hd ⟨2 * T, by ring⟩
      · exact dvd_trans hd (dvd_mul_left S 4)
    have htl (d : ℤ) (hd : d ∣ T) : d ∣ h - (4 - f) ^ 2 * g := by
      apply ht d
      · exact dvd_trans hd ⟨2 * S, by ring⟩
      · exact dvd_trans hd (dvd_mul_left T 4)
    have hSlarge (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hd : (p : ℤ) ∣ S) :
        ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ l ∧
          (p : ℤ) ∣ (h - g) * (h - 9 * g) * (9 * h - g) := by
      refine ⟨p, hp, hp5, Int.natCast_dvd_natCast.mp (dvd_trans hd hSl), ?_⟩
      have ha := hsl _ hd
      rcases hf with hh | hh
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by simpa [hh] using ha) _) _
      · exact dvd_mul_of_dvd_right (by norm_num [hh] at ha; exact ha) _
    have hTlarge (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hd : (p : ℤ) ∣ T) :
        ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ l ∧
          (p : ℤ) ∣ (h - g) * (h - 9 * g) * (9 * h - g) := by
      refine ⟨p, hp, hp5, Int.natCast_dvd_natCast.mp (dvd_trans hd hTl), ?_⟩
      have ha := htl _ hd
      rcases hf with hh | hh
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by norm_num [hh] at ha; exact ha) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num [hh] at ha; exact ha) _) _
    by_cases hbig : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ ((p : ℤ) ∣ S ∨ (p : ℤ) ∣ T)
    · obtain ⟨p, hp, hp5, hpd | hpd⟩ := hbig
      · exact Or.inr (Or.inr (Or.inr (hSlarge p hp hp5 hpd)))
      · exact Or.inr (Or.inr (Or.inr (hTlarge p hp hp5 hpd)))
    have hSF : ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ (p : ℤ) ∣ S :=
      fun p hp hp5 hd => hbig ⟨p, hp, hp5, Or.inl hd⟩
    have hTF : ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ (p : ℤ) ∣ T :=
      fun p hp hp5 hd => hbig ⟨p, hp, hp5, Or.inr hd⟩
    have hS3 := three_dvd_or_one hS hSe hSF
    have hT3 := three_dvd_or_one hT hTe hTF
    have hone : ¬ (S = 1 ∧ T = 1) := by
      rintro ⟨rfl, rfl⟩
      rcases hf with hh | hh <;> omega
    have h3l : 3 ∣ l := by
      apply Int.natCast_dvd_natCast.mp
      rcases hS3 with h | hd
      · rcases hT3 with hh | hh
        · exact (hone ⟨h, hh⟩).elim
        · exact dvd_trans hh hTl
      · exact dvd_trans hd hSl
    by_cases h3h : (3 : ℤ) ∣ h - g
    · exact Or.inr (Or.inl ⟨h3l, h3h⟩)
    have hS1 : S = 1 := by
      rcases hS3 with hh | hd
      · exact hh
      · exfalso
        have hs' := hsl 3 hd
        rcases hf with hh | hh
        · exact h3h (by simpa [hh] using hs')
        · norm_num [hh] at hs'
          have hg3 : (3 : ℤ) ∣ g := by omega
          rw [hh] at hfg
          obtain ⟨a, b, hab⟩ := hfg
          have h := dvd_add (dvd_mul_right (3 : ℤ) a)
            (dvd_mul_of_dvd_right hg3 b)
          have heq : 3 * a + b * g = 1 := by linarith
          rw [heq] at h
          norm_num at h
    have hT3' : (3 : ℤ) ∣ T := hT3.resolve_left (fun h => hone ⟨hS1, h⟩)
    have hf1 : f = 1 := by
      rcases hf with hh | hh
      · exact hh
      · have ht' := htl 3 hT3'
        exact (h3h (by norm_num [hh] at ht'; exact ht')).elim
    obtain ⟨z, hz⟩ := hT3'
    have hzpos : 0 < z := by omega
    have hoddz : ¬ (2 : ℤ) ∣ z := by
      intro hd
      obtain ⟨w, hw⟩ := hd
      exact hTe ⟨3 * w, by omega⟩
    have hTFz : ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ (p : ℤ) ∣ z := by
      intro p hp hp5 hd
      apply hTF p hp hp5
      rw [hz]
      exact dvd_mul_of_dvd_right hd _
    have hz3 : (3 : ℤ) ∣ z := by
      apply (three_dvd_or_one hzpos hoddz hTFz).resolve_left
      intro heq
      rw [hf1, hz, heq, hS1] at hneq3
      norm_num at hneq3
    have h9T : (9 : ℤ) ∣ T := by
      obtain ⟨w, hw⟩ := hz3
      exact ⟨w, by omega⟩
    have h9l : 9 ∣ l := Int.natCast_dvd_natCast.mp (dvd_trans h9T hTl)
    have h9h := htl 9 h9T
    norm_num [hf1] at h9h
    exact Or.inr (Or.inr (Or.inl ⟨h9l, by omega⟩))

private theorem necessary {m : ℕ} {b : ℤ} (hm : 0 < m) (hQ : HasQuad m b) :
    ∃ g : ℕ, 0 < g ∧ g ∣ m ∧ (g : ℤ) ∣ b ∧
      Cover (m / g) (b / (g : ℤ)) (g : ℤ) := by
  obtain ⟨A, B, hA, hAB, hsq⟩ := hQ
  obtain ⟨q, a, k, hq, hqm, ha, _, hcop, hmod, hneq, hdet⟩ :=
    quad_to_row hm hA hAB hsq
  obtain ⟨u, v, k0, k1, k2, k3, e, hu, huv, hc, he, hne, hm0, hm1, _, _,
    hk0, hk1, hk2, _⟩ := row_criterion hq ha hcop hmod hneq hdet
  obtain ⟨g, hg, hgm, hgb, U, V, f, S, T, hS, hT, hUV, hf, hfg, hsub, hadd,
    hneq, hneq3, hl, hs, ht⟩ := extract_row hq hqm hu huv hc he hne hm0 hm1 hk0 hk1 hk2
  exact ⟨g, hg, hgm, hgb, row_cover hS hT hUV hf hfg hsub hadd hneq hneq3 hl hs ht⟩

end Conjectures.CenterManuscripts.QuadDujellaCriterionAux

theorem Conjectures.CenterManuscripts.QuadDujellaCriterion : (by
  classical
  exact let Q := fun (m : ℕ) (b : ℤ) => ∃ A B : Fin 4 → ℤ, (∀ i, A i ≠ 0) ∧ Function.Injective (fun i => (A i,B i)) ∧ (∀ i j, i ≠ j → ∃ R : Polynomial ℤ, (Polynomial.C (A i)*Polynomial.X + Polynomial.C (B i)) * (Polynomial.C (A j)*Polynomial.X + Polynomial.C (B j)) + (Polynomial.C (2*(m:ℤ))*Polynomial.X + Polynomial.C b) = R^2); ∀ (m : ℕ) (b : ℤ), 0 < m → (Q m b ↔ ∃ g : ℕ, 0 < g ∧ g ∣ m ∧ (g : ℤ) ∣ b ∧ (let h := b / g; let l := m / g; (2:ℤ) ∣ h-g ∧ ((8 ∣ l ∧ ((16:ℤ) ∣ h-g ∨ (16:ℤ) ∣ h-9*g)) ∨ (3 ∣ l ∧ (3:ℤ) ∣ h-g) ∨ (9 ∣ l ∧ (9:ℤ) ∣ h) ∨ ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ l ∧ (p:ℤ) ∣ (h-g)*(h-9*g)*(9*h-g))))) := by
  dsimp only
  intro m b hm
  constructor
  · exact Conjectures.CenterManuscripts.QuadDujellaCriterionAux.necessary hm
  · rintro ⟨g, hg, hgm, hgb, hcov⟩
    exact Conjectures.CenterManuscripts.QuadDujellaCriterionAux.sufficient hm hg hgm hgb hcov
