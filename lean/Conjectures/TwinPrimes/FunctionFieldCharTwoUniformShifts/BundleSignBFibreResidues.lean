import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleSignBFibreW

/- SignBFibreResidues -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/Algebra/FourPowerFibre.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
Also adapted from the same source, lean/New/TwinPrimes/Assembly.lean.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
This version uses the stronger equivariant form of the sign calculation for
both parities. Common calculations are factored out across the cases.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

section EquivariantMTwistedFreezing

set_option maxHeartbeats 4000000 in
/-- Degree bound for `evenPart (M * r' + M' * r)` when `r.natDegree - M.natDegree` is even. -/
lemma natDegree_evenPart_QT2_le_of_even {F : Type*} [Field F] [CharP F 2] {r M : F[X]}
    (hr : r.Monic) (hM : M.Monic) (hlt : M.natDegree < r.natDegree)
    (heven : Even (r.natDegree - M.natDegree)) :
    (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).natDegree ≤
      (r.natDegree + M.natDegree) / 2 - 1 := by
  set Q_T2 := M * Polynomial.derivative r + Polynomial.derivative M * r
  set Q_u := evenPart Q_T2
  by_cases hQu0 : Q_u = 0
  · simp [hQu0]
  have hQ_eq : Q_T2 = Q_u.comp (Polynomial.X ^ 2) := Q_T2_eq_evenPart_comp_X_sq r M
  have hQ_deg : Q_T2.natDegree = 2 * Q_u.natDegree := by rw [hQ_eq, natDegree_comp_X_sq]
  have hQ_le : Q_T2.natDegree ≤ r.natDegree + M.natDegree - 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rcases eq_or_lt_of_le (show r.natDegree + M.natDegree - 1 ≤ j by omega) with rfl | hgt
    · -- Top potential coefficient `r.natDegree + M.natDegree - 1` cancels in char 2!
      have h1 : (M * Polynomial.derivative r).coeff (r.natDegree + M.natDegree - 1) =
          (r.natDegree : F) := by
        have hM_deg : M.natDegree + (r.natDegree - 1) = r.natDegree + M.natDegree - 1 := by omega
        rw [← hM_deg, Polynomial.coeff_mul]
        rw [Finset.sum_eq_single (M.natDegree, r.natDegree - 1)]
        · dsimp only
          rw [Polynomial.coeff_natDegree, hM.leadingCoeff, one_mul, Polynomial.coeff_derivative,
            Nat.sub_add_cancel (by omega : 1 ≤ r.natDegree), Polynomial.coeff_natDegree,
            hr.leadingCoeff, one_mul, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ r.natDegree)]
        · rintro ⟨a, b⟩ hab hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
          dsimp only
          by_cases ha : M.natDegree < a
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ha, zero_mul]
          · have hb : r.natDegree - 1 < b := by
              by_contra hble; apply hne; exact Prod.ext (by omega) (by omega)
            rw [Polynomial.coeff_derivative,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < b + 1),
              zero_mul, mul_zero]
        · intro hmem; exfalso; apply hmem; rw [Finset.HasAntidiagonal.mem_antidiagonal]
      have h2 : (Polynomial.derivative M * r).coeff (r.natDegree + M.natDegree - 1) =
          (M.natDegree : F) := by
        by_cases hM0 : M.natDegree = 0
        · have hM1 : M = 1 := Polynomial.eq_one_of_monic_natDegree_zero hM hM0
          simp [hM1]
        · have hM_deg : (M.natDegree - 1) + r.natDegree = r.natDegree + M.natDegree - 1 := by omega
          rw [← hM_deg, Polynomial.coeff_mul]
          rw [Finset.sum_eq_single (M.natDegree - 1, r.natDegree)]
          · dsimp only
            rw [Polynomial.coeff_natDegree, hr.leadingCoeff, mul_one, Polynomial.coeff_derivative,
              Nat.sub_add_cancel (by omega : 1 ≤ M.natDegree), Polynomial.coeff_natDegree,
              hM.leadingCoeff, one_mul, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ M.natDegree)]
          · rintro ⟨a, b⟩ hab hne
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
            dsimp only
            by_cases hb : r.natDegree < b
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hb, mul_zero]
            · have ha : M.natDegree - 1 < a := by
                by_contra hale; apply hne; exact Prod.ext (by omega) (by omega)
              rw [Polynomial.coeff_derivative,
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : M.natDegree < a + 1),
                zero_mul, zero_mul]
          · intro hmem; exfalso; apply hmem; rw [Finset.HasAntidiagonal.mem_antidiagonal]
      dsimp only [Q_T2]
      rw [Polynomial.coeff_add, h1, h2, ← Nat.cast_add]
      rcases heven with ⟨k, hk⟩
      have hev_sum : r.natDegree + M.natDegree = 2 * (k + M.natDegree) := by omega
      rw [hev_sum, Nat.cast_mul, Nat.cast_ofNat, CharTwo.two_eq_zero, zero_mul]
    · have h1 : (M * Polynomial.derivative r).natDegree < j := by
        have := Polynomial.natDegree_mul_le (p := M) (q := Polynomial.derivative r)
        have := Polynomial.natDegree_derivative_le r
        omega
      have h2 : (Polynomial.derivative M * r).natDegree < j := by
        by_cases hM0 : M.natDegree = 0
        · have hM1 : M = 1 := Polynomial.eq_one_of_monic_natDegree_zero hM hM0
          simp only [hM1, Polynomial.derivative_one, zero_mul, Polynomial.natDegree_zero]
          omega
        · have := Polynomial.natDegree_mul_le (p := Polynomial.derivative M) (q := r)
          have := Polynomial.natDegree_derivative_le M
          omega
      dsimp only [Q_T2]
      rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt h1,
        Polynomial.coeff_eq_zero_of_natDegree_lt h2, add_zero]
  rcases heven with ⟨k, hk⟩
  omega

set_option maxHeartbeats 4000000 in
/-- **Even-`m` Infinity Residue Constancy for `M`-Twisted Four-Power Fibres**:
generalizes `resInfty_twisted_const` to even `m = r.natDegree - M.natDegree` with infinity
freezing `e_inf = ((r.natDegree + M.natDegree) / 2 - 1 - Q_u.natDegree) + 1`. -/
lemma resInfty_twisted_const_even {F : Type*} [Field F] [CharP F 2] {r M w0 w : F[X]}
    (hr : r.Monic) (hM : M.Monic) (hlt : M.natDegree < r.natDegree)
    (heven : Even (r.natDegree - M.natDegree))
    (hQu_ne : evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r) ≠ 0)
    (hw0 : w0.degree < (((r.natDegree - M.natDegree + 3) / 4 : ℕ) : WithBot ℕ))
    (hw : w.degree < (((r.natDegree - M.natDegree + 3) / 4 : ℕ) : WithBot ℕ))
    (hdiff : (w - w0).degree <
      ((((r.natDegree - M.natDegree + 3) / 4) -
        (((r.natDegree + M.natDegree) / 2 - 1 -
          (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).natDegree) + 1) : ℕ) :
        WithBot ℕ)) :
    let f_w := r + M * fourPowComp w
    let f0 := r + M * fourPowComp w0
    let Ft_w := f_w * M ^ 3
    let Ft_0 := f0 * M ^ 3
    let Ft_r := r * M ^ 3
    let N1 := Polynomial.hasseDeriv 1 Ft_r
    let N2 := Polynomial.hasseDeriv 2 Ft_r
    let N3 := Polynomial.hasseDeriv 3 Ft_r
    let N4_w := Polynomial.hasseDeriv 4 Ft_w
    resInfty (Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * N4_w)) (Ft_w * N1 ^ 2) =
      ((Nat.choose (r.natDegree + 3 * M.natDegree) 4 : ℕ) : F) +
        resInfty (Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3)) (Ft_0 * N1 ^ 2) := by
  intro f_w f0 Ft_w Ft_0 Ft_r N1 N2 N3 N4_w
  set Q_T2 := M * Polynomial.derivative r + Polynomial.derivative M * r
  set Q_u := evenPart Q_T2
  obtain ⟨hfw_mon, hfw_deg⟩ := monic_add_M_mul_fourPowComp hr hM hlt hw
  obtain ⟨hf0_mon, hf0_deg⟩ := monic_add_M_mul_fourPowComp hr hM hlt hw0
  have hFtw_mon : Ft_w.Monic := hfw_mon.mul (hM.pow 3)
  have hFt0_mon : Ft_0.Monic := hf0_mon.mul (hM.pow 3)
  have hFtr_mon : Ft_r.Monic := hr.mul (hM.pow 3)
  have hFtw_deg : Ft_w.natDegree = r.natDegree + 3 * M.natDegree := by
    rw [show Ft_w = f_w * M ^ 3 from rfl, Polynomial.natDegree_mul hfw_mon.ne_zero (hM.pow 3).ne_zero,
      Polynomial.natDegree_pow, hfw_deg]
  have hFt0_deg : Ft_0.natDegree = r.natDegree + 3 * M.natDegree := by
    rw [show Ft_0 = f0 * M ^ 3 from rfl, Polynomial.natDegree_mul hf0_mon.ne_zero (hM.pow 3).ne_zero,
      Polynomial.natDegree_pow, hf0_deg]
  have hFtr_deg : Ft_r.natDegree = r.natDegree + 3 * M.natDegree := by
    rw [show Ft_r = r * M ^ 3 from rfl, Polynomial.natDegree_mul hr.ne_zero (hM.pow 3).ne_zero,
      Polynomial.natDegree_pow]
  have hQT2_eq : Q_T2 = Q_u.comp (Polynomial.X ^ 2) := Q_T2_eq_evenPart_comp_X_sq r M
  have hQT2_ne : Q_T2 ≠ 0 := by
    intro h0; apply hQu_ne
    exact comp_X_sq_injective (by dsimp only; rw [← hQT2_eq, h0, Polynomial.zero_comp])
  have hN1_eq : N1 = M ^ 2 * Q_T2 := hasseDeriv_one_mul_cube r M
  have hN1_ne : N1 ≠ 0 := by rw [hN1_eq]; exact mul_ne_zero (hM.pow 2).ne_zero hQT2_ne
  have hN1_deg : N1.natDegree = 2 * M.natDegree + 2 * Q_u.natDegree := by
    rw [hN1_eq, Polynomial.natDegree_mul (hM.pow 2).ne_zero hQT2_ne, Polynomial.natDegree_pow,
      hQT2_eq, natDegree_comp_X_sq]
  have hsplit : Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * N4_w) =
      Polynomial.X ^ 3 * N4_w * N1 ^ 2 + Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3) := by ring
  rw [hsplit, resInfty_add_left, resInfty_mul_right_cancel (pow_ne_zero 2 hN1_ne),
    resInfty_X_cube_hasseDeriv_four hFtw_mon, hFtw_deg]
  congr 1
  have hQ1_ne : Ft_w * N1 ^ 2 ≠ 0 := mul_ne_zero hFtw_mon.ne_zero (pow_ne_zero 2 hN1_ne)
  have hQ2_ne : Ft_0 * N1 ^ 2 ≠ 0 := mul_ne_zero hFt0_mon.ne_zero (pow_ne_zero 2 hN1_ne)
  apply resInfty_sub_eq_zero_of_degree hQ1_ne hQ2_ne
  by_cases hww0 : w - w0 = 0
  · have hweq : w = w0 := sub_eq_zero.mp hww0
    exact Or.inr (Or.inl (by simp [Ft_w, Ft_0, f_w, f0, hweq]))
  refine Or.inr (Or.inr ?_)
  rcases heven with ⟨k, hk⟩
  have hNdeg2 : 2 ≤ Ft_r.natDegree := by omega
  have hN_deg : (Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3)).natDegree ≤ 3 * Ft_r.natDegree - 3 :=
    natDegree_N12_le hNdeg2
  have hQ1_deg : (Ft_w * N1 ^ 2).natDegree = Ft_r.natDegree + 2 * N1.natDegree := by
    rw [Polynomial.natDegree_mul hFtw_mon.ne_zero (pow_ne_zero 2 hN1_ne),
      Polynomial.natDegree_pow, hFtw_deg, ← hFtr_deg]
  have hQ2_deg : (Ft_0 * N1 ^ 2).natDegree = Ft_r.natDegree + 2 * N1.natDegree := by
    rw [Polynomial.natDegree_mul hFt0_mon.ne_zero (pow_ne_zero 2 hN1_ne),
      Polynomial.natDegree_pow, hFt0_deg, ← hFtr_deg]
  have hdiff_eq : Ft_w * N1 ^ 2 - Ft_0 * N1 ^ 2 = M ^ 4 * fourPowComp (w - w0) * N1 ^ 2 := by
    have h4sub : fourPowComp w - fourPowComp w0 = fourPowComp (w - w0) :=
      (fourPowComp_sub w w0).symm
    simp only [Ft_w, Ft_0, f_w, f0]
    linear_combination M ^ 4 * N1 ^ 2 * h4sub
  have hQu_le := natDegree_evenPart_QT2_le_of_even hr hM hlt ⟨k, hk⟩
  rw [Polynomial.degree_eq_natDegree hww0, Nat.cast_lt] at hdiff
  have hdiff_deg : (Ft_w * N1 ^ 2 - Ft_0 * N1 ^ 2).natDegree ≤
      4 * M.natDegree + 4 * (w - w0).natDegree + 2 * N1.natDegree := by
    rw [hdiff_eq]
    calc (M ^ 4 * fourPowComp (w - w0) * N1 ^ 2).natDegree
        ≤ (M ^ 4 * fourPowComp (w - w0)).natDegree + (N1 ^ 2).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (M ^ 4).natDegree + (fourPowComp (w - w0)).natDegree + (N1 ^ 2).natDegree :=
          Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ = 4 * M.natDegree + 4 * (w - w0).natDegree + 2 * N1.natDegree := by
          rw [Polynomial.natDegree_pow, natDegree_fourPowComp, Polynomial.natDegree_pow]
  omega

set_option maxHeartbeats 4000000 in
/-- Local copy of `resInfty_A4_const` (in `FourPowerFibre`), needed for our unified
odd/even-`m` Frobenius-equivariant `M`-twisted freezing theorem. -/
lemma resInfty_A4_const' {F : Type*} [Field F] [CharP F 2]
    {r M Q_bad Q_good Q_fr w0 v U4 U4_0 : F[X]} {c : F}
    (hM : M.Monic) (hc : c ≠ 0) (hcop_rM : IsCoprime r M)
    (hQT2_eq : M * Polynomial.derivative r + Polynomial.derivative M * r =
      C c * Q_good.comp (Polynomial.X ^ 2) * Q_bad.comp (Polynomial.X ^ 2))
    (hcop_gb : IsCoprime Q_good Q_bad)
    (hcop_gM : IsCoprime (Q_good.comp (Polynomial.X ^ 2)) M)
    (hcop_sqfM_b : IsCoprime (sqfPart M) (Q_bad.comp (Polynomial.X ^ 2)))
    (hP2_dvd : ∀ P ∈ primes F, P ∣ powPart M → P ^ 2 ∣ Q_bad.comp (Polynomial.X ^ 2))
    (hQ_dvd : Q_bad ∣ Q_fr)
    (hcop0_b : IsCoprime (r + M * fourPowComp w0) (Q_bad.comp (Polynomial.X ^ 2)))
    (hU4_0 : C (c ^ 2) * powPart M ^ 7 * (Q_bad.comp (Polynomial.X ^ 2)) ^ 2 ∣
      (r + M * fourPowComp w0) * sqfPart M ^ 7 * (Q_good.comp (Polynomial.X ^ 2)) ^ 2 * U4_0 -
        Polynomial.X ^ 3 * (Polynomial.hasseDeriv 2 ((r + M * fourPowComp w0) * M ^ 3) ^ 3 +
          Polynomial.hasseDeriv 1 ((r + M * fourPowComp w0) * M ^ 3) *
            Polynomial.hasseDeriv 2 ((r + M * fourPowComp w0) * M ^ 3) *
            Polynomial.hasseDeriv 3 ((r + M * fourPowComp w0) * M ^ 3) +
          Polynomial.hasseDeriv 1 ((r + M * fourPowComp w0) * M ^ 3) ^ 2 *
            Polynomial.hasseDeriv 4 ((r + M * fourPowComp w0) * M ^ 3)))
    (hU4 : C (c ^ 2) * powPart M ^ 7 * (Q_bad.comp (Polynomial.X ^ 2)) ^ 2 ∣
      (r + M * fourPowComp (w0 + Q_fr * v)) * sqfPart M ^ 7 * (Q_good.comp (Polynomial.X ^ 2)) ^ 2 * U4 -
        Polynomial.X ^ 3 * (Polynomial.hasseDeriv 2 ((r + M * fourPowComp (w0 + Q_fr * v)) * M ^ 3) ^ 3 +
          Polynomial.hasseDeriv 1 ((r + M * fourPowComp (w0 + Q_fr * v)) * M ^ 3) *
            Polynomial.hasseDeriv 2 ((r + M * fourPowComp (w0 + Q_fr * v)) * M ^ 3) *
            Polynomial.hasseDeriv 3 ((r + M * fourPowComp (w0 + Q_fr * v)) * M ^ 3) +
          Polynomial.hasseDeriv 1 ((r + M * fourPowComp (w0 + Q_fr * v)) * M ^ 3) ^ 2 *
            Polynomial.hasseDeriv 4 ((r + M * fourPowComp (w0 + Q_fr * v)) * M ^ 3))) :
    resInfty U4 (C (c ^ 2) * powPart M ^ 7 * (Q_bad.comp (Polynomial.X ^ 2)) ^ 2) =
      resInfty U4_0 (C (c ^ 2) * powPart M ^ 7 * (Q_bad.comp (Polynomial.X ^ 2)) ^ 2) := by
  set M_sqf := sqfPart M
  set M_pow := powPart M
  set QgT := Q_good.comp (Polynomial.X ^ 2)
  set QbT := Q_bad.comp (Polynomial.X ^ 2)
  set A4 := C (c ^ 2) * M_pow ^ 7 * QbT ^ 2
  set f0 := r + M * fourPowComp w0
  set f_w := r + M * fourPowComp (w0 + Q_fr * v)
  set Ft0 := f0 * M ^ 3
  set Ftw := f_w * M ^ 3
  set N1 := Polynomial.hasseDeriv 1 (r * M ^ 3)
  set N2 := Polynomial.hasseDeriv 2 (r * M ^ 3)
  set N3 := Polynomial.hasseDeriv 3 (r * M ^ 3)
  set N0 := Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * Polynomial.hasseDeriv 4 Ft0)
  set Nw := Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * Polynomial.hasseDeriv 4 Ftw)
  have hU4_0' : A4 ∣ f0 * M_sqf ^ 7 * QgT ^ 2 * U4_0 - N0 := by
    simpa only [A4, f0, Ft0, N0, N1, N2, N3, M_sqf, M_pow, QgT, QbT,
      hasseDeriv_mul_cube_add_fourPowComp r M w0 (Or.inl rfl),
      hasseDeriv_mul_cube_add_fourPowComp r M w0 (Or.inr (Or.inl rfl)),
      hasseDeriv_mul_cube_add_fourPowComp r M w0 (Or.inr (Or.inr rfl))] using hU4_0
  have hU4' : A4 ∣ f_w * M_sqf ^ 7 * QgT ^ 2 * U4 - Nw := by
    simpa only [A4, f_w, Ftw, Nw, N1, N2, N3, M_sqf, M_pow, QgT, QbT,
      hasseDeriv_mul_cube_add_fourPowComp r M (w0 + Q_fr * v) (Or.inl rfl),
      hasseDeriv_mul_cube_add_fourPowComp r M (w0 + Q_fr * v) (Or.inr (Or.inl rfl)),
      hasseDeriv_mul_cube_add_fourPowComp r M (w0 + Q_fr * v) (Or.inr (Or.inr rfl))] using hU4
  set s2 := (normalizedFactors M).toFinset.filter (fun P ↦ 2 ≤ (normalizedFactors M).count P)
  have hs2_pr : ∀ P ∈ s2, P ∈ primes F := fun P hP ↦ by
    have hm := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hP).1
    refine ⟨?_, irreducible_of_normalized_factor P hm⟩
    rw [← normalize_normalized_factor P hm]
    exact Polynomial.monic_normalize (irreducible_of_normalized_factor P hm).ne_zero
  have hMpow_pow_dvd : ∀ (k : ℕ) (G : F[X]),
      (∀ P ∈ s2, P ^ (k * (normalizedFactors M).count P) ∣ G) → M_pow ^ k ∣ G := by
    intro k G hG
    have hpow_eq : M_pow ^ k = ∏ P ∈ s2, P ^ (k * (normalizedFactors M).count P) := by
      change (∏ P ∈ s2, P ^ (normalizedFactors M).count P) ^ k = _
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun P _ ↦ by rw [← pow_mul, mul_comm]
    rw [hpow_eq]
    refine Finset.prod_dvd_of_coprime (fun P hP Q hQ hne ↦
      (isCoprime_of_mem_primes_ne (hs2_pr P hP) (hs2_pr Q hQ) hne).pow_left.pow_right) hG
  have hP_dvd_Mpow : ∀ P ∈ s2, P ∣ M_pow := fun P hP ↦
    (dvd_pow_self P (by have := (Finset.mem_filter.mp hP).2; omega)).trans
      (show P ^ (normalizedFactors M).count P ∣ M_pow from
        Finset.dvd_prod_of_mem (fun Q ↦ Q ^ (normalizedFactors M).count Q) hP)
  have hMpow_dvd_M : M_pow ∣ M := ⟨M_sqf, by rw [mul_comm, sqfPart_mul_powPart hM]⟩
  have hPe_dvd_M : ∀ P ∈ s2, P ^ (normalizedFactors M).count P ∣ M := fun P hP ↦
    (show P ^ (normalizedFactors M).count P ∣ M_pow from
      Finset.dvd_prod_of_mem (fun Q ↦ Q ^ (normalizedFactors M).count Q) hP).trans hMpow_dvd_M
  have hMpow6_dvd_N0 : M_pow ^ 6 ∣ N0 := by
    apply hMpow_pow_dvd 6 N0
    intro P hP
    set e := (normalizedFactors M).count P
    have he2 : 2 ≤ e := (Finset.mem_filter.mp hP).2
    have hPe_M : P ^ e ∣ M := hPe_dvd_M P hP
    have hP2_QT2 : P ^ 2 ∣ M * Polynomial.derivative r + Polynomial.derivative M * r := by
      rw [hQT2_eq]; exact (hP2_dvd P (hs2_pr P hP) (hP_dvd_Mpow P hP)).trans (dvd_mul_left _ _)
    have hP2e_N2 : P ^ (2 * e) ∣ N2 := by
      rw [show N2 = M ^ 2 * W2 r M + M * Polynomial.derivative M *
          (M * Polynomial.derivative r + Polynomial.derivative M * r) from hasseDeriv_two_mul_cube r M]
      refine dvd_add ?_ ?_
      · exact (show P ^ (2 * e) ∣ M ^ 2 from by
            rw [mul_comm 2 e, pow_mul]; exact pow_dvd_pow_of_dvd hPe_M 2).trans (dvd_mul_right _ _)
      · have hMd : P ^ (e - 1) ∣ Polynomial.derivative M := by
          rw [← Polynomial.hasseDeriv_one]; exact pow_sub_dvd_hasseDeriv_of_pow_dvd hPe_M 1
        have hmul : P ^ (e + (e - 1) + 2) ∣
            M * Polynomial.derivative M * (M * Polynomial.derivative r + Polynomial.derivative M * r) := by
          rw [pow_add, pow_add]; exact mul_dvd_mul (mul_dvd_mul hPe_M hMd) hP2_QT2
        exact (pow_dvd_pow P (by omega : 2 * e ≤ e + (e - 1) + 2)).trans hmul
    have hN1_dvd : P ^ (2 * e + 2) ∣ N1 := by
      rw [show N1 = M ^ 2 * (M * Polynomial.derivative r + Polynomial.derivative M * r) from
        hasseDeriv_one_mul_cube r M, pow_add]
      exact mul_dvd_mul (show P ^ (2 * e) ∣ M ^ 2 from by
        rw [mul_comm 2 e, pow_mul]; exact pow_dvd_pow_of_dvd hPe_M 2) hP2_QT2
    have hN3_dvd : P ^ (3 * e - 3) ∣ N3 :=
      pow_sub_dvd_hasseDeriv_of_pow_dvd
        (by rw [mul_comm 3 e, pow_mul]; exact (pow_dvd_pow_of_dvd hPe_M 3).trans (dvd_mul_left _ _)) 3
    have hN4_dvd : P ^ (3 * e - 4) ∣ Polynomial.hasseDeriv 4 Ft0 :=
      pow_sub_dvd_hasseDeriv_of_pow_dvd
        (by rw [mul_comm 3 e, pow_mul]; exact (pow_dvd_pow_of_dvd hPe_M 3).trans (dvd_mul_left _ _)) 4
    refine dvd_mul_of_dvd_right (dvd_add (dvd_add ?_ ?_) ?_) (Polynomial.X ^ 3)
    · rw [show 6 * e = (2 * e) * 3 by ring, pow_mul]; exact pow_dvd_pow_of_dvd hP2e_N2 3
    · have hmul : P ^ ((2 * e + 2) + 2 * e + (3 * e - 3)) ∣ N1 * N2 * N3 := by
        rw [pow_add, pow_add]; exact mul_dvd_mul (mul_dvd_mul hN1_dvd hP2e_N2) hN3_dvd
      exact (pow_dvd_pow P (by omega : 6 * e ≤ (2 * e + 2) + 2 * e + (3 * e - 3))).trans hmul
    · have hmul : P ^ (2 * (2 * e + 2) + (3 * e - 4)) ∣ N1 ^ 2 * Polynomial.hasseDeriv 4 Ft0 := by
        rw [pow_add, mul_comm 2 (2 * e + 2), pow_mul]
        exact mul_dvd_mul (pow_dvd_pow_of_dvd hN1_dvd 2) hN4_dvd
      exact (pow_dvd_pow P (by omega : 6 * e ≤ 2 * (2 * e + 2) + (3 * e - 4))).trans hmul
  have hcop_f0_M : IsCoprime f0 M := isCoprime_of_dvd_sub hcop_rM ⟨fourPowComp w0, by simp [f0]⟩
  have hcop_Mpow_f0 : IsCoprime M_pow f0 := (isCoprime_of_dvd_right' hcop_f0_M hMpow_dvd_M).symm
  have hcop_Mpow_Msqf : IsCoprime M_pow M_sqf := (isCoprime_sqfPart_powPart M).symm
  have hcop_Mpow_QgT : IsCoprime M_pow QgT := (isCoprime_of_dvd_right' hcop_gM hMpow_dvd_M).symm
  have hMpow6_dvd_U40 : M_pow ^ 6 ∣ U4_0 := by
    have h6_A4 : M_pow ^ 6 ∣ A4 :=
      ((pow_dvd_pow M_pow (by decide : 6 ≤ 7)).trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)
    have h6_prod : M_pow ^ 6 ∣ f0 * M_sqf ^ 7 * QgT ^ 2 * U4_0 := by
      simpa [sub_add_cancel] using dvd_add (h6_A4.trans hU4_0') hMpow6_dvd_N0
    have hcop6 : IsCoprime (M_pow ^ 6) (f0 * M_sqf ^ 7 * QgT ^ 2) :=
      ((hcop_Mpow_f0.mul_right hcop_Mpow_Msqf.pow_right).mul_right hcop_Mpow_QgT.pow_right).pow_left
    exact hcop6.dvd_of_dvd_mul_left h6_prod
  have hQb2_dvd_wdiff : QbT ^ 2 ∣ fourPowComp (w0 + Q_fr * v) - fourPowComp w0 :=
    comp_X_sq_sq_dvd_fourPowComp_sub hQ_dvd
  have hA4_dvd_fdiff_U40 : A4 ∣ (f_w - f0) * U4_0 := by
    have hfdiff : f_w - f0 = M * (fourPowComp (w0 + Q_fr * v) - fourPowComp w0) := by
      simp only [f_w, f0]; ring
    have hMpow_Qb2 : M_pow * QbT ^ 2 ∣ f_w - f0 := by
      rw [hfdiff]; exact mul_dvd_mul hMpow_dvd_M hQb2_dvd_wdiff
    have h7 : M_pow ^ 7 * QbT ^ 2 ∣ (f_w - f0) * U4_0 := by
      have hmul := mul_dvd_mul hMpow_Qb2 hMpow6_dvd_U40
      rwa [show M_pow * QbT ^ 2 * M_pow ^ 6 = M_pow ^ 7 * QbT ^ 2 by ring] at hmul
    obtain ⟨q, hq⟩ := h7
    refine ⟨C ((c ^ 2)⁻¹) * q, ?_⟩
    rw [hq, show A4 = C (c ^ 2) * M_pow ^ 7 * QbT ^ 2 from rfl]
    have hc2 : C (c ^ 2) * C ((c ^ 2)⁻¹) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero 2 hc), map_one]
    linear_combination (M_pow ^ 7 * QbT ^ 2 * q) * hc2.symm
  have hMpow3_dvd_N4diff : M_pow ^ 3 ∣ Polynomial.hasseDeriv 4 Ftw - Polynomial.hasseDeriv 4 Ft0 := by
    have hFdiff : Ftw - Ft0 = M ^ 4 * (fourPowComp (w0 + Q_fr * v) - fourPowComp w0) := by
      simp only [Ftw, Ft0, f_w, f0]; ring
    rw [← map_sub, hFdiff, Polynomial.hasseDeriv_mul]
    apply hMpow_pow_dvd 3
    intro P hP
    set e := (normalizedFactors M).count P
    have he2 : 2 ≤ e := (Finset.mem_filter.mp hP).2
    have hPe_M : P ^ e ∣ M := hPe_dvd_M P hP
    have hP4e_M4 : P ^ (4 * e) ∣ M ^ 4 := by
      rw [mul_comm 4 e, pow_mul]; exact pow_dvd_pow_of_dvd hPe_M 4
    have hP4_wdiff : P ^ 4 ∣ fourPowComp (w0 + Q_fr * v) - fourPowComp w0 :=
      (show P ^ 4 ∣ QbT ^ 2 by
        rw [show 4 = 2 * 2 by decide, pow_mul]
        exact pow_dvd_pow_of_dvd (hP2_dvd P (hs2_pr P hP) (hP_dvd_Mpow P hP)) 2).trans hQb2_dvd_wdiff
    refine Finset.dvd_sum fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hmul : P ^ ((4 * e - p.1) + (4 - p.2)) ∣
        Polynomial.hasseDeriv p.1 (M ^ 4) *
          Polynomial.hasseDeriv p.2 (fourPowComp (w0 + Q_fr * v) - fourPowComp w0) := by
      rw [pow_add]
      exact mul_dvd_mul (pow_sub_dvd_hasseDeriv_of_pow_dvd hP4e_M4 p.1)
        (pow_sub_dvd_hasseDeriv_of_pow_dvd hP4_wdiff p.2)
    exact (pow_dvd_pow P (by omega : 3 * e ≤ (4 * e - p.1) + (4 - p.2))).trans hmul
  have hA4_dvd_Ndiff : A4 ∣ Nw - N0 := by
    have hNdiff : Nw - N0 = Polynomial.X ^ 3 * N1 ^ 2 *
        (Polynomial.hasseDeriv 4 Ftw - Polynomial.hasseDeriv 4 Ft0) := by simp only [Nw, N0]; ring
    rw [hNdiff]
    have hN1sq : C (c ^ 2) * M_pow ^ 4 * QbT ^ 2 ∣ N1 ^ 2 := by
      rw [show N1 = M ^ 2 * (C c * QgT * QbT) from by
        rw [show N1 = Polynomial.hasseDeriv 1 (r * M ^ 3) from rfl, hasseDeriv_one_mul_cube, hQT2_eq]]
      refine ⟨M_sqf ^ 4 * QgT ^ 2, ?_⟩
      rw [(sqfPart_mul_powPart hM).symm, map_pow]; ring
    have hmul := mul_dvd_mul hN1sq hMpow3_dvd_N4diff
    rw [show C (c ^ 2) * M_pow ^ 4 * QbT ^ 2 * M_pow ^ 3 = A4 by simp only [A4]; ring] at hmul
    exact hmul.trans (by rw [mul_assoc]; exact dvd_mul_left _ _)
  have hcop_fw_M : IsCoprime f_w M :=
    isCoprime_of_dvd_sub hcop_rM ⟨fourPowComp (w0 + Q_fr * v), by simp [f_w]⟩
  have hcop_fw_QbT : IsCoprime f_w QbT := by
    have hQb1 : QbT ∣ f_w - f0 := by
      rw [show f_w - f0 = M * (fourPowComp (w0 + Q_fr * v) - fourPowComp w0) by simp only [f_w, f0]; ring]
      exact ((dvd_pow_self QbT (by decide : 2 ≠ 0)).trans hQb2_dvd_wdiff).trans (dvd_mul_left _ _)
    exact isCoprime_of_dvd_sub hcop0_b hQb1
  have hcop_A4_rhs : IsCoprime A4 (f_w * M_sqf ^ 7 * QgT ^ 2) := by
    have hcop_c : IsCoprime (C (c ^ 2)) (f_w * M_sqf ^ 7 * QgT ^ 2) :=
      (isCoprime_C_right (pow_ne_zero 2 hc) _).symm
    have hcop_Mpow : IsCoprime (M_pow ^ 7) (f_w * M_sqf ^ 7 * QgT ^ 2) :=
      (((isCoprime_of_dvd_right' hcop_fw_M hMpow_dvd_M).symm.mul_right
        hcop_Mpow_Msqf.pow_right).mul_right hcop_Mpow_QgT.pow_right).pow_left
    have hcop_QbT : IsCoprime (QbT ^ 2) (f_w * M_sqf ^ 7 * QgT ^ 2) :=
      ((hcop_fw_QbT.symm.mul_right hcop_sqfM_b.symm.pow_right).mul_right
        (isCoprime_comp_X_sq hcop_gb).symm.pow_right).pow_left
    exact (hcop_c.mul_left hcop_Mpow).mul_left hcop_QbT
  have hA4_dvd_mul : A4 ∣ f_w * M_sqf ^ 7 * QgT ^ 2 * (U4 - U4_0) := by
    have hident : f_w * M_sqf ^ 7 * QgT ^ 2 * (U4 - U4_0) =
        (f_w * M_sqf ^ 7 * QgT ^ 2 * U4 - Nw) - (f0 * M_sqf ^ 7 * QgT ^ 2 * U4_0 - N0) -
          (f_w - f0) * U4_0 * (M_sqf ^ 7 * QgT ^ 2) + (Nw - N0) := by ring
    rw [hident]
    exact dvd_add (dvd_sub (dvd_sub hU4' hU4_0') (dvd_mul_of_dvd_left hA4_dvd_fdiff_U40 _)) hA4_dvd_Ndiff
  exact resInfty_mod_eq U4 U4_0 A4 (hcop_A4_rhs.dvd_of_dvd_mul_left hA4_dvd_mul)

set_option maxHeartbeats 4000000 in
/-- Local copy of `resInfty_Q_good_twisted` (in `FourPowerFibre`). -/
lemma resInfty_Q_good_twisted' {F L : Type*} [Field F] [CharP F 2] [Field L] [Algebra F L]
    {r M Q_good Q_bad w U3 : F[X]} {c : F}
    (hc : c ≠ 0)
    (hQT2_eq : M * Polynomial.derivative r + Polynomial.derivative M * r =
      C c * Q_good.comp (Polynomial.X ^ 2) * Q_bad.comp (Polynomial.X ^ 2))
    (hcop_gb : IsCoprime Q_good Q_bad)
    (hcop_gM : IsCoprime (Q_good.comp (Polynomial.X ^ 2)) M)
    {rootsG : Finset L}
    (hsplitG : Q_good.map (algebraMap F L) = ∏ β ∈ rootsG, (Polynomial.X - C β))
    {t₀ u_val γ_val : L → L}
    (ht₀ : ∀ β ∈ rootsG, (t₀ β) ^ 2 = β)
    (hu : ∀ β ∈ rootsG, (u_val β) ^ 2 =
      r.eval₂ (algebraMap F L) (t₀ β) / M.eval₂ (algebraMap F L) (t₀ β))
    (hγ : ∀ β ∈ rootsG, (γ_val β) ^ 2 =
      ((Polynomial.hasseDeriv 2 (r * M ^ 3)).eval₂ (algebraMap F L) (t₀ β)) ^ 3 /
        (((Polynomial.hasseDeriv 3 (r * M ^ 3)).eval₂ (algebraMap F L) (t₀ β)) ^ 2 *
          (M.eval₂ (algebraMap F L) (t₀ β)) ^ 4))
    (hw_ne : ∀ β ∈ rootsG, w.eval₂ (algebraMap F L) β + u_val β ≠ 0)
    (hU3 : (Q_good.comp (Polynomial.X ^ 2)) ^ 2 ∣
      (r + M * fourPowComp w) * M ^ 7 * (C c * Q_bad.comp (Polynomial.X ^ 2)) ^ 2 * U3 -
        Polynomial.X ^ 3 * (Polynomial.hasseDeriv 2 ((r + M * fourPowComp w) * M ^ 3) ^ 3 +
          Polynomial.hasseDeriv 1 ((r + M * fourPowComp w) * M ^ 3) *
            Polynomial.hasseDeriv 2 ((r + M * fourPowComp w) * M ^ 3) *
            Polynomial.hasseDeriv 3 ((r + M * fourPowComp w) * M ^ 3) +
          Polynomial.hasseDeriv 1 ((r + M * fourPowComp w) * M ^ 3) ^ 2 *
            Polynomial.hasseDeriv 4 ((r + M * fourPowComp w) * M ^ 3))) :
    let y_S : L :=
      ∑ β ∈ rootsG,
        t₀ β * ((Polynomial.hasseDeriv 2 (r * M ^ 3)).eval₂ (algebraMap F L) (t₀ β)) ^ 2 /
          ((Polynomial.hasseDeriv 3 (r * M ^ 3)).eval₂ (algebraMap F L) (t₀ β) *
            ((r + M * fourPowComp w) * M ^ 3).eval₂ (algebraMap F L) (t₀ β))
    algebraMap F L (resInfty U3 ((Q_good.comp (Polynomial.X ^ 2)) ^ 2)) =
      (∑ β ∈ rootsG, γ_val β / (w.eval₂ (algebraMap F L) β + u_val β)) ^ 2 + (y_S ^ 2 + y_S) := by
  have : CharP L 2 := charP_two_of_algebra' F
  let ι : F →+* L := algebraMap F L
  set f_w := r + M * fourPowComp w
  set Ftw := f_w * M ^ 3
  set N1 := Polynomial.hasseDeriv 1 (r * M ^ 3)
  set N2 := Polynomial.hasseDeriv 2 (r * M ^ 3)
  set N3 := Polynomial.hasseDeriv 3 (r * M ^ 3)
  set N12 := Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3)
  have hN1_eq : N1 = M ^ 2 * (C c * Q_good.comp (Polynomial.X ^ 2) * Q_bad.comp (Polynomial.X ^ 2)) := by
    rw [show N1 = Polynomial.hasseDeriv 1 (r * M ^ 3) from rfl, hasseDeriv_one_mul_cube, hQT2_eq]
  have hU3_main : (Q_good.comp (Polynomial.X ^ 2)) ^ 2 ∣
      f_w * M ^ 7 * (C c * Q_bad.comp (Polynomial.X ^ 2)) ^ 2 * U3 - N12 := by
    have hU3' : (Q_good.comp (Polynomial.X ^ 2)) ^ 2 ∣
        f_w * M ^ 7 * (C c * Q_bad.comp (Polynomial.X ^ 2)) ^ 2 * U3 -
          (N12 + Polynomial.X ^ 3 * N1 ^ 2 * Polynomial.hasseDeriv 4 Ftw) := by
      have heq : Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * Polynomial.hasseDeriv 4 Ftw) =
          N12 + Polynomial.X ^ 3 * N1 ^ 2 * Polynomial.hasseDeriv 4 Ftw := by simp only [N12]; ring
      rw [← heq]
      simpa only [f_w, Ftw, N1, N2, N3,
        hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inl rfl),
        hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inr (Or.inl rfl)),
        hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inr (Or.inr rfl))] using hU3
    have hQg2_N12 : (Q_good.comp (Polynomial.X ^ 2)) ^ 2 ∣
        Polynomial.X ^ 3 * N1 ^ 2 * Polynomial.hasseDeriv 4 Ftw := by
      have hd1 : Q_good.comp (Polynomial.X ^ 2) ∣ N1 := by
        rw [hN1_eq]; exact ⟨M ^ 2 * C c * Q_bad.comp (Polynomial.X ^ 2), by ring⟩
      exact ((pow_dvd_pow_of_dvd hd1 2).trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)
    have hsum := dvd_add hU3' hQg2_N12
    rwa [show f_w * M ^ 7 * (C c * Q_bad.comp (Polynomial.X ^ 2)) ^ 2 * U3 -
        (N12 + Polynomial.X ^ 3 * N1 ^ 2 * Polynomial.hasseDeriv 4 Ftw) +
        Polynomial.X ^ 3 * N1 ^ 2 * Polynomial.hasseDeriv 4 Ftw =
        f_w * M ^ 7 * (C c * Q_bad.comp (Polynomial.X ^ 2)) ^ 2 * U3 - N12 by ring] at hsum
  have hQg_comp_map : (Q_good.comp (Polynomial.X ^ 2)).map ι =
      ∏ β ∈ rootsG, (Polynomial.X - C (t₀ β)) ^ 2 := by
    rw [Polynomial.map_comp, hsplitG, Polynomial.map_pow, Polynomial.map_X, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun β hβ ↦ ?_
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, CharTwo.sub_eq_add,
      CharTwo.sub_eq_add, CharTwo.add_sq, ← map_pow, ht₀ β hβ]
  have hQg2_map : ((Q_good.comp (Polynomial.X ^ 2)) ^ 2).map ι =
      ∏ β ∈ rootsG, (Polynomial.X - C (t₀ β)) ^ 4 := by
    rw [Polynomial.map_pow, hQg_comp_map, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun β _ ↦ by ring
  have ht₀_inj : Set.InjOn t₀ rootsG := fun β₁ hβ₁ β₂ hβ₂ heq ↦ by
    calc β₁ = (t₀ β₁) ^ 2 := (ht₀ β₁ hβ₁).symm
      _ = (t₀ β₂) ^ 2 := by rw [heq]
      _ = β₂ := ht₀ β₂ hβ₂
  have hcop4 : (rootsG : Set L).Pairwise (fun β₁ β₂ ↦
      IsCoprime ((Polynomial.X - C (t₀ β₁)) ^ 4) ((Polynomial.X - C (t₀ β₂)) ^ 4)) :=
    fun β₁ hβ₁ β₂ hβ₂ hne ↦
      (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hne (ht₀_inj hβ₁ hβ₂ h)))).pow_left.pow_right
  have hU_exists : ∀ β ∈ rootsG, ∃ U : L[X],
      (Polynomial.X - C (t₀ β)) ^ 4 ∣
        (∏ γ ∈ rootsG.erase β, (Polynomial.X - C (t₀ γ)) ^ 4) * U - U3.map ι := by
    intro β hβ
    have hcop_β : IsCoprime ((Polynomial.X - C (t₀ β)) ^ 4)
        (∏ γ ∈ rootsG.erase β, (Polynomial.X - C (t₀ γ)) ^ 4) :=
      IsCoprime.prod_right fun γ hγ ↦
        hcop4 hβ (Finset.mem_of_mem_erase hγ) (Finset.ne_of_mem_erase hγ).symm
    obtain ⟨a, b, hab⟩ := hcop_β
    exact ⟨b * U3.map ι, -(a * U3.map ι), by have hmul := congrArg (· * U3.map ι) hab; linear_combination hmul⟩
  let U : L → L[X] := fun β ↦ if hβ : β ∈ rootsG then (hU_exists β hβ).choose else 0
  have hU_spec : ∀ β ∈ rootsG,
      (Polynomial.X - C (t₀ β)) ^ 4 ∣
        (∏ γ ∈ rootsG.erase β, (Polynomial.X - C (t₀ γ)) ^ 4) * U β - U3.map ι :=
    fun β hβ ↦ by simpa only [U, hβ, ↓reduceDIte] using (hU_exists β hβ).choose_spec
  have hpf : algebraMap F L (resInfty U3 ((Q_good.comp (Polynomial.X ^ 2)) ^ 2)) =
      ∑ β ∈ rootsG, resInfty (U β) ((Polynomial.X - C (t₀ β)) ^ 4) := by
    rw [← resInfty_map ι, hQg2_map]
    exact resInfty_partial_fraction_finset rootsG (fun β ↦ (Polynomial.X - C (t₀ β)) ^ 4) U (U3.map ι)
      (fun β _ ↦ ((Polynomial.monic_X_sub_C (t₀ β)).pow 4).ne_zero) hcop4 hU_spec
  have hterm : ∀ β ∈ rootsG,
      resInfty (U β) ((Polynomial.X - C (t₀ β)) ^ 4) =
        (γ_val β / (w.eval₂ ι β + u_val β)) ^ 2 +
          ((t₀ β * (N2.eval₂ ι (t₀ β)) ^ 2 / (N3.eval₂ ι (t₀ β) * Ftw.eval₂ ι (t₀ β))) ^ 2 +
            t₀ β * (N2.eval₂ ι (t₀ β)) ^ 2 / (N3.eval₂ ι (t₀ β) * Ftw.eval₂ ι (t₀ β))) := by
    intro β hβ
    set P : L[X] := Ftw.map ι
    set S_er : L[X] := ∏ γ ∈ rootsG.erase β, (Polynomial.X - C (t₀ γ)) ^ 2
    set Q : L[X] := (M ^ 2 * C c * Q_bad.comp (Polynomial.X ^ 2)).map ι * S_er
    have hP1 : Polynomial.hasseDeriv 1 P = (Polynomial.X - C (t₀ β)) ^ 2 * Q := by
      have h1 : Polynomial.hasseDeriv 1 Ftw =
          M ^ 2 * C c * Q_bad.comp (Polynomial.X ^ 2) * Q_good.comp (Polynomial.X ^ 2) := by
        rw [hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inl rfl),
          show Polynomial.hasseDeriv 1 (r * M ^ 3) = N1 from rfl, hN1_eq]; ring
      rw [show P = Ftw.map ι from rfl, Polynomial.hasseDeriv_map, h1, Polynomial.map_mul,
        hQg_comp_map, ← Finset.mul_prod_erase rootsG (fun γ ↦ (Polynomial.X - C (t₀ γ)) ^ 2) hβ]
      simp only [Q]; ring
    have hM_ne : M.eval₂ ι (t₀ β) ≠ 0 := by
      obtain ⟨a, b, hab⟩ := hcop_gM
      have hQg0 : (Q_good.comp (Polynomial.X ^ 2)).eval₂ ι (t₀ β) = 0 := by
        rw [← Polynomial.eval_map, hQg_comp_map, Polynomial.eval_prod]
        exact Finset.prod_eq_zero hβ (by simp)
      have hev := congrArg (Polynomial.eval₂ ι (t₀ β)) hab
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hQg0,
        mul_zero, zero_add] at hev
      intro hM0; rw [hM0, mul_zero] at hev; exact zero_ne_one hev
    have hP_eval : P.eval (t₀ β) = (M.eval₂ ι (t₀ β)) ^ 4 * (w.eval₂ ι β + u_val β) ^ 2 := by
      rw [show P = Ftw.map ι from rfl, Polynomial.eval_map, show Ftw = f_w * M ^ 3 from rfl,
        Polynomial.eval₂_mul, Polynomial.eval₂_pow, show f_w = r + M * fourPowComp w from rfl,
        Polynomial.eval₂_add, Polynomial.eval₂_mul, eval₂_fourPowComp, ht₀ β hβ, CharTwo.add_sq,
        hu β hβ]
      dsimp only [ι] at hM_ne ⊢; field_simp [hM_ne]; ring
    have hP0 : P.eval (t₀ β) ≠ 0 := by
      rw [hP_eval]; exact mul_ne_zero (pow_ne_zero 4 hM_ne) (pow_ne_zero 2 (hw_ne β hβ))
    have hP3 : (Polynomial.hasseDeriv 3 P).eval (t₀ β) ≠ 0 := by
      rw [show Polynomial.hasseDeriv 3 P = N3.map ι from by
        rw [show P = Ftw.map ι from rfl, Polynomial.hasseDeriv_map,
          hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inr (Or.inr rfl))], Polynomial.eval_map]
      have hQT2_comp : M * Polynomial.derivative r + Polynomial.derivative M * r =
          (C c * Q_good * Q_bad).comp (Polynomial.X ^ 2) := by
        rw [hQT2_eq, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp]
      have hQg0 : (Q_good.map ι).eval β = 0 := by
        rw [hsplitG, Polynomial.eval_prod]; exact Finset.prod_eq_zero hβ (by simp)
      have hQT2_0 : (M * Polynomial.derivative r + Polynomial.derivative M * r).eval₂ ι (t₀ β) = 0 := by
        have hQg0' : Q_good.eval₂ ι β = 0 := by rwa [← Polynomial.eval_map]
        rw [hQT2_comp, Polynomial.eval₂_comp, Polynomial.eval₂_pow, Polynomial.eval₂_X, ht₀ β hβ,
          Polynomial.eval₂_mul, Polynomial.eval₂_mul, hQg0', mul_zero, zero_mul]
      have hN3_ev : N3.eval₂ ι (t₀ β) =
          (M.eval₂ ι (t₀ β)) ^ 2 * (ι c * (Polynomial.derivative (Q_good.map ι)).eval β * Q_bad.eval₂ ι β) := by
        rw [show N3 = Polynomial.hasseDeriv 3 (r * M ^ 3) from rfl, hasseDeriv_three_mul_cube r M,
          Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
          hQT2_0, mul_zero, add_zero, hQT2_comp, hasseDeriv_two_comp_X_sq, Polynomial.eval₂_comp]
        simp only [Polynomial.eval₂_pow, Polynomial.eval₂_X, ht₀ β hβ]
        congr 1
        rw [← Polynomial.eval_map, ← Polynomial.derivative_map, Polynomial.map_mul,
          Polynomial.map_mul, Polynomial.map_C]
        simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hQg0, mul_zero, add_zero,
          Polynomial.eval_map]
      have hG_deriv_ne : (Polynomial.derivative (Q_good.map ι)).eval β ≠ 0 := by
        rw [hsplitG, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum, Finset.sum_eq_single β]
        · simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
            sub_zero, mul_one, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C]
          rw [Finset.prod_ne_zero_iff]
          intro γ hγ; exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hγ).symm
        · intro γ _ hγβ
          rw [Polynomial.eval_mul, Polynomial.eval_prod,
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hγβ.symm, hβ⟩) (by simp), zero_mul]
        · intro hnot; exact absurd hβ hnot
      have hQb_ne : Q_bad.eval₂ ι β ≠ 0 := by
        obtain ⟨a, b, hab⟩ := hcop_gb
        have hev := congrArg (Polynomial.eval₂ ι β) hab
        have hQg0' : Q_good.eval₂ ι β = 0 := by rwa [← Polynomial.eval_map]
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hQg0',
          mul_zero, zero_add] at hev
        intro h0; rw [h0, mul_zero] at hev; exact zero_ne_one hev
      rw [hN3_ev]
      exact mul_ne_zero (pow_ne_zero 2 hM_ne)
        (mul_ne_zero (mul_ne_zero ((map_ne_zero ι).mpr hc) hG_deriv_ne) hQb_ne)
    have hU_local : (Polynomial.X - C (t₀ β)) ^ 4 ∣
        P * Q ^ 2 * U β - Polynomial.X ^ 3 * (Polynomial.hasseDeriv 2 P ^ 3 +
          Polynomial.hasseDeriv 1 P * Polynomial.hasseDeriv 2 P * Polynomial.hasseDeriv 3 P) := by
      have hN12_eq : Polynomial.X ^ 3 * (Polynomial.hasseDeriv 2 P ^ 3 +
          Polynomial.hasseDeriv 1 P * Polynomial.hasseDeriv 2 P * Polynomial.hasseDeriv 3 P) =
          N12.map ι := by
        simp only [P, Polynomial.hasseDeriv_map]
        rw [show Ftw = (r + M * fourPowComp w) * M ^ 3 from rfl,
          hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inl rfl),
          hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inr (Or.inl rfl)),
          hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inr (Or.inr rfl))]
        simp only [N12, N1, N2, N3, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
          Polynomial.map_X]
      rw [hN12_eq]
      have hU3_map : ((Q_good.comp (Polynomial.X ^ 2)) ^ 2).map ι ∣
          (f_w * M ^ 7 * (C c * Q_bad.comp (Polynomial.X ^ 2)) ^ 2).map ι * U3.map ι - N12.map ι := by
        simpa only [Polynomial.map_sub, Polynomial.map_mul] using Polynomial.map_dvd ι hU3_main
      have h1 : (Polynomial.X - C (t₀ β)) ^ 4 ∣
          (f_w * M ^ 7 * (C c * Q_bad.comp (Polynomial.X ^ 2)) ^ 2).map ι * U3.map ι - N12.map ι :=
        (hQg2_map ▸ Finset.dvd_prod_of_mem _ hβ).trans hU3_map
      have hPQ2_eq : P * Q ^ 2 =
          (f_w * M ^ 7 * (C c * Q_bad.comp (Polynomial.X ^ 2)) ^ 2).map ι *
            ∏ γ ∈ rootsG.erase β, (Polynomial.X - C (t₀ γ)) ^ 4 := by
        have hS_er2 : S_er ^ 2 = ∏ γ ∈ rootsG.erase β, (Polynomial.X - C (t₀ γ)) ^ 4 := by
          rw [show S_er = ∏ γ ∈ rootsG.erase β, (Polynomial.X - C (t₀ γ)) ^ 2 from rfl, ← Finset.prod_pow]
          exact Finset.prod_congr rfl fun γ _ ↦ by ring
        simp only [P, Ftw, Q, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C]
        rw [mul_pow, hS_er2]; ring
      have h2 : (Polynomial.X - C (t₀ β)) ^ 4 ∣
          (f_w * M ^ 7 * (C c * Q_bad.comp (Polynomial.X ^ 2)) ^ 2).map ι *
            ((∏ γ ∈ rootsG.erase β, (Polynomial.X - C (t₀ γ)) ^ 4) * U β - U3.map ι) :=
        dvd_mul_of_dvd_right (hU_spec β hβ) _
      rw [show P * Q ^ 2 * U β - N12.map ι =
          (f_w * M ^ 7 * (C c * Q_bad.comp (Polynomial.X ^ 2)) ^ 2).map ι *
            ((∏ γ ∈ rootsG.erase β, (Polynomial.X - C (t₀ γ)) ^ 4) * U β - U3.map ι) +
            ((f_w * M ^ 7 * (C c * Q_bad.comp (Polynomial.X ^ 2)) ^ 2).map ι * U3.map ι - N12.map ι)
          by rw [hPQ2_eq]; ring]
      exact dvd_add h2 h1
    rw [resInfty_local_pole_order_4 hP1 hP0 hP3 hU_local]
    have hP2_ev : (Polynomial.hasseDeriv 2 P).eval (t₀ β) = N2.eval₂ ι (t₀ β) := by
      rw [show P = Ftw.map ι from rfl, Polynomial.hasseDeriv_map,
        hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inr (Or.inl rfl)), Polynomial.eval_map]
    have hP3_ev : (Polynomial.hasseDeriv 3 P).eval (t₀ β) = N3.eval₂ ι (t₀ β) := by
      rw [show P = Ftw.map ι from rfl, Polynomial.hasseDeriv_map,
        hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inr (Or.inr rfl)), Polynomial.eval_map]
    have hP0_ev : P.eval (t₀ β) = Ftw.eval₂ ι (t₀ β) := by rw [show P = Ftw.map ι from rfl, Polynomial.eval_map]
    rw [hP2_ev, hP3_ev, hP0_ev]
    congr 1; rw [← hP0_ev, hP_eval, div_pow, hγ β hβ, div_div, mul_assoc]
  rw [hpf, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← CharTwo.sum_sq, ← CharTwo.sum_sq]

set_option maxHeartbeats 4000000 in
/-- Local copy of `resInfty_f_add_Msqf_twisted` (in `FourPowerFibre`). -/
lemma resInfty_f_add_Msqf_twisted' {F L : Type*} [Field F] [PerfectField F] [CharP F 2]
    [Field L] [Algebra F L] [IsAlgClosed L]
    {r M Q_bad Q_fr w0 v U1 U2 : F[X]}
    (hM : M.Monic) (hcop_rM : IsCoprime r M)
    (hP2_dvd : ∀ P ∈ primes F, P ∣ powPart M → P ^ 2 ∣ Q_bad.comp (Polynomial.X ^ 2))
    (hQ_dvd : Q_bad ∣ Q_fr)
    {f_w : F[X]} (hf_eq : f_w = r + M * fourPowComp (w0 + Q_fr * v))
    (hfw_mon : f_w.Monic) (hfw_sep : f_w.Separable)
    {α : Fin f_w.natDegree → L}
    (hsplit_f : f_w.map (algebraMap F L) = ∏ i : Fin f_w.natDegree, (Polynomial.X - C (α i)))
    {γ_odd : Fin (oddMultPart M).natDegree → L}
    (hsplit_Modd : (oddMultPart M).map (algebraMap F L) =
      ∏ j : Fin (oddMultPart M).natDegree, (Polynomial.X - C (γ_odd j)))
    (hU1 : f_w ∣ M ^ 3 * (Polynomial.hasseDeriv 1 (f_w * M ^ 3)) ^ 2 * U1 -
      Polynomial.X ^ 3 * (Polynomial.hasseDeriv 2 (f_w * M ^ 3) ^ 3 +
        Polynomial.hasseDeriv 1 (f_w * M ^ 3) * Polynomial.hasseDeriv 2 (f_w * M ^ 3) *
          Polynomial.hasseDeriv 3 (f_w * M ^ 3) +
        Polynomial.hasseDeriv 1 (f_w * M ^ 3) ^ 2 * Polynomial.hasseDeriv 4 (f_w * M ^ 3)))
    (hU2 : (sqfPart M) ^ 7 ∣
      f_w * (powPart M) ^ 7 *
        (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2 * U2 -
      Polynomial.X ^ 3 * (Polynomial.hasseDeriv 2 (f_w * M ^ 3) ^ 3 +
        Polynomial.hasseDeriv 1 (f_w * M ^ 3) * Polynomial.hasseDeriv 2 (f_w * M ^ 3) *
          Polynomial.hasseDeriv 3 (f_w * M ^ 3) +
        Polynomial.hasseDeriv 1 (f_w * M ^ 3) ^ 2 * Polynomial.hasseDeriv 4 (f_w * M ^ 3))) :
    let ι := algebraMap F L
    let rootsMsqf := ((sqfPart M).map ι).roots.toFinset
    let rootsModd := ((oddMultPart M).map ι).roots.toFinset
    let rootsMpowOdd := ((powOddMultPart M).map ι).roots.toFinset
    let f0 := r + M * fourPowComp w0
    let C_1 : L :=
      ((Nat.choose f_w.natDegree 2 + f_w.natDegree * rootsModd.card : ℕ) : L) +
        delta2Roots γ_odd +
        (∑ γ ∈ rootsMsqf, ∑ γ' ∈ rootsModd.erase γ, γ ^ 3 / (γ + γ') ^ 3) +
        (∑ γ ∈ rootsMpowOdd, γ ^ 3 * hasseP3 (f0.map ι) γ)
    let y_M : L :=
      ∑ γ ∈ rootsMsqf,
        γ * ((Polynomial.hasseDeriv 1 f_w).eval₂ ι γ / f_w.eval₂ ι γ +
          (Polynomial.hasseDeriv 2 M).eval₂ ι γ / (Polynomial.hasseDeriv 1 M).eval₂ ι γ)
    algebraMap F L (resInfty U1 f_w + resInfty U2 ((sqfPart M) ^ 7)) =
      delta2Roots (Fin.append α γ_odd) + C_1 + (y_M ^ 2 + y_M) := by
  have : CharP L 2 := charP_two_of_algebra' F
  have h2L : (2 : L) = 0 := CharTwo.two_eq_zero
  let ι : F →+* L := algebraMap F L
  let M_sqf := sqfPart M
  let M_pow := powPart M
  let M_odd := oddMultPart M
  let M_half := halfPowPart M
  let M_powOdd := powOddMultPart M
  set Ftw := f_w * M ^ 3
  set N1 := Polynomial.hasseDeriv 1 Ftw
  set N2 := Polynomial.hasseDeriv 2 Ftw
  set N3 := Polynomial.hasseDeriv 3 Ftw
  set N4 := Polynomial.hasseDeriv 4 Ftw
  set N := Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * N4)
  obtain ⟨hModd_mon, hModd_sqf, _, hM_odd_half, hMpowOdd_mon, hMpowOdd_sqf, hM_split_odd,
    hcop_sqf_powOdd, hMpowOdd_dvd⟩ := oddMultPart_props hM
  set rootsMsqf := (M_sqf.map ι).roots.toFinset
  set rootsModd := (M_odd.map ι).roots.toFinset
  set rootsMpowOdd := (M_powOdd.map ι).roots.toFinset
  have hsplit_Msqf := monic_squarefree_splits_finset (L := L) (sqfPart_monic M) (sqfPart_squarefree M)
  have hsplit_Modd_fs := monic_squarefree_splits_finset (L := L) hModd_mon hModd_sqf
  have hsplit_MpowOdd_fs := monic_squarefree_splits_finset (L := L) hMpowOdd_mon hMpowOdd_sqf
  have hinj_α : Function.Injective α := injective_roots_of_separable hfw_sep hsplit_f
  have hModd_sep : M_odd.Separable := PerfectField.separable_iff_squarefree.mpr hModd_sqf
  have hinj_γ : Function.Injective γ_odd := injective_roots_of_separable hModd_sep hsplit_Modd
  have hroots_disj : Disjoint rootsMsqf rootsMpowOdd := by
    rw [Finset.disjoint_left]; intro γ h1 h2
    have hev1 : M_sqf.eval₂ ι γ = 0 := by
      rw [← Polynomial.eval_map, hsplit_Msqf.1, Polynomial.eval_prod]; exact Finset.prod_eq_zero h1 (by simp)
    have hev2 : M_powOdd.eval₂ ι γ = 0 := by
      rw [← Polynomial.eval_map, hsplit_MpowOdd_fs.1, Polynomial.eval_prod]; exact Finset.prod_eq_zero h2 (by simp)
    obtain ⟨a, b, hab⟩ := hcop_sqf_powOdd
    have hev := congrArg (Polynomial.eval₂ ι γ) hab
    dsimp only [M_sqf, M_powOdd] at hev1 hev2; simp [hev1, hev2] at hev
  have hroots_union : rootsModd = rootsMsqf ∪ rootsMpowOdd := by
    ext γ
    simp only [rootsModd, rootsMsqf, rootsMpowOdd, M_odd, M_sqf, M_powOdd, Finset.mem_union,
      Multiset.mem_toFinset, Polynomial.mem_roots (hModd_mon.map ι).ne_zero,
      Polynomial.mem_roots ((sqfPart_monic M).map ι).ne_zero,
      Polynomial.mem_roots (hMpowOdd_mon.map ι).ne_zero, Polynomial.IsRoot, Polynomial.eval_map]
    rw [← hM_split_odd, Polynomial.eval₂_mul, mul_eq_zero]
  have hroots_img : rootsModd = Finset.univ.image γ_odd := by
    ext γ
    change γ ∈ (M_odd.map ι).roots.toFinset ↔ γ ∈ Finset.univ.image γ_odd
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hModd_mon.map ι).ne_zero, Polynomial.IsRoot,
      hsplit_Modd, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero, Finset.mem_image]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩
  have hcop_fw_M : IsCoprime f_w M :=
    isCoprime_of_dvd_sub hcop_rM ⟨fourPowComp (w0 + Q_fr * v), by simp [hf_eq]⟩
  have hα_ne_γ : ∀ (i : Fin f_w.natDegree), ∀ γ ∈ rootsModd, α i ≠ γ := by
    intro i γ hγ heq; subst heq
    have hf0 : f_w.eval₂ ι (α i) = 0 := by
      rw [← Polynomial.eval_map, hsplit_f, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hM0 : M.eval₂ ι (α i) = 0 := by
      have hModd0 : M_odd.eval₂ ι (α i) = 0 := by
        rw [← Polynomial.eval_map, hsplit_Modd_fs.1, Polynomial.eval_prod]
        exact Finset.prod_eq_zero hγ (by simp)
      rw [← hM_odd_half, Polynomial.eval₂_mul, hModd0, zero_mul]
    obtain ⟨a, b, hab⟩ := hcop_fw_M
    have hev := congrArg (Polynomial.eval₂ ι (α i)) hab; simp [hf0, hM0] at hev
  -- Part A: `ι (resInfty U1 f_w)`.
  have hPartA : ι (resInfty U1 f_w) =
      ((Nat.choose f_w.natDegree 2 : ℕ) : L) + delta2Roots α +
        ∑ i : Fin f_w.natDegree, ∑ γ ∈ rootsModd, (α i) ^ 3 / (α i + γ) ^ 3 := by
    rw [resInfty_eq_sum_roots hfw_mon hfw_sep hsplit_f U1]
    have htermA : ∀ i : Fin f_w.natDegree,
        U1.eval₂ ι (α i) / (Polynomial.derivative f_w).eval₂ ι (α i) =
          (α i) ^ 3 * (∑ j ∈ Finset.univ.erase i, (α i + α j)⁻¹ ^ 3) +
            ∑ γ ∈ rootsModd, (α i) ^ 3 / (α i + γ) ^ 3 := by
      intro i
      have hf_root : f_w.eval₂ ι (α i) = 0 := by
        rw [← Polynomial.eval_map, hsplit_f, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      have hM_ne : M.eval₂ ι (α i) ≠ 0 := by
        obtain ⟨a, b, hab⟩ := hcop_fw_M
        have hev := congrArg (Polynomial.eval₂ ι (α i)) hab
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hf_root,
          mul_zero, zero_add] at hev
        intro h0; rw [h0, mul_zero] at hev; exact zero_ne_one hev
      have hfd_ne : (Polynomial.derivative f_w).eval₂ ι (α i) ≠ 0 := by
        obtain ⟨a, b, hab⟩ := hfw_sep
        have hev := congrArg (Polynomial.eval₂ ι (α i)) hab
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hf_root,
          mul_zero, zero_add] at hev
        intro h0; rw [h0, mul_zero] at hev; exact zero_ne_one hev
      have hN1_ev : N1.eval₂ ι (α i) = (Polynomial.derivative f_w).eval₂ ι (α i) * (M.eval₂ ι (α i)) ^ 3 := by
        rw [show N1 = Polynomial.hasseDeriv 1 (f_w * M ^ 3) from rfl, Polynomial.hasseDeriv_one,
          Polynomial.derivative_mul]; simp [hf_root, Polynomial.eval₂_pow]
      have hU1_ev : (M.eval₂ ι (α i)) ^ 3 * (N1.eval₂ ι (α i)) ^ 2 * U1.eval₂ ι (α i) = N.eval₂ ι (α i) := by
        obtain ⟨k, hk⟩ := hU1
        have hev := congrArg (Polynomial.eval₂ ι (α i)) hk
        simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, hf_root, zero_mul] at hev
        exact sub_eq_zero.mp hev
      have hratio : U1.eval₂ ι (α i) / (Polynomial.derivative f_w).eval₂ ι (α i) =
          N.eval₂ ι (α i) / (N1.eval₂ ι (α i)) ^ 3 := by
        have hN1_ne : N1.eval₂ ι (α i) ≠ 0 := by rw [hN1_ev]; exact mul_ne_zero hfd_ne (pow_ne_zero 3 hM_ne)
        rw [← hU1_ev]; field_simp [hfd_ne, hN1_ne, hM_ne]; rw [hN1_ev]; ring
      rw [hratio]
      set H_i : L[X] := (∏ j ∈ Finset.univ.erase i, (Polynomial.X - C (α j))) * (M.map ι) ^ 3
      have hFt_eq : Ftw.map ι = (Polynomial.X - C (α i)) * H_i := by
        rw [show Ftw = f_w * M ^ 3 from rfl, Polynomial.map_mul, Polynomial.map_pow, hsplit_f,
          ← Finset.mul_prod_erase Finset.univ (fun j ↦ Polynomial.X - C (α j)) (Finset.mem_univ i)]
        simp only [H_i]; ring
      have hHi_ne : H_i.eval (α i) ≠ 0 := by
        rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_map]
        refine mul_ne_zero ?_ (pow_ne_zero 3 hM_ne)
        rw [Finset.prod_ne_zero_iff]; intro j hj
        simp [sub_ne_zero.mpr (fun h ↦ (Finset.ne_of_mem_erase hj).symm (hinj_α h))]
      have hNev : N.eval₂ ι (α i) / (N1.eval₂ ι (α i)) ^ 3 = (α i) ^ 3 * hasseP3 H_i (α i) := by
        have h := eval_N_div_N1_cube_at_simple_root hHi_ne; rw [← hFt_eq] at h
        simpa only [N, N1, N2, N3, N4, ← Polynomial.eval_map, Polynomial.map_mul, Polynomial.map_add,
          Polynomial.map_pow, Polynomial.map_X, ← Polynomial.hasseDeriv_map] using h
      rw [hNev]
      have hprod_ne : (∏ j ∈ Finset.univ.erase i, (Polynomial.X - C (α j))).eval (α i) ≠ 0 := by
        rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]; intro j hj
        simp [sub_ne_zero.mpr (fun h ↦ (Finset.ne_of_mem_erase hj).symm (hinj_α h))]
      have hM_map_ne : (M.map ι).eval (α i) ≠ 0 := by rwa [Polynomial.eval_map]
      have hM3_ne : ((M.map ι) ^ 3).eval (α i) ≠ 0 := by
        simpa [Polynomial.eval_pow] using pow_ne_zero 3 hM_map_ne
      have hModd_ne : (M_odd.map ι).eval (α i) ≠ 0 := fun h0 ↦ hM_map_ne (by
        rw [← hM_odd_half, Polynomial.map_mul, Polynomial.eval_mul, h0, zero_mul])
      have hMhalf_ne : (M_half.map ι).eval (α i) ≠ 0 := fun h0 ↦ hM_map_ne (by
        rw [← hM_odd_half, Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_mul,
          Polynomial.eval_pow, h0, zero_pow (by decide : 2 ≠ 0), mul_zero])
      have hP3_M : hasseP3 (M.map ι) (α i) = ∑ γ ∈ rootsModd, (α i + γ)⁻¹ ^ 3 := by
        rw [← hM_odd_half, Polynomial.map_mul, Polynomial.map_pow,
          hasseP3_mul hModd_ne (by simpa [Polynomial.eval_pow] using pow_ne_zero 2 hMhalf_ne),
          hasseP3_sq hMhalf_ne, add_zero, hsplit_Modd_fs.1]
        exact hasseP3_prod_X_sub_C rootsModd (fun γ ↦ γ) (fun γ hγ ↦ hα_ne_γ i γ hγ)
      rw [show H_i = (∏ j ∈ Finset.univ.erase i, (Polynomial.X - C (α j))) * (M.map ι) ^ 3 from rfl,
        hasseP3_mul hprod_ne hM3_ne, hasseP3_cube hM_map_ne, hP3_M,
        hasseP3_prod_X_sub_C (Finset.univ.erase i) α
          (fun j hj h ↦ (Finset.ne_of_mem_erase hj).symm (hinj_α h)), mul_add]
      congr 1; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun γ _ ↦ by rw [inv_pow, div_eq_mul_inv]
    rw [Finset.sum_congr rfl (fun i _ ↦ htermA i), Finset.sum_add_distrib]; congr 1
    let n := f_w.natDegree
    have h1 : (∑ i : Fin n, (α i) ^ 3 * ∑ j ∈ Finset.univ.erase i, ((α i + α j)⁻¹) ^ 3) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
          (α p.1) ^ 3 / (α p.1 + α p.2) ^ 3 := by
      calc (∑ i : Fin n, (α i) ^ 3 * ∑ j ∈ Finset.univ.erase i, ((α i + α j)⁻¹) ^ 3)
          = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (α i) ^ 3 / (α i + α j) ^ 3 :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [inv_pow, div_eq_mul_inv]
        _ = ∑ p ∈ Finset.univ.sigma (fun i : Fin n ↦ Finset.univ.erase i),
              (α p.1) ^ 3 / (α p.1 + α p.2) ^ 3 := by rw [Finset.sum_sigma]
        _ = ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
              (α p.1) ^ 3 / (α p.1 + α p.2) ^ 3 := by
            refine Finset.sum_bij (fun p _ ↦ (p.1, p.2)) ?_ ?_ ?_ ?_
            · intro p hp; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hp
              simp [hp.1.symm]
            · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; cases h; rfl
            · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              exact ⟨⟨p.1, p.2⟩, by simp [hp.symm], rfl⟩
            · intro _ _; rfl
    set pairsLT := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
    have hsplit_ne : Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2) =
        pairsLT ∪ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, pairsLT]
      exact ne_iff_lt_or_gt
    have hdisj_ne : Disjoint pairsLT (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
    have hswap : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1),
          (α p.1) ^ 3 / (α p.1 + α p.2) ^ 3) =
        ∑ p ∈ pairsLT, (α p.2) ^ 3 / (α p.1 + α p.2) ^ 3 := by
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ by simpa [pairsLT] using hp)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl) (fun p hp ↦ ⟨(p.2, p.1), by simpa [pairsLT] using hp, rfl⟩)
        (fun p _ ↦ by rw [add_comm (α p.1)])
    have hcard_pairs : pairsLT.card = Nat.choose n 2 := by
      have hfin : (Finset.univ : Finset (Fin n)).card = n := by simp
      conv_rhs => rw [← hfin, ← Finset.card_powersetCard 2 (Finset.univ : Finset (Fin n))]
      refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (Finset.mem_filter.mp hp).2.ne⟩
      · intro p hp q hq heq
        have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
        have h1 : p.1 ∈ ({q.1, q.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
        have h2 : p.2 ∈ ({q.1, q.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hp_lt.ne
        · exact Prod.ext h1 h2
        · exact absurd (h1 ▸ h2 ▸ hp_lt) (not_lt_of_gt hq_lt)
        · exact absurd (h1.trans h2.symm) hp_lt.ne
      · intro t ht
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp ht).2
        rcases lt_or_gt_of_ne hab with h | h
        · exact ⟨(a, b), by simp [pairsLT, h], rfl⟩
        · exact ⟨(b, a), by simp [pairsLT, h], by rw [Finset.pair_comm]⟩
    rw [h1, hsplit_ne, Finset.sum_union hdisj_ne, hswap, ← Finset.sum_add_distrib]
    have hpair_id : ∀ p ∈ pairsLT,
        (α p.1) ^ 3 / (α p.1 + α p.2) ^ 3 + (α p.2) ^ 3 / (α p.1 + α p.2) ^ 3 =
          1 + (α p.1 * α p.2) / (α p.1 + α p.2) ^ 2 := by
      intro p hp
      have hne : α p.1 + α p.2 ≠ 0 :=
        fun h0 ↦ (Finset.mem_filter.mp hp).2.ne (hinj_α (CharTwo.add_eq_zero.mp h0))
      field_simp [hne]; linear_combination -(2 * α p.1 ^ 2 * α p.2 + 2 * α p.1 * α p.2 ^ 2) * h2L
    rw [Finset.sum_congr rfl hpair_id, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, hcard_pairs]; rfl
  -- Part B: `ι (resInfty U2 (M_sqf ^ 7))`.
  have hPartB : ι (resInfty U2 (M_sqf ^ 7)) =
      (∑ γ ∈ rootsMsqf, ∑ i : Fin f_w.natDegree, γ ^ 3 / (γ + α i) ^ 3) +
        (∑ γ ∈ rootsMsqf, ∑ γ' ∈ rootsModd.erase γ, γ ^ 3 / (γ + γ') ^ 3) +
        ((∑ γ ∈ rootsMsqf, γ * ((Polynomial.hasseDeriv 1 f_w).eval₂ ι γ / f_w.eval₂ ι γ +
          (Polynomial.hasseDeriv 2 M).eval₂ ι γ / (Polynomial.hasseDeriv 1 M).eval₂ ι γ)) ^ 2 +
          ∑ γ ∈ rootsMsqf, γ * ((Polynomial.hasseDeriv 1 f_w).eval₂ ι γ / f_w.eval₂ ι γ +
            (Polynomial.hasseDeriv 2 M).eval₂ ι γ / (Polynomial.hasseDeriv 1 M).eval₂ ι γ)) := by
    have hMsqf7_map : (M_sqf ^ 7).map ι = ∏ γ ∈ rootsMsqf, (Polynomial.X - C γ) ^ 7 := by
      rw [Polynomial.map_pow, hsplit_Msqf.1, ← Finset.prod_pow]
    have hcop7 : (rootsMsqf : Set L).Pairwise (fun γ₁ γ₂ ↦
        IsCoprime ((Polynomial.X - C γ₁) ^ 7) ((Polynomial.X - C γ₂) ^ 7)) := fun γ₁ _ γ₂ _ hne ↦
      (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))).pow_left.pow_right
    have hW_exists : ∀ γ ∈ rootsMsqf, ∃ W : L[X],
        (Polynomial.X - C γ) ^ 7 ∣
          (∏ γ' ∈ rootsMsqf.erase γ, (Polynomial.X - C γ') ^ 7) * W - U2.map ι := by
      intro γ hγ
      have hcop_γ : IsCoprime ((Polynomial.X - C γ) ^ 7)
          (∏ γ' ∈ rootsMsqf.erase γ, (Polynomial.X - C γ') ^ 7) :=
        IsCoprime.prod_right fun γ' hγ' ↦
          hcop7 hγ (Finset.mem_of_mem_erase hγ') (Finset.ne_of_mem_erase hγ').symm
      obtain ⟨a, b, hab⟩ := hcop_γ
      exact ⟨b * U2.map ι, -(a * U2.map ι), by have hmul := congrArg (· * U2.map ι) hab; linear_combination hmul⟩
    let W : L → L[X] := fun γ ↦ if hγ : γ ∈ rootsMsqf then (hW_exists γ hγ).choose else 0
    have hW_spec : ∀ γ ∈ rootsMsqf,
        (Polynomial.X - C γ) ^ 7 ∣
          (∏ γ' ∈ rootsMsqf.erase γ, (Polynomial.X - C γ') ^ 7) * W γ - U2.map ι :=
      fun γ hγ ↦ by simpa only [W, hγ, ↓reduceDIte] using (hW_exists γ hγ).choose_spec
    have hpf2 : ι (resInfty U2 (M_sqf ^ 7)) = ∑ γ ∈ rootsMsqf, resInfty (W γ) ((Polynomial.X - C γ) ^ 7) := by
      rw [← resInfty_map ι, hMsqf7_map]
      exact resInfty_partial_fraction_finset rootsMsqf (fun γ ↦ (Polynomial.X - C γ) ^ 7) W (U2.map ι)
        (fun γ _ ↦ ((Polynomial.monic_X_sub_C γ).pow 7).ne_zero) hcop7 hW_spec
    have htermB : ∀ γ ∈ rootsMsqf,
        resInfty (W γ) ((Polynomial.X - C γ) ^ 7) =
          (∑ i : Fin f_w.natDegree, γ ^ 3 / (γ + α i) ^ 3) +
            (∑ γ' ∈ rootsModd.erase γ, γ ^ 3 / (γ + γ') ^ 3) +
            ((γ * ((Polynomial.hasseDeriv 1 f_w).eval₂ ι γ / f_w.eval₂ ι γ +
              (Polynomial.hasseDeriv 2 M).eval₂ ι γ / (Polynomial.hasseDeriv 1 M).eval₂ ι γ)) ^ 2 +
              γ * ((Polynomial.hasseDeriv 1 f_w).eval₂ ι γ / f_w.eval₂ ι γ +
                (Polynomial.hasseDeriv 2 M).eval₂ ι γ / (Polynomial.hasseDeriv 1 M).eval₂ ι γ)) := by
      intro γ hγ
      have hγ_odd : γ ∈ rootsModd := hroots_union ▸ Finset.mem_union_left _ hγ
      set M_er : L[X] := (∏ γ' ∈ rootsMsqf.erase γ, (Polynomial.X - C γ')) * M_pow.map ι
      have hM_fac : M.map ι = (Polynomial.X - C γ) * M_er := by
        rw [← sqfPart_mul_powPart hM, Polynomial.map_mul, hsplit_Msqf.1,
          ← Finset.mul_prod_erase rootsMsqf (fun γ' ↦ Polynomial.X - C γ') hγ]
        simp only [M_er]; ring
      set H_γ : L[X] := f_w.map ι * M_er ^ 3
      set K_γ : L[X] := M_er ^ 2 *
        (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w).map ι
      have hFt_fac : Ftw.map ι = (Polynomial.X - C γ) ^ 3 * H_γ := by
        rw [show Ftw = f_w * M ^ 3 from rfl, Polynomial.map_mul, Polynomial.map_pow, hM_fac]
        simp only [H_γ]; ring
      have hK_eq : Polynomial.hasseDeriv 1 ((Polynomial.X - C γ) ^ 3 * H_γ) =
          (Polynomial.X - C γ) ^ 2 * K_γ := by
        rw [← hFt_fac, Polynomial.hasseDeriv_map, show Ftw = f_w * M ^ 3 from rfl,
          hasseDeriv_one_mul_cube, Polynomial.map_mul, Polynomial.map_pow, hM_fac]
        simp only [K_γ]; ring
      have hMsqf_0 : M_sqf.eval₂ ι γ = 0 := by
        rw [← Polynomial.eval_map, hsplit_Msqf.1, Polynomial.eval_prod]; exact Finset.prod_eq_zero hγ (by simp)
      have hM_0 : M.eval₂ ι γ = 0 := by
        rw [← sqfPart_mul_powPart hM, Polynomial.eval₂_mul, hMsqf_0, zero_mul]
      have hf_ne : f_w.eval₂ ι γ ≠ 0 := by
        obtain ⟨a, b, hab⟩ := hcop_fw_M
        have hev := congrArg (Polynomial.eval₂ ι γ) hab
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hM_0,
          mul_zero, add_zero] at hev
        intro h0; rw [h0, mul_zero] at hev; exact zero_ne_one hev
      have hMpow_ne : M_pow.eval₂ ι γ ≠ 0 := by
        obtain ⟨a, b, hab⟩ := isCoprime_sqfPart_powPart M
        have hev := congrArg (Polynomial.eval₂ ι γ) hab
        dsimp only [M_sqf] at hMsqf_0; dsimp only [M_pow]
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hMsqf_0,
          mul_zero, zero_add] at hev
        intro h0; rw [h0, mul_zero] at hev; exact zero_ne_one hev
      have hMer_ne : M_er.eval γ ≠ 0 := by
        rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_map]
        refine mul_ne_zero ?_ hMpow_ne
        rw [Finset.prod_ne_zero_iff]; intro γ' hγ'
        simp [sub_ne_zero.mpr (Finset.ne_of_mem_erase hγ').symm]
      have hH_ne : H_γ.eval γ ≠ 0 := by
        rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_map]
        exact mul_ne_zero hf_ne (pow_ne_zero 3 hMer_ne)
      have hW_local : (Polynomial.X - C γ) ^ 7 ∣
          H_γ * K_γ ^ 2 * W γ - Polynomial.X ^ 3 *
            (Polynomial.hasseDeriv 2 ((Polynomial.X - C γ) ^ 3 * H_γ) ^ 3 +
              Polynomial.hasseDeriv 1 ((Polynomial.X - C γ) ^ 3 * H_γ) *
                Polynomial.hasseDeriv 2 ((Polynomial.X - C γ) ^ 3 * H_γ) *
                Polynomial.hasseDeriv 3 ((Polynomial.X - C γ) ^ 3 * H_γ) +
              Polynomial.hasseDeriv 1 ((Polynomial.X - C γ) ^ 3 * H_γ) ^ 2 *
                Polynomial.hasseDeriv 4 ((Polynomial.X - C γ) ^ 3 * H_γ)) := by
        have hN_eq : Polynomial.X ^ 3 *
            (Polynomial.hasseDeriv 2 ((Polynomial.X - C γ) ^ 3 * H_γ) ^ 3 +
              Polynomial.hasseDeriv 1 ((Polynomial.X - C γ) ^ 3 * H_γ) *
                Polynomial.hasseDeriv 2 ((Polynomial.X - C γ) ^ 3 * H_γ) *
                Polynomial.hasseDeriv 3 ((Polynomial.X - C γ) ^ 3 * H_γ) +
              Polynomial.hasseDeriv 1 ((Polynomial.X - C γ) ^ 3 * H_γ) ^ 2 *
                Polynomial.hasseDeriv 4 ((Polynomial.X - C γ) ^ 3 * H_γ)) = N.map ι := by
          rw [← hFt_fac]
          simp only [N, N1, N2, N3, N4, Polynomial.hasseDeriv_map, Polynomial.map_mul,
            Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X]
        rw [hN_eq]
        have hU2_map : (M_sqf ^ 7).map ι ∣
            (f_w * M_pow ^ 7 *
              (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2).map ι *
              U2.map ι - N.map ι := by
          simpa only [Polynomial.map_sub, Polynomial.map_mul] using Polynomial.map_dvd ι hU2
        have h1 : (Polynomial.X - C γ) ^ 7 ∣
            (f_w * M_pow ^ 7 *
              (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2).map ι *
              U2.map ι - N.map ι :=
          (hMsqf7_map ▸ Finset.dvd_prod_of_mem _ hγ).trans hU2_map
        have hHK2_eq : H_γ * K_γ ^ 2 =
            (f_w * M_pow ^ 7 *
              (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2).map ι *
              ∏ γ' ∈ rootsMsqf.erase γ, (Polynomial.X - C γ') ^ 7 := by
          have hpow7 : (∏ γ' ∈ rootsMsqf.erase γ, (Polynomial.X - C γ')) ^ 7 =
              ∏ γ' ∈ rootsMsqf.erase γ, (Polynomial.X - C γ') ^ 7 := (Finset.prod_pow _ _ _).symm
          simp only [H_γ, K_γ, M_er, Polynomial.map_mul, Polynomial.map_pow]
          rw [← hpow7]; ring
        have h2 : (Polynomial.X - C γ) ^ 7 ∣
            (f_w * M_pow ^ 7 *
              (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2).map ι *
              ((∏ γ' ∈ rootsMsqf.erase γ, (Polynomial.X - C γ') ^ 7) * W γ - U2.map ι) :=
          dvd_mul_of_dvd_right (hW_spec γ hγ) _
        rw [show H_γ * K_γ ^ 2 * W γ - N.map ι =
            (f_w * M_pow ^ 7 *
              (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2).map ι *
              ((∏ γ' ∈ rootsMsqf.erase γ, (Polynomial.X - C γ') ^ 7) * W γ - U2.map ι) +
              ((f_w * M_pow ^ 7 *
                (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2).map ι *
                U2.map ι - N.map ι) by rw [hHK2_eq]; ring]
        exact dvd_add h2 h1
      rw [resInfty_local_pole_order_7 hH_ne hK_eq hW_local]
      have hP3_H : hasseP3 H_γ γ =
          (∑ i : Fin f_w.natDegree, (γ + α i)⁻¹ ^ 3) +
            ∑ γ' ∈ rootsModd.erase γ, (γ + γ')⁻¹ ^ 3 := by
        have hMer_alt : M_er = (∏ γ' ∈ rootsModd.erase γ, (Polynomial.X - C γ')) * (M_half.map ι) ^ 2 := by
          apply mul_left_cancel₀ (Polynomial.monic_X_sub_C γ).ne_zero
          rw [← hM_fac, ← hM_odd_half, Polynomial.map_mul, Polynomial.map_pow, hsplit_Modd_fs.1,
            ← Finset.mul_prod_erase rootsModd (fun γ' ↦ Polynomial.X - C γ') hγ_odd]; ring
        have hMhalf_ne : (M_half.map ι).eval γ ≠ 0 := by
          intro h0; obtain ⟨q, hq⟩ := halfPowPart_dvd_powPart M; apply hMpow_ne; dsimp only [M_pow]
          rw [← Polynomial.eval_map, hq, Polynomial.map_mul, Polynomial.eval_mul, h0, zero_mul]
        have hprod_Modd_ne : (∏ γ' ∈ rootsModd.erase γ, (Polynomial.X - C γ')).eval γ ≠ 0 := by
          rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]; intro γ' hγ'
          simp [sub_ne_zero.mpr (Finset.ne_of_mem_erase hγ').symm]
        have hf_map_ne : (f_w.map ι).eval γ ≠ 0 := by rwa [Polynomial.eval_map]
        have hMer3_ne : (M_er ^ 3).eval γ ≠ 0 := by
          simpa [Polynomial.eval_pow] using pow_ne_zero 3 hMer_ne
        rw [show H_γ = f_w.map ι * M_er ^ 3 from rfl, hasseP3_mul hf_map_ne hMer3_ne,
          hasseP3_cube hMer_ne, hsplit_f,
          hasseP3_prod_X_sub_C Finset.univ α (fun i _ h ↦ hα_ne_γ i γ hγ_odd h.symm), hMer_alt,
          hasseP3_mul hprod_Modd_ne (by simpa [Polynomial.eval_pow] using pow_ne_zero 2 hMhalf_ne),
          hasseP3_sq hMhalf_ne, add_zero]
        congr 1
        exact hasseP3_prod_X_sub_C (rootsModd.erase γ) (fun γ' ↦ γ')
          (fun γ' hγ' h ↦ (Finset.ne_of_mem_erase hγ').symm h)
      have he1_eq : (Polynomial.hasseDeriv 1 H_γ).eval γ / H_γ.eval γ =
          (Polynomial.hasseDeriv 1 f_w).eval₂ ι γ / f_w.eval₂ ι γ +
            (Polynomial.hasseDeriv 2 M).eval₂ ι γ / (Polynomial.hasseDeriv 1 M).eval₂ ι γ := by
        have hM1_eq : (Polynomial.hasseDeriv 1 M).eval₂ ι γ = M_er.eval γ := by
          rw [← Polynomial.eval_map, ← Polynomial.hasseDeriv_map, hM_fac, ← Polynomial.taylor_coeff,
            Polynomial.taylor_mul, taylor_X_sub_C, Polynomial.coeff_X_mul, Polynomial.taylor_coeff,
            Polynomial.hasseDeriv_zero]; rfl
        have hM2_eq : (Polynomial.hasseDeriv 2 M).eval₂ ι γ = (Polynomial.hasseDeriv 1 M_er).eval γ := by
          rw [← Polynomial.eval_map, ← Polynomial.hasseDeriv_map, hM_fac, ← Polynomial.taylor_coeff,
            Polynomial.taylor_mul, taylor_X_sub_C, Polynomial.coeff_X_mul, Polynomial.taylor_coeff]
        have hH1 : Polynomial.hasseDeriv 1 H_γ =
            Polynomial.hasseDeriv 1 (f_w.map ι) * M_er ^ 3 +
              f_w.map ι * (M_er ^ 2 * Polynomial.hasseDeriv 1 M_er) := by
          have hC3 : (C (3 : L) : L[X]) = 1 := by
            rw [show (3 : L) = 1 by linear_combination h2L, map_one]
          rw [show H_γ = f_w.map ι * M_er ^ 3 from rfl, Polynomial.hasseDeriv_one,
            Polynomial.derivative_mul, Polynomial.derivative_pow]
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, hC3, one_mul]
        rw [hM1_eq, hM2_eq, hH1]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.hasseDeriv_map, Polynomial.eval_map, show H_γ = f_w.map ι * M_er ^ 3 from rfl]
        field_simp [hf_ne, hMer_ne]
      rw [hP3_H, he1_eq, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1; congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [inv_pow, div_eq_mul_inv]
      · exact Finset.sum_congr rfl fun γ' _ ↦ by rw [inv_pow, div_eq_mul_inv]
    rw [hpf2, Finset.sum_congr rfl htermB, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← CharTwo.sum_sq]
  -- Part C: Freeze `hasseP3` at `γ ∈ rootsMpowOdd`.
  set f0 := r + M * fourPowComp w0
  have hP3_powOdd_const : ∀ γ ∈ rootsMpowOdd,
      (∑ i : Fin f_w.natDegree, γ ^ 3 / (γ + α i) ^ 3) = γ ^ 3 * hasseP3 (f0.map ι) γ := by
    intro γ hγ
    have hγ_odd : γ ∈ rootsModd := hroots_union ▸ Finset.mem_union_right _ hγ
    have hf_P3 : hasseP3 (f_w.map ι) γ = ∑ i : Fin f_w.natDegree, (γ + α i)⁻¹ ^ 3 := by
      rw [hsplit_f]; exact hasseP3_prod_X_sub_C Finset.univ α (fun i _ h ↦ hα_ne_γ i γ hγ_odd h.symm)
    have hX4_dvd_fdiff : (Polynomial.X - C γ) ^ 4 ∣ f_w.map ι - f0.map ι := by
      have hMpow_0 : M_pow.eval₂ ι γ = 0 := by
        have h0 : M_powOdd.eval₂ ι γ = 0 := by
          rw [← Polynomial.eval_map, hsplit_MpowOdd_fs.1, Polynomial.eval_prod]
          exact Finset.prod_eq_zero hγ (by simp)
        obtain ⟨q, hq⟩ := hMpowOdd_dvd
        dsimp only [M_pow]; dsimp only [M_powOdd] at h0; rw [hq, Polynomial.eval₂_mul, h0, zero_mul]
      have hMpow_prod : M_pow = ∏ P ∈ (normalizedFactors M).toFinset.filter
          (fun P ↦ 2 ≤ (normalizedFactors M).count P), P ^ (normalizedFactors M).count P := rfl
      rw [hMpow_prod, ← Polynomial.eval_map, Polynomial.map_prod, Polynomial.eval_prod,
        Finset.prod_eq_zero_iff] at hMpow_0
      obtain ⟨P, hP_mem, hPpow0⟩ := hMpow_0
      have hP_pr : P ∈ primes F := by
        have hm := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hP_mem).1
        refine ⟨?_, irreducible_of_normalized_factor P hm⟩
        rw [← normalize_normalized_factor P hm]
        exact Polynomial.monic_normalize (irreducible_of_normalized_factor P hm).ne_zero
      have hP0 : (P.map ι).eval γ = 0 := by
        rw [Polynomial.map_pow, Polynomial.eval_pow] at hPpow0; exact eq_zero_of_pow_eq_zero hPpow0
      have hX_dvd_P : Polynomial.X - C γ ∣ P.map ι := Polynomial.dvd_iff_isRoot.mpr hP0
      have hP_dvd_Mpow : P ∣ M_pow :=
        (dvd_pow_self P (by have := (Finset.mem_filter.mp hP_mem).2; omega)).trans
          (show P ^ (normalizedFactors M).count P ∣ M_pow from
            Finset.dvd_prod_of_mem (fun Q ↦ Q ^ (normalizedFactors M).count Q) hP_mem)
      have hP2_M : P ^ 2 ∣ M :=
        ((powPart_isPowerful M).2 P hP_pr hP_dvd_Mpow).trans ⟨M_sqf, by rw [mul_comm, sqfPart_mul_powPart hM]⟩
      have hP4_fdiff : P ^ 4 ∣ f_w - f0 := by
        rw [show f_w - f0 = M * (fourPowComp (w0 + Q_fr * v) - fourPowComp w0) by simp only [hf_eq, f0]; ring]
        have hP2_w : P ^ 2 ∣ fourPowComp (w0 + Q_fr * v) - fourPowComp w0 :=
          ((hP2_dvd P hP_pr hP_dvd_Mpow).trans (dvd_pow_self _ (by decide : 2 ≠ 0))).trans
            (comp_X_sq_sq_dvd_fourPowComp_sub hQ_dvd)
        have hmul := mul_dvd_mul hP2_M hP2_w; rwa [← pow_add] at hmul
      exact (by rw [Polynomial.map_pow]; exact pow_dvd_pow_of_dvd hX_dvd_P 4 :
          (Polynomial.X - C γ) ^ 4 ∣ (P ^ 4).map ι).trans
        (by rw [← Polynomial.map_sub]; exact Polynomial.map_dvd ι hP4_fdiff)
    rw [← (hasseP3_eq_of_X_sub_C_pow_four_dvd hX4_dvd_fdiff).2, hf_P3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inv_pow, div_eq_mul_inv]
  -- Part D: Combine Parts A, B, C and `delta2Roots_append`.
  have hcross_sum :
      (∑ i : Fin f_w.natDegree, ∑ γ ∈ rootsModd, (α i) ^ 3 / (α i + γ) ^ 3) +
        (∑ γ ∈ rootsMsqf, ∑ i : Fin f_w.natDegree, γ ^ 3 / (γ + α i) ^ 3) =
      ((f_w.natDegree * rootsModd.card : ℕ) : L) +
        (∑ i : Fin f_w.natDegree, ∑ j : Fin M_odd.natDegree, (α i * γ_odd j) / (α i + γ_odd j) ^ 2) +
        (∑ γ ∈ rootsMpowOdd, γ ^ 3 * hasseP3 (f0.map ι) γ) := by
    have hpair : ∀ (i : Fin f_w.natDegree), ∀ γ ∈ rootsModd,
        (α i) ^ 3 / (α i + γ) ^ 3 + γ ^ 3 / (γ + α i) ^ 3 = 1 + (α i * γ) / (α i + γ) ^ 2 := by
      intro i γ hγ
      have hne : α i + γ ≠ 0 := fun h0 ↦ hα_ne_γ i γ hγ (CharTwo.add_eq_zero.mp h0)
      rw [add_comm γ (α i)]; field_simp [hne]
      linear_combination -(2 * α i ^ 2 * γ + 2 * α i * γ ^ 2) * h2L
    have hadd_all :
        (∑ i : Fin f_w.natDegree, ∑ γ ∈ rootsModd, (α i) ^ 3 / (α i + γ) ^ 3) +
          (∑ γ ∈ rootsModd, ∑ i : Fin f_w.natDegree, γ ^ 3 / (γ + α i) ^ 3) =
        ((f_w.natDegree * rootsModd.card : ℕ) : L) +
          ∑ i : Fin f_w.natDegree, ∑ j : Fin M_odd.natDegree, (α i * γ_odd j) / (α i + γ_odd j) ^ 2 := by
      rw [Finset.sum_comm (s := rootsModd), ← Finset.sum_add_distrib]
      have hinner : ∀ i : Fin f_w.natDegree,
          (∑ γ ∈ rootsModd, (α i) ^ 3 / (α i + γ) ^ 3) + (∑ γ ∈ rootsModd, γ ^ 3 / (γ + α i) ^ 3) =
          (rootsModd.card : L) + ∑ γ ∈ rootsModd, (α i * γ) / (α i + γ) ^ 2 := fun i ↦ by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun γ hγ ↦ hpair i γ hγ),
          Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl (fun i _ ↦ hinner i), Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hroots_img, Finset.sum_image (fun j₁ _ j₂ _ h ↦ hinj_γ h)]
    have hsplit_B :
        (∑ γ ∈ rootsModd, ∑ i : Fin f_w.natDegree, γ ^ 3 / (γ + α i) ^ 3) =
          (∑ γ ∈ rootsMsqf, ∑ i : Fin f_w.natDegree, γ ^ 3 / (γ + α i) ^ 3) +
            ∑ γ ∈ rootsMpowOdd, γ ^ 3 * hasseP3 (f0.map ι) γ := by
      rw [hroots_union, Finset.sum_union hroots_disj]
      congr 1; exact Finset.sum_congr rfl hP3_powOdd_const
    rw [hsplit_B] at hadd_all
    linear_combination hadd_all - (∑ γ ∈ rootsMpowOdd, γ ^ 3 * hasseP3 (f0.map ι) γ) * h2L
  rw [map_add]
  change ι (resInfty U1 f_w) + ι (resInfty U2 (M_sqf ^ 7)) = _
  rw [hPartA, hPartB, delta2Roots_append, Nat.cast_add]
  linear_combination hcross_sum - delta2Roots γ_odd * h2L

end EquivariantMTwistedFreezing

end ChowlaAndTwinPrimeOverFqT
end
