import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleSignBFibreCube

/- SignBFibreW -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/Algebra/FourPowerFibre.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Reorganized for this project with explicit dependencies and resource limits,
and updated for the pinned compiler and library.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial


/-! ## §4. Universal `M`-Twisted Modular-Inverse Mimicry & `W₂`-Shift / `W₃`-Norm Freezing -/

section MTwistedFibre

/-- The second-order Wronskian `W₂(r, M) = M * hasseDeriv 2 r + hasseDeriv 2 M * r`. -/
noncomputable def W2 {F : Type*} [Field F] (r M : F[X]) : F[X] :=
  M * Polynomial.hasseDeriv 2 r + Polynomial.hasseDeriv 2 M * r

set_option maxHeartbeats 4000000 in
/-- Leibniz rule for `hasseDeriv 2` of a product. -/
lemma hasseDeriv_mul_two {R : Type*} [CommSemiring R] (f g : R[X]) :
    Polynomial.hasseDeriv 2 (f * g) =
      f * Polynomial.hasseDeriv 2 g + Polynomial.hasseDeriv 1 f * Polynomial.hasseDeriv 1 g +
        Polynomial.hasseDeriv 2 f * g := by
  rw [Polynomial.hasseDeriv_mul]
  simp [Finset.Nat.sum_antidiagonal_succ, Polynomial.hasseDeriv_zero, add_assoc]

set_option maxHeartbeats 4000000 in
/-- Leibniz rule for `hasseDeriv 3` of a product. -/
lemma hasseDeriv_mul_three {R : Type*} [CommSemiring R] (f g : R[X]) :
    Polynomial.hasseDeriv 3 (f * g) =
      f * Polynomial.hasseDeriv 3 g + Polynomial.hasseDeriv 1 f * Polynomial.hasseDeriv 2 g +
        Polynomial.hasseDeriv 2 f * Polynomial.hasseDeriv 1 g + Polynomial.hasseDeriv 3 f * g := by
  rw [Polynomial.hasseDeriv_mul]
  simp [Finset.Nat.sum_antidiagonal_succ, Polynomial.hasseDeriv_zero, add_assoc]

set_option maxHeartbeats 4000000 in
/-- In characteristic 2, `hasseDeriv 1 (X ^ 2 * fourPowComp v) = 0`. -/
lemma hasseDeriv_one_X_sq_mul_fourPowComp {F : Type*} [Field F] [CharP F 2] (v : F[X]) :
    Polynomial.hasseDeriv 1 (X ^ 2 * fourPowComp v) = 0 := by
  rw [Polynomial.hasseDeriv_one, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
    ← Polynomial.hasseDeriv_one, hasseDeriv_one_fourPowComp, mul_zero, add_zero]
  have h2 : (C (2 : F) : F[X]) = 0 := by rw [CharTwo.two_eq_zero, map_zero]
  simp [h2]

set_option maxHeartbeats 4000000 in
/-- In characteristic 2, `hasseDeriv 2 (X ^ 2 * fourPowComp v) = fourPowComp v`. -/
lemma hasseDeriv_two_X_sq_mul_fourPowComp {F : Type*} [Field F] [CharP F 2] (v : F[X]) :
    Polynomial.hasseDeriv 2 (X ^ 2 * fourPowComp v) = fourPowComp v := by
  rw [hasseDeriv_mul_two, hasseDeriv_one_fourPowComp, hasseDeriv_two_fourPowComp,
    mul_zero, mul_zero, zero_add, zero_add]
  have hX2 : Polynomial.hasseDeriv 2 (X ^ 2 : F[X]) = 1 := by
    ext m
    rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    rcases m with _ | m
    · simp
    · simp
  rw [hX2, one_mul]

set_option maxHeartbeats 4000000 in
/-- **Exact `W₂` Wronskian Shift Identity**:
In characteristic 2, `W2 (r + M * X ^ 2 * fourPowComp v) M = W2 r M + M ^ 2 * fourPowComp v`. -/
theorem W2_shift_fourPowComp {F : Type*} [Field F] [CharP F 2] (r M v : F[X]) :
    W2 (r + M * X ^ 2 * fourPowComp v) M = W2 r M + M ^ 2 * fourPowComp v := by
  have h2_mul : Polynomial.hasseDeriv 2 (M * (X ^ 2 * fourPowComp v)) =
      M * fourPowComp v + Polynomial.hasseDeriv 2 M * (X ^ 2 * fourPowComp v) := by
    rw [hasseDeriv_mul_two, hasseDeriv_one_X_sq_mul_fourPowComp,
      hasseDeriv_two_X_sq_mul_fourPowComp, mul_zero, add_zero]
  unfold W2
  rw [mul_assoc M (X ^ 2), map_add, h2_mul]
  have h2P : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  linear_combination (Polynomial.hasseDeriv 2 M * M * X ^ 2 * fourPowComp v) * h2P

set_option maxHeartbeats 4000000 in
/-- In characteristic 2, `Q_T2 = M * derivative r + derivative M * r` has vanishing derivative,
hence `Q_T2 = (evenPart Q_T2).comp (X ^ 2)`. -/
lemma Q_T2_eq_evenPart_comp_X_sq {F : Type*} [Field F] [CharP F 2] (r M : F[X]) :
    M * Polynomial.derivative r + Polynomial.derivative M * r =
      (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).comp (X ^ 2) := by
  set Q := M * Polynomial.derivative r + Polynomial.derivative M * r
  have hderiv0 : Polynomial.derivative Q = 0 := by
    have hdd : ∀ p : F[X], Polynomial.derivative (Polynomial.derivative p) = 0 := fun p ↦ by
      rw [← Polynomial.hasseDeriv_one, hasseDeriv_comp_apply 1 1 p]
      have h2 : ((Nat.choose 2 1 : ℕ) : F) = 0 := by
        rw [show Nat.choose 2 1 = 2 by decide]; exact CharTwo.two_eq_zero
      rw [h2, map_zero, zero_mul]
    simp only [Q, Polynomial.derivative_add, Polynomial.derivative_mul, hdd, mul_zero, zero_mul, add_zero, zero_add]
    rw [mul_comm (Polynomial.derivative M), CharTwo.add_self_eq_zero]
  rw [derivative_eq_oddPart_comp_sq] at hderiv0
  have hodd0 : oddPart Q = 0 := comp_X_sq_injective (by simpa using hderiv0)
  conv_lhs => rw [eq_evenPart_add_X_mul_oddPart Q]
  simp [hodd0]

set_option maxHeartbeats 4000000 in
/-- In characteristic 2, `Q_T2` is invariant under `r ↦ r + M * fourPowComp w`. -/
lemma Q_T2_add_M_mul_fourPowComp {F : Type*} [Field F] [CharP F 2] (r M w : F[X]) :
    M * Polynomial.derivative (r + M * fourPowComp w) +
      Polynomial.derivative M * (r + M * fourPowComp w) =
    M * Polynomial.derivative r + Polynomial.derivative M * r := by
  have hdw : Polynomial.derivative (fourPowComp w) = 0 := by
    rw [← Polynomial.hasseDeriv_one, hasseDeriv_one_fourPowComp]
  rw [Polynomial.derivative_add, Polynomial.derivative_mul, hdw, mul_zero, add_zero]
  have h2P : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  linear_combination (M * Polynomial.derivative M * fourPowComp w) * h2P

set_option maxHeartbeats 4000000 in
/-- For monic `r, M` with `M.natDegree < r.natDegree` and odd `r.natDegree - M.natDegree`,
`Q_T2 = M * r' + M' * r` is monic of degree `r.natDegree + M.natDegree - 1`. -/
lemma Q_T2_monic_of_odd_sub {F : Type*} [Field F] [CharP F 2] {r M : F[X]}
    (hr : r.Monic) (hM : M.Monic) (hlt : M.natDegree < r.natDegree)
    (hodd : Odd (r.natDegree - M.natDegree)) :
    (M * Polynomial.derivative r + Polynomial.derivative M * r).Monic ∧
      (M * Polynomial.derivative r + Polynomial.derivative M * r).natDegree =
        r.natDegree + M.natDegree - 1 := by
  set Q := M * Polynomial.derivative r + Polynomial.derivative M * r
  set d := r.natDegree + M.natDegree - 1
  have hdeg_le : Q.natDegree ≤ d := by
    have h1 : (M * Polynomial.derivative r).natDegree ≤ d := by
      calc (M * Polynomial.derivative r).natDegree
          ≤ M.natDegree + (Polynomial.derivative r).natDegree := Polynomial.natDegree_mul_le
        _ ≤ M.natDegree + (r.natDegree - 1) :=
            Nat.add_le_add_left (Polynomial.natDegree_derivative_le r) _
        _ = d := by omega
    have h2 : (Polynomial.derivative M * r).natDegree ≤ d := by
      by_cases hM0 : M.natDegree = 0
      · have hM1 : M = 1 := Polynomial.eq_one_of_monic_natDegree_zero hM hM0
        simp [hM1]
      · calc (Polynomial.derivative M * r).natDegree
            ≤ (Polynomial.derivative M).natDegree + r.natDegree := Polynomial.natDegree_mul_le
          _ ≤ (M.natDegree - 1) + r.natDegree :=
              Nat.add_le_add_right (Polynomial.natDegree_derivative_le M) _
          _ = d := by omega
    exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
  -- Compute `Q.coeff d = (r.natDegree + M.natDegree : F) = 1`.
  have hc1 : (M * Polynomial.derivative r).coeff d = (r.natDegree : F) := by
    rw [Polynomial.coeff_mul]
    have hmem : (M.natDegree, r.natDegree - 1) ∈ Finset.antidiagonal d := by
      rw [Finset.mem_antidiagonal]; omega
    rw [Finset.sum_eq_single (M.natDegree, r.natDegree - 1)]
    · rw [Polynomial.coeff_natDegree, hM.leadingCoeff, one_mul, Polynomial.coeff_derivative]
      have hsub : r.natDegree - 1 + 1 = r.natDegree := by omega
      dsimp only
      rw [hsub, Polynomial.coeff_natDegree, hr.leadingCoeff, one_mul, ← Nat.cast_add_one]
      exact congrArg Nat.cast hsub
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      by_cases h1 : M.natDegree < p.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, zero_mul]
      · have h2 : r.natDegree - 1 < p.2 := by
          by_contra hle; apply hne; ext <;> dsimp <;> omega
        rw [Polynomial.coeff_derivative,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < p.2 + 1), zero_mul,
          mul_zero]
    · intro hnot; exact absurd hmem hnot
  have hc2 : (Polynomial.derivative M * r).coeff d = (M.natDegree : F) := by
    by_cases hM0 : M.natDegree = 0
    · have hM1 : M = 1 := Polynomial.eq_one_of_monic_natDegree_zero hM hM0
      simp [hM1]
    · rw [Polynomial.coeff_mul]
      have hmem : (M.natDegree - 1, r.natDegree) ∈ Finset.antidiagonal d := by
        rw [Finset.mem_antidiagonal]; omega
      rw [Finset.sum_eq_single (M.natDegree - 1, r.natDegree)]
      · rw [Polynomial.coeff_natDegree, hr.leadingCoeff, mul_one, Polynomial.coeff_derivative]
        have hsub : M.natDegree - 1 + 1 = M.natDegree := by omega
        dsimp only
        rw [hsub, Polynomial.coeff_natDegree, hM.leadingCoeff, one_mul, ← Nat.cast_add_one]
        exact congrArg Nat.cast hsub
      · intro p hp hne
        rw [Finset.mem_antidiagonal] at hp
        by_cases h2 : r.natDegree < p.2
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h2, mul_zero]
        · have h1 : M.natDegree - 1 < p.1 := by
            by_contra hle; apply hne; ext <;> dsimp <;> omega
          rw [Polynomial.coeff_derivative,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : M.natDegree < p.1 + 1), zero_mul,
            zero_mul]
      · intro hnot; exact absurd hmem hnot
  have hcQ : Q.coeff d = 1 := by
    rw [Polynomial.coeff_add, hc1, hc2, ← Nat.cast_add]
    rcases hodd with ⟨k, hk⟩
    have hsum : r.natDegree + M.natDegree = 2 * (k + M.natDegree) + 1 := by omega
    rw [hsum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, CharTwo.two_eq_zero,
      zero_mul, zero_add]
  have hdeg_eq : Q.natDegree = d :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hcQ]; exact one_ne_zero))
  refine ⟨?_, hdeg_eq⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcQ]

set_option maxHeartbeats 4000000 in
/-- Divisibility over `F[X]` descends from divisibility over `L[X]`. -/
lemma dvd_of_map_dvd' {F L : Type*} [Field F] [Field L] [Algebra F L]
    {g P : F[X]} (hdvd : g.map (algebraMap F L) ∣ P.map (algebraMap F L)) :
    g ∣ P := by
  by_cases hg : g = 0
  · subst hg
    simp only [Polynomial.map_zero, zero_dvd_iff] at hdvd
    have hP : P = 0 := Polynomial.map_injective _ (algebraMap F L).injective (by simpa using hdvd)
    simp [hP]
  · have hmod : P % g = 0 := by
      by_contra hne
      have hdiv_eq : P = g * (P / g) + P % g := (EuclideanDomain.div_add_mod P g).symm
      have hmap_eq : P.map (algebraMap F L) =
          g.map (algebraMap F L) * (P / g).map (algebraMap F L) + (P % g).map (algebraMap F L) := by
        rw [← Polynomial.map_mul, ← Polynomial.map_add, ← hdiv_eq]
      have hdvd_rem : g.map (algebraMap F L) ∣ (P % g).map (algebraMap F L) := by
        have h1 : (P % g).map (algebraMap F L) =
            P.map (algebraMap F L) - g.map (algebraMap F L) * (P / g).map (algebraMap F L) := by
          rw [hmap_eq]; ring
        rw [h1]
        exact dvd_sub hdvd (dvd_mul_right _ _)
      have hrem_ne : (P % g).map (algebraMap F L) ≠ 0 := fun h0 ↦
        hne (Polynomial.map_injective _ (algebraMap F L).injective (by simpa using h0))
      have hle : (g.map (algebraMap F L)).degree ≤ ((P % g).map (algebraMap F L)).degree :=
        Polynomial.degree_le_of_dvd hdvd_rem hrem_ne
      rw [Polynomial.degree_map_eq_of_injective (algebraMap F L).injective,
        Polynomial.degree_map_eq_of_injective (algebraMap F L).injective] at hle
      exact not_le_of_gt (Polynomial.degree_mod_lt P hg) hle
    have hdiv := EuclideanDomain.div_add_mod P g
    rw [hmod, add_zero] at hdiv
    exact ⟨P / g, hdiv.symm⟩

set_option maxHeartbeats 4000000 in
private lemma eval_powPart_eq_zero_of_M_QT2 {F L : Type*} [Field F] [PerfectField F] [CharP F 2]
    [Field L] [Algebra F L] {r M : F[X]} (hM : M.Monic) (hcop : IsCoprime r M) {γ : L}
    (hMγ : M.eval₂ (algebraMap F L) γ = 0)
    (hQγ : (M * Polynomial.derivative r + Polynomial.derivative M * r).eval₂ (algebraMap F L) γ = 0) :
    (powPart M).eval₂ (algebraMap F L) γ = 0 := by
  have hrγ : r.eval₂ (algebraMap F L) γ ≠ 0 := by
    obtain ⟨a, b, hab⟩ := hcop
    have hev := congrArg (Polynomial.eval₂ (algebraMap F L) γ) hab
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hMγ,
      mul_zero, add_zero] at hev
    intro hr0
    rw [hr0, mul_zero] at hev
    exact zero_ne_one hev
  have hMdγ : (Polynomial.derivative M).eval₂ (algebraMap F L) γ = 0 := by
    have hQev : (M * Polynomial.derivative r + Polynomial.derivative M * r).eval₂ (algebraMap F L) γ =
        M.eval₂ (algebraMap F L) γ * (Polynomial.derivative r).eval₂ (algebraMap F L) γ +
          (Polynomial.derivative M).eval₂ (algebraMap F L) γ * r.eval₂ (algebraMap F L) γ := by simp
    rw [hQγ, hMγ, zero_mul, zero_add] at hQev
    exact (mul_eq_zero.mp hQev.symm).resolve_right hrγ
  by_contra hpow_ne
  have hMfact : M = sqfPart M * powPart M := (sqfPart_mul_powPart hM).symm
  have hsqf0 : (sqfPart M).eval₂ (algebraMap F L) γ = 0 := by
    have hm := congrArg (Polynomial.eval₂ (algebraMap F L) γ) hMfact
    rw [hMγ, Polynomial.eval₂_mul] at hm
    exact (mul_eq_zero.mp hm.symm).resolve_right hpow_ne
  have hsqf_sep : (sqfPart M).Separable :=
    PerfectField.separable_iff_squarefree.mpr (sqfPart_squarefree M)
  have hsqfd_ne : (Polynomial.derivative (sqfPart M)).eval₂ (algebraMap F L) γ ≠ 0 := by
    obtain ⟨a, b, hab⟩ := hsqf_sep
    have hev := congrArg (Polynomial.eval₂ (algebraMap F L) γ) hab
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hsqf0,
      mul_zero, zero_add] at hev
    intro h0
    rw [h0, mul_zero] at hev
    exact zero_ne_one hev
  have hMd_eq : (Polynomial.derivative M).eval₂ (algebraMap F L) γ =
      (Polynomial.derivative (sqfPart M)).eval₂ (algebraMap F L) γ *
        (powPart M).eval₂ (algebraMap F L) γ := by
    conv_lhs => rw [hMfact]
    simp [Polynomial.derivative_mul, hsqf0]
  rw [hMdγ] at hMd_eq
  exact mul_ne_zero hsqfd_ne hpow_ne hMd_eq.symm

set_option maxHeartbeats 4000000 in
/-- Coprimality with a multiset product. -/
private lemma isCoprime_multiset_prod_right {R : Type*} [CommRing R] {a : R} {s : Multiset R}
    (h : ∀ b ∈ s, IsCoprime a b) : IsCoprime a s.prod := by
  induction s using Multiset.induction_on with
  | empty => exact isCoprime_one_right
  | cons b s ih =>
    rw [Multiset.prod_cons]
    exact (h b (Multiset.mem_cons_self b s)).mul_right
      (ih fun c hc ↦ h c (Multiset.mem_cons_of_mem hc))

set_option maxHeartbeats 4000000 in
/-- Abstract algebraic properties of a factorization `Q_sqf = Q_good * g`, `Q_bad = Q_pow * g`. -/
private lemma Q_good_bad_factor_aux {F : Type*} [Field F]
    {Q_u_mon Q_sqf Q_pow g Q_good Q_bad : F[X]}
    (hQum : Q_sqf * Q_pow = Q_u_mon)
    (hQsqf_mon : Q_sqf.Monic) (hQpow_mon : Q_pow.Monic) (hg_mon : g.Monic)
    (hQsqf_sqf : Squarefree Q_sqf) (hcop_sp : IsCoprime Q_sqf Q_pow)
    (hQsqf_eq : Q_good * g = Q_sqf) (hQbad_eq : Q_bad = Q_pow * g) :
    Q_good * Q_bad = Q_u_mon ∧ Q_good.Monic ∧ Q_bad.Monic ∧ Squarefree Q_good ∧
      IsCoprime Q_good g ∧ IsCoprime Q_good Q_bad := by
  have hQgood_mon : Q_good.Monic := hg_mon.of_mul_monic_right (hQsqf_eq.symm ▸ hQsqf_mon)
  have hQbad_mon : Q_bad.Monic := hQbad_eq ▸ hQpow_mon.mul hg_mon
  have hQgood_bad : Q_good * Q_bad = Q_u_mon := by
    calc Q_good * Q_bad = (Q_good * g) * Q_pow := by rw [hQbad_eq]; ring
      _ = Q_sqf * Q_pow := by rw [hQsqf_eq]
      _ = Q_u_mon := hQum
  have hQgood_sqf : Squarefree Q_good := fun d hd ↦
    hQsqf_sqf d (hd.trans (hQsqf_eq ▸ dvd_mul_right Q_good g))
  have hcop_good_g : IsCoprime Q_good g := by
    classical
    by_contra hnot
    set d := EuclideanDomain.gcd Q_good g
    have hd_not_unit : ¬ IsUnit d := by
      intro hu
      obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hu
      have hab := EuclideanDomain.gcd_eq_gcd_ab Q_good g
      apply hnot
      refine ⟨EuclideanDomain.gcdA Q_good g * u, EuclideanDomain.gcdB Q_good g * u, ?_⟩
      linear_combination u * hab.symm + hu
    have hd2 : d * d ∣ Q_sqf := by
      rw [← hQsqf_eq]
      exact mul_dvd_mul (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
    exact hd_not_unit (hQsqf_sqf d hd2)
  have hcop_good_pow : IsCoprime Q_good Q_pow := by
    rw [← hQsqf_eq] at hcop_sp
    exact hcop_sp.of_mul_left_left
  have hcop_good_bad : IsCoprime Q_good Q_bad := by
    rw [hQbad_eq]
    exact hcop_good_pow.mul_right hcop_good_g
  exact ⟨hQgood_bad, hQgood_mon, hQbad_mon, hQgood_sqf, hcop_good_g, hcop_good_bad⟩

set_option maxHeartbeats 4000000 in
/-- Abstract coprimality & prime-power divisibility for `(Q_good, Q_bad)`. -/
private lemma Q_good_bad_coprime_aux {F : Type*} [Field F] [PerfectField F] [CharP F 2]
    {r M Q_u Q_u_mon Q_sqf Q_pow M_pow_u g Q_good Q_bad : F[X]}
    (hM : M.Monic) (hcop : IsCoprime r M)
    (hQu_def : Q_u = evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r))
    (hQu : Q_u ≠ 0)
    (hQum_def : Q_u_mon = C Q_u.leadingCoeff⁻¹ * Q_u)
    (hMpowu_def : M_pow_u = evenPart ((powPart M) ^ 2))
    (hQgood_bad : Q_good * Q_bad = Q_u_mon)
    (hQsqf_eq : Q_good * g = Q_sqf)
    (hQbad_eq : Q_bad = Q_pow * g)
    (hQum_sp : Q_sqf * Q_pow = Q_u_mon)
    (hcop_good_g : IsCoprime Q_good g)
    (hg_zero : ∀ β : AlgebraicClosure F,
      Q_sqf.eval₂ (algebraMap F (AlgebraicClosure F)) β = 0 →
      M_pow_u.eval₂ (algebraMap F (AlgebraicClosure F)) β = 0 →
      g.eval₂ (algebraMap F (AlgebraicClosure F)) β = 0) :
    IsCoprime (Q_good.comp (X ^ 2)) M ∧
      IsCoprime (sqfPart M) (Q_bad.comp (X ^ 2)) ∧
      (∀ P ∈ primes F, P ∣ powPart M → P ^ 2 ∣ Q_bad.comp (X ^ 2)) := by
  classical
  have hcQ : Q_u.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQu
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  have : CharP L 2 := charP_two_of_algebra' F
  have hQT2_eq : M * Polynomial.derivative r + Polynomial.derivative M * r = Q_u.comp (X ^ 2) := by
    rw [hQu_def]; exact Q_T2_eq_evenPart_comp_X_sq r M
  have hQu_of_Qum : ∀ β : L, Q_u_mon.eval₂ ι β = 0 → Q_u.eval₂ ι β = 0 := by
    intro β h1
    rw [hQum_def, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h1
    exact (mul_eq_zero.mp h1).resolve_left ((map_ne_zero ι).mpr (inv_ne_zero hcQ))
  have hMpowu_of_Mpow : ∀ γ : L, (powPart M).eval₂ ι γ = 0 → M_pow_u.eval₂ ι (γ ^ 2) = 0 := by
    intro γ h0
    have hsq := sq_eq_evenPart_comp_X_sq (powPart M)
    have hev := congrArg (Polynomial.eval₂ ι γ) hsq
    simp only [Polynomial.eval₂_pow, h0, zero_pow (by decide : 2 ≠ 0),
      Polynomial.eval₂_comp, Polynomial.eval₂_X] at hev
    rw [hMpowu_def]
    exact hev.symm
  -- (1) `IsCoprime (Q_good.comp (X ^ 2)) M`.
  have hcop_good_M : IsCoprime (Q_good.comp (X ^ 2)) M := by
    rw [isCoprime_iff_map (L := L)]
    have hM_splits : M.map ι = ((M.map ι).roots.map (fun γ ↦ X - C γ)).prod :=
      (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hM.map ι)
        (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _)).symm).symm
    rw [hM_splits]
    refine isCoprime_multiset_prod_right fun q hq ↦ ?_
    obtain ⟨γ, hγ_mem, rfl⟩ := Multiset.mem_map.mp hq
    rw [isCoprime_X_sub_C_iff_eval_ne_zero]
    intro hQg_eval
    have hMγ : M.eval₂ ι γ = 0 := by
      rw [← Polynomial.eval_map]; exact (Polynomial.mem_roots (hM.map ι).ne_zero).mp hγ_mem
    have hQg_sq : Q_good.eval₂ ι (γ ^ 2) = 0 := by
      simpa [Polynomial.eval_map, Polynomial.eval₂_comp] using hQg_eval
    have hQsqf_sq : Q_sqf.eval₂ ι (γ ^ 2) = 0 := by
      rw [← hQsqf_eq, Polynomial.eval₂_mul, hQg_sq, zero_mul]
    have hQu_sq : Q_u.eval₂ ι (γ ^ 2) = 0 :=
      hQu_of_Qum _ (by rw [← hQgood_bad, Polynomial.eval₂_mul, hQg_sq, zero_mul])
    have hQT2γ : (M * Polynomial.derivative r + Polynomial.derivative M * r).eval₂ ι γ = 0 := by
      rw [hQT2_eq, Polynomial.eval₂_comp]; simpa using hQu_sq
    have hMpowγ : (powPart M).eval₂ ι γ = 0 := eval_powPart_eq_zero_of_M_QT2 hM hcop hMγ hQT2γ
    obtain ⟨a, b, hab⟩ := hcop_good_g
    have hg0 : g.eval₂ ι (γ ^ 2) = 0 := hg_zero (γ ^ 2) hQsqf_sq (hMpowu_of_Mpow γ hMpowγ)
    have hev := congrArg (Polynomial.eval₂ ι (γ ^ 2)) hab
    simp [hQg_sq, hg0] at hev
  -- (2) `IsCoprime (sqfPart M) (Q_bad.comp (X ^ 2))`.
  have hcop_sqfM_bad : IsCoprime (sqfPart M) (Q_bad.comp (X ^ 2)) := by
    rw [isCoprime_iff_map (L := L)]
    have hsplit_sqf := monic_squarefree_splits_finset (L := L) (sqfPart_monic M) (sqfPart_squarefree M)
    rw [hsplit_sqf.1, isCoprime_comm, IsCoprime.prod_right_iff]
    intro γ hγ
    rw [isCoprime_X_sub_C_iff_eval_ne_zero]
    intro hQb_eval
    have hsqfγ : (sqfPart M).eval₂ ι γ = 0 := by
      rw [← Polynomial.eval_map, hsplit_sqf.1, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hγ (by simp)
    have hMγ : M.eval₂ ι γ = 0 := by
      rw [← sqfPart_mul_powPart hM, Polynomial.eval₂_mul, hsqfγ, zero_mul]
    have hQb_sq : Q_bad.eval₂ ι (γ ^ 2) = 0 := by
      simpa [Polynomial.eval_map, Polynomial.eval₂_comp] using hQb_eval
    have hQu_sq : Q_u.eval₂ ι (γ ^ 2) = 0 :=
      hQu_of_Qum _ (by rw [← hQgood_bad, Polynomial.eval₂_mul, hQb_sq, mul_zero])
    have hQT2γ : (M * Polynomial.derivative r + Polynomial.derivative M * r).eval₂ ι γ = 0 := by
      rw [hQT2_eq, Polynomial.eval₂_comp]; simpa using hQu_sq
    have hMpowγ : (powPart M).eval₂ ι γ = 0 := eval_powPart_eq_zero_of_M_QT2 hM hcop hMγ hQT2γ
    obtain ⟨a, b, hab⟩ := isCoprime_sqfPart_powPart M
    have hev := congrArg (Polynomial.eval₂ ι γ) hab
    simp [hsqfγ, hMpowγ] at hev
  -- (3) For every `P ∈ primes F` with `P ∣ powPart M`, `P ^ 2 ∣ Q_bad.comp (X ^ 2)`.
  have hP2_dvd : ∀ P ∈ primes F, P ∣ powPart M → P ^ 2 ∣ Q_bad.comp (X ^ 2) := by
    intro P hP hPM
    apply dvd_of_map_dvd' (L := L)
    have hsplitP := monic_squarefree_splits_finset (L := L) hP.1 hP.2.squarefree
    rw [Polynomial.map_pow, hsplitP.1, ← Finset.prod_pow]
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro γ₁ _ γ₂ _ hne
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))).pow_left.pow_right
    · intro γ hγ
      have hPγ : P.eval₂ ι γ = 0 := by
        rw [← Polynomial.eval_map, hsplitP.1, Polynomial.eval_prod]
        exact Finset.prod_eq_zero hγ (by simp)
      have hP2_dvd_M : P ^ 2 ∣ M :=
        ((powPart_isPowerful M).2 P hP hPM).trans ⟨sqfPart M, by rw [mul_comm, sqfPart_mul_powPart hM]⟩
      have hMγ : M.eval₂ ι γ = 0 := by
        obtain ⟨q, hq⟩ := hP2_dvd_M
        rw [hq, Polynomial.eval₂_mul, Polynomial.eval₂_pow, hPγ]
        simp
      have hMdγ : (Polynomial.derivative M).eval₂ ι γ = 0 := by
        obtain ⟨q, hq⟩ := hP2_dvd_M
        have hC2 : (C (2 : F) : F[X]) = 0 := by rw [CharTwo.two_eq_zero, map_zero]
        rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow]
        simp [Polynomial.eval₂_pow, hPγ, hC2]
      have hQT2γ : (M * Polynomial.derivative r + Polynomial.derivative M * r).eval₂ ι γ = 0 := by
        simp [hMγ, hMdγ]
      have hQu_sq : Q_u.eval₂ ι (γ ^ 2) = 0 := by
        rw [hQT2_eq, Polynomial.eval₂_comp] at hQT2γ
        simpa using hQT2γ
      have hQum_sq : Q_u_mon.eval₂ ι (γ ^ 2) = 0 := by rw [hQum_def]; simp [hQu_sq]
      have hMpowγ : (powPart M).eval₂ ι γ = 0 := by obtain ⟨q, hq⟩ := hPM; rw [hq]; simp [hPγ]
      have hQbad_sq : Q_bad.eval₂ ι (γ ^ 2) = 0 := by
        rw [← hQum_sp, Polynomial.eval₂_mul] at hQum_sq
        rcases mul_eq_zero.mp hQum_sq with hsqf0 | hpow0
        · rw [hQbad_eq, Polynomial.eval₂_mul,
            hg_zero (γ ^ 2) hsqf0 (hMpowu_of_Mpow γ hMpowγ), mul_zero]
        · rw [hQbad_eq, Polynomial.eval₂_mul, hpow0, zero_mul]
      obtain ⟨q, hq⟩ := (Polynomial.dvd_iff_isRoot (p := Q_bad.map ι) (a := γ ^ 2)).mpr
        (by rw [Polynomial.IsRoot, Polynomial.eval_map]; exact hQbad_sq)
      refine ⟨q.comp (X ^ 2), ?_⟩
      rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, hq, Polynomial.mul_comp,
        Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, CharTwo.sub_eq_add,
        CharTwo.sub_eq_add, CharTwo.add_sq, map_pow]
  exact ⟨hcop_good_M, hcop_sqfM_bad, hP2_dvd⟩

open Classical in
set_option maxHeartbeats 4000000 in
/-- Structural properties of the `(Q_good, Q_bad)` splitting of `Q_u = evenPart Q_T2`
over a perfect field of characteristic 2, including **`isCoprime_Q_good_M`**! -/
theorem isCoprime_Q_good_M_props {F : Type*} [Field F] [PerfectField F] [CharP F 2]
    {r M : F[X]} (hM : M.Monic) (hcop : IsCoprime r M)
    (hQu : evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r) ≠ 0) :
    let Q_T2 := M * Polynomial.derivative r + Polynomial.derivative M * r
    let Q_u := evenPart Q_T2
    let Q_u_mon := C Q_u.leadingCoeff⁻¹ * Q_u
    let M_pow_T := powPart M
    let M_pow_u := evenPart (M_pow_T ^ 2)
    let Q_sqf := sqfPart Q_u_mon
    let Q_pow := powPart Q_u_mon
    let g := normalize (EuclideanDomain.gcd Q_sqf M_pow_u)
    let Q_bad := Q_pow * g
    let Q_good := Q_sqf / g
    Q_good * Q_bad = Q_u_mon ∧
      Q_good.Monic ∧ Q_bad.Monic ∧ Squarefree Q_good ∧
      IsCoprime Q_good Q_bad ∧
      IsCoprime (Q_good.comp (X ^ 2)) M ∧
      IsCoprime (sqfPart M) (Q_bad.comp (X ^ 2)) ∧
      (∀ P ∈ primes F, P ∣ M_pow_T → P ^ 2 ∣ Q_bad.comp (X ^ 2)) := by
  intro Q_T2 Q_u Q_u_mon M_pow_T M_pow_u Q_sqf Q_pow g Q_bad Q_good
  have hQum_mon : Q_u_mon.Monic := by
    rw [show Q_u_mon = C Q_u.leadingCoeff⁻¹ * Q_u from rfl, mul_comm]
    exact Polynomial.monic_mul_leadingCoeff_inv hQu
  have hgcd_ne : EuclideanDomain.gcd Q_sqf M_pow_u ≠ 0 := fun h0 ↦
    (sqfPart_monic Q_u_mon).ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  have hg_mon : g.Monic := Polynomial.monic_normalize hgcd_ne
  have hg_dvd : g ∣ Q_sqf := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
  have hQsqf_eq : Q_good * g = Q_sqf := by
    rw [mul_comm]; exact EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd
  have hfac := Q_good_bad_factor_aux (sqfPart_mul_powPart hQum_mon) (sqfPart_monic Q_u_mon)
    (powPart_monic Q_u_mon) hg_mon (sqfPart_squarefree Q_u_mon)
    (isCoprime_sqfPart_powPart Q_u_mon) hQsqf_eq rfl
  have hg_zero : ∀ β : AlgebraicClosure F,
      Q_sqf.eval₂ (algebraMap F (AlgebraicClosure F)) β = 0 →
      M_pow_u.eval₂ (algebraMap F (AlgebraicClosure F)) β = 0 →
      g.eval₂ (algebraMap F (AlgebraicClosure F)) β = 0 := by
    intro β h1 h2
    obtain ⟨u, hu⟩ := (normalize_associated (EuclideanDomain.gcd Q_sqf M_pow_u)).symm
    have hab := EuclideanDomain.gcd_eq_gcd_ab Q_sqf M_pow_u
    have hg_eq : g = (Q_sqf * EuclideanDomain.gcdA Q_sqf M_pow_u +
        M_pow_u * EuclideanDomain.gcdB Q_sqf M_pow_u) * (u : F[X]) := by
      rw [← hab]
      exact hu.symm
    rw [hg_eq]; simp [h1, h2]
  have hcop3 := Q_good_bad_coprime_aux hM hcop rfl hQu rfl rfl hfac.1 hQsqf_eq rfl
    (sqfPart_mul_powPart hQum_mon) hfac.2.2.2.2.1 hg_zero
  exact ⟨hfac.1, hfac.2.1, hfac.2.2.1, hfac.2.2.2.1, hfac.2.2.2.2.2,
    hcop3.1, hcop3.2.1, hcop3.2.2⟩

open Classical in
set_option maxHeartbeats 4000000 in
/-- **`isCoprime_Q_good_M`**: `Q_good(X^2)` is coprime to `M`. -/
theorem isCoprime_Q_good_M {F : Type*} [Field F] [PerfectField F] [CharP F 2]
    {r M : F[X]} (hM : M.Monic) (hcop : IsCoprime r M)
    (hQu : evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r) ≠ 0) :
    let Q_T2 := M * Polynomial.derivative r + Polynomial.derivative M * r
    let Q_u := evenPart Q_T2
    let Q_u_mon := C Q_u.leadingCoeff⁻¹ * Q_u
    let M_pow_u := evenPart ((powPart M) ^ 2)
    let Q_sqf := sqfPart Q_u_mon
    let g := normalize (EuclideanDomain.gcd Q_sqf M_pow_u)
    IsCoprime ((Q_sqf / g).comp (X ^ 2)) M :=
  (isCoprime_Q_good_M_props hM hcop hQu).2.2.2.2.2.1

set_option maxHeartbeats 4000000 in
/-- Universal Hasse-derivative divisibility: `P ^ (m - j) ∣ hasseDeriv j (P ^ m)`. -/
lemma pow_sub_dvd_hasseDeriv_pow {R : Type*} [CommRing R] (P : R[X]) :
    ∀ m j : ℕ, P ^ (m - j) ∣ Polynomial.hasseDeriv j (P ^ m) := by
  intro m
  induction m with
  | zero =>
    intro j
    simp
  | succ m ih =>
    intro j
    rw [pow_succ', Polynomial.hasseDeriv_mul]
    refine Finset.dvd_sum fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rcases p with ⟨a, b⟩
    dsimp only at hp ⊢
    rcases a with _ | a
    · simp only [Polynomial.hasseDeriv_zero, LinearMap.id_apply]
      have hsub : m + 1 - j ≤ 1 + (m - b) := by omega
      have h1 : P ^ (1 + (m - b)) ∣ P * Polynomial.hasseDeriv b (P ^ m) := by
        rw [pow_add, pow_one]
        exact mul_dvd_mul_left P (ih b)
      exact (pow_dvd_pow P hsub).trans h1
    · have hsub : m + 1 - j ≤ m - b := by omega
      exact ((pow_dvd_pow P hsub).trans (ih b)).trans (dvd_mul_left _ _)

set_option maxHeartbeats 4000000 in
/-- If `P ^ m ∣ G`, then `P ^ (m - j) ∣ hasseDeriv j G`. -/
lemma pow_sub_dvd_hasseDeriv_of_pow_dvd {R : Type*} [CommRing R] {P G : R[X]} {m : ℕ}
    (h : P ^ m ∣ G) (j : ℕ) : P ^ (m - j) ∣ Polynomial.hasseDeriv j G := by
  obtain ⟨H, rfl⟩ := h
  rw [Polynomial.hasseDeriv_mul]
  refine Finset.dvd_sum fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  have hle : m - j ≤ m - p.1 := by omega
  exact ((pow_dvd_pow P hle).trans (pow_sub_dvd_hasseDeriv_pow P m p.1)).trans (dvd_mul_right _ _)

set_option maxHeartbeats 4000000 in
/-- Exact Hasse-derivative identities for `f * M ^ 3` in characteristic 2. -/
lemma hasseDeriv_one_mul_cube {F : Type*} [Field F] [CharP F 2] (f M : F[X]) :
    Polynomial.hasseDeriv 1 (f * M ^ 3) =
      M ^ 2 * (M * Polynomial.derivative f + Polynomial.derivative M * f) := by
  have hC3 : (C (3 : F) : F[X]) = 1 := by
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    have h3F : (3 : F) = 1 := by linear_combination h2
    rw [h3F, map_one]
  rw [Polynomial.hasseDeriv_one, Polynomial.derivative_mul, Polynomial.derivative_pow]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, hC3, one_mul]
  ring

set_option maxHeartbeats 4000000 in
lemma hasseDeriv_two_mul_cube {F : Type*} [Field F] [CharP F 2] (f M : F[X]) :
    Polynomial.hasseDeriv 2 (f * M ^ 3) =
      M ^ 2 * W2 f M + M * Polynomial.derivative M *
        (M * Polynomial.derivative f + Polynomial.derivative M * f) := by
  have h2P : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  have hC2 : (C (2 : F) : F[X]) = 0 := by rw [CharTwo.two_eq_zero, map_zero]
  have hC3 : (C (3 : F) : F[X]) = 1 := by
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    have h3F : (3 : F) = 1 := by linear_combination h2
    rw [h3F, map_one]
  have hM2_1 : Polynomial.hasseDeriv 1 (M ^ 2) = 0 := by
    rw [Polynomial.hasseDeriv_one, Polynomial.derivative_pow]
    simp [hC2]
  have hM2_2 : Polynomial.hasseDeriv 2 (M ^ 2) = (Polynomial.derivative M) ^ 2 := by
    rw [sq, hasseDeriv_mul_two, Polynomial.hasseDeriv_one]
    linear_combination (M * Polynomial.hasseDeriv 2 M) * h2P
  have hM3_1 : Polynomial.hasseDeriv 1 (M ^ 3) = M ^ 2 * Polynomial.derivative M := by
    rw [Polynomial.hasseDeriv_one, Polynomial.derivative_pow]
    simp [hC3]
  have hM3_2 : Polynomial.hasseDeriv 2 (M ^ 3) =
      M * (Polynomial.derivative M) ^ 2 + M ^ 2 * Polynomial.hasseDeriv 2 M := by
    rw [show M ^ 3 = M * M ^ 2 by ring, hasseDeriv_mul_two, hM2_1, hM2_2, mul_zero, add_zero]
    ring
  rw [hasseDeriv_mul_two, hM3_1, hM3_2, Polynomial.hasseDeriv_one, W2]
  ring

set_option maxHeartbeats 4000000 in
lemma hasseDeriv_three_mul_cube {F : Type*} [Field F] [CharP F 2] (f M : F[X]) :
    let Q := M * Polynomial.derivative f + Polynomial.derivative M * f
    Polynomial.hasseDeriv 3 (f * M ^ 3) =
      M ^ 2 * Polynomial.hasseDeriv 2 Q + (Polynomial.derivative M) ^ 2 * Q := by
  have h2P : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  have hC2 : (C (2 : F) : F[X]) = 0 := by rw [CharTwo.two_eq_zero, map_zero]
  have hcomp : Polynomial.hasseDeriv 2 (Polynomial.hasseDeriv 1 (f * M ^ 3)) =
      Polynomial.hasseDeriv 3 (f * M ^ 3) := by
    rw [hasseDeriv_comp_apply 2 1]
    have h3 : ((Nat.choose 3 2 : ℕ) : F) = 1 := by
      rw [show Nat.choose 3 2 = 3 by decide]
      have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
      change ((2 + 1 : ℕ) : F) = 1
      rw [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, h2, zero_add]
    rw [h3, map_one, one_mul]
  have hM2_1 : Polynomial.hasseDeriv 1 (M ^ 2) = 0 := by
    rw [Polynomial.hasseDeriv_one, Polynomial.derivative_pow]
    simp [hC2]
  have hM2_2 : Polynomial.hasseDeriv 2 (M ^ 2) = (Polynomial.derivative M) ^ 2 := by
    rw [sq, hasseDeriv_mul_two, Polynomial.hasseDeriv_one]
    linear_combination (M * Polynomial.hasseDeriv 2 M) * h2P
  rw [← hcomp, hasseDeriv_one_mul_cube, hasseDeriv_mul_two, hM2_1, hM2_2, zero_mul, add_zero]

set_option maxHeartbeats 4000000 in
/-- For `k = 1, 2, 3`, `hasseDeriv k ((r + M * fourPowComp w) * M ^ 3) = hasseDeriv k (r * M ^ 3)`. -/
lemma hasseDeriv_mul_cube_add_fourPowComp {F : Type*} [Field F] [CharP F 2]
    (r M w : F[X]) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    Polynomial.hasseDeriv k ((r + M * fourPowComp w) * M ^ 3) =
      Polynomial.hasseDeriv k (r * M ^ 3) := by
  have heq : (r + M * fourPowComp w) * M ^ 3 = r * M ^ 3 + M ^ 4 * fourPowComp w := by ring
  rw [heq, map_add]
  have hzero : Polynomial.hasseDeriv k (M ^ 4 * fourPowComp w) = 0 := by
    rw [Polynomial.hasseDeriv_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rcases p with ⟨a, b⟩
    dsimp only at hp ⊢
    by_cases ha : a = 0
    · subst ha
      have hb : b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases hb with rfl | rfl | rfl
      · rw [hasseDeriv_one_fourPowComp, mul_zero]
      · rw [hasseDeriv_two_fourPowComp, mul_zero]
      · rw [hasseDeriv_three_fourPowComp, mul_zero]
    · have ha' : a = 1 ∨ a = 2 ∨ a = 3 := by omega
      rw [hasseDeriv_pow_four_eq_zero M ha', zero_mul]
  rw [hzero, add_zero]

/-- The characteristic-2 logarithmic power-sum invariant
`hasseP3 P a = e₁³ + e₁ e₂ + e₃` where `e_k = (hasseDeriv k P)(a) / P(a)`.
It is additive under multiplication (`hasseP3 (P * Q) a = hasseP3 P a + hasseP3 Q a`),
vanishes on squares, and equals `∑_r (a + r)⁻³` on a split polynomial. -/
noncomputable def hasseP3 {L : Type*} [Field L] (P : L[X]) (a : L) : L :=
  ((Polynomial.hasseDeriv 1 P).eval a / P.eval a) ^ 3 +
    ((Polynomial.hasseDeriv 1 P).eval a / P.eval a) *
      ((Polynomial.hasseDeriv 2 P).eval a / P.eval a) +
    (Polynomial.hasseDeriv 3 P).eval a / P.eval a

set_option maxHeartbeats 4000000 in
lemma hasseP3_one {L : Type*} [Field L] (a : L) : hasseP3 (1 : L[X]) a = 0 := by
  unfold hasseP3
  have h2 : Polynomial.hasseDeriv 2 (1 : L[X]) = 0 := hasseDeriv_eq_zero_of_natDegree_lt (by simp)
  have h3 : Polynomial.hasseDeriv 3 (1 : L[X]) = 0 := hasseDeriv_eq_zero_of_natDegree_lt (by simp)
  simp [Polynomial.hasseDeriv_one, h2, h3]

set_option maxHeartbeats 4000000 in
lemma hasseP3_X_sub_C {L : Type*} [Field L] [CharP L 2] (r a : L) :
    hasseP3 (X - C r) a = (a + r)⁻¹ ^ 3 := by
  unfold hasseP3
  have h1 : Polynomial.hasseDeriv 1 (X - C r : L[X]) = 1 := by
    rw [Polynomial.hasseDeriv_one]; simp
  have h2 : Polynomial.hasseDeriv 2 (X - C r : L[X]) = 0 :=
    hasseDeriv_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_X_sub_C]; decide)
  have h3 : Polynomial.hasseDeriv 3 (X - C r : L[X]) = 0 :=
    hasseDeriv_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_X_sub_C]; decide)
  rw [h1, h2, h3]
  simp [CharTwo.sub_eq_add]

set_option maxHeartbeats 4000000 in
lemma hasseP3_mul {L : Type*} [Field L] [CharP L 2] {P Q : L[X]} {a : L}
    (hP : P.eval a ≠ 0) (hQ : Q.eval a ≠ 0) :
    hasseP3 (P * Q) a = hasseP3 P a + hasseP3 Q a := by
  have h2L : (2 : L) = 0 := CharTwo.two_eq_zero
  have h1 : Polynomial.hasseDeriv 1 (P * Q) =
      P * Polynomial.hasseDeriv 1 Q + Polynomial.hasseDeriv 1 P * Q := by
    rw [Polynomial.hasseDeriv_one, Polynomial.derivative_mul]; ring
  have h2 := hasseDeriv_mul_two P Q
  have h3 := hasseDeriv_mul_three P Q
  unfold hasseP3
  rw [h1, h2, h3]
  simp only [Polynomial.eval_add, Polynomial.eval_mul]
  set p0 := P.eval a
  set p1 := (Polynomial.hasseDeriv 1 P).eval a
  set p2 := (Polynomial.hasseDeriv 2 P).eval a
  set p3 := (Polynomial.hasseDeriv 3 P).eval a
  set q0 := Q.eval a
  set q1 := (Polynomial.hasseDeriv 1 Q).eval a
  set q2 := (Polynomial.hasseDeriv 2 Q).eval a
  set q3 := (Polynomial.hasseDeriv 3 Q).eval a
  field_simp [hP, hQ]
  linear_combination
    (2 * p0 * p1 ^ 2 * q0 ^ 2 * q1 + 2 * p0 ^ 2 * p1 * q0 * q1 ^ 2 +
      p0 ^ 2 * p1 * q0 ^ 2 * q2 + p0 ^ 2 * p2 * q0 ^ 2 * q1) * h2L

set_option maxHeartbeats 4000000 in
lemma hasseP3_sq {L : Type*} [Field L] [CharP L 2] {P : L[X]} {a : L} (hP : P.eval a ≠ 0) :
    hasseP3 (P ^ 2) a = 0 := by
  rw [sq, hasseP3_mul hP hP, CharTwo.add_self_eq_zero]

set_option maxHeartbeats 4000000 in
lemma hasseP3_cube {L : Type*} [Field L] [CharP L 2] {P : L[X]} {a : L} (hP : P.eval a ≠ 0) :
    hasseP3 (P ^ 3) a = hasseP3 P a := by
  have hP2 : (P ^ 2).eval a ≠ 0 := by simpa [Polynomial.eval_pow] using pow_ne_zero 2 hP
  rw [show P ^ 3 = P * P ^ 2 by ring, hasseP3_mul hP hP2, hasseP3_sq hP, add_zero]

set_option maxHeartbeats 4000000 in
lemma hasseP3_prod_X_sub_C {ι L : Type*} [Field L] [CharP L 2] (s : Finset ι)
    (r : ι → L) {a : L} (hne : ∀ i ∈ s, a ≠ r i) :
    hasseP3 (∏ i ∈ s, (X - C (r i))) a = ∑ i ∈ s, (a + r i)⁻¹ ^ 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasseP3_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have h1 : (X - C (r i)).eval a ≠ 0 := by
      simp [sub_ne_zero.mpr (hne i (Finset.mem_insert_self i s))]
    have h2 : (∏ j ∈ s, (X - C (r j))).eval a ≠ 0 := by
      rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro j hj
      simp [sub_ne_zero.mpr (hne j (Finset.mem_insert_of_mem hj))]
    rw [hasseP3_mul h1 h2, hasseP3_X_sub_C, ih (fun j hj ↦ hne j (Finset.mem_insert_of_mem hj))]

set_option maxHeartbeats 4000000 in
lemma hasseP3_eq_of_X_sub_C_pow_four_dvd {L : Type*} [Field L] {P Q : L[X]} {a : L}
    (hdvd : (X - C a) ^ 4 ∣ P - Q) :
    P.eval a = Q.eval a ∧ hasseP3 P a = hasseP3 Q a := by
  have hX4 : X ^ 4 ∣ Polynomial.taylor a P - Polynomial.taylor a Q := by
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨Polynomial.taylor a q, ?_⟩
    have ht := congrArg (Polynomial.taylor a) hq
    rw [map_sub, Polynomial.taylor_mul, taylor_pow, taylor_X_sub_C] at ht
    exact ht
  have hk : ∀ k < 4, (Polynomial.hasseDeriv k P).eval a = (Polynomial.hasseDeriv k Q).eval a := by
    intro k hk
    obtain ⟨q, hq⟩ := hX4
    have h0 : (Polynomial.taylor a P - Polynomial.taylor a Q).coeff k = 0 := by
      rw [hq, Polynomial.coeff_X_pow_mul']
      simp [show ¬ 4 ≤ k by omega]
    rw [Polynomial.coeff_sub, Polynomial.taylor_coeff, Polynomial.taylor_coeff, sub_eq_zero] at h0
    exact h0
  have h0 : P.eval a = Q.eval a := by
    simpa [Polynomial.hasseDeriv_zero] using hk 0 (by decide)
  refine ⟨h0, ?_⟩
  unfold hasseP3
  rw [h0, hk 1 (by decide), hk 2 (by decide), hk 3 (by decide)]

set_option maxHeartbeats 4000000 in
/-- For `Ft = (X - C α) * H` with `H(α) ≠ 0`,
`(X^3 * (N₂^3 + N₁ N₂ N₃ + N₁^2 N₄))(α) / N₁(α)^3 = α^3 * hasseP3 H α`. -/
lemma eval_N_div_N1_cube_at_simple_root {L : Type*} [Field L] {H : L[X]} {α : L}
    (hH : H.eval α ≠ 0) :
    let Ft := (X - C α) * H
    let N1 := Polynomial.hasseDeriv 1 Ft
    let N2 := Polynomial.hasseDeriv 2 Ft
    let N3 := Polynomial.hasseDeriv 3 Ft
    let N4 := Polynomial.hasseDeriv 4 Ft
    (X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * N4)).eval α / (N1.eval α) ^ 3 =
      α ^ 3 * hasseP3 H α := by
  set Ft := (X - C α) * H
  have hsucc : ∀ k : ℕ, (Polynomial.hasseDeriv (k + 1) Ft).eval α = (Polynomial.hasseDeriv k H).eval α := by
    intro k
    rw [← Polynomial.taylor_coeff, show Ft = (X - C α) * H from rfl, Polynomial.taylor_mul,
      taylor_X_sub_C, Polynomial.coeff_X_mul, Polynomial.taylor_coeff]
  have h1 : (Polynomial.hasseDeriv 1 Ft).eval α = H.eval α := by
    simpa [Polynomial.hasseDeriv_zero] using hsucc 0
  have h2 : (Polynomial.hasseDeriv 2 Ft).eval α = (Polynomial.hasseDeriv 1 H).eval α := hsucc 1
  have h3 : (Polynomial.hasseDeriv 3 Ft).eval α = (Polynomial.hasseDeriv 2 H).eval α := hsucc 2
  have h4 : (Polynomial.hasseDeriv 4 Ft).eval α = (Polynomial.hasseDeriv 3 H).eval α := hsucc 3
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    h1, h2, h3, h4, hasseP3]
  field_simp [hH]

set_option maxHeartbeats 4000000 in
private lemma coeff_mul_4 {L : Type*} [Semiring L] (p q : L[X]) :
    (p * q).coeff 4 =
      p.coeff 0 * q.coeff 4 + p.coeff 1 * q.coeff 3 + p.coeff 2 * q.coeff 2 +
        p.coeff 3 * q.coeff 1 + p.coeff 4 * q.coeff 0 := by
  simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, add_assoc]

set_option maxHeartbeats 4000000 in
private lemma coeff_mul_5 {L : Type*} [Semiring L] (p q : L[X]) :
    (p * q).coeff 5 =
      p.coeff 0 * q.coeff 5 + p.coeff 1 * q.coeff 4 + p.coeff 2 * q.coeff 3 +
        p.coeff 3 * q.coeff 2 + p.coeff 4 * q.coeff 1 + p.coeff 5 * q.coeff 0 := by
  simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, add_assoc]

set_option maxHeartbeats 4000000 in
private lemma coeff_mul_6 {L : Type*} [Semiring L] (p q : L[X]) :
    (p * q).coeff 6 =
      p.coeff 0 * q.coeff 6 + p.coeff 1 * q.coeff 5 + p.coeff 2 * q.coeff 4 +
        p.coeff 3 * q.coeff 3 + p.coeff 4 * q.coeff 2 + p.coeff 5 * q.coeff 1 +
        p.coeff 6 * q.coeff 0 := by
  simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, add_assoc]

set_option maxHeartbeats 4000000 in
/-- **Exact Local Pole-Order-7 Taylor Law at a Simple Root `γ` of `M` in Char 2**:
For `F̃ = (X - C γ)^3 * H` (`H(γ) ≠ 0`) and `N₁ = (X - C γ)^2 * K`, if
`(X - C γ)^7 ∣ H * K^2 * U - X^3 * (N₂^3 + N₁ N₂ N₃ + N₁^2 N₄)`, then
`resInfty U ((X - C γ)^7) = γ^3 * hasseP3 H γ + (γ * e₁)^2 + γ * e₁`,
where `e₁ = (hasseDeriv 1 H)(γ) / H(γ)`. -/
theorem resInfty_local_pole_order_7 {L : Type*} [Field L] [CharP L 2]
    {H K U : L[X]} {γ : L} (hH : H.eval γ ≠ 0)
    (hK : Polynomial.hasseDeriv 1 ((X - C γ) ^ 3 * H) = (X - C γ) ^ 2 * K)
    (hU : (X - C γ) ^ 7 ∣
      H * K ^ 2 * U - X ^ 3 *
        (Polynomial.hasseDeriv 2 ((X - C γ) ^ 3 * H) ^ 3 +
          Polynomial.hasseDeriv 1 ((X - C γ) ^ 3 * H) *
            Polynomial.hasseDeriv 2 ((X - C γ) ^ 3 * H) *
            Polynomial.hasseDeriv 3 ((X - C γ) ^ 3 * H) +
          Polynomial.hasseDeriv 1 ((X - C γ) ^ 3 * H) ^ 2 *
            Polynomial.hasseDeriv 4 ((X - C γ) ^ 3 * H))) :
    resInfty U ((X - C γ) ^ 7) =
      γ ^ 3 * hasseP3 H γ +
        ((γ * ((Polynomial.hasseDeriv 1 H).eval γ / H.eval γ)) ^ 2 +
          γ * ((Polynomial.hasseDeriv 1 H).eval γ / H.eval γ)) := by
  have h2L : (2 : L) = 0 := CharTwo.two_eq_zero
  set Ft : L[X] := (X - C γ) ^ 3 * H
  let Ht : L[X] := Polynomial.taylor γ H
  let Kt : L[X] := Polynomial.taylor γ K
  let Ut : L[X] := Polynomial.taylor γ U
  let N1t : L[X] := Polynomial.taylor γ (Polynomial.hasseDeriv 1 Ft)
  let N2t : L[X] := Polynomial.taylor γ (Polynomial.hasseDeriv 2 Ft)
  let N3t : L[X] := Polynomial.taylor γ (Polynomial.hasseDeriv 3 Ft)
  let N4t : L[X] := Polynomial.taylor γ (Polynomial.hasseDeriv 4 Ft)
  let M : L[X] := N2t ^ 3 + N1t * N2t * N3t + N1t ^ 2 * N4t
  let Nt : L[X] := (X + C γ) ^ 3 * M
  have hFt : Polynomial.taylor γ Ft = X ^ 3 * Ht := by
    rw [show Ft = (X - C γ) ^ 3 * H from rfl, Polynomial.taylor_mul, taylor_pow, taylor_X_sub_C]
  have hN1t_eq : N1t = X ^ 2 * Kt := by
    have ht := congrArg (Polynomial.taylor γ) hK
    rw [Polynomial.taylor_mul, taylor_pow, taylor_X_sub_C] at ht
    exact ht
  have hNjt : ∀ j m, (Polynomial.taylor γ (Polynomial.hasseDeriv j Ft)).coeff m =
      ((Nat.choose (m + j) j : ℕ) : L) * (X ^ 3 * Ht).coeff (m + j) := by
    intro j m
    rw [taylor_hasseDeriv, hFt, Polynomial.hasseDeriv_coeff]
  have hX3H : ∀ k, (X ^ 3 * Ht).coeff k = if 3 ≤ k then Ht.coeff (k - 3) else 0 := by
    intro k
    rw [Polynomial.coeff_X_pow_mul']
  let h0 : L := Ht.coeff 0
  let h1 : L := Ht.coeff 1
  let h2 : L := Ht.coeff 2
  let h3 : L := Ht.coeff 3
  let h4 : L := Ht.coeff 4
  have hh0 : h0 = H.eval γ := by
    rw [show h0 = Ht.coeff 0 from rfl, Polynomial.taylor_coeff, Polynomial.hasseDeriv_zero]; rfl
  have hh1 : h1 = (Polynomial.hasseDeriv 1 H).eval γ := Polynomial.taylor_coeff γ H 1
  have hh2 : h2 = (Polynomial.hasseDeriv 2 H).eval γ := Polynomial.taylor_coeff γ H 2
  have hh3 : h3 = (Polynomial.hasseDeriv 3 H).eval γ := Polynomial.taylor_coeff γ H 3
  -- Helper for evaluating `((Nat.choose n k : ℕ) : L)` in char 2.
  have hcast_even : ∀ n : ℕ, Even n → (n : L) = 0 := fun n ⟨m, hm⟩ ↦ by
    rw [hm, show m + m = 2 * m by omega, Nat.cast_mul, Nat.cast_ofNat, h2L, zero_mul]
  have hcast_odd : ∀ n : ℕ, Odd n → (n : L) = 1 := fun n ⟨m, hm⟩ ↦ by
    rw [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h2L, zero_mul, zero_add]
  -- Coefficients `0..6` of `N1t`.
  have hN1_0 : N1t.coeff 0 = 0 := by rw [hNjt 1 0, hX3H]; simp
  have hN1_1 : N1t.coeff 1 = 0 := by rw [hNjt 1 1, hX3H]; simp
  have hN1_2 : N1t.coeff 2 = h0 := by
    rw [hNjt 1 2, hX3H, hcast_odd _ (by decide)]; simp [h0]
  have hN1_3 : N1t.coeff 3 = 0 := by
    rw [hNjt 1 3, hcast_even _ (by decide), zero_mul]
  have hN1_4 : N1t.coeff 4 = h2 := by
    rw [hNjt 1 4, hX3H, hcast_odd _ (by decide)]; simp [h2]
  have hN1_5 : N1t.coeff 5 = 0 := by
    rw [hNjt 1 5, hcast_even _ (by decide), zero_mul]
  have hN1_6 : N1t.coeff 6 = h4 := by
    rw [hNjt 1 6, hX3H, hcast_odd _ (by decide)]; simp [h4]
  -- Coefficients `0..4` of `Kt` and `0..6` of `Kt ^ 2`.
  have hKt0 : Kt.coeff 0 = h0 := by
    have h := congrArg (fun p : L[X] ↦ p.coeff 2) hN1t_eq
    rw [hN1_2, Polynomial.coeff_X_pow_mul Kt 2 0] at h; exact h.symm
  have hKt1 : Kt.coeff 1 = 0 := by
    have h := congrArg (fun p : L[X] ↦ p.coeff 3) hN1t_eq
    rw [hN1_3, Polynomial.coeff_X_pow_mul Kt 2 1] at h; exact h.symm
  have hKt2 : Kt.coeff 2 = h2 := by
    have h := congrArg (fun p : L[X] ↦ p.coeff 4) hN1t_eq
    rw [hN1_4, Polynomial.coeff_X_pow_mul Kt 2 2] at h; exact h.symm
  have hKt3 : Kt.coeff 3 = 0 := by
    have h := congrArg (fun p : L[X] ↦ p.coeff 5) hN1t_eq
    rw [hN1_5, Polynomial.coeff_X_pow_mul Kt 2 3] at h; exact h.symm
  have hKt2_0 : (Kt ^ 2).coeff 0 = h0 ^ 2 := by rw [coeff_sq_char2]; simp [hKt0]
  have hKt2_1 : (Kt ^ 2).coeff 1 = 0 := by
    rw [coeff_sq_char2]
    have h : ¬ Even 1 := by decide
    simp [h]
  have hKt2_2 : (Kt ^ 2).coeff 2 = 0 := by
    rw [coeff_sq_char2]
    have h : Even 2 := by decide
    simp [h, hKt1]
  have hKt2_3 : (Kt ^ 2).coeff 3 = 0 := by
    rw [coeff_sq_char2]
    have h : ¬ Even 3 := by decide
    simp [h]
  have hKt2_4 : (Kt ^ 2).coeff 4 = h2 ^ 2 := by
    rw [coeff_sq_char2]
    have h : Even 4 := by decide
    simp [h, hKt2]
  have hKt2_5 : (Kt ^ 2).coeff 5 = 0 := by
    rw [coeff_sq_char2]
    have h : ¬ Even 5 := by decide
    simp [h]
  have hKt2_6 : (Kt ^ 2).coeff 6 = 0 := by
    rw [coeff_sq_char2]
    have h : Even 6 := by decide
    simp [h, hKt3]
  -- Coefficients `0..6` of `N2t`.
  have hN2_0 : N2t.coeff 0 = 0 := by rw [hNjt 2 0, hX3H]; simp
  have hN2_1 : N2t.coeff 1 = h0 := by
    rw [hNjt 2 1, hX3H, hcast_odd _ (by decide)]; simp [h0]
  have hN2_2 : N2t.coeff 2 = 0 := by rw [hNjt 2 2, hcast_even _ (by decide), zero_mul]
  have hN2_3 : N2t.coeff 3 = 0 := by rw [hNjt 2 3, hcast_even _ (by decide), zero_mul]
  have hN2_4 : N2t.coeff 4 = h3 := by
    rw [hNjt 2 4, hX3H, hcast_odd _ (by decide)]; simp [h3]
  have hN2_5 : N2t.coeff 5 = h4 := by
    rw [hNjt 2 5, hX3H, hcast_odd _ (by decide)]; simp [h4]
  have hN2_6 : N2t.coeff 6 = 0 := by rw [hNjt 2 6, hcast_even _ (by decide), zero_mul]
  -- Coefficients `0..6` of `N3t`.
  have hN3_0 : N3t.coeff 0 = h0 := by
    rw [hNjt 3 0, hX3H, hcast_odd _ (by decide)]; simp [h0]
  have hN3_1 : N3t.coeff 1 = 0 := by rw [hNjt 3 1, hcast_even _ (by decide), zero_mul]
  have hN3_2 : N3t.coeff 2 = 0 := by rw [hNjt 3 2, hcast_even _ (by decide), zero_mul]
  have hN3_3 : N3t.coeff 3 = 0 := by rw [hNjt 3 3, hcast_even _ (by decide), zero_mul]
  -- Coefficients `0..2` of `N4t`.
  have hN4_0 : N4t.coeff 0 = h1 := by
    rw [hNjt 4 0, hX3H, hcast_odd _ (by decide)]; simp [h1]
  have hN4_1 : N4t.coeff 1 = h2 := by
    rw [hNjt 4 1, hX3H, hcast_odd _ (by decide)]; simp [h2]
  have hN4_2 : N4t.coeff 2 = h3 := by
    rw [hNjt 4 2, hX3H, hcast_odd _ (by decide)]; simp [h3]
  -- Coefficients `0..6` of `N2t ^ 2`, `N2t ^ 3`, `N1t * N2t`, `N1t * N2t * N3t`, `N1t ^ 2`, `N1t ^ 2 * N4t`, and `M`.
  have hN2sq0 : (N2t ^ 2).coeff 0 = 0 := by rw [coeff_sq_char2]; simp [hN2_0]
  have hN2sq1 : (N2t ^ 2).coeff 1 = 0 := by
    rw [coeff_sq_char2]
    have h : ¬ Even 1 := by decide
    simp [h]
  have hN2sq2 : (N2t ^ 2).coeff 2 = h0 ^ 2 := by
    rw [coeff_sq_char2]
    have h : Even 2 := by decide
    simp [h, hN2_1]
  have hN2sq3 : (N2t ^ 2).coeff 3 = 0 := by
    rw [coeff_sq_char2]
    have h : ¬ Even 3 := by decide
    simp [h]
  have hN2sq4 : (N2t ^ 2).coeff 4 = 0 := by
    rw [coeff_sq_char2]
    have h : Even 4 := by decide
    simp [h, hN2_2]
  have hN2sq5 : (N2t ^ 2).coeff 5 = 0 := by
    rw [coeff_sq_char2]
    have h : ¬ Even 5 := by decide
    simp [h]
  have hN2sq6 : (N2t ^ 2).coeff 6 = 0 := by
    rw [coeff_sq_char2]
    have h : Even 6 := by decide
    simp [h, hN2_3]
  have hN23_eq : N2t ^ 3 = N2t ^ 2 * N2t := by ring
  have hN23_0 : (N2t ^ 3).coeff 0 = 0 := by rw [hN23_eq, coeff_mul_0, hN2sq0]; ring
  have hN23_1 : (N2t ^ 3).coeff 1 = 0 := by rw [hN23_eq, coeff_mul_1, hN2sq0, hN2sq1]; ring
  have hN23_2 : (N2t ^ 3).coeff 2 = 0 := by rw [hN23_eq, coeff_mul_2, hN2sq0, hN2sq1, hN2sq2, hN2_0]; ring
  have hN23_3 : (N2t ^ 3).coeff 3 = h0 ^ 3 := by
    rw [hN23_eq, coeff_mul_3, hN2sq0, hN2sq1, hN2sq2, hN2sq3, hN2_0, hN2_1]; ring
  have hN23_4 : (N2t ^ 3).coeff 4 = 0 := by
    rw [hN23_eq, coeff_mul_4, hN2sq0, hN2sq1, hN2sq2, hN2sq3, hN2sq4, hN2_0, hN2_1, hN2_2]; ring
  have hN23_5 : (N2t ^ 3).coeff 5 = 0 := by
    rw [hN23_eq, coeff_mul_5, hN2sq0, hN2sq1, hN2sq2, hN2sq3, hN2sq4, hN2sq5, hN2_0, hN2_1, hN2_2, hN2_3]; ring
  have hN23_6 : (N2t ^ 3).coeff 6 = h0 ^ 2 * h3 := by
    rw [hN23_eq, coeff_mul_6, hN2sq0, hN2sq1, hN2sq2, hN2sq3, hN2sq4, hN2sq5, hN2sq6,
      hN2_0, hN2_1, hN2_2, hN2_3, hN2_4]; ring
  have h12_0 : (N1t * N2t).coeff 0 = 0 := by rw [coeff_mul_0, hN1_0]; ring
  have h12_1 : (N1t * N2t).coeff 1 = 0 := by rw [coeff_mul_1, hN1_0, hN1_1]; ring
  have h12_2 : (N1t * N2t).coeff 2 = 0 := by rw [coeff_mul_2, hN1_0, hN1_1, hN1_2, hN2_0]; ring
  have h12_3 : (N1t * N2t).coeff 3 = h0 ^ 2 := by
    rw [coeff_mul_3, hN1_0, hN1_1, hN1_2, hN1_3, hN2_0, hN2_1]; ring
  have h12_4 : (N1t * N2t).coeff 4 = 0 := by
    rw [coeff_mul_4, hN1_0, hN1_1, hN1_2, hN1_3, hN1_4, hN2_0, hN2_1, hN2_2]; ring
  have h12_5 : (N1t * N2t).coeff 5 = h0 * h2 := by
    rw [coeff_mul_5, hN1_0, hN1_1, hN1_2, hN1_3, hN1_4, hN1_5, hN2_0, hN2_1, hN2_2, hN2_3]; ring
  have h12_6 : (N1t * N2t).coeff 6 = h0 * h3 := by
    rw [coeff_mul_6, hN1_0, hN1_1, hN1_2, hN1_3, hN1_4, hN1_5, hN1_6,
      hN2_0, hN2_1, hN2_2, hN2_3, hN2_4]; ring
  have h123_0 : (N1t * N2t * N3t).coeff 0 = 0 := by rw [coeff_mul_0, h12_0]; ring
  have h123_1 : (N1t * N2t * N3t).coeff 1 = 0 := by rw [coeff_mul_1, h12_0, h12_1]; ring
  have h123_2 : (N1t * N2t * N3t).coeff 2 = 0 := by rw [coeff_mul_2, h12_0, h12_1, h12_2]; ring
  have h123_3 : (N1t * N2t * N3t).coeff 3 = h0 ^ 3 := by
    rw [coeff_mul_3, h12_0, h12_1, h12_2, h12_3, hN3_0]; ring
  have h123_4 : (N1t * N2t * N3t).coeff 4 = 0 := by
    rw [coeff_mul_4, h12_0, h12_1, h12_2, h12_3, h12_4, hN3_0, hN3_1]; ring
  have h123_5 : (N1t * N2t * N3t).coeff 5 = h0 ^ 2 * h2 := by
    rw [coeff_mul_5, h12_0, h12_1, h12_2, h12_3, h12_4, h12_5, hN3_0, hN3_1, hN3_2]; ring
  have h123_6 : (N1t * N2t * N3t).coeff 6 = h0 ^ 2 * h3 := by
    rw [coeff_mul_6, h12_0, h12_1, h12_2, h12_3, h12_4, h12_5, h12_6, hN3_0, hN3_1, hN3_2, hN3_3]; ring
  have hN1sq0 : (N1t ^ 2).coeff 0 = 0 := by rw [coeff_sq_char2]; simp [hN1_0]
  have hN1sq1 : (N1t ^ 2).coeff 1 = 0 := by
    rw [coeff_sq_char2]
    have h : ¬ Even 1 := by decide
    simp [h]
  have hN1sq2 : (N1t ^ 2).coeff 2 = 0 := by
    rw [coeff_sq_char2]
    have h : Even 2 := by decide
    simp [h, hN1_1]
  have hN1sq3 : (N1t ^ 2).coeff 3 = 0 := by
    rw [coeff_sq_char2]
    have h : ¬ Even 3 := by decide
    simp [h]
  have hN1sq4 : (N1t ^ 2).coeff 4 = h0 ^ 2 := by
    rw [coeff_sq_char2]
    have h : Even 4 := by decide
    simp [h, hN1_2]
  have hN1sq5 : (N1t ^ 2).coeff 5 = 0 := by
    rw [coeff_sq_char2]
    have h : ¬ Even 5 := by decide
    simp [h]
  have hN1sq6 : (N1t ^ 2).coeff 6 = 0 := by
    rw [coeff_sq_char2]
    have h : Even 6 := by decide
    simp [h, hN1_3]
  have h114_0 : (N1t ^ 2 * N4t).coeff 0 = 0 := by rw [coeff_mul_0, hN1sq0]; ring
  have h114_1 : (N1t ^ 2 * N4t).coeff 1 = 0 := by rw [coeff_mul_1, hN1sq0, hN1sq1]; ring
  have h114_2 : (N1t ^ 2 * N4t).coeff 2 = 0 := by rw [coeff_mul_2, hN1sq0, hN1sq1, hN1sq2]; ring
  have h114_3 : (N1t ^ 2 * N4t).coeff 3 = 0 := by rw [coeff_mul_3, hN1sq0, hN1sq1, hN1sq2, hN1sq3]; ring
  have h114_4 : (N1t ^ 2 * N4t).coeff 4 = h0 ^ 2 * h1 := by
    rw [coeff_mul_4, hN1sq0, hN1sq1, hN1sq2, hN1sq3, hN1sq4, hN4_0]; ring
  have h114_5 : (N1t ^ 2 * N4t).coeff 5 = h0 ^ 2 * h2 := by
    rw [coeff_mul_5, hN1sq0, hN1sq1, hN1sq2, hN1sq3, hN1sq4, hN1sq5, hN4_0, hN4_1]; ring
  have h114_6 : (N1t ^ 2 * N4t).coeff 6 = h0 ^ 2 * h3 := by
    rw [coeff_mul_6, hN1sq0, hN1sq1, hN1sq2, hN1sq3, hN1sq4, hN1sq5, hN1sq6, hN4_0, hN4_1, hN4_2]; ring
  have hM0 : M.coeff 0 = 0 := by simp [M, hN23_0, h123_0, h114_0]
  have hM1 : M.coeff 1 = 0 := by simp [M, hN23_1, h123_1, h114_1]
  have hM2 : M.coeff 2 = 0 := by simp [M, hN23_2, h123_2, h114_2]
  have hM3 : M.coeff 3 = 0 := by
    rw [show M = N2t ^ 3 + N1t * N2t * N3t + N1t ^ 2 * N4t from rfl,
      Polynomial.coeff_add, Polynomial.coeff_add, hN23_3, h123_3, h114_3, CharTwo.add_self_eq_zero,
      zero_add]
  have hM4 : M.coeff 4 = h0 ^ 2 * h1 := by simp [M, hN23_4, h123_4, h114_4]
  have hM5 : M.coeff 5 = 0 := by
    rw [show M = N2t ^ 3 + N1t * N2t * N3t + N1t ^ 2 * N4t from rfl,
      Polynomial.coeff_add, Polynomial.coeff_add, hN23_5, h123_5, h114_5, zero_add,
      CharTwo.add_self_eq_zero]
  have hM6 : M.coeff 6 = h0 ^ 2 * h3 := by
    rw [show M = N2t ^ 3 + N1t * N2t * N3t + N1t ^ 2 * N4t from rfl,
      Polynomial.coeff_add, Polynomial.coeff_add, hN23_6, h123_6, h114_6,
      CharTwo.add_self_eq_zero, zero_add]
  -- Coefficients `0..6` of `(X + C γ) ^ 3` and `Nt = (X + C γ) ^ 3 * M`.
  have hX3_eq : (X + C γ : L[X]) ^ 3 = C (γ ^ 3) + C (γ ^ 2) * X + C γ * X ^ 2 + X ^ 3 := by
    have h2P : (2 : L[X]) = 0 := CharTwo.two_eq_zero
    rw [map_pow, map_pow]
    linear_combination (X ^ 2 * C γ + X * C γ ^ 2) * h2P
  have hX3_0 : ((X + C γ : L[X]) ^ 3).coeff 0 = γ ^ 3 := by
    rw [hX3_eq]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]; simp
  have hX3_1 : ((X + C γ : L[X]) ^ 3).coeff 1 = γ ^ 2 := by
    rw [hX3_eq]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]; simp
  have hX3_2 : ((X + C γ : L[X]) ^ 3).coeff 2 = γ := by
    rw [hX3_eq]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]; simp
  have hX3_3 : ((X + C γ : L[X]) ^ 3).coeff 3 = 1 := by
    rw [hX3_eq]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]; simp
  have hNt0 : Nt.coeff 0 = 0 := by rw [show Nt = (X + C γ) ^ 3 * M from rfl, coeff_mul_0, hM0]; ring
  have hNt1 : Nt.coeff 1 = 0 := by rw [show Nt = (X + C γ) ^ 3 * M from rfl, coeff_mul_1, hM0, hM1]; ring
  have hNt2 : Nt.coeff 2 = 0 := by rw [show Nt = (X + C γ) ^ 3 * M from rfl, coeff_mul_2, hM0, hM1, hM2]; ring
  have hNt3 : Nt.coeff 3 = 0 := by rw [show Nt = (X + C γ) ^ 3 * M from rfl, coeff_mul_3, hM0, hM1, hM2, hM3]; ring
  have hNt4 : Nt.coeff 4 = γ ^ 3 * h0 ^ 2 * h1 := by
    rw [show Nt = (X + C γ) ^ 3 * M from rfl, coeff_mul_4, hX3_0, hM0, hM1, hM2, hM3, hM4]; ring
  have hNt5 : Nt.coeff 5 = γ ^ 2 * h0 ^ 2 * h1 := by
    rw [show Nt = (X + C γ) ^ 3 * M from rfl, coeff_mul_5, hX3_0, hX3_1, hM0, hM1, hM2, hM3, hM4, hM5]; ring
  have hNt6 : Nt.coeff 6 = γ * h0 ^ 2 * h1 + γ ^ 3 * h0 ^ 2 * h3 := by
    rw [show Nt = (X + C γ) ^ 3 * M from rfl, coeff_mul_6, hX3_0, hX3_1, hX3_2,
      hM0, hM1, hM2, hM3, hM4, hM5, hM6]; ring
  -- Coefficients `0..2` of `A := Ht * Kt ^ 2`.
  let A : L[X] := Ht * Kt ^ 2
  have hA0 : A.coeff 0 = h0 ^ 3 := by rw [coeff_mul_0, show Ht.coeff 0 = h0 from rfl, hKt2_0]; ring
  have hA1 : A.coeff 1 = h0 ^ 2 * h1 := by
    rw [coeff_mul_1, show Ht.coeff 0 = h0 from rfl, show Ht.coeff 1 = h1 from rfl, hKt2_0, hKt2_1]; ring
  have hA2 : A.coeff 2 = h0 ^ 2 * h2 := by
    rw [coeff_mul_2, show Ht.coeff 0 = h0 from rfl, show Ht.coeff 1 = h1 from rfl,
      show Ht.coeff 2 = h2 from rfl, hKt2_0, hKt2_1, hKt2_2]; ring
  -- Apply `taylor γ` to `hU`.
  have hX7_dvd : X ^ 7 ∣ A * Ut - Nt := by
    obtain ⟨q, hq⟩ := hU
    refine ⟨Polynomial.taylor γ q, ?_⟩
    have ht := congrArg (Polynomial.taylor γ) hq
    rw [map_sub, Polynomial.taylor_mul, Polynomial.taylor_mul, Polynomial.taylor_mul,
      Polynomial.taylor_mul, map_add, map_add, Polynomial.taylor_mul, Polynomial.taylor_mul,
      Polynomial.taylor_mul, taylor_pow, taylor_pow, taylor_pow, taylor_pow, taylor_pow,
      taylor_X_sub_C, Polynomial.taylor_X] at ht
    exact ht
  have hcoeff_eq : ∀ k < 7, (A * Ut).coeff k = Nt.coeff k := by
    intro k hk
    obtain ⟨q, hq⟩ := hX7_dvd
    have h0' : (A * Ut - Nt).coeff k = 0 := by
      rw [hq, Polynomial.coeff_X_pow_mul']
      simp [show ¬ 7 ≤ k by omega]
    rw [Polynomial.coeff_sub, sub_eq_zero] at h0'
    exact h0'
  have hh0_ne : h0 ≠ 0 := by rwa [hh0]
  have hh03_ne : h0 ^ 3 ≠ 0 := pow_ne_zero 3 hh0_ne
  have hu0 : Ut.coeff 0 = 0 := by
    have h := hcoeff_eq 0 (by decide)
    rw [coeff_mul_0, hA0, hNt0] at h
    exact (mul_eq_zero.mp h).resolve_left hh03_ne
  have hu1 : Ut.coeff 1 = 0 := by
    have h := hcoeff_eq 1 (by decide)
    rw [coeff_mul_1, hA0, hu0, mul_zero, add_zero, hNt1] at h
    exact (mul_eq_zero.mp h).resolve_left hh03_ne
  have hu2 : Ut.coeff 2 = 0 := by
    have h := hcoeff_eq 2 (by decide)
    rw [coeff_mul_2, hA0, hu0, hu1, mul_zero, mul_zero, add_zero, add_zero, hNt2] at h
    exact (mul_eq_zero.mp h).resolve_left hh03_ne
  have hu3 : Ut.coeff 3 = 0 := by
    have h := hcoeff_eq 3 (by decide)
    rw [coeff_mul_3, hA0, hu0, hu1, hu2, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero, hNt3] at h
    exact (mul_eq_zero.mp h).resolve_left hh03_ne
  have heq4 : h0 ^ 3 * Ut.coeff 4 = γ ^ 3 * h0 ^ 2 * h1 := by
    have h := hcoeff_eq 4 (by decide)
    rw [coeff_mul_4, hA0, hu0, hu1, hu2, hu3, hNt4] at h
    linear_combination h
  have heq5 : h0 ^ 3 * Ut.coeff 5 + h0 ^ 2 * h1 * Ut.coeff 4 = γ ^ 2 * h0 ^ 2 * h1 := by
    have h := hcoeff_eq 5 (by decide)
    rw [coeff_mul_5, hA0, hA1, hu0, hu1, hu2, hu3, hNt5] at h
    linear_combination h
  have heq6 : h0 ^ 3 * Ut.coeff 6 + h0 ^ 2 * h1 * Ut.coeff 5 + h0 ^ 2 * h2 * Ut.coeff 4 =
      γ * h0 ^ 2 * h1 + γ ^ 3 * h0 ^ 2 * h3 := by
    have h := hcoeff_eq 6 (by decide)
    rw [coeff_mul_6, hA0, hA1, hA2, hu0, hu1, hu2, hu3, hNt6] at h
    linear_combination h
  -- Solve for `Ut.coeff 6`.
  rw [resInfty_X_sub_C_pow U γ (by decide : 1 ≤ 7)]
  unfold hasseP3
  rw [show (7 - 1 : ℕ) = 6 from rfl, ← hh0, ← hh1, ← hh2, ← hh3]
  change Ut.coeff 6 = γ ^ 3 * ((h1 / h0) ^ 3 + h1 / h0 * (h2 / h0) + h3 / h0) +
    ((γ * (h1 / h0)) ^ 2 + γ * (h1 / h0))
  field_simp [hh0_ne]
  have h4' : h0 * Ut.coeff 4 = γ ^ 3 * h1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hh0_ne)
    linear_combination heq4
  have h5' : h0 * Ut.coeff 5 + h1 * Ut.coeff 4 = γ ^ 2 * h1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hh0_ne)
    linear_combination heq5
  have h6' : h0 * Ut.coeff 6 + h1 * Ut.coeff 5 + h2 * Ut.coeff 4 = γ * h1 + γ ^ 3 * h3 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hh0_ne)
    linear_combination heq6
  linear_combination h0 ^ 2 * h6' - h0 * h1 * h5' + (h1 ^ 2 - h0 * h2) * h4' -
    (γ ^ 3 * h0 * h1 * h2 + γ ^ 2 * h0 * h1 ^ 2) * h2L

open Classical in
/-- The odd-multiplicity squarefree part of `M`: product of all monic irreducibles appearing
with odd multiplicity in `M`. -/
noncomputable def oddMultPart {F : Type*} [Field F] (M : F[X]) : F[X] :=
  ∏ P ∈ (normalizedFactors M).toFinset.filter (fun P ↦ Odd ((normalizedFactors M).count P)), P

open Classical in
/-- The half-power part of `M`: `∏ P ^ (count P / 2)`, satisfying
`oddMultPart M * (halfPowPart M) ^ 2 = M` for monic `M`. -/
noncomputable def halfPowPart {F : Type*} [Field F] (M : F[X]) : F[X] :=
  ∏ P ∈ (normalizedFactors M).toFinset, P ^ ((normalizedFactors M).count P / 2)

open Classical in
/-- Product of all monic irreducibles appearing with odd multiplicity `≥ 3` in `M`. -/
noncomputable def powOddMultPart {F : Type*} [Field F] (M : F[X]) : F[X] :=
  ∏ P ∈ (normalizedFactors M).toFinset.filter
    (fun P ↦ Odd ((normalizedFactors M).count P) ∧ 2 ≤ (normalizedFactors M).count P), P

set_option maxHeartbeats 4000000 in
lemma oddMultPart_props {F : Type*} [Field F] {M : F[X]} (hM : M.Monic) :
    (oddMultPart M).Monic ∧ Squarefree (oddMultPart M) ∧
      (halfPowPart M).Monic ∧
      oddMultPart M * (halfPowPart M) ^ 2 = M ∧
      (powOddMultPart M).Monic ∧ Squarefree (powOddMultPart M) ∧
      sqfPart M * powOddMultPart M = oddMultPart M ∧
      IsCoprime (sqfPart M) (powOddMultPart M) ∧
      powOddMultPart M ∣ powPart M := by
  classical
  set s := (normalizedFactors M).toFinset
  set e : F[X] → ℕ := fun P ↦ (normalizedFactors M).count P
  have hs_pr : ∀ P ∈ s, P ∈ primes F := fun P hP ↦ by
    have hmem : P ∈ normalizedFactors M := Multiset.mem_toFinset.mp hP
    refine ⟨?_, irreducible_of_normalized_factor P hmem⟩
    rw [← normalize_normalized_factor P hmem]
    exact Polynomial.monic_normalize (irreducible_of_normalized_factor P hmem).ne_zero
  have hprod_sqf : ∀ t : Finset F[X], (∀ P ∈ t, P ∈ primes F) → Squarefree (∏ P ∈ t, P) := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | insert P t hPt ih =>
      rw [Finset.prod_insert hPt]
      have hP := ht P (Finset.mem_insert_self P t)
      have ht' := fun Q hQ ↦ ht Q (Finset.mem_insert_of_mem hQ)
      have hcop : IsCoprime P (∏ Q ∈ t, Q) :=
        IsCoprime.prod_right fun Q hQ ↦
          isCoprime_of_mem_primes_ne hP (ht' Q hQ) (fun h ↦ hPt (h ▸ hQ))
      exact squarefree_mul_iff.mpr ⟨hcop.isRelPrime, hP.2.squarefree, ih ht'⟩
  have hodd_mon : (oddMultPart M).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun P hP ↦ (hs_pr P (Finset.mem_filter.mp hP).1).1
  have hodd_sqf : Squarefree (oddMultPart M) :=
    hprod_sqf _ fun P hP ↦ hs_pr P (Finset.mem_filter.mp hP).1
  have hhalf_mon : (halfPowPart M).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun P hP ↦ (hs_pr P hP).1.pow _
  have hpowodd_mon : (powOddMultPart M).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun P hP ↦ (hs_pr P (Finset.mem_filter.mp hP).1).1
  have hpowodd_sqf : Squarefree (powOddMultPart M) :=
    hprod_sqf _ fun P hP ↦ hs_pr P (Finset.mem_filter.mp hP).1
  have hM_eq : oddMultPart M * (halfPowPart M) ^ 2 = M := by
    have hMprod : ∏ P ∈ s, P ^ e P = M := by
      rw [← Finset.prod_multiset_count, prod_normalizedFactors_eq hM.ne_zero, hM.normalize_eq_self]
    have hodd_ite : oddMultPart M = ∏ P ∈ s, P ^ (if Odd (e P) then 1 else 0) := by
      unfold oddMultPart
      rw [← Finset.prod_filter_mul_prod_filter_not s (fun P ↦ Odd (e P))]
      have h1 : (∏ P ∈ s.filter (fun P ↦ Odd (e P)), P ^ (if Odd (e P) then 1 else 0)) =
          ∏ P ∈ s.filter (fun P ↦ Odd (e P)), P :=
        Finset.prod_congr rfl fun P hP ↦ by simp [(Finset.mem_filter.mp hP).2]
      have h2 : (∏ P ∈ s.filter (fun P ↦ ¬ Odd (e P)), P ^ (if Odd (e P) then 1 else 0)) = 1 :=
        Finset.prod_eq_one fun P hP ↦ by simp [(Finset.mem_filter.mp hP).2]
      rw [h1, h2, mul_one]
    rw [hodd_ite, show halfPowPart M = ∏ P ∈ s, P ^ (e P / 2) from rfl,
      ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← hMprod]
    refine Finset.prod_congr rfl fun P _ ↦ ?_
    rw [← pow_mul, ← pow_add]
    congr 1
    by_cases ho : Odd (e P)
    · rcases ho with ⟨k, hk⟩; simp [show Odd (e P) from ⟨k, hk⟩]; omega
    · have he : Even (e P) := Nat.not_odd_iff_even.mp ho
      rcases he with ⟨k, hk⟩; simp [ho]; omega
  have hsplit_odd : sqfPart M * powOddMultPart M = oddMultPart M := by
    unfold sqfPart powOddMultPart oddMultPart
    rw [← Finset.prod_union]
    · congr 1
      ext P
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hP, h1⟩ | ⟨hP, ho, _⟩)
        · exact ⟨hP, by rw [h1]; exact odd_one⟩
        · exact ⟨hP, ho⟩
      · rintro ⟨hP, ho⟩
        have hpos : 1 ≤ e P := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hP)
        rcases eq_or_lt_of_le hpos with h1 | h2
        · exact Or.inl ⟨hP, h1.symm⟩
        · exact Or.inr ⟨hP, ho, h2⟩
    · rw [Finset.disjoint_filter]
      intro P _ h1 h2
      omega
  have hcop_sqf_powodd : IsCoprime (sqfPart M) (powOddMultPart M) := by
    unfold sqfPart powOddMultPart
    refine IsCoprime.prod_left fun P hP ↦ IsCoprime.prod_right fun Q hQ ↦ ?_
    have hne : P ≠ Q := by
      rintro rfl
      have h1 := (Finset.mem_filter.mp hP).2
      have h2 := (Finset.mem_filter.mp hQ).2.2
      omega
    exact isCoprime_of_mem_primes_ne (hs_pr P (Finset.mem_filter.mp hP).1)
      (hs_pr Q (Finset.mem_filter.mp hQ).1) hne
  have hpowodd_dvd : powOddMultPart M ∣ powPart M := by
    unfold powOddMultPart powPart
    have hsub : s.filter (fun P ↦ Odd (e P) ∧ 2 ≤ e P) ⊆ s.filter (fun P ↦ 2 ≤ e P) := fun P hP ↦ by
      simp only [Finset.mem_filter] at hP ⊢
      exact ⟨hP.1, hP.2.2⟩
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun P hP ↦ ?_).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    have h2 : 2 ≤ (normalizedFactors M).count P := (Finset.mem_filter.mp hP).2.2
    exact dvd_pow_self P (by omega)
  exact ⟨hodd_mon, hodd_sqf, hhalf_mon, hM_eq, hpowodd_mon, hpowodd_sqf,
    hsplit_odd, hcop_sqf_powodd, hpowodd_dvd⟩

set_option maxHeartbeats 4000000 in
/-- `delta2Roots` of an appended root tuple `Fin.append α γ` splits into
`delta2Roots α + delta2Roots γ + ∑ i, ∑ j, (α i * γ j) / (α i + γ j) ^ 2`. -/
lemma delta2Roots_append {L : Type*} [Field L] {n m : ℕ} (α : Fin n → L) (γ : Fin m → L) :
    delta2Roots (Fin.append α γ) =
      delta2Roots α + delta2Roots γ +
        ∑ i : Fin n, ∑ j : Fin m, (α i * γ j) / (α i + γ j) ^ 2 := by
  classical
  set P := Finset.univ.filter (fun p : Fin (n + m) × Fin (n + m) ↦ p.1 < p.2)
  set P1 := P.filter (fun p ↦ p.2.1 < n)
  set P2 := P.filter (fun p ↦ n ≤ p.1.1)
  set P3 := P.filter (fun p ↦ p.1.1 < n ∧ n ≤ p.2.1)
  have hdisj12 : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    have : p.1.1 < p.2.1 := hlt
    omega
  have hdisj12_3 : Disjoint (P1 ∪ P2) P3 := by
    rw [Finset.disjoint_left]
    intro p hp12 hp3
    have h3 := (Finset.mem_filter.mp hp3).2
    rcases Finset.mem_union.mp hp12 with hp1 | hp2
    · have h1 := (Finset.mem_filter.mp hp1).2; omega
    · have h2 := (Finset.mem_filter.mp hp2).2; omega
  have hunion : P = (P1 ∪ P2) ∪ P3 := by
    ext p
    simp only [Finset.mem_union, P1, P2, P3, Finset.mem_filter]
    constructor
    · intro hp
      have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2
      by_cases h1 : p.2.1 < n
      · exact Or.inl (Or.inl ⟨hp, h1⟩)
      · by_cases h2 : n ≤ p.1.1
        · exact Or.inl (Or.inr ⟨hp, h2⟩)
        · exact Or.inr ⟨hp, by omega, by omega⟩
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have happ_left : ∀ k : Fin (n + m), (hk : k.1 < n) → Fin.append α γ k = α ⟨k.1, hk⟩ := by
    intro k hk
    have hkeq : k = Fin.castAdd m ⟨k.1, hk⟩ := by ext; simp
    conv_lhs => rw [hkeq]
    exact Fin.append_left α γ ⟨k.1, hk⟩
  have happ_right : ∀ k : Fin (n + m), (hk : n ≤ k.1) →
      Fin.append α γ k = γ ⟨k.1 - n, by omega⟩ := by
    intro k hk
    have hkeq : k = Fin.natAdd n ⟨k.1 - n, by omega⟩ := by ext; simp; omega
    conv_lhs => rw [hkeq]
    exact Fin.append_right α γ ⟨k.1 - n, by omega⟩
  unfold delta2Roots
  change ∑ p ∈ P, (Fin.append α γ p.1 * Fin.append α γ p.2) /
      (Fin.append α γ p.1 + Fin.append α γ p.2) ^ 2 = _
  rw [hunion, Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]
  congr 1
  · congr 1
    · refine Finset.sum_bij (fun p hp ↦ (⟨p.1.1, by
          have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have h2 := (Finset.mem_filter.mp hp).2
          omega⟩, ⟨p.2.1, (Finset.mem_filter.mp hp).2⟩)) ?_ ?_ ?_ ?_
      · intro p hp
        have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hlt
      · intro p₁ _ p₂ _ heq
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
        exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
      · intro q hq
        have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
        refine ⟨(Fin.castAdd m q.1, Fin.castAdd m q.2), ?_, ?_⟩
        · simp only [P1, P, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hlt, q.2.2⟩
        · ext <;> simp
      · intro p hp
        have h2 : p.2.1 < n := (Finset.mem_filter.mp hp).2
        have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        rw [happ_left p.1 (by omega), happ_left p.2 h2]
    · refine Finset.sum_bij (fun p hp ↦
        (⟨p.1.1 - n, by
          have h1 : n ≤ p.1.1 := (Finset.mem_filter.mp hp).2
          have := p.1.2
          omega⟩, ⟨p.2.1 - n, by
          have h1 : n ≤ p.1.1 := (Finset.mem_filter.mp hp).2
          have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have := p.2.2
          omega⟩)) ?_ ?_ ?_ ?_
      · intro p hp
        have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have h1 : n ≤ p.1.1 := (Finset.mem_filter.mp hp).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Fin.lt_def.mpr (show p.1.1 - n < p.2.1 - n by omega)
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        have hlt1 : p₁.1.1 < p₁.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
        have hlt2 : p₂.1.1 < p₂.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro q hq
        have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
        refine ⟨(Fin.natAdd n q.1, Fin.natAdd n q.2), ?_, ?_⟩
        · simp only [P2, P, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨Fin.lt_def.mpr (by simp; exact hlt), by simp⟩
        · ext <;> simp
      · intro p hp
        have h1 : n ≤ p.1.1 := (Finset.mem_filter.mp hp).2
        have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        rw [happ_right p.1 h1, happ_right p.2 (by omega)]
  · rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p hp ↦
      (⟨p.1.1, (Finset.mem_filter.mp hp).2.1⟩, ⟨p.2.1 - n, by
        have h3 := (Finset.mem_filter.mp hp).2
        have := p.2.2
        omega⟩)) ?_ ?_ ?_ ?_
    · intro _ _; simp
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
      exact Prod.ext (Fin.ext heq.1) (Fin.ext (by omega))
    · intro q _
      refine ⟨(Fin.castAdd m q.1, Fin.natAdd n q.2), ?_, ?_⟩
      · simp only [P3, P, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Fin.lt_def.mpr (by simp; omega), by simp, by simp⟩
      · ext <;> simp
    · intro p hp
      have h3 := (Finset.mem_filter.mp hp).2
      rw [happ_left p.1 h3.1, happ_right p.2 h3.2]

set_option maxHeartbeats 4000000 in
/-- Adding `M * fourPowComp w` with `w.degree < (r.natDegree - M.natDegree + 3) / 4` preserves
monicity and degree. -/
lemma monic_add_M_mul_fourPowComp {F : Type*} [Field F] {r M w : F[X]}
    (hr : r.Monic) (hM : M.Monic) (hlt : M.natDegree < r.natDegree)
    (hw : w.degree < (((r.natDegree - M.natDegree + 3) / 4 : ℕ) : WithBot ℕ)) :
    (r + M * fourPowComp w).Monic ∧ (r + M * fourPowComp w).natDegree = r.natDegree := by
  have hdeg_lt : (M * fourPowComp w).degree < r.degree := by
    by_cases hw0 : w = 0
    · simp only [hw0, fourPowComp_zero, mul_zero, Polynomial.degree_zero]
      exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hr.ne_zero)
    · have hfw_ne : fourPowComp w ≠ 0 := by rwa [ne_eq, fourPowComp_eq_zero_iff]
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hM.ne_zero hfw_ne),
        Polynomial.natDegree_mul hM.ne_zero hfw_ne, natDegree_fourPowComp,
        Polynomial.degree_eq_natDegree hr.ne_zero]
      rw [Polynomial.degree_eq_natDegree hw0] at hw
      have hw_nat : w.natDegree < (r.natDegree - M.natDegree + 3) / 4 := by exact_mod_cast hw
      have h4 : M.natDegree + 4 * w.natDegree < r.natDegree := by omega
      exact_mod_cast h4
  refine ⟨hr.add_of_left hdeg_lt, ?_⟩
  have hne : r + M * fourPowComp w ≠ 0 := (hr.add_of_left hdeg_lt).ne_zero
  have hdeg := Polynomial.degree_add_eq_left_of_degree_lt hdeg_lt
  rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hr.ne_zero] at hdeg
  exact WithBot.coe_injective hdeg

set_option maxHeartbeats 4000000 in
/-- For any monic polynomial `P`, `resInfty (X ^ 3 * hasseDeriv 4 P) P = C(deg P, 4)`. -/
lemma resInfty_X_cube_hasseDeriv_four {F : Type*} [Field F] {P : F[X]} (hP : P.Monic) :
    resInfty (X ^ 3 * Polynomial.hasseDeriv 4 P) P = ((Nat.choose P.natDegree 4 : ℕ) : F) := by
  by_cases h4 : P.natDegree < 4
  · rw [hasseDeriv_eq_zero_of_natDegree_lt h4, mul_zero, resInfty_zero_left,
      Nat.choose_eq_zero_of_lt h4, Nat.cast_zero]
  · have hge4 : 4 ≤ P.natDegree := by omega
    have hdeg_lt : (X ^ 3 * Polynomial.hasseDeriv 4 P).degree < P.degree := by
      by_cases h0 : Polynomial.hasseDeriv 4 P = 0
      · simp only [h0, mul_zero, Polynomial.degree_zero]
        exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hP.ne_zero)
      · have hne : X ^ 3 * Polynomial.hasseDeriv 4 P ≠ 0 :=
          mul_ne_zero (pow_ne_zero 3 Polynomial.X_ne_zero) h0
        rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hP.ne_zero]
        have hle1 : (X ^ 3 * Polynomial.hasseDeriv 4 P).natDegree ≤
            3 + (Polynomial.hasseDeriv 4 P).natDegree := by
          calc (X ^ 3 * Polynomial.hasseDeriv 4 P).natDegree
              ≤ (X ^ 3 : F[X]).natDegree + (Polynomial.hasseDeriv 4 P).natDegree :=
                Polynomial.natDegree_mul_le
            _ = 3 + (Polynomial.hasseDeriv 4 P).natDegree := by rw [Polynomial.natDegree_X_pow]
        have hle2 : (Polynomial.hasseDeriv 4 P).natDegree ≤ P.natDegree - 4 :=
          natDegree_hasseDeriv_le 4 P
        have hlt : (X ^ 3 * Polynomial.hasseDeriv 4 P).natDegree < P.natDegree := by omega
        exact_mod_cast hlt
    have hmod : (X ^ 3 * Polynomial.hasseDeriv 4 P) % P = X ^ 3 * Polynomial.hasseDeriv 4 P :=
      (Polynomial.mod_eq_self_iff hP.ne_zero).mpr hdeg_lt
    unfold resInfty
    have hne0 : P.natDegree ≠ 0 := by omega
    rw [ite_eq_right (fun h ↦ absurd h hne0), hmod, hP.leadingCoeff, div_one,
      Polynomial.coeff_X_pow_mul']
    have h3le : 3 ≤ P.natDegree - 1 := by omega
    rw [ite_eq_left h3le, Polynomial.hasseDeriv_coeff]
    have hsub : P.natDegree - 1 - 3 + 4 = P.natDegree := by omega
    rw [hsub, Polynomial.coeff_natDegree, hP.leadingCoeff, mul_one]

set_option maxHeartbeats 4000000 in
/-- **Infinity Residue Constancy for `M`-Twisted Four-Power Fibres**:
For monic `r, M` with odd `m = r.natDegree - M.natDegree` and `w.degree < (m + 3) / 4`,
the infinity residue `resInfty (X^3 * (N2^3 + N1 N2 N3 + N1^2 N4_w)) (Ft_w * N1^2)` is constant
in `w`. -/
lemma resInfty_twisted_const {F : Type*} [Field F] [CharP F 2] {r M w : F[X]}
    (hr : r.Monic) (hM : M.Monic) (hlt : M.natDegree < r.natDegree)
    (hodd : Odd (r.natDegree - M.natDegree))
    (hw : w.degree < (((r.natDegree - M.natDegree + 3) / 4 : ℕ) : WithBot ℕ)) :
    let f_w := r + M * fourPowComp w
    let Ft_w := f_w * M ^ 3
    let Ft_r := r * M ^ 3
    let N1 := Polynomial.hasseDeriv 1 Ft_r
    let N2 := Polynomial.hasseDeriv 2 Ft_r
    let N3 := Polynomial.hasseDeriv 3 Ft_r
    let N4_w := Polynomial.hasseDeriv 4 Ft_w
    resInfty (X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * N4_w)) (Ft_w * N1 ^ 2) =
      ((Nat.choose (r.natDegree + 3 * M.natDegree) 4 : ℕ) : F) +
        resInfty (X ^ 3 * (N2 ^ 3 + N1 * N2 * N3)) (Ft_r * N1 ^ 2) := by
  intro f_w Ft_w Ft_r N1 N2 N3 N4_w
  obtain ⟨hfw_mon, hfw_deg⟩ := monic_add_M_mul_fourPowComp hr hM hlt hw
  have hFtw_mon : Ft_w.Monic := hfw_mon.mul (hM.pow 3)
  have hFtr_mon : Ft_r.Monic := hr.mul (hM.pow 3)
  have hFtw_deg : Ft_w.natDegree = r.natDegree + 3 * M.natDegree := by
    rw [show Ft_w = f_w * M ^ 3 from rfl, Polynomial.natDegree_mul hfw_mon.ne_zero (hM.pow 3).ne_zero,
      Polynomial.natDegree_pow, hfw_deg]
  have hFtr_deg : Ft_r.natDegree = r.natDegree + 3 * M.natDegree := by
    rw [show Ft_r = r * M ^ 3 from rfl, Polynomial.natDegree_mul hr.ne_zero (hM.pow 3).ne_zero,
      Polynomial.natDegree_pow]
  obtain ⟨hQT2_mon, hQT2_deg⟩ := Q_T2_monic_of_odd_sub hr hM hlt hodd
  have hN1_eq : N1 = M ^ 2 * (M * Polynomial.derivative r + Polynomial.derivative M * r) :=
    hasseDeriv_one_mul_cube r M
  have hN1_mon : N1.Monic := hN1_eq ▸ (hM.pow 2).mul hQT2_mon
  have hN1_deg : N1.natDegree = Ft_r.natDegree - 1 := by
    rw [hN1_eq, Polynomial.natDegree_mul (hM.pow 2).ne_zero hQT2_mon.ne_zero,
      Polynomial.natDegree_pow, hQT2_deg, hFtr_deg]
    omega
  have hsplit : X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * N4_w) =
      X ^ 3 * N4_w * N1 ^ 2 + X ^ 3 * (N2 ^ 3 + N1 * N2 * N3) := by ring
  rw [hsplit, resInfty_add_left, resInfty_mul_right_cancel (hN1_mon.pow 2).ne_zero,
    resInfty_X_cube_hasseDeriv_four hFtw_mon, hFtw_deg]
  congr 1
  by_cases hNdeg1 : Ft_r.natDegree = 1
  · have hN2_0 : N2 = 0 := hasseDeriv_eq_zero_of_natDegree_lt (by omega)
    simp [hN2_0]
  have hNdeg2 : 2 ≤ Ft_r.natDegree := by omega
  have hQ1_ne : Ft_w * N1 ^ 2 ≠ 0 := mul_ne_zero hFtw_mon.ne_zero (hN1_mon.pow 2).ne_zero
  have hQ2_ne : Ft_r * N1 ^ 2 ≠ 0 := mul_ne_zero hFtr_mon.ne_zero (hN1_mon.pow 2).ne_zero
  apply resInfty_sub_eq_zero_of_degree hQ1_ne hQ2_ne
  by_cases hw0 : w = 0
  · exact Or.inr (Or.inl (by simp [Ft_w, Ft_r, f_w, hw0]))
  refine Or.inr (Or.inr ?_)
  have hN_deg : (X ^ 3 * (N2 ^ 3 + N1 * N2 * N3)).natDegree ≤ 3 * Ft_r.natDegree - 3 :=
    natDegree_N12_le hNdeg2
  have hQ1_deg : (Ft_w * N1 ^ 2).natDegree = 3 * Ft_r.natDegree - 2 := by
    rw [Polynomial.natDegree_mul hFtw_mon.ne_zero (hN1_mon.pow 2).ne_zero,
      Polynomial.natDegree_pow, hFtw_deg, ← hFtr_deg, hN1_deg]
    omega
  have hQ2_deg : (Ft_r * N1 ^ 2).natDegree = 3 * Ft_r.natDegree - 2 := by
    rw [Polynomial.natDegree_mul hFtr_mon.ne_zero (hN1_mon.pow 2).ne_zero,
      Polynomial.natDegree_pow, hN1_deg]
    omega
  have hdiff_eq : Ft_w * N1 ^ 2 - Ft_r * N1 ^ 2 = M ^ 4 * fourPowComp w * N1 ^ 2 := by
    simp only [Ft_w, Ft_r, f_w]; ring
  rw [Polynomial.degree_eq_natDegree hw0] at hw
  have hw_nat : w.natDegree < (r.natDegree - M.natDegree + 3) / 4 := by exact_mod_cast hw
  have h4w : 4 * w.natDegree ≤ r.natDegree - M.natDegree - 1 := by
    rcases hodd with ⟨k, hk⟩
    omega
  have hdiff_deg : (Ft_w * N1 ^ 2 - Ft_r * N1 ^ 2).natDegree ≤ 3 * Ft_r.natDegree - 3 := by
    rw [hdiff_eq]
    calc (M ^ 4 * fourPowComp w * N1 ^ 2).natDegree
        ≤ (M ^ 4 * fourPowComp w).natDegree + (N1 ^ 2).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (M ^ 4).natDegree + (fourPowComp w).natDegree + (N1 ^ 2).natDegree :=
          Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ = 4 * M.natDegree + 4 * w.natDegree + 2 * N1.natDegree := by
          rw [Polynomial.natDegree_pow, natDegree_fourPowComp, Polynomial.natDegree_pow]
      _ ≤ (Ft_r.natDegree - 1) + 2 * (Ft_r.natDegree - 1) := by rw [hN1_deg, hFtr_deg]; omega
      _ = 3 * Ft_r.natDegree - 3 := by omega
  omega

set_option maxHeartbeats 4000000 in
/-- `halfPowPart M ∣ powPart M` for any polynomial `M`. -/
lemma halfPowPart_dvd_powPart {F : Type*} [Field F] (M : F[X]) :
    halfPowPart M ∣ powPart M := by
  classical
  unfold halfPowPart powPart
  set s := (normalizedFactors M).toFinset
  rw [← Finset.prod_filter_mul_prod_filter_not s (fun P ↦ 2 ≤ (normalizedFactors M).count P)]
  have h1 : (∏ P ∈ s.filter (fun P ↦ ¬ 2 ≤ (normalizedFactors M).count P),
      P ^ ((normalizedFactors M).count P / 2)) = 1 := by
    refine Finset.prod_eq_one fun P hP ↦ ?_
    have hlt : (normalizedFactors M).count P < 2 := Nat.not_le.mp (Finset.mem_filter.mp hP).2
    have hdiv0 : (normalizedFactors M).count P / 2 = 0 := by omega
    rw [hdiv0, pow_zero]
  rw [h1, mul_one]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun P _ ↦ ?_
  exact pow_dvd_pow P (Nat.div_le_self _ 2)

set_option maxHeartbeats 4000000 in
/-- For any monic squarefree `P ∈ F[X]`, `moebius P = 1 ∨ moebius P = -1`. -/
lemma moebius_eq_one_or_neg_one_of_squarefree {F : Type*} [Field F] {P : F[X]}
    (hPm : P.Monic) (hPsq : Squarefree P) : moebius P = 1 ∨ moebius P = -1 := by
  classical
  have hnd : (normalizedFactors P).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hPm.ne_zero).mp hPsq
  let S : Finset F[X] := (normalizedFactors P).toFinset
  have hmem : ∀ Q ∈ S, Q ∈ primes F := fun Q hQ ↦ by
    rw [Multiset.mem_toFinset] at hQ
    refine ⟨?_, irreducible_of_normalized_factor Q hQ⟩
    rw [← normalize_normalized_factor Q hQ]
    exact Polynomial.monic_normalize (irreducible_of_normalized_factor Q hQ).ne_zero
  let S' : Finset (primes F) := S.subtype (· ∈ primes F)
  have hprod : P = ∏ Q ∈ S', (Q : F[X]) := by
    rw [Finset.prod_subtype_eq_prod_filter (fun x ↦ x), Finset.filter_true_of_mem hmem,
      Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd,
      Multiset.map_id', prod_normalizedFactors_eq hPm.ne_zero, hPm.normalize_eq_self]
  rw [hprod, moebius_prod_primes]
  exact neg_one_pow_eq_or ℤ S'.card

end MTwistedFibre


end ChowlaAndTwinPrimeOverFqT
end
