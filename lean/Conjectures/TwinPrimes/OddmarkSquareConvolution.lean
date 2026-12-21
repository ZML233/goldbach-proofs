import Mathlib

namespace OddmarkSquareConvolutionAux

open Polynomial UniqueFactorizationMonoid
open scoped Classical

private lemma mkV_degree_lt {F : Type*} [Field F] (k : ℕ) (r : Fin k → F) :
    (∑ i : Fin k, C (r i) * X ^ (i : ℕ)).degree < (k : WithBot ℕ) := by
  refine (degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun i _ => ?_
  refine (degree_mul_le _ _).trans_lt ?_
  rw [degree_X_pow]
  have h1 : (C (r i)).degree + (i.1 : WithBot ℕ) ≤ 0 + (i.1 : WithBot ℕ) := by
    gcongr
    exact degree_C_le
  rw [zero_add] at h1
  exact lt_of_le_of_lt h1 (WithBot.coe_lt_coe.mpr i.2)

private lemma mkM_monic {F : Type*} [Field F] (k : ℕ) (r : Fin k → F) :
    (X ^ k + ∑ i : Fin k, C (r i) * X ^ (i : ℕ)).Monic := by
  have hdeg : (∑ i : Fin k, C (r i) * X ^ (i : ℕ)).degree < (X ^ k : Polynomial F).degree := by
    rw [degree_X_pow]
    exact mkV_degree_lt k r
  exact (monic_X_pow k).add_of_left hdeg

private lemma mkM_natDegree {F : Type*} [Field F] (k : ℕ) (r : Fin k → F) :
    (X ^ k + ∑ i : Fin k, C (r i) * X ^ (i : ℕ)).natDegree = k := by
  have hdeg : (∑ i : Fin k, C (r i) * X ^ (i : ℕ)).degree < (X ^ k : Polynomial F).degree := by
    rw [degree_X_pow]
    exact mkV_degree_lt k r
  rw [natDegree_add_eq_left_of_degree_lt hdeg, natDegree_X_pow]

private lemma mkM_coeff_eq {F : Type*} [Field F] {Q : Polynomial F} (hQ : Q.Monic) :
    X ^ Q.natDegree + ∑ i : Fin Q.natDegree, C (Q.coeff (i : ℕ)) * X ^ (i : ℕ) = Q := by
  rw [Fin.sum_univ_eq_sum_range (fun i => C (Q.coeff i) * X ^ i)]
  have hsum := (as_sum_range_C_mul_X_pow Q).symm
  rw [Finset.sum_range_succ] at hsum
  have hlead : C (Q.coeff Q.natDegree) * X ^ Q.natDegree = X ^ Q.natDegree := by
    have h1 : Q.coeff Q.natDegree = 1 := hQ.leadingCoeff
    rw [h1, map_one, one_mul]
  rw [hlead, add_comm] at hsum
  exact hsum

private lemma mkM_inj {F : Type*} [Field F] (k : ℕ) {r₁ r₂ : Fin k → F}
    (h : X ^ k + ∑ i : Fin k, C (r₁ i) * X ^ (i : ℕ) =
         X ^ k + ∑ i : Fin k, C (r₂ i) * X ^ (i : ℕ)) : r₁ = r₂ := by
  funext j
  have hsub : (∑ i : Fin k, C (r₁ i) * X ^ (i : ℕ)) = ∑ i : Fin k, C (r₂ i) * X ^ (i : ℕ) := by
    linear_combination h
  have hc := congrArg (Polynomial.lcoeff F (j : ℕ)) hsub
  simp only [map_sum, Polynomial.lcoeff_apply, coeff_C_mul_X_pow] at hc
  have h1 : ∀ r : Fin k → F,
      (∑ i : Fin k, if (j : ℕ) = (i : ℕ) then r i else 0) = r j := by
    intro r
    have hpt : ∀ i : Fin k, (if (j : ℕ) = (i : ℕ) then r i else 0) = if i = j then r i else 0 := by
      intro i
      by_cases h1 : (j : ℕ) = (i : ℕ)
      · have h2 : i = j := Fin.ext h1.symm
        simp [h1, h2]
      · have h2 : i ≠ j := fun h => h1 (congrArg Fin.val h.symm)
        simp [h1, h2]
    simp_rw [hpt]
    simp
  rw [h1 r₁, h1 r₂] at hc
  exact hc

private lemma associated_monic_eq {F : Type*} [Field F] {P Q : Polynomial F}
    (hP : P.Monic) (hQ : Q.Monic) (hA : Associated P Q) : P = Q := by
  rcases hA with ⟨u, hu⟩
  have hlc := congrArg Polynomial.leadingCoeff hu
  rw [leadingCoeff_mul, hP.leadingCoeff, hQ.leadingCoeff, one_mul] at hlc
  have hdeg : (u : Polynomial F).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
  have hu1 : (u : Polynomial F) = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    have hcoeff : (u : Polynomial F).coeff 0 = 1 := by
      rw [← hdeg]
      exact hlc
    rw [hcoeff, map_one]
  rw [hu1, mul_one] at hu
  exact hu

private lemma monic_of_mem_normalizedFactors {F : Type*} [Field F] {Y P : Polynomial F}
    (hP : P ∈ normalizedFactors Y) : P.Monic := by
  have hirr : Irreducible P := irreducible_of_normalized_factor P hP
  have hnorm : normalize P = P := normalize_normalized_factor P hP
  exact hnorm ▸ Polynomial.monic_normalize hirr.ne_zero

private lemma assoc_of_dvd_irred {F : Type*} [Field F] {P Q : Polynomial F}
    (hP : Irreducible P) (hQ : Irreducible Q) (hdvd : P ∣ Q) : Associated P Q := by
  rcases hdvd with ⟨c, hc⟩
  rcases hQ.isUnit_or_isUnit hc with hu | hu
  · exact absurd hu hP.not_isUnit
  · exact ⟨hu.unit, by rw [hc]; rfl⟩

private lemma card_factors_eq_card_normalizedFactors {F : Type*} [Field F] {Q : Polynomial F}
    (_hQ : Q ≠ 0) : (factors Q).card = (normalizedFactors Q).card := by
  simp [normalizedFactors]

private lemma count_normalizedFactors_le_one_of_squarefree {F : Type*} [Field F]
    {Q P : Polynomial F} (hQ_ne : Q ≠ 0) (hQ_sf : Squarefree Q) :
    (normalizedFactors Q).count P ≤ 1 := by
  by_contra hgt
  have h2 : 2 ≤ (normalizedFactors Q).count P := by omega
  have hmem : P ∈ normalizedFactors Q := Multiset.count_pos.mp (by omega)
  have hirr : Irreducible P := irreducible_of_normalized_factor P hmem
  have hsub : Multiset.replicate 2 P ≤ normalizedFactors Q :=
    Multiset.le_iff_count.mpr fun x => by
      by_cases hx : x = P
      · subst hx; simpa using h2
      · simp [hx]
  have hdvd : P * P ∣ Q := by
    have hprod_dvd : (Multiset.replicate 2 P).prod ∣ (normalizedFactors Q).prod :=
      Multiset.prod_dvd_prod_of_le hsub
    have hassoc := prod_normalizedFactors hQ_ne
    have hrep : (Multiset.replicate 2 P).prod = P * P := by simp
    rw [hrep] at hprod_dvd
    exact hprod_dvd.trans hassoc.dvd
  exact hirr.not_isUnit (hQ_sf P hdvd)

private lemma prime_dvd_finset_prod {F : Type*} [Field F] {P : Polynomial F} (hP : Prime P)
    (s : Finset (Polynomial F)) (hdvd : P ∣ ∏ Q ∈ s, Q) : ∃ Q ∈ s, P ∣ Q := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd (isUnit_of_dvd_one hdvd) hP.not_isUnit
  | @insert Q t hQt ih =>
    rw [Finset.prod_insert hQt] at hdvd
    rcases hP.dvd_or_dvd hdvd with h1 | h2
    · exact ⟨Q, Finset.mem_insert_self Q t, h1⟩
    · rcases ih h2 with ⟨R, hRt, hPR⟩
      exact ⟨R, Finset.mem_insert_of_mem hRt, hPR⟩

private lemma squarefree_prod_distinct_irred {F : Type*} [Field F]
    (T : Finset (Polynomial F)) (hT : ∀ P ∈ T, Irreducible P ∧ P.Monic) :
    Squarefree (∏ P ∈ T, P) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert P s hPs ih =>
    rw [Finset.prod_insert hPs]
    have hP := hT P (Finset.mem_insert_self P s)
    have hs_sf : Squarefree (∏ Q ∈ s, Q) := ih fun Q hQ => hT Q (Finset.mem_insert_of_mem hQ)
    have hprime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP.1
    have hndvd : ¬ P ∣ ∏ Q ∈ s, Q := by
      intro hdvd
      rcases prime_dvd_finset_prod hprime s hdvd with ⟨Q, hQs, hPQ⟩
      have hQ := hT Q (Finset.mem_insert_of_mem hQs)
      have hassoc : Associated P Q := assoc_of_dvd_irred hP.1 hQ.1 hPQ
      have heq : P = Q := associated_monic_eq hP.2 hQ.2 hassoc
      exact hPs (heq ▸ hQs)
    intro x hx
    by_contra hnu
    have hx_ne : x ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_dvd_iff] at hx
      have hprod_ne : P * ∏ Q ∈ s, Q ≠ 0 :=
        mul_ne_zero hP.1.ne_zero (Finset.prod_ne_zero_iff.mpr fun Q hQ => (hT Q (Finset.mem_insert_of_mem hQ)).1.ne_zero)
      exact hprod_ne hx
    obtain ⟨q, hq_irred, hqx⟩ := WfDvdMonoid.exists_irreducible_factor hnu hx_ne
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irred
    have hq2 : q * q ∣ P * ∏ Q ∈ s, Q := (mul_dvd_mul hqx hqx).trans hx
    have hq1 : q ∣ P * ∏ Q ∈ s, Q := (dvd_mul_right q q).trans hq2
    rcases hq_prime.dvd_or_dvd hq1 with hqP | hqS
    · have hassoc : Associated q P := assoc_of_dvd_irred hq_irred hP.1 hqP
      have hP2 : P * P ∣ P * ∏ Q ∈ s, Q := (mul_dvd_mul hassoc.symm.dvd hassoc.symm.dvd).trans hq2
      exact hndvd ((mul_dvd_mul_iff_left hP.1.ne_zero).mp hP2)
    · have hcop : IsRelPrime q P := by
        refine (hq_irred.isRelPrime_iff_not_dvd).mpr fun hd => ?_
        have hassoc : Associated q P := assoc_of_dvd_irred hq_irred hP.1 hd
        exact hndvd (hassoc.symm.dvd.trans hqS)
      have hcop2 : IsRelPrime (q * q) P := hcop.mul_left hcop
      have hq2S : q * q ∣ ∏ Q ∈ s, Q := hcop2.dvd_of_dvd_mul_left hq2
      exact hq_irred.not_isUnit (hs_sf q hq2S)

end OddmarkSquareConvolutionAux

theorem Conjectures.TwinPrimes.OddmarkSquareConvolution : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let mu : Polynomial F → ℤ := fun f => UniqueFactorizationMonoid.moebius f
      let liouv : Polynomial F → ℤ := fun f =>
        (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card
      ∀ (N : ℕ) (Y : Polynomial F), Y.Monic → Y.natDegree = N →
        liouv Y = ∑ k ∈ Finset.range (N/2+1), ∑ r : Fin k → F,
          if (mkM k r)^2 ∣ Y then mu (Y /ₘ ((mkM k r)^2)) else 0) := by
  classical
  intro F _ _ _ _q mkV mkM mu liouv N Y hY_monic hdegY
  set S := UniqueFactorizationMonoid.normalizedFactors Y
  have hY_ne : Y ≠ 0 := hY_monic.ne_zero
  have hS_monic : ∀ P ∈ S.toFinset, P.Monic := fun P hP =>
    OddmarkSquareConvolutionAux.monic_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hP)
  have hS_irred : ∀ P ∈ S.toFinset, Irreducible P := fun P hP =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
  let R₀ : Polynomial F := ∏ P ∈ S.toFinset, P ^ (S.count P / 2)
  let Q₀ : Polynomial F := ∏ P ∈ S.toFinset, P ^ (S.count P % 2)
  have hR₀_monic : R₀.Monic := Polynomial.monic_prod_of_monic _ _ fun P hP => (hS_monic P hP).pow _
  have hQ₀_monic : Q₀.Monic := Polynomial.monic_prod_of_monic _ _ fun P hP => (hS_monic P hP).pow _
  have hS_prod : S.prod = Y := by
    have hprod_monic : S.prod.Monic := by
      rw [Finset.prod_multiset_count S]
      exact Polynomial.monic_prod_of_monic _ _ fun P hP => (hS_monic P hP).pow _
    exact OddmarkSquareConvolutionAux.associated_monic_eq hprod_monic hY_monic
      (UniqueFactorizationMonoid.prod_normalizedFactors hY_ne)
  have hfactor_eq : R₀ ^ 2 * Q₀ = Y := by
    rw [← hS_prod, Finset.prod_multiset_count S]
    dsimp only [R₀, Q₀]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun P _ => ?_
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hQ₀_sf : Squarefree Q₀ := by
    let T := S.toFinset.filter (fun P => S.count P % 2 = 1)
    have hQ₀_eq : Q₀ = ∏ P ∈ T, P := by
      dsimp only [Q₀, T]
      rw [← Finset.prod_filter_mul_prod_filter_not S.toFinset (fun P => S.count P % 2 = 1)]
      have h1 : ∏ P ∈ S.toFinset.filter (fun P => S.count P % 2 = 1), P ^ (S.count P % 2) =
          ∏ P ∈ S.toFinset.filter (fun P => S.count P % 2 = 1), P := by
        refine Finset.prod_congr rfl fun P hP => by rw [(Finset.mem_filter.mp hP).2, pow_one]
      have h2 : ∏ P ∈ S.toFinset.filter (fun P => ¬ S.count P % 2 = 1), P ^ (S.count P % 2) = 1 := by
        refine Finset.prod_eq_one fun P hP => ?_
        have hmod : S.count P % 2 = 0 := by
          have := (Finset.mem_filter.mp hP).2; omega
        rw [hmod, pow_zero]
      rw [h1, h2, mul_one]
    rw [hQ₀_eq]
    exact OddmarkSquareConvolutionAux.squarefree_prod_distinct_irred T fun P hP =>
      ⟨hS_irred P (Finset.mem_filter.mp hP).1, hS_monic P (Finset.mem_filter.mp hP).1⟩
  have hk₀_le : R₀.natDegree ≤ N / 2 := by
    have hdeg_eq : (R₀ ^ 2 * Q₀).natDegree = 2 * R₀.natDegree + Q₀.natDegree := by
      rw [Polynomial.natDegree_mul (hR₀_monic.pow 2).ne_zero hQ₀_monic.ne_zero,
        hR₀_monic.natDegree_pow]
    rw [hfactor_eq, hdegY] at hdeg_eq
    omega
  set k₀ : ℕ := R₀.natDegree
  let r₀ : Fin k₀ → F := fun i => R₀.coeff (i : ℕ)
  have hmkM_r₀ : mkM k₀ r₀ = R₀ := OddmarkSquareConvolutionAux.mkM_coeff_eq hR₀_monic
  have hunique : ∀ k ∈ Finset.range (N / 2 + 1), ∀ r : Fin k → F,
      (if (mkM k r) ^ 2 ∣ Y then mu (Y /ₘ ((mkM k r) ^ 2)) else 0) =
      if h : k = k₀ ∧ mkM k r = R₀ then mu Q₀ else 0 := by
    intro k _ r
    set R := mkM k r
    have hR_monic : R.Monic := OddmarkSquareConvolutionAux.mkM_monic k r
    have hR_deg : R.natDegree = k := OddmarkSquareConvolutionAux.mkM_natDegree k r
    by_cases hdvd : R ^ 2 ∣ Y
    · simp only [hdvd, ↓reduceIte]
      set Q := Y /ₘ (R ^ 2)
      have hRQ : R ^ 2 * Q = Y := by
        rcases hdvd with ⟨Q', hQ'⟩
        have hdiv : Q = Q' := by
          dsimp only [Q]
          rw [hQ', Polynomial.mul_divByMonic_cancel_left _ (hR_monic.pow 2)]
        rw [hdiv, ← hQ']
      have hQ_ne : Q ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hRQ
        exact hY_ne hRQ.symm
      by_cases hQ_sf : Squarefree Q
      · have hR_eq : R = R₀ := by
          have hnf_eq : UniqueFactorizationMonoid.normalizedFactors R =
              UniqueFactorizationMonoid.normalizedFactors R₀ := by
            ext P
            have h1 := congrArg (Multiset.count P)
              (UniqueFactorizationMonoid.normalizedFactors_mul (hR_monic.pow 2).ne_zero hQ_ne)
            have h2 := congrArg (Multiset.count P)
              (UniqueFactorizationMonoid.normalizedFactors_mul (hR₀_monic.pow 2).ne_zero hQ₀_monic.ne_zero)
            rw [hRQ] at h1
            rw [hfactor_eq] at h2
            rw [UniqueFactorizationMonoid.normalizedFactors_pow] at h1 h2
            simp only [Multiset.count_add, Multiset.count_nsmul] at h1 h2
            have hq1 := OddmarkSquareConvolutionAux.count_normalizedFactors_le_one_of_squarefree hQ_ne hQ_sf (P := P)
            have hq0 := OddmarkSquareConvolutionAux.count_normalizedFactors_le_one_of_squarefree hQ₀_monic.ne_zero hQ₀_sf (P := P)
            omega
          have hassoc : Associated R R₀ := by
            have h1 := UniqueFactorizationMonoid.prod_normalizedFactors hR_monic.ne_zero
            have h2 := UniqueFactorizationMonoid.prod_normalizedFactors hR₀_monic.ne_zero
            rw [hnf_eq] at h1
            exact h1.symm.trans h2
          exact OddmarkSquareConvolutionAux.associated_monic_eq hR_monic hR₀_monic hassoc
        have hk_eq : k = k₀ := by rw [← hR_deg, hR_eq]
        have hQ_eq : Q = Q₀ := by
          rw [hR_eq] at hRQ
          have h1 : R₀ ^ 2 * Q = R₀ ^ 2 * Q₀ := hRQ.trans hfactor_eq.symm
          exact mul_left_cancel₀ (hR₀_monic.pow 2).ne_zero h1
        rw [dite_eq_left_iff.mpr (fun h => absurd ⟨hk_eq, hR_eq⟩ h), hQ_eq]
      · have hmu0 : mu Q = 0 := UniqueFactorizationMonoid.moebius_of_not_squarefree hQ_sf
        rw [hmu0]
        by_cases hcond : k = k₀ ∧ R = R₀
        · exfalso
          have hQ_eq : Q = Q₀ := by
            rw [hcond.2] at hRQ
            exact mul_left_cancel₀ (hR₀_monic.pow 2).ne_zero (hRQ.trans hfactor_eq.symm)
          exact hQ_sf (hQ_eq ▸ hQ₀_sf)
        · exact (dite_eq_right_iff.mpr fun h => absurd h hcond).symm
    · simp only [hdvd, ↓reduceIte]
      by_cases hcond : k = k₀ ∧ R = R₀
      · exfalso
        exact hdvd ⟨Q₀, by rw [hcond.2, hfactor_eq]⟩
      · exact (dite_eq_right_iff.mpr fun h => absurd h hcond).symm
  have hrhs_eq : (∑ k ∈ Finset.range (N / 2 + 1), ∑ r : Fin k → F,
      if (mkM k r) ^ 2 ∣ Y then mu (Y /ₘ ((mkM k r) ^ 2)) else 0) = mu Q₀ := by
    have hrew1 : ∀ k ∈ Finset.range (N / 2 + 1),
        (∑ r : Fin k → F, if (mkM k r) ^ 2 ∣ Y then mu (Y /ₘ ((mkM k r) ^ 2)) else 0) =
        if k = k₀ then mu Q₀ else 0 := by
      intro k hk
      rw [Finset.sum_congr rfl fun r _ => hunique k hk r]
      by_cases hk_eq : k = k₀
      · subst hk_eq
        simp only [true_and, dite_eq_ite, ↓reduceIte]
        have hpt : ∀ r : Fin k₀ → F,
            (if mkM k₀ r = R₀ then mu Q₀ else 0) = if r = r₀ then mu Q₀ else 0 := by
          intro r
          by_cases h1 : mkM k₀ r = R₀
          · have h2 : r = r₀ := OddmarkSquareConvolutionAux.mkM_inj k₀ (h1.trans hmkM_r₀.symm)
            subst h2
            simp [hmkM_r₀]
          · have h2 : r ≠ r₀ := fun h => h1 (h ▸ hmkM_r₀)
            simp [h1, h2]
        simp_rw [hpt]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · simp only [hk_eq, false_and, ↓reduceDIte, Finset.sum_const_zero, ↓reduceIte]
    rw [Finset.sum_congr rfl hrew1, Finset.sum_ite_eq']
    have hk₀_mem : k₀ ∈ Finset.range (N / 2 + 1) := Finset.mem_range.mpr (by omega)
    simp [hk₀_mem]
  rw [hrhs_eq]
  dsimp only [liouv, mu]
  rw [hQ₀_sf.moebius_eq, OddmarkSquareConvolutionAux.card_factors_eq_card_normalizedFactors hQ₀_monic.ne_zero]
  have hcard_eq : S.card =
      2 * (UniqueFactorizationMonoid.normalizedFactors R₀).card +
        (UniqueFactorizationMonoid.normalizedFactors Q₀).card := by
    have hmul := UniqueFactorizationMonoid.normalizedFactors_mul (hR₀_monic.pow 2).ne_zero hQ₀_monic.ne_zero
    rw [hfactor_eq, UniqueFactorizationMonoid.normalizedFactors_pow] at hmul
    have hc := congrArg Multiset.card hmul
    simp only [Multiset.card_add, Multiset.card_nsmul] at hc
    exact hc
  rw [hcard_eq, pow_add, pow_mul]
  norm_num
