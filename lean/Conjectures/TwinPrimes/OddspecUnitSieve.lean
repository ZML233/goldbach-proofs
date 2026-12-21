import Mathlib

namespace OddspecUnitSieveAux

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

private lemma mkV_inj {F : Type*} [Field F] (k : ℕ) {r₁ r₂ : Fin k → F}
    (h : (∑ i : Fin k, C (r₁ i) * X ^ (i : ℕ)) = ∑ i : Fin k, C (r₂ i) * X ^ (i : ℕ)) :
    r₁ = r₂ := by
  funext j
  have hc := congrArg (Polynomial.lcoeff F (j : ℕ)) h
  simp only [map_sum, Polynomial.lcoeff_apply, coeff_C_mul_X_pow] at hc
  have h1 : ∀ r : Fin k → F,
      (∑ i : Fin k, if (j : ℕ) = (i : ℕ) then r i else 0) = r j := by
    intro r
    have hpt : ∀ i : Fin k, (if (j : ℕ) = (i : ℕ) then r i else 0) = if i = j then r i else 0 := by
      intro i
      by_cases hi : i = j
      · subst hi; simp
      · have hne : (j : ℕ) ≠ (i : ℕ) := fun h => hi (Fin.ext h.symm)
        simp [hi, hne]
    simp_rw [hpt]
    simp
  rw [h1 r₁, h1 r₂] at hc
  exact hc

private lemma mkV_coeff_of_degree_lt {F : Type*} [Field F] {n : ℕ} {R : Polynomial F}
    (hR : R.degree < (n : WithBot ℕ)) :
    (∑ i : Fin n, C (R.coeff (i : ℕ)) * X ^ (i : ℕ)) = R := by
  ext k
  have h1 : (∑ i : Fin n, C (R.coeff (i : ℕ)) * X ^ (i : ℕ)).coeff k =
      ∑ i : Fin n, (C (R.coeff (i : ℕ)) * X ^ (i : ℕ)).coeff k := by
    simpa [Polynomial.lcoeff_apply] using
      map_sum (Polynomial.lcoeff F k) (fun i : Fin n => C (R.coeff (i : ℕ)) * X ^ (i : ℕ)) Finset.univ
  rw [h1]
  simp only [coeff_C_mul_X_pow]
  by_cases hk : k < n
  · have hpt : ∀ i : Fin n, (if k = (i : ℕ) then R.coeff (i : ℕ) else 0) =
        if i = ⟨k, hk⟩ then R.coeff (i : ℕ) else 0 := by
      intro i
      by_cases hi : i = ⟨k, hk⟩
      · subst hi; simp
      · have hne : k ≠ (i : ℕ) := fun h => hi (Fin.ext h.symm)
        simp [hi, hne]
    simp_rw [hpt]
    simp
  · have h0 : ∀ i : Fin n, (if k = (i : ℕ) then R.coeff (i : ℕ) else 0) = 0 := by
      intro i
      have hne : k ≠ (i : ℕ) := by omega
      simp [hne]
    simp_rw [h0]
    simp only [Finset.sum_const_zero]
    symm
    exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hR (Nat.cast_le.mpr (Nat.le_of_not_lt hk)))

private lemma mul_modByMonic_eq_zero {F : Type*} [Field F] {M Q : Polynomial F} (hM : M.Monic) :
    (M * Q) %ₘ M = 0 :=
  (Polynomial.modByMonic_eq_zero_iff_dvd hM).mpr (dvd_mul_right M Q)

private lemma modByMonic_eq_of_dvd_sub {F : Type*} [Field F] {c A B : Polynomial F}
    (hc : c.Monic) (h : c ∣ A - B) : A %ₘ c = B %ₘ c := by
  rcases h with ⟨q, hq⟩
  have hA : A = B + c * q := by linear_combination hq
  rw [hA, Polynomial.add_modByMonic, mul_modByMonic_eq_zero hc, add_zero]

private lemma eq_of_degree_lt_of_dvd_sub {F : Type*} [Field F] {c A B : Polynomial F}
    (hc : c.Monic) (hA : A.degree < (c.natDegree : WithBot ℕ))
    (hB : B.degree < (c.natDegree : WithBot ℕ)) (hdvd : c ∣ A - B) : A = B := by
  have hdeg_c : (c.natDegree : WithBot ℕ) = c.degree := (Polynomial.degree_eq_natDegree hc.ne_zero).symm
  have hmod := modByMonic_eq_of_dvd_sub hc hdvd
  rw [(Polynomial.modByMonic_eq_self_iff hc).mpr (hdeg_c ▸ hA),
      (Polynomial.modByMonic_eq_self_iff hc).mpr (hdeg_c ▸ hB)] at hmod
  exact hmod

private lemma dvd_modByMonic_sub {F : Type*} [Field F] (A c : Polynomial F) :
    c ∣ A %ₘ c - A := by
  refine ⟨-(A /ₘ c), ?_⟩
  have h := Polynomial.modByMonic_add_div A c
  linear_combination h

private lemma isCoprime_of_dvd_sub {F : Type*} [Field F] {c u v : Polynomial F}
    (hu : IsCoprime u c) (hdvd : c ∣ u - v) : IsCoprime v c := by
  rcases hu with ⟨a, b, hab⟩
  rcases hdvd with ⟨k, hk⟩
  exact ⟨a, b + a * k, by linear_combination hab - a * hk⟩

private lemma modByMonic_mul_left {F : Type*} [Field F] {B c A : Polynomial F}
    (hB : B.Monic) (hc : c.Monic) :
    (c * A) %ₘ (B * c) = c * (A %ₘ B) := by
  have hBc : (B * c).Monic := hB.mul hc
  have hdeg : (c * (A %ₘ B)).degree < (B * c).degree := by
    by_cases h0 : A %ₘ B = 0
    · rw [h0, mul_zero, degree_zero]
      exact WithBot.bot_lt_coe _ |> fun h => by rwa [degree_eq_natDegree hBc.ne_zero]
    · rw [degree_mul, degree_mul, add_comm B.degree c.degree]
      have hlt : (A %ₘ B).degree < B.degree := degree_modByMonic_lt A hB
      have hc_deg : c.degree = (c.natDegree : WithBot ℕ) := degree_eq_natDegree hc.ne_zero
      rw [hc_deg]
      exact WithBot.add_lt_add_left (WithBot.coe_ne_bot) hlt
  have hdecomp : c * A = c * (A %ₘ B) + (B * c) * (A /ₘ B) := by
    have hdiv := (modByMonic_add_div A B).symm
    calc
      c * A = c * (A %ₘ B + B * (A /ₘ B)) := by rw [← hdiv]
      _ = c * (A %ₘ B) + (B * c) * (A /ₘ B) := by ring
  rw [hdecomp, add_modByMonic, mul_modByMonic_eq_zero hBc, add_zero, modByMonic_eq_self_iff hBc]
  exact hdeg

private lemma coeff_mul_top_of_degree_lt {F : Type*} [Field F] {c R : Polynomial F} {d : ℕ}
    (hc : c.Monic) (hd : 1 ≤ d) (hR : R.degree < (d : WithBot ℕ)) :
    (c * R).coeff (d + c.natDegree - 1) = R.coeff (d - 1) := by
  rw [coeff_mul]
  have hmem : (c.natDegree, d - 1) ∈ Finset.HasAntidiagonal.antidiagonal (d + c.natDegree - 1) := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    omega
  rw [Finset.sum_eq_single (c.natDegree, d - 1)]
  · have hlc : c.coeff c.natDegree = 1 := hc.leadingCoeff
    rw [hlc, one_mul]
  · intro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    by_cases hi : c.natDegree < i
    · rw [coeff_eq_zero_of_natDegree_lt hi, zero_mul]
    · have hj : d ≤ j := by
        by_contra hlt
        have hi_eq : i = c.natDegree := by omega
        have hj_eq : j = d - 1 := by omega
        exact hne (Prod.ext hi_eq hj_eq)
      have hR0 : R.coeff j = 0 := by
        refine coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hR ?_)
        exact WithBot.coe_le_coe.mpr hj
      rw [hR0, mul_zero]
  · intro hnot
    exact absurd hmem hnot

private lemma resChar_mul_left {F : Type*} [Field F] (ψ : AddChar F ℂ)
    {B c A : Polynomial F} (hB : B.Monic) (hc : c.Monic) :
    ψ (((c * A) %ₘ (B * c)).coeff ((B * c).natDegree - 1)) =
      ψ ((A %ₘ B).coeff (B.natDegree - 1)) := by
  by_cases hB0 : B.natDegree = 0
  · have hB1 : B = 1 := Polynomial.eq_one_of_monic_natDegree_zero hB hB0
    subst hB1
    rw [one_mul, modByMonic_one, mul_modByMonic_eq_zero hc]
    simp
  · have hd : 1 ≤ B.natDegree := by omega
    rw [modByMonic_mul_left hB hc, Polynomial.natDegree_mul hB.ne_zero hc.ne_zero]
    have hR : (A %ₘ B).degree < (B.natDegree : WithBot ℕ) := by
      rw [← degree_eq_natDegree hB.ne_zero]
      exact degree_modByMonic_lt A hB
    rw [coeff_mul_top_of_degree_lt hc hd hR]

private lemma resChar_add {F : Type*} [Field F] (ψ : AddChar F ℂ)
    {M A₁ A₂ : Polynomial F} :
    ψ (((A₁ + A₂) %ₘ M).coeff (M.natDegree - 1)) =
      ψ ((A₁ %ₘ M).coeff (M.natDegree - 1)) * ψ ((A₂ %ₘ M).coeff (M.natDegree - 1)) := by
  rw [add_modByMonic, coeff_add, AddChar.map_add_eq_mul]

private lemma mkV_add {F : Type*} [Field F] (k : ℕ) (z₁ z₂ : Fin k → F) :
    (∑ i : Fin k, C (z₁ i + z₂ i) * X ^ (i : ℕ)) =
      (∑ i : Fin k, C (z₁ i) * X ^ (i : ℕ)) + (∑ i : Fin k, C (z₂ i) * X ^ (i : ℕ)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, add_mul]

private lemma sum_eq_zero_of_shift {G : Type*} [AddCommGroup G] [Fintype G]
    (χ : G → ℂ) (hmul : ∀ x y, χ (x + y) = χ x * χ y)
    (z₀ : G) (hne : χ z₀ ≠ 1) :
    ∑ z : G, χ z = 0 := by
  have hshift : (∑ z : G, χ (z + z₀)) = ∑ z : G, χ z :=
    Equiv.sum_comp (Equiv.addRight z₀) χ
  have hfact : (∑ z : G, χ (z + z₀)) = (∑ z : G, χ z) * χ z₀ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => hmul z z₀
  have heq : (∑ z : G, χ z) * (χ z₀ - 1) = 0 := by
    have : (∑ z : G, χ z) * χ z₀ = ∑ z : G, χ z := hfact.symm.trans hshift
    linear_combination this
  exact (mul_eq_zero.mp heq).resolve_right (sub_ne_zero.mpr hne)

private lemma lift_orthog {F : Type*} [Field F] [Fintype F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (B c x m : Polynomial F) (hB : B.Monic) (hc : c.Monic) :
    (∑ z : Fin B.natDegree → F,
      ψ (((m * (x + c * ∑ i : Fin B.natDegree, C (z i) * X ^ (i : ℕ))) %ₘ (B * c)).coeff
        ((B * c).natDegree - 1))) =
    if B ∣ m then ((Fintype.card F : ℝ) : ℂ) ^ B.natDegree *
      ψ ((((m /ₘ B) * x) %ₘ c).coeff (c.natDegree - 1)) else 0 := by
  let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k v =>
    ∑ i : Fin k, C (v i) * X ^ (i : ℕ)
  let resChar : Polynomial F → Polynomial F → ℂ := fun M A =>
    ψ ((A %ₘ M).coeff (M.natDegree - 1))
  change (∑ z : Fin B.natDegree → F, resChar (B * c) (m * (x + c * mkV B.natDegree z))) = _
  have hsplit : ∀ z : Fin B.natDegree → F,
      resChar (B * c) (m * (x + c * mkV B.natDegree z)) =
        resChar (B * c) (m * x) * resChar B (m * mkV B.natDegree z) := by
    intro z
    have hmul : m * (x + c * mkV B.natDegree z) = m * x + c * (m * mkV B.natDegree z) := by ring
    rw [hmul]
    dsimp only [resChar]
    rw [resChar_add ψ, resChar_mul_left ψ hB hc]
  simp_rw [hsplit]
  rw [← Finset.mul_sum]
  by_cases hdvd : B ∣ m
  · simp only [hdvd, ↓reduceIte]
    have hinner : ∑ z : Fin B.natDegree → F, resChar B (m * mkV B.natDegree z) =
        ((Fintype.card F : ℝ) : ℂ) ^ B.natDegree := by
      have hpt : ∀ z : Fin B.natDegree → F, resChar B (m * mkV B.natDegree z) = 1 := by
        intro z
        rcases hdvd with ⟨Q, rfl⟩
        dsimp only [resChar]
        rw [mul_assoc, mul_modByMonic_eq_zero hB, Polynomial.coeff_zero, AddChar.map_zero_eq_one]
      simp_rw [hpt]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      push_cast
      rfl
    have houter : resChar (B * c) (m * x) = resChar c ((m /ₘ B) * x) := by
      rcases hdvd with ⟨Q, rfl⟩
      rw [Polynomial.mul_divByMonic_cancel_left Q hB, mul_assoc, mul_comm B c]
      dsimp only [resChar]
      exact resChar_mul_left ψ hc hB
    rw [hinner, houter, mul_comm]
  · simp only [hdvd, ↓reduceIte]
    have hB_pos : 1 ≤ B.natDegree := by
      by_contra h0
      have hdeg0 : B.natDegree = 0 := by omega
      have hB1 : B = 1 := Polynomial.eq_one_of_monic_natDegree_zero hB hdeg0
      exact hdvd (hB1 ▸ one_dvd m)
    have hpsi_ex : ∃ a : F, ψ a ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hψ
      ext a
      exact hall a
    rcases hpsi_ex with ⟨a, ha⟩
    set r : Polynomial F := m %ₘ B
    have hr_ne : r ≠ 0 := by
      intro h0
      have hdiv := Polynomial.modByMonic_add_div m B
      rw [show m %ₘ B = 0 from h0, zero_add] at hdiv
      exact hdvd ⟨m /ₘ B, hdiv.symm⟩
    have hr_lt : r.natDegree < B.natDegree := by
      have hlt := Polynomial.degree_modByMonic_lt m hB
      rw [Polynomial.degree_eq_natDegree hr_ne, Polynomial.degree_eq_natDegree hB.ne_zero] at hlt
      exact WithBot.coe_lt_coe.mp hlt
    let idx : Fin B.natDegree := ⟨B.natDegree - 1 - r.natDegree, by omega⟩
    let z₀ : Fin B.natDegree → F := fun i => if i = idx then a * r.leadingCoeff⁻¹ else 0
    have hmkV_z₀ : mkV B.natDegree z₀ =
        Polynomial.C (a * r.leadingCoeff⁻¹) * Polynomial.X ^ (idx : ℕ) := by
      dsimp only [mkV, z₀]
      have hpt : ∀ i : Fin B.natDegree,
          Polynomial.C (if i = idx then a * r.leadingCoeff⁻¹ else 0) * Polynomial.X ^ (i : ℕ) =
          if i = idx then Polynomial.C (a * r.leadingCoeff⁻¹) * Polynomial.X ^ (i : ℕ) else 0 := by
        intro i; split_ifs <;> simp
      simp_rw [hpt]; simp
    have hchi_mul : ∀ z₁ z₂ : Fin B.natDegree → F,
        resChar B (m * mkV B.natDegree (z₁ + z₂)) =
          resChar B (m * mkV B.natDegree z₁) * resChar B (m * mkV B.natDegree z₂) := by
      intro z₁ z₂
      have hadd : mkV B.natDegree (z₁ + z₂) = mkV B.natDegree z₁ + mkV B.natDegree z₂ :=
        mkV_add B.natDegree z₁ z₂
      rw [hadd, mul_add]
      exact resChar_add ψ
    have hchi_z₀ : resChar B (m * mkV B.natDegree z₀) = ψ a := by
      have hmod_eq : (m * mkV B.natDegree z₀) %ₘ B = r * mkV B.natDegree z₀ := by
        have hdiv := (Polynomial.modByMonic_add_div m B).symm
        have hdecomp : m * mkV B.natDegree z₀ =
            r * mkV B.natDegree z₀ + B * ((m /ₘ B) * mkV B.natDegree z₀) := by
          calc
            m * mkV B.natDegree z₀ = (r + B * (m /ₘ B)) * mkV B.natDegree z₀ := by rw [← hdiv]
            _ = r * mkV B.natDegree z₀ + B * ((m /ₘ B) * mkV B.natDegree z₀) := by ring
        rw [hdecomp, Polynomial.add_modByMonic, mul_modByMonic_eq_zero hB, add_zero,
          Polynomial.modByMonic_eq_self_iff hB, hmkV_z₀]
        by_cases ha0 : a * r.leadingCoeff⁻¹ = 0
        · rw [ha0, map_zero, zero_mul, mul_zero, Polynomial.degree_zero,
            Polynomial.degree_eq_natDegree hB.ne_zero]
          exact WithBot.bot_lt_coe _
        · have hdeg1 : (Polynomial.C (a * r.leadingCoeff⁻¹) * Polynomial.X ^ (idx : ℕ)).degree =
              ((idx : ℕ) : WithBot ℕ) := Polynomial.degree_C_mul_X_pow _ ha0
          rw [Polynomial.degree_mul, hdeg1, Polynomial.degree_eq_natDegree hr_ne,
            Polynomial.degree_eq_natDegree hB.ne_zero]
          exact WithBot.coe_lt_coe.mpr (by dsimp [idx]; omega)
      dsimp only [resChar]
      rw [hmod_eq, hmkV_z₀]
      have hcoeff : (r * (Polynomial.C (a * r.leadingCoeff⁻¹) * Polynomial.X ^ (idx : ℕ))).coeff
          (B.natDegree - 1) = a := by
        rw [mul_comm r, mul_assoc, Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ (idx : ℕ)),
          Polynomial.coeff_mul_X_pow']
        have hle : (idx : ℕ) ≤ B.natDegree - 1 := by dsimp [idx]; omega
        simp only [hle, ↓reduceIte]
        have hsub : B.natDegree - 1 - (idx : ℕ) = r.natDegree := by dsimp [idx]; omega
        rw [hsub]
        have hlc_ne : r.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr_ne
        change a * r.leadingCoeff⁻¹ * r.leadingCoeff = a
        rw [mul_assoc, inv_mul_cancel₀ hlc_ne, mul_one]
      rw [hcoeff]
    have hsum0 : ∑ z : Fin B.natDegree → F, resChar B (m * mkV B.natDegree z) = 0 :=
      sum_eq_zero_of_shift (fun z => resChar B (m * mkV B.natDegree z)) hchi_mul z₀ (hchi_z₀ ▸ ha)
    rw [hsum0, mul_zero]

private lemma primitive_det {F : Type*} [Field F] [Fintype F] (ψ : AddChar F ℂ)
    (c H m l : Polynomial F) (hc : c.Monic) :
    let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k v =>
      ∑ i : Fin k, C (v i) * X ^ (i : ℕ)
    let resChar : Polynomial F → Polynomial F → ℂ := fun c A =>
      ψ ((A %ₘ c).coeff (c.natDegree - 1))
    let modInv : Polynomial F → Polynomial F → Polynomial F := fun x c =>
      if h : IsCoprime x c then h.choose else 0
    let Kl : Polynomial F → Polynomial F → Polynomial F → ℂ := fun c a b =>
      ∑ x ∈ (Finset.univ : Finset (Fin c.natDegree → F)).filter
        (fun x => IsCoprime (mkV c.natDegree x) c),
        resChar c (a * mkV c.natDegree x + b * modInv (mkV c.natDegree x) c)
    (∑ x : Fin c.natDegree → F, ∑ y : Fin c.natDegree → F,
      if c ∣ mkV c.natDegree x * mkV c.natDegree y - H ∧ IsCoprime (mkV c.natDegree y) c
      then resChar c (m * mkV c.natDegree x + l * mkV c.natDegree y) else 0) =
    Kl c (H * m) l := by
  intro mkV resChar modInv Kl
  set n := c.natDegree
  have hdeg_c : c.degree = (n : WithBot ℕ) := Polynomial.degree_eq_natDegree hc.ne_zero
  have hmodInv_mul : ∀ {x : Polynomial F}, IsCoprime x c → c ∣ modInv x c * x - 1 := by
    intro x hx
    dsimp only [modInv]
    simp only [hx, ↓reduceDIte]
    rcases hx.choose_spec with ⟨b, hb⟩
    exact ⟨-b, by linear_combination hb⟩
  have hmodInv_cop : ∀ {x : Polynomial F}, IsCoprime x c → IsCoprime (modInv x c) c := by
    intro x hx
    rcases hmodInv_mul hx with ⟨k, hk⟩
    exact ⟨x, -k, by linear_combination hk⟩
  have hresChar_congr : ∀ {A B : Polynomial F}, c ∣ A - B → resChar c A = resChar c B := by
    intro A B hdvd
    dsimp only [resChar]
    rw [modByMonic_eq_of_dvd_sub hc hdvd]
  have hmkV_mod : ∀ P : Polynomial F,
      mkV n (fun i : Fin n => (P %ₘ c).coeff (i : ℕ)) = P %ₘ c := by
    intro P
    exact mkV_coeff_of_degree_lt (hdeg_c ▸ Polynomial.degree_modByMonic_lt P hc)
  rw [Finset.sum_comm]
  have hcollapse : ∀ y : Fin n → F,
      (∑ x : Fin n → F,
        if c ∣ mkV n x * mkV n y - H ∧ IsCoprime (mkV n y) c
        then resChar c (m * mkV n x + l * mkV n y) else 0) =
      if IsCoprime (mkV n y) c then
        resChar c ((H * m) * modInv (mkV n y) c + l * mkV n y)
      else 0 := by
    intro y
    by_cases hy : IsCoprime (mkV n y) c
    · simp only [hy, and_true, ↓reduceIte]
      set Y := mkV n y
      set Z := modInv Y c
      have hZY : c ∣ Z * Y - 1 := hmodInv_mul hy
      let x₀ : Fin n → F := fun i => ((H * Z) %ₘ c).coeff (i : ℕ)
      have hx₀_dvd : c ∣ mkV n x₀ - H * Z := by
        rw [hmkV_mod (H * Z)]
        exact dvd_modByMonic_sub (H * Z) c
      have hiff : ∀ x : Fin n → F, (c ∣ mkV n x * Y - H) ↔ x = x₀ := by
        intro x
        constructor
        · intro hx
          rcases hx with ⟨q₁, hq₁⟩
          rcases hZY with ⟨q₂, hq₂⟩
          rcases hx₀_dvd with ⟨q₃, hq₃⟩
          have hsub : c ∣ mkV n x - mkV n x₀ :=
            ⟨q₁ * Z - mkV n x * q₂ - q₃, by linear_combination Z * hq₁ - mkV n x * hq₂ - hq₃⟩
          exact mkV_inj n (eq_of_degree_lt_of_dvd_sub hc (mkV_degree_lt n x) (mkV_degree_lt n x₀) hsub)
        · intro hx
          subst hx
          rcases hx₀_dvd with ⟨q₁, hq₁⟩
          rcases hZY with ⟨q₂, hq₂⟩
          exact ⟨q₁ * Y + H * q₂, by linear_combination Y * hq₁ + H * hq₂⟩
      have hpt : ∀ x : Fin n → F,
          (if c ∣ mkV n x * Y - H then resChar c (m * mkV n x + l * Y) else 0) =
          if x = x₀ then resChar c (m * mkV n x + l * Y) else 0 := fun x => by simp only [hiff x]
      simp_rw [hpt]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      apply hresChar_congr
      rcases hx₀_dvd with ⟨q, hq⟩
      exact ⟨m * q, by linear_combination m * hq⟩
    · simp only [hy, and_false, ↓reduceIte, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun y _ => hcollapse y, ← Finset.sum_filter]
  dsimp only [Kl]
  let inv : (Fin n → F) → (Fin n → F) := fun y i => ((modInv (mkV n y) c) %ₘ c).coeff (i : ℕ)
  have hinv_dvd : ∀ y : Fin n → F, c ∣ mkV n (inv y) - modInv (mkV n y) c := by
    intro y
    rw [hmkV_mod (modInv (mkV n y) c)]
    exact dvd_modByMonic_sub (modInv (mkV n y) c) c
  have hinv_mem : ∀ y : Fin n → F, IsCoprime (mkV n y) c → IsCoprime (mkV n (inv y)) c := by
    intro y hy
    rcases hinv_dvd y with ⟨q, hq⟩
    exact isCoprime_of_dvd_sub (hmodInv_cop hy) ⟨-q, by linear_combination -hq⟩
  have hinv_invol : ∀ y : Fin n → F, IsCoprime (mkV n y) c → inv (inv y) = y := by
    intro y hy
    have hy' : IsCoprime (mkV n (inv y)) c := hinv_mem y hy
    rcases hinv_dvd y with ⟨q₁, hq₁⟩
    rcases hmodInv_mul hy with ⟨q₂, hq₂⟩
    rcases hinv_dvd (inv y) with ⟨q₃, hq₃⟩
    rcases hmodInv_mul hy' with ⟨q₄, hq₄⟩
    have hsub : c ∣ mkV n (inv (inv y)) - mkV n y :=
      ⟨-mkV n (inv (inv y)) * (q₁ * mkV n y + q₂) + (q₃ * mkV n (inv y) + q₄) * mkV n y, by
        linear_combination -mkV n (inv (inv y)) * (mkV n y * hq₁ + hq₂) +
          (mkV n (inv y) * hq₃ + hq₄) * mkV n y⟩
    exact mkV_inj n (eq_of_degree_lt_of_dvd_sub hc (mkV_degree_lt n _) (mkV_degree_lt n _) hsub)
  refine Finset.sum_bij (fun y _ => inv y) ?_ ?_ ?_ ?_
  · intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinv_mem y (Finset.mem_filter.mp hy).2⟩
  · intro y₁ hy₁ y₂ hy₂ heq
    rw [← hinv_invol y₁ (Finset.mem_filter.mp hy₁).2, ← hinv_invol y₂ (Finset.mem_filter.mp hy₂).2, heq]
  · intro x hx
    have hx' : IsCoprime (mkV n x) c := (Finset.mem_filter.mp hx).2
    exact ⟨inv x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinv_mem x hx'⟩, hinv_invol x hx'⟩
  · intro y hy
    have hy' : IsCoprime (mkV n y) c := (Finset.mem_filter.mp hy).2
    have hiy' : IsCoprime (mkV n (inv y)) c := hinv_mem y hy'
    apply hresChar_congr
    rcases hinv_dvd y with ⟨q₁, hq₁⟩
    rcases hmodInv_mul hy' with ⟨q₂, hq₂⟩
    rcases hmodInv_mul hiy' with ⟨q₃, hq₃⟩
    have hinv2_sub : c ∣ mkV n y - modInv (mkV n (inv y)) c :=
      ⟨modInv (mkV n (inv y)) c * (q₁ * mkV n y + q₂) - q₃ * mkV n y, by
        linear_combination modInv (mkV n (inv y)) c * (mkV n y * hq₁ + hq₂) - mkV n y * hq₃⟩
    rcases hinv2_sub with ⟨q₄, hq₄⟩
    exact ⟨-(H * m) * q₁ + l * q₄, by linear_combination -(H * m) * hq₁ + l * hq₄⟩

private lemma associated_monic_eq {F : Type*} [Field F] {P Q : Polynomial F}
    (hP : P.Monic) (hQ : Q.Monic) (hA : Associated P Q) : P = Q := by
  rcases hA with ⟨u, hu⟩
  have hlc := congrArg Polynomial.leadingCoeff hu
  rw [leadingCoeff_mul, hP.leadingCoeff, hQ.leadingCoeff, one_mul] at hlc
  have hdeg : (u : Polynomial F).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
  have hu1 : (u : Polynomial F) = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    have hcoeff : (u : Polynomial F).coeff 0 = 1 := by rw [← hdeg]; exact hlc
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
      have heq : P = Q := associated_monic_eq hP.2 hQ.2 (assoc_of_dvd_irred hP.1 hQ.1 hPQ)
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
    · have hcop : IsRelPrime q P :=
        hq_irred.isRelPrime_iff_not_dvd.mpr fun hd =>
          hndvd ((assoc_of_dvd_irred hq_irred hP.1 hd).symm.dvd.trans hqS)
      exact hq_irred.not_isUnit (hs_sf q ((hcop.mul_left hcop).dvd_of_dvd_mul_left hq2))

private lemma mem_divs_iff {F : Type*} [Field F] [Fintype F] {H B : Polynomial F} (hH : H ≠ 0) :
    B ∈ (Finset.range (H.natDegree + 1)).biUnion (fun k =>
      ((Finset.univ : Finset (Fin k → F)).image (fun c => X ^ k + ∑ i : Fin k, C (c i) * X ^ (i : ℕ))).filter
        (fun D => D ∣ H)) ↔ B.Monic ∧ B ∣ H := by
  constructor
  · intro h
    rcases Finset.mem_biUnion.mp h with ⟨k, _, hk⟩
    rcases Finset.mem_filter.mp hk with ⟨himg, hdvd⟩
    rcases Finset.mem_image.mp himg with ⟨c, _, rfl⟩
    exact ⟨mkM_monic k c, hdvd⟩
  · rintro ⟨hB_monic, hB_dvd⟩
    have hdeg : B.natDegree ≤ H.natDegree := Polynomial.natDegree_le_of_dvd hB_dvd hH
    refine Finset.mem_biUnion.mpr ⟨B.natDegree, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_filter.mpr ⟨?_, hB_dvd⟩
    refine Finset.mem_image.mpr ⟨fun i => B.coeff (i : ℕ), Finset.mem_univ _, mkM_coeff_eq hB_monic⟩

private lemma sum_powerset_neg_one {α : Type*} (s : Finset α) :
    (∑ T ∈ s.powerset, (-1 : ℤ) ^ T.card) = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
    simp only [hne, ↓reduceIte]
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hpt : ∀ T ∈ s.powerset, (-1 : ℤ) ^ (insert a T).card = -((-1 : ℤ) ^ T.card) := by
          intro T hT
          have haT : a ∉ T := fun h => has (Finset.mem_powerset.mp hT h)
          rw [Finset.card_insert_of_notMem haT, pow_succ]
          ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_neg_distrib, add_neg_cancel]
      · intro T₁ hT₁ T₂ hT₂ heq
        have ha₁ : a ∉ T₁ := fun h => has (Finset.mem_powerset.mp hT₁ h)
        have ha₂ : a ∉ T₂ := fun h => has (Finset.mem_powerset.mp hT₂ h)
        have h1 := congrArg (fun u => u.erase a) heq
        simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using h1
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨U, _, rfl⟩
      exact has (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a U))

private lemma card_factors_prod_distinct {F : Type*} [Field F]
    (T : Finset (Polynomial F)) (hT : ∀ P ∈ T, Irreducible P ∧ P.Monic) :
    (normalizedFactors (∏ P ∈ T, P)).card = T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert P s hPs ih =>
    rw [Finset.prod_insert hPs, Finset.card_insert_of_notMem hPs]
    have hP := hT P (Finset.mem_insert_self P s)
    have hs_ne : ∏ Q ∈ s, Q ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun Q hQ => (hT Q (Finset.mem_insert_of_mem hQ)).1.ne_zero
    rw [normalizedFactors_mul hP.1.ne_zero hs_ne, Multiset.card_add,
      normalizedFactors_irreducible hP.1, Multiset.card_singleton,
      ih fun Q hQ => hT Q (Finset.mem_insert_of_mem hQ), add_comm]

private lemma sum_moebius_divs {F : Type*} [Field F] [Fintype F]
    {g : Polynomial F} (hg : g.Monic) :
    (∑ B ∈ (Finset.range (g.natDegree + 1)).biUnion (fun k =>
      ((Finset.univ : Finset (Fin k → F)).image (fun c => X ^ k + ∑ i : Fin k, C (c i) * X ^ (i : ℕ))).filter
        (fun D => D ∣ g)), (moebius B : ℤ)) = if g = 1 then 1 else 0 := by
  set Dg := (Finset.range (g.natDegree + 1)).biUnion (fun k =>
    ((Finset.univ : Finset (Fin k → F)).image (fun c => X ^ k + ∑ i : Fin k, C (c i) * X ^ (i : ℕ))).filter
      (fun D => D ∣ g))
  set S := (normalizedFactors g).toFinset
  have hS : ∀ P ∈ S, Irreducible P ∧ P.Monic := fun P hP =>
    ⟨irreducible_of_normalized_factor P (Multiset.mem_toFinset.mp hP),
     monic_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hP)⟩
  have hfilt : (∑ B ∈ Dg, moebius B) = ∑ B ∈ Dg.filter Squarefree, moebius B := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases hsf : Squarefree B
    · simp [hsf]
    · simp [hsf, moebius_of_not_squarefree hsf]
  rw [hfilt]
  have hbij : (∑ B ∈ Dg.filter Squarefree, moebius B) = ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card := by
    symm
    refine Finset.sum_bij (fun T _ => ∏ P ∈ T, P) ?_ ?_ ?_ ?_
    · intro T hT
      have hT_sub : T ⊆ S := Finset.mem_powerset.mp hT
      have hT_prop : ∀ P ∈ T, Irreducible P ∧ P.Monic := fun P hP => hS P (hT_sub hP)
      have hmon : (∏ P ∈ T, P).Monic := Polynomial.monic_prod_of_monic _ _ fun P hP => (hT_prop P hP).2
      have hsf : Squarefree (∏ P ∈ T, P) := squarefree_prod_distinct_irred T hT_prop
      have hdvd : (∏ P ∈ T, P) ∣ g := by
        have hle : T.val ≤ normalizedFactors g := by
          refine Multiset.le_iff_count.mpr fun P => ?_
          by_cases hP : P ∈ T
          · have h1 : T.val.count P = 1 := Multiset.count_eq_one_of_mem T.nodup hP
            have h2 : 0 < (normalizedFactors g).count P :=
              Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hT_sub hP))
            omega
          · simp [Multiset.count_eq_zero.mpr hP]
        have hprod := Multiset.prod_dvd_prod_of_le hle
        have hpeq : (∏ P ∈ T, P) = T.val.prod := by
          change (T.val.map id).prod = T.val.prod
          simp
        rw [hpeq]
        exact hprod.trans (prod_normalizedFactors hg.ne_zero).dvd
      exact Finset.mem_filter.mpr ⟨(mem_divs_iff hg.ne_zero).mpr ⟨hmon, hdvd⟩, hsf⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      have hsub₁ := Finset.mem_powerset.mp hT₁
      have hsub₂ := Finset.mem_powerset.mp hT₂
      ext P
      constructor
      · intro hP
        have hP_prop := hS P (hsub₁ hP)
        have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_prop.1
        have hdvd : P ∣ ∏ Q ∈ T₂, Q := heq ▸ Finset.dvd_prod_of_mem _ hP
        rcases prime_dvd_finset_prod hprime T₂ hdvd with ⟨Q, hQT₂, hPQ⟩
        have hQ_prop := hS Q (hsub₂ hQT₂)
        have hPQ_eq : P = Q := associated_monic_eq hP_prop.2 hQ_prop.2 (assoc_of_dvd_irred hP_prop.1 hQ_prop.1 hPQ)
        exact hPQ_eq ▸ hQT₂
      · intro hP
        have hP_prop := hS P (hsub₂ hP)
        have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_prop.1
        have hdvd : P ∣ ∏ Q ∈ T₁, Q := heq.symm ▸ Finset.dvd_prod_of_mem _ hP
        rcases prime_dvd_finset_prod hprime T₁ hdvd with ⟨Q, hQT₁, hPQ⟩
        have hQ_prop := hS Q (hsub₁ hQT₁)
        have hPQ_eq : P = Q := associated_monic_eq hP_prop.2 hQ_prop.2 (assoc_of_dvd_irred hP_prop.1 hQ_prop.1 hPQ)
        exact hPQ_eq ▸ hQT₁
    · intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBDg, hB_sf⟩
      rcases (mem_divs_iff hg.ne_zero).mp hBDg with ⟨hB_monic, hB_dvd⟩
      let T := (normalizedFactors B).toFinset
      have hT_sub : T ⊆ S := by
        intro P hP
        have hP_mem := Multiset.mem_toFinset.mp hP
        rcases hB_dvd with ⟨Q, hQ⟩
        have hQ_ne : Q ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hQ; exact hg.ne_zero hQ
        have hmul := normalizedFactors_mul hB_monic.ne_zero hQ_ne
        rw [← hQ] at hmul
        exact Multiset.mem_toFinset.mpr (hmul ▸ Multiset.mem_add.mpr (Or.inl hP_mem))
      have hnodup : (normalizedFactors B).Nodup := by
        rw [Multiset.nodup_iff_count_le_one]
        intro P
        by_contra hgt
        have h2 : 2 ≤ (normalizedFactors B).count P := by omega
        have hmem : P ∈ normalizedFactors B := Multiset.count_pos.mp (by omega)
        have hirr := irreducible_of_normalized_factor P hmem
        have hsub : Multiset.replicate 2 P ≤ normalizedFactors B :=
          Multiset.le_iff_count.mpr fun x => by
            by_cases hx : x = P
            · subst hx; simpa using h2
            · simp [hx]
        have hdvd : P * P ∣ B := by
          have h1 := Multiset.prod_dvd_prod_of_le hsub
          simp only [Multiset.prod_replicate, sq] at h1
          exact h1.trans (prod_normalizedFactors hB_monic.ne_zero).dvd
        exact hirr.not_isUnit (hB_sf P hdvd)
      have hprod : ∏ P ∈ T, P = B := by
        have h1 : (∏ P ∈ T, P) = (normalizedFactors B).prod := by
          dsimp only [T]
          change ((normalizedFactors B).toFinset.val.map id).prod = (normalizedFactors B).prod
          rw [Multiset.map_id, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
        have hmon : (normalizedFactors B).prod.Monic := by
          rw [← h1]
          exact Polynomial.monic_prod_of_monic _ _ fun P hP => (hS P (hT_sub hP)).2
        rw [h1]
        exact associated_monic_eq hmon hB_monic (prod_normalizedFactors hB_monic.ne_zero)
      exact ⟨T, Finset.mem_powerset.mpr hT_sub, hprod⟩
    · intro T hT
      have hT_prop : ∀ P ∈ T, Irreducible P ∧ P.Monic := fun P hP => hS P (Finset.mem_powerset.mp hT hP)
      have hsf := squarefree_prod_distinct_irred T hT_prop
      rw [hsf.moebius_eq]
      have hcard : (factors (∏ P ∈ T, P)).card = T.card := by
        have h1 : (factors (∏ P ∈ T, P)).card = (normalizedFactors (∏ P ∈ T, P)).card := by
          simp [normalizedFactors]
        rw [h1, card_factors_prod_distinct T hT_prop]
      rw [hcard]
  rw [hbij, sum_powerset_neg_one]
  have hiff : S = ∅ ↔ g = 1 := by
    constructor
    · intro h0
      have hnf0 : normalizedFactors g = 0 := by
        ext P
        have hnot : P ∉ normalizedFactors g := fun hmem =>
          (h0 ▸ Finset.notMem_empty P) (Multiset.mem_toFinset.mpr hmem)
        simp [Multiset.count_eq_zero.mpr hnot]
      have hassoc := prod_normalizedFactors hg.ne_zero
      rw [hnf0, Multiset.prod_zero] at hassoc
      exact (associated_monic_eq monic_one hg hassoc).symm
    · intro hg1
      subst hg1
      simp [S]
  simp only [hiff]

private lemma moebius_coprime_indicator {F : Type*} [Field F] [Fintype F]
    {c Y : Polynomial F} (hc : c.Monic) :
    (∑ B ∈ (Finset.range (c.natDegree + 1)).biUnion (fun k =>
      ((Finset.univ : Finset (Fin k → F)).image (fun v => X ^ k + ∑ i : Fin k, C (v i) * X ^ (i : ℕ))).filter
        (fun D => D ∣ c)),
      if B ∣ Y then (moebius B : ℂ) else 0) = if IsCoprime Y c then 1 else 0 := by
  set Dc := (Finset.range (c.natDegree + 1)).biUnion (fun k =>
    ((Finset.univ : Finset (Fin k → F)).image (fun v => X ^ k + ∑ i : Fin k, C (v i) * X ^ (i : ℕ))).filter
      (fun D => D ∣ c))
  set g := normalize (EuclideanDomain.gcd Y c)
  have hgcd_ne : EuclideanDomain.gcd Y c ≠ 0 := by
    intro h0
    have hd : EuclideanDomain.gcd Y c ∣ c := EuclideanDomain.gcd_dvd_right Y c
    rw [h0, zero_dvd_iff] at hd
    exact hc.ne_zero hd
  have hg_monic : g.Monic := Polynomial.monic_normalize hgcd_ne
  have hg_dvd_c : g ∣ c := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right Y c)
  set Dg := (Finset.range (g.natDegree + 1)).biUnion (fun k =>
    ((Finset.univ : Finset (Fin k → F)).image (fun v => X ^ k + ∑ i : Fin k, C (v i) * X ^ (i : ℕ))).filter
      (fun D => D ∣ g))
  have hfilt_eq : Dc.filter (fun B => B ∣ Y) = Dg := by
    ext B
    simp only [Finset.mem_filter, Dc, Dg, mem_divs_iff hc.ne_zero, mem_divs_iff hg_monic.ne_zero]
    constructor
    · rintro ⟨⟨hBm, hBc⟩, hBY⟩
      exact ⟨hBm, (EuclideanDomain.dvd_gcd hBY hBc).trans (normalize_associated _).symm.dvd⟩
    · rintro ⟨hBm, hBg⟩
      exact ⟨⟨hBm, hBg.trans hg_dvd_c⟩,
        hBg.trans ((normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left Y c))⟩
  rw [← Finset.sum_filter, hfilt_eq]
  have hsum_int : (∑ B ∈ Dg, (moebius B : ℂ)) = ((∑ B ∈ Dg, moebius B : ℤ) : ℂ) := by
    push_cast; rfl
  rw [hsum_int, sum_moebius_divs hg_monic]
  have hg1_iff : g = 1 ↔ IsCoprime Y c := by
    constructor
    · intro hg1
      have hu : IsUnit (EuclideanDomain.gcd Y c) := by
        have hassoc : Associated (EuclideanDomain.gcd Y c) 1 := hg1 ▸ (normalize_associated _).symm
        exact isUnit_of_dvd_one hassoc.dvd
      rcases hu with ⟨u, hu⟩
      have hbez := EuclideanDomain.gcd_eq_gcd_ab Y c
      refine ⟨EuclideanDomain.gcdA Y c * (u⁻¹ : (Polynomial F)ˣ),
              EuclideanDomain.gcdB Y c * (u⁻¹ : (Polynomial F)ˣ), ?_⟩
      have hmul : (EuclideanDomain.gcdA Y c * Y + EuclideanDomain.gcdB Y c * c) *
          ((u⁻¹ : (Polynomial F)ˣ) : Polynomial F) = 1 := by
        have h1 : Y * EuclideanDomain.gcdA Y c + c * EuclideanDomain.gcdB Y c = u :=
          hbez.symm.trans hu.symm
        calc
          (EuclideanDomain.gcdA Y c * Y + EuclideanDomain.gcdB Y c * c) *
              ((u⁻¹ : (Polynomial F)ˣ) : Polynomial F)
              = (Y * EuclideanDomain.gcdA Y c + c * EuclideanDomain.gcdB Y c) *
                ((u⁻¹ : (Polynomial F)ˣ) : Polynomial F) := by ring
          _ = (u : Polynomial F) * ((u⁻¹ : (Polynomial F)ˣ) : Polynomial F) := by rw [h1]
          _ = 1 := u.mul_inv
      linear_combination hmul
    · intro hcop
      have hu : IsUnit (EuclideanDomain.gcd Y c) := by
        rcases hcop with ⟨a, b, hab⟩
        refine isUnit_of_dvd_one ?_
        rw [← hab]
        exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left Y c) a)
                      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right Y c) b)
      have hassoc : Associated g 1 :=
        (normalize_associated _).trans (associated_one_iff_isUnit.mpr hu)
      exact associated_monic_eq hg_monic monic_one hassoc
  by_cases hc_cop : IsCoprime Y c
  · simp [hg1_iff.mpr hc_cop, hc_cop]
  · have hne : g ≠ 1 := fun h => hc_cop (hg1_iff.mp h)
    simp [hne, hc_cop]

private lemma inner_B_eval {F : Type*} [Field F] [Fintype F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (c H m l B : Polynomial F) (hc : c.Monic) (hB_monic : B.Monic) (hBc : B ∣ c) (hBH : B ∣ H) :
    let q : ℝ := (Fintype.card F : ℝ)
    let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
      ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    let resChar : Polynomial F → Polynomial F → ℂ := fun c A =>
      ψ ((A %ₘ c).coeff (c.natDegree - 1))
    let U : Polynomial F → Polynomial F → Polynomial F → Polynomial F → ℂ := fun c H m l =>
      ∑ x : Fin c.natDegree → F, ∑ y : Fin c.natDegree → F,
        if c ∣ mkV _ x * mkV _ y - H then resChar c (m * mkV _ x + l * mkV _ y) else 0
    (∑ x : Fin c.natDegree → F, ∑ y : Fin c.natDegree → F,
      if c ∣ mkV c.natDegree x * mkV c.natDegree y - H ∧ B ∣ mkV c.natDegree y
      then resChar c (m * mkV c.natDegree x + l * mkV c.natDegree y) else 0) =
    if B ∣ m then (q : ℂ) ^ B.natDegree * U (c /ₘ B) (H /ₘ B) (m /ₘ B) l else 0 := by
  intro q mkV resChar U
  set c' := c /ₘ B
  set H' := H /ₘ B
  have hBc'_eq : B * c' = c := by
    rcases hBc with ⟨Q, hQ⟩
    have hdiv : c' = Q := by dsimp only [c']; rw [hQ, Polynomial.mul_divByMonic_cancel_left Q hB_monic]
    rw [hdiv, ← hQ]
  have hBH'_eq : B * H' = H := by
    rcases hBH with ⟨Q, hQ⟩
    have hdiv : H' = Q := by dsimp only [H']; rw [hQ, Polynomial.mul_divByMonic_cancel_left Q hB_monic]
    rw [hdiv, ← hQ]
  have hc'_ne : c' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hBc'_eq; exact hc.ne_zero hBc'_eq.symm
  have hc'_monic : c'.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hBc'_eq
    rw [Polynomial.leadingCoeff_mul, hB_monic.leadingCoeff, hc.leadingCoeff, one_mul] at hlc
    exact hlc
  have hdeg_sum : c.natDegree = B.natDegree + c'.natDegree := by
    rw [← hBc'_eq, Polynomial.natDegree_mul hB_monic.ne_zero hc'_monic.ne_zero]
  -- Step 1: reindex y with B ∣ mkV y as y' : Fin c'.natDegree → F with mkV y = B * mkV y'
  have hy_reindex : ∀ x : Fin c.natDegree → F,
      (∑ y : Fin c.natDegree → F,
        if c ∣ mkV c.natDegree x * mkV c.natDegree y - H ∧ B ∣ mkV c.natDegree y
        then resChar c (m * mkV c.natDegree x + l * mkV c.natDegree y) else 0) =
      ∑ y' : Fin c'.natDegree → F,
        if c' ∣ mkV c.natDegree x * mkV c'.natDegree y' - H'
        then resChar c (m * mkV c.natDegree x + l * (B * mkV c'.natDegree y')) else 0 := by
    intro x
    have hrew : (∑ y : Fin c.natDegree → F,
        if c ∣ mkV c.natDegree x * mkV c.natDegree y - H ∧ B ∣ mkV c.natDegree y
        then resChar c (m * mkV c.natDegree x + l * mkV c.natDegree y) else 0) =
        ∑ y ∈ (Finset.univ : Finset (Fin c.natDegree → F)).filter (fun y => B ∣ mkV c.natDegree y),
          if c ∣ mkV c.natDegree x * mkV c.natDegree y - H
          then resChar c (m * mkV c.natDegree x + l * mkV c.natDegree y) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => by by_cases h1 : B ∣ mkV c.natDegree y <;> by_cases h2 : c ∣ mkV c.natDegree x * mkV c.natDegree y - H <;> simp [h1, h2]
    rw [hrew]
    symm
    refine Finset.sum_bij
      (fun (y' : Fin c'.natDegree → F) _ =>
        fun i : Fin c.natDegree => (B * mkV c'.natDegree y').coeff (i : ℕ))
      ?_ ?_ ?_ ?_
    · intro y' _
      have hdeg : (B * mkV c'.natDegree y').degree < (c.natDegree : WithBot ℕ) := by
        by_cases h0 : mkV c'.natDegree y' = 0
        · rw [h0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
        · rw [degree_mul, degree_eq_natDegree hB_monic.ne_zero, hdeg_sum, Nat.cast_add]
          exact WithBot.add_lt_add_left WithBot.coe_ne_bot (mkV_degree_lt c'.natDegree y')
      have heq := mkV_coeff_of_degree_lt hdeg
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change B ∣ mkV c.natDegree (fun i => (B * mkV c'.natDegree y').coeff (i : ℕ))
      rw [show mkV c.natDegree (fun i => (B * mkV c'.natDegree y').coeff (i : ℕ)) =
        B * mkV c'.natDegree y' from heq]
      exact dvd_mul_right _ _
    · intro y₁ _ y₂ _ heq
      have hdeg₁ : (B * mkV c'.natDegree y₁).degree < (c.natDegree : WithBot ℕ) := by
        by_cases h0 : mkV c'.natDegree y₁ = 0
        · rw [h0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
        · rw [degree_mul, degree_eq_natDegree hB_monic.ne_zero, hdeg_sum, Nat.cast_add]
          exact WithBot.add_lt_add_left WithBot.coe_ne_bot (mkV_degree_lt c'.natDegree y₁)
      have hdeg₂ : (B * mkV c'.natDegree y₂).degree < (c.natDegree : WithBot ℕ) := by
        by_cases h0 : mkV c'.natDegree y₂ = 0
        · rw [h0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
        · rw [degree_mul, degree_eq_natDegree hB_monic.ne_zero, hdeg_sum, Nat.cast_add]
          exact WithBot.add_lt_add_left WithBot.coe_ne_bot (mkV_degree_lt c'.natDegree y₂)
      have h1 := mkV_coeff_of_degree_lt hdeg₁
      have h2 := mkV_coeff_of_degree_lt hdeg₂
      have hmul : B * mkV c'.natDegree y₁ = B * mkV c'.natDegree y₂ := by
        rw [← h1, ← h2]
        exact congrArg (mkV c.natDegree) heq
      exact mkV_inj c'.natDegree (mul_left_cancel₀ hB_monic.ne_zero hmul)
    · intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨Q, hQ⟩
      have hQ_deg : Q.degree < (c'.natDegree : WithBot ℕ) := by
        by_cases h0 : Q = 0
        · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
        · have hlt : (mkV c.natDegree y).degree < (c.natDegree : WithBot ℕ) :=
            mkV_degree_lt c.natDegree y
          rw [hQ, degree_mul, degree_eq_natDegree hB_monic.ne_zero, hdeg_sum, Nat.cast_add] at hlt
          rw [degree_eq_natDegree h0] at hlt ⊢
          have hnat : B.natDegree + Q.natDegree < B.natDegree + c'.natDegree := by
            exact_mod_cast hlt
          exact Nat.cast_lt.mpr (by omega)
      let y' : Fin c'.natDegree → F := fun i => Q.coeff (i : ℕ)
      have hy'_eq : mkV c'.natDegree y' = Q := mkV_coeff_of_degree_lt hQ_deg
      refine ⟨y', Finset.mem_univ _, ?_⟩
      apply mkV_inj c.natDegree
      have hdeg : (B * mkV c'.natDegree y').degree < (c.natDegree : WithBot ℕ) := by
        rw [hy'_eq, ← hQ]
        exact mkV_degree_lt c.natDegree y
      exact (mkV_coeff_of_degree_lt hdeg).trans (by rw [hy'_eq, ← hQ])
    · intro y' _
      have hdeg : (B * mkV c'.natDegree y').degree < (c.natDegree : WithBot ℕ) := by
        by_cases h0 : mkV c'.natDegree y' = 0
        · rw [h0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
        · rw [degree_mul, degree_eq_natDegree hB_monic.ne_zero, hdeg_sum, Nat.cast_add]
          exact WithBot.add_lt_add_left WithBot.coe_ne_bot (mkV_degree_lt c'.natDegree y')
      have heq : mkV c.natDegree (fun i => (B * mkV c'.natDegree y').coeff (i : ℕ)) =
          B * mkV c'.natDegree y' := mkV_coeff_of_degree_lt hdeg
      rw [heq]
      have hiff : (c' ∣ mkV c.natDegree x * mkV c'.natDegree y' - H') ↔
          (c ∣ mkV c.natDegree x * (B * mkV c'.natDegree y') - H) := by
        set X := mkV c.natDegree x
        rw [← hBc'_eq, ← hBH'_eq]
        have hfact : X * (B * mkV c'.natDegree y') - B * H' =
            B * (X * mkV c'.natDegree y' - H') := by ring
        rw [hfact, mul_dvd_mul_iff_left hB_monic.ne_zero]
      simp only [hiff]
  simp_rw [hy_reindex]
  -- Step 2: reindex x : Fin c.natDegree → F as (x', z) ∈ (Fin c'.natDegree → F) × (Fin B.natDegree → F)
  have hx_reindex : (∑ x : Fin c.natDegree → F, ∑ y' : Fin c'.natDegree → F,
      if c' ∣ mkV c.natDegree x * mkV c'.natDegree y' - H'
      then resChar c (m * mkV c.natDegree x + l * (B * mkV c'.natDegree y')) else 0) =
      ∑ p : (Fin c'.natDegree → F) × (Fin B.natDegree → F), ∑ y' : Fin c'.natDegree → F,
        if c' ∣ (mkV c'.natDegree p.1 + c' * mkV B.natDegree p.2) * mkV c'.natDegree y' - H'
        then resChar c (m * (mkV c'.natDegree p.1 + c' * mkV B.natDegree p.2) +
          l * (B * mkV c'.natDegree y')) else 0 := by
    symm
    refine Finset.sum_bij
      (fun (p : (Fin c'.natDegree → F) × (Fin B.natDegree → F)) _ =>
        fun i : Fin c.natDegree => (mkV c'.natDegree p.1 + c' * mkV B.natDegree p.2).coeff (i : ℕ))
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ _ p₂ _ heq
      have hdeg_p : ∀ p : (Fin c'.natDegree → F) × (Fin B.natDegree → F),
          (mkV c'.natDegree p.1 + c' * mkV B.natDegree p.2).degree < (c.natDegree : WithBot ℕ) := by
        intro p
        refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · exact (mkV_degree_lt c'.natDegree p.1).trans_le (Nat.cast_le.mpr (by omega))
        · by_cases h0 : mkV B.natDegree p.2 = 0
          · rw [h0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
          · rw [degree_mul, degree_eq_natDegree hc'_monic.ne_zero, hdeg_sum, Nat.cast_add, add_comm]
            exact WithBot.add_lt_add_right WithBot.coe_ne_bot (mkV_degree_lt B.natDegree p.2)
      have hpol : mkV c'.natDegree p₁.1 + c' * mkV B.natDegree p₁.2 =
          mkV c'.natDegree p₂.1 + c' * mkV B.natDegree p₂.2 := by
        rw [← mkV_coeff_of_degree_lt (hdeg_p p₁), ← mkV_coeff_of_degree_lt (hdeg_p p₂)]
        exact congrArg (mkV c.natDegree) heq
      have hmod : mkV c'.natDegree p₁.1 = mkV c'.natDegree p₂.1 := by
        have h1 := congrArg (fun P => P %ₘ c') hpol
        simp only [add_modByMonic, mul_modByMonic_eq_zero hc'_monic, add_zero] at h1
        have hlt₁ : (mkV c'.natDegree p₁.1).degree < c'.degree :=
          (degree_eq_natDegree hc'_monic.ne_zero).symm ▸ mkV_degree_lt c'.natDegree p₁.1
        have hlt₂ : (mkV c'.natDegree p₂.1).degree < c'.degree :=
          (degree_eq_natDegree hc'_monic.ne_zero).symm ▸ mkV_degree_lt c'.natDegree p₂.1
        rwa [(modByMonic_eq_self_iff hc'_monic).mpr hlt₁,
             (modByMonic_eq_self_iff hc'_monic).mpr hlt₂] at h1
      have hp1 : p₁.1 = p₂.1 := mkV_inj c'.natDegree hmod
      have hmul : c' * mkV B.natDegree p₁.2 = c' * mkV B.natDegree p₂.2 := by
        rw [hmod] at hpol
        linear_combination hpol
      have hp2 : p₁.2 = p₂.2 := mkV_inj B.natDegree (mul_left_cancel₀ hc'_monic.ne_zero hmul)
      exact Prod.ext hp1 hp2
    · intro x _
      set R := mkV c.natDegree x %ₘ c'
      set Q := mkV c.natDegree x /ₘ c'
      have hR_deg : R.degree < (c'.natDegree : WithBot ℕ) :=
        (degree_eq_natDegree hc'_monic.ne_zero) ▸ degree_modByMonic_lt _ hc'_monic
      have hQ_deg : Q.degree < (B.natDegree : WithBot ℕ) := by
        by_cases h0 : Q = 0
        · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
        · have hdecomp := modByMonic_add_div (mkV c.natDegree x) c'
          have hQc'_deg : (c' * Q).degree = ((c'.natDegree + Q.natDegree : ℕ) : WithBot ℕ) := by
            rw [degree_mul, degree_eq_natDegree hc'_monic.ne_zero, degree_eq_natDegree h0, Nat.cast_add]
          have hlt : (c' * Q).degree < (c.natDegree : WithBot ℕ) := by
            have hsub : c' * Q = mkV c.natDegree x - R := by linear_combination hdecomp
            rw [hsub]
            refine (degree_sub_le _ _).trans_lt (max_lt (mkV_degree_lt c.natDegree x) ?_)
            exact hR_deg.trans_le (Nat.cast_le.mpr (by omega))
          rw [hQc'_deg] at hlt
          have hnat : c'.natDegree + Q.natDegree < c.natDegree := by exact_mod_cast hlt
          rw [degree_eq_natDegree h0]
          exact Nat.cast_lt.mpr (by omega)
      let x' : Fin c'.natDegree → F := fun i => R.coeff (i : ℕ)
      let z : Fin B.natDegree → F := fun i => Q.coeff (i : ℕ)
      have hsum : mkV c'.natDegree x' + c' * mkV B.natDegree z = mkV c.natDegree x := by
        have h1 : mkV c'.natDegree x' = R := mkV_coeff_of_degree_lt hR_deg
        have h2 : mkV B.natDegree z = Q := mkV_coeff_of_degree_lt hQ_deg
        rw [h1, h2]
        exact modByMonic_add_div (mkV c.natDegree x) c'
      refine ⟨(x', z), Finset.mem_univ _, ?_⟩
      apply mkV_inj c.natDegree
      have hdeg : (mkV c'.natDegree x' + c' * mkV B.natDegree z).degree < (c.natDegree : WithBot ℕ) := by
        rw [hsum]; exact mkV_degree_lt c.natDegree x
      exact (mkV_coeff_of_degree_lt hdeg).trans hsum
    · intro p _
      have hdeg : (mkV c'.natDegree p.1 + c' * mkV B.natDegree p.2).degree < (c.natDegree : WithBot ℕ) := by
        refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · exact (mkV_degree_lt c'.natDegree p.1).trans_le (Nat.cast_le.mpr (by omega))
        · by_cases h0 : mkV B.natDegree p.2 = 0
          · rw [h0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
          · rw [degree_mul, degree_eq_natDegree hc'_monic.ne_zero, hdeg_sum, Nat.cast_add, add_comm]
            exact WithBot.add_lt_add_right WithBot.coe_ne_bot (mkV_degree_lt B.natDegree p.2)
      have heq : mkV c.natDegree (fun i => (mkV c'.natDegree p.1 + c' * mkV B.natDegree p.2).coeff (i : ℕ)) =
          mkV c'.natDegree p.1 + c' * mkV B.natDegree p.2 := mkV_coeff_of_degree_lt hdeg
      rw [heq]
  rw [hx_reindex, Fintype.sum_prod_type]
  -- Step 3: swap z inside y', apply lift_orthog
  have hstep3 : ∀ x' : Fin c'.natDegree → F,
      (∑ z : Fin B.natDegree → F, ∑ y' : Fin c'.natDegree → F,
        if c' ∣ (mkV c'.natDegree x' + c' * mkV B.natDegree z) * mkV c'.natDegree y' - H'
        then resChar c (m * (mkV c'.natDegree x' + c' * mkV B.natDegree z) +
          l * (B * mkV c'.natDegree y')) else 0) =
      if B ∣ m then (q : ℂ) ^ B.natDegree *
        (∑ y' : Fin c'.natDegree → F,
          if c' ∣ mkV c'.natDegree x' * mkV c'.natDegree y' - H'
          then resChar c' ((m /ₘ B) * mkV c'.natDegree x' + l * mkV c'.natDegree y') else 0)
      else 0 := by
    intro x'
    rw [Finset.sum_comm]
    have hy_term : ∀ y' : Fin c'.natDegree → F,
        (∑ z : Fin B.natDegree → F,
          if c' ∣ (mkV c'.natDegree x' + c' * mkV B.natDegree z) * mkV c'.natDegree y' - H'
          then resChar c (m * (mkV c'.natDegree x' + c' * mkV B.natDegree z) +
            l * (B * mkV c'.natDegree y')) else 0) =
        if B ∣ m then (q : ℂ) ^ B.natDegree *
          (if c' ∣ mkV c'.natDegree x' * mkV c'.natDegree y' - H'
           then resChar c' ((m /ₘ B) * mkV c'.natDegree x' + l * mkV c'.natDegree y') else 0)
        else 0 := by
      intro y'
      have hcond : ∀ z : Fin B.natDegree → F,
          (c' ∣ (mkV c'.natDegree x' + c' * mkV B.natDegree z) * mkV c'.natDegree y' - H') ↔
          (c' ∣ mkV c'.natDegree x' * mkV c'.natDegree y' - H') := by
        intro z
        have hrew : (mkV c'.natDegree x' + c' * mkV B.natDegree z) * mkV c'.natDegree y' - H' =
            (mkV c'.natDegree x' * mkV c'.natDegree y' - H') +
            c' * (mkV B.natDegree z * mkV c'.natDegree y') := by ring
        rw [hrew, dvd_add_left (dvd_mul_right c' _)]
      simp_rw [hcond]
      by_cases hcy : c' ∣ mkV c'.natDegree x' * mkV c'.natDegree y' - H'
      · simp only [hcy, ↓reduceIte]
        have hfac : ∀ z : Fin B.natDegree → F,
            resChar c (m * (mkV c'.natDegree x' + c' * mkV B.natDegree z) +
              l * (B * mkV c'.natDegree y')) =
            resChar (B * c') (m * (mkV c'.natDegree x' + c' * mkV B.natDegree z)) *
              resChar c' (l * mkV c'.natDegree y') := by
          intro z
          rw [← hBc'_eq]
          dsimp only [resChar]
          rw [resChar_add ψ]
          congr 1
          rw [show l * (B * mkV c'.natDegree y') = B * (l * mkV c'.natDegree y') by ring,
              mul_comm B c']
          exact resChar_mul_left ψ hc'_monic hB_monic
        simp_rw [hfac, ← Finset.sum_mul]
        have hlo := lift_orthog ψ hψ B c' (mkV c'.natDegree x') m hB_monic hc'_monic
        change (∑ z : Fin B.natDegree → F,
          resChar (B * c') (m * (mkV c'.natDegree x' + c' * mkV B.natDegree z))) *
          resChar c' (l * mkV c'.natDegree y') = _
        rw [hlo]
        by_cases hBm : B ∣ m
        · simp only [hBm, ↓reduceIte]
          dsimp only [resChar, q]
          rw [mul_assoc, ← resChar_add ψ]
        · simp [hBm]
      · simp [hcy]
    simp_rw [hy_term]
    by_cases hBm : B ∣ m
    · simp only [hBm, ↓reduceIte, ← Finset.mul_sum]
    · simp [hBm]
  simp_rw [hstep3]
  by_cases hBm : B ∣ m
  · simp only [hBm, ↓reduceIte, ← Finset.mul_sum]
    rfl
  · simp [hBm]

private lemma unit_sieve {F : Type*} [Field F] [Fintype F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (c H m l : Polynomial F) (hc : c.Monic) (hH : H ≠ 0) :
    let q : ℝ := (Fintype.card F : ℝ)
    let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
      ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
      Polynomial.X ^ k + mkV k c
    let resChar : Polynomial F → Polynomial F → ℂ := fun c A =>
      ψ ((A %ₘ c).coeff (c.natDegree - 1))
    let modInv : Polynomial F → Polynomial F → Polynomial F := fun x c =>
      if h : IsCoprime x c then h.choose else 0
    let Kl : Polynomial F → Polynomial F → Polynomial F → ℂ := fun c a b =>
      ∑ x ∈ (Finset.univ : Finset (Fin c.natDegree → F)).filter
        (fun x => IsCoprime (mkV c.natDegree x) c),
        resChar c (a * mkV c.natDegree x + b * modInv (mkV c.natDegree x) c)
    let U : Polynomial F → Polynomial F → Polynomial F → Polynomial F → ℂ := fun c H m l =>
      ∑ x : Fin c.natDegree → F, ∑ y : Fin c.natDegree → F,
        if c ∣ mkV _ x * mkV _ y - H then resChar c (m * mkV _ x + l * mkV _ y) else 0
    let mu : Polynomial F → ℤ := fun f => UniqueFactorizationMonoid.moebius f
    let divs := fun H : Polynomial F =>
      (Finset.range (H.natDegree + 1)).biUnion fun k =>
        ((Finset.univ : Finset (Fin k → F)).image (mkM k)).filter (fun B => B ∣ H)
    Kl c (H * m) l =
      ∑ B ∈ (divs H).filter (fun B => B ∣ c ∧ B ∣ m),
        (mu B : ℂ) * (q : ℂ) ^ B.natDegree * U (c /ₘ B) (H /ₘ B) (m /ₘ B) l := by
  intro q mkV mkM resChar modInv Kl U mu divs
  have hdet : (∑ x : Fin c.natDegree → F, ∑ y : Fin c.natDegree → F,
      if c ∣ mkV c.natDegree x * mkV c.natDegree y - H ∧ IsCoprime (mkV c.natDegree y) c
      then resChar c (m * mkV c.natDegree x + l * mkV c.natDegree y) else 0) =
      Kl c (H * m) l := primitive_det ψ c H m l hc
  rw [← hdet]
  have hstep1 : ∀ x y : Fin c.natDegree → F,
      (if c ∣ mkV c.natDegree x * mkV c.natDegree y - H ∧ IsCoprime (mkV c.natDegree y) c
       then resChar c (m * mkV c.natDegree x + l * mkV c.natDegree y) else 0) =
      ∑ B ∈ divs c,
        (mu B : ℂ) *
          (if c ∣ mkV c.natDegree x * mkV c.natDegree y - H ∧ B ∣ mkV c.natDegree y
           then resChar c (m * mkV c.natDegree x + l * mkV c.natDegree y) else 0) := by
    intro x y
    by_cases hcongr : c ∣ mkV c.natDegree x * mkV c.natDegree y - H
    · simp only [hcongr, true_and]
      have hm := moebius_coprime_indicator (Y := mkV c.natDegree y) hc
      have hrew : (if IsCoprime (mkV c.natDegree y) c then
          resChar c (m * mkV c.natDegree x + l * mkV c.natDegree y) else 0) =
          (if IsCoprime (mkV c.natDegree y) c then (1 : ℂ) else 0) *
            resChar c (m * mkV c.natDegree x + l * mkV c.natDegree y) := by
        split_ifs <;> simp
      rw [hrew, ← hm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun B _ => ?_
      split_ifs <;> ring
    · simp only [hcongr, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  simp_rw [hstep1]
  rw [Finset.sum_comm]
  have hswap : ∀ x : Fin c.natDegree → F,
      (∑ y : Fin c.natDegree → F, ∑ B ∈ divs c,
        (mu B : ℂ) *
          (if c ∣ mkV c.natDegree x * mkV c.natDegree y - H ∧ B ∣ mkV c.natDegree y
           then resChar c (m * mkV c.natDegree x + l * mkV c.natDegree y) else 0)) =
      ∑ B ∈ divs c, (mu B : ℂ) *
        (∑ y : Fin c.natDegree → F,
          if c ∣ mkV c.natDegree x * mkV c.natDegree y - H ∧ B ∣ mkV c.natDegree y
          then resChar c (m * mkV c.natDegree x + l * mkV c.natDegree y) else 0) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => (Finset.mul_sum _ _ _).symm
  -- Actually swap directly before pulling mu B out
  have houter_swap : (∑ y : Fin c.natDegree → F, ∑ x : Fin c.natDegree → F, ∑ B ∈ divs c,
      (mu B : ℂ) *
        (if c ∣ mkV c.natDegree x * mkV c.natDegree y - H ∧ B ∣ mkV c.natDegree y
         then resChar c (m * mkV c.natDegree x + l * mkV c.natDegree y) else 0)) =
      ∑ B ∈ divs c, (mu B : ℂ) *
        (∑ x : Fin c.natDegree → F, ∑ y : Fin c.natDegree → F,
          if c ∣ mkV c.natDegree x * mkV c.natDegree y - H ∧ B ∣ mkV c.natDegree y
          then resChar c (m * mkV c.natDegree x + l * mkV c.natDegree y) else 0) := by
    calc
      (∑ y, ∑ x, ∑ B ∈ divs c, (mu B : ℂ) *
          (if c ∣ mkV c.natDegree x * mkV c.natDegree y - H ∧ B ∣ mkV c.natDegree y
           then resChar c (m * mkV c.natDegree x + l * mkV c.natDegree y) else 0))
          = ∑ y, ∑ B ∈ divs c, ∑ x, (mu B : ℂ) *
              (if c ∣ mkV c.natDegree x * mkV c.natDegree y - H ∧ B ∣ mkV c.natDegree y
               then resChar c (m * mkV c.natDegree x + l * mkV c.natDegree y) else 0) :=
            Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ B ∈ divs c, ∑ y, ∑ x, (mu B : ℂ) *
            (if c ∣ mkV c.natDegree x * mkV c.natDegree y - H ∧ B ∣ mkV c.natDegree y
             then resChar c (m * mkV c.natDegree x + l * mkV c.natDegree y) else 0) := Finset.sum_comm
      _ = ∑ B ∈ divs c, (mu B : ℂ) *
            (∑ x, ∑ y, if c ∣ mkV c.natDegree x * mkV c.natDegree y - H ∧ B ∣ mkV c.natDegree y
             then resChar c (m * mkV c.natDegree x + l * mkV c.natDegree y) else 0) := by
            refine Finset.sum_congr rfl fun B _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  rw [houter_swap]
  have hrestrict_H : (∑ B ∈ divs c, (mu B : ℂ) *
      (∑ x : Fin c.natDegree → F, ∑ y : Fin c.natDegree → F,
        if c ∣ mkV c.natDegree x * mkV c.natDegree y - H ∧ B ∣ mkV c.natDegree y
        then resChar c (m * mkV c.natDegree x + l * mkV c.natDegree y) else 0)) =
      ∑ B ∈ (divs H).filter (fun B => B ∣ c), (mu B : ℂ) *
        (∑ x : Fin c.natDegree → F, ∑ y : Fin c.natDegree → F,
          if c ∣ mkV c.natDegree x * mkV c.natDegree y - H ∧ B ∣ mkV c.natDegree y
          then resChar c (m * mkV c.natDegree x + l * mkV c.natDegree y) else 0) := by
    have hset : (divs c).filter (fun B => B ∣ H) = (divs H).filter (fun B => B ∣ c) := by
      ext B
      simp only [Finset.mem_filter, divs, mkM, mkV, mem_divs_iff hc.ne_zero, mem_divs_iff hH]
      tauto
    rw [← hset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun B hB => ?_
    have hBc : B ∣ c := ((mem_divs_iff hc.ne_zero).mp hB).2
    by_cases hBH : B ∣ H
    · simp [hBH]
    · simp only [hBH, ↓reduceIte]
      have hzero : ∀ x y : Fin c.natDegree → F,
          ¬ (c ∣ mkV c.natDegree x * mkV c.natDegree y - H ∧ B ∣ mkV c.natDegree y) := by
        intro x y ⟨hc_dvd, hBy⟩
        have h1 : B ∣ mkV c.natDegree x * mkV c.natDegree y - H := hBc.trans hc_dvd
        have h2 : B ∣ mkV c.natDegree x * mkV c.natDegree y := dvd_mul_of_dvd_right hBy _
        have h3 : B ∣ H := by
          rcases h1 with ⟨q₁, hq₁⟩
          rcases h2 with ⟨q₂, hq₂⟩
          exact ⟨q₂ - q₁, by linear_combination hq₂ - hq₁⟩
        exact hBH h3
      have hsum0 : (∑ x : Fin c.natDegree → F, ∑ y : Fin c.natDegree → F,
          if c ∣ mkV c.natDegree x * mkV c.natDegree y - H ∧ B ∣ mkV c.natDegree y
          then resChar c (m * mkV c.natDegree x + l * mkV c.natDegree y) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        simp [hzero x y]
      rw [hsum0, mul_zero]
  rw [hrestrict_H]
  have hfilt_m : (divs H).filter (fun B => B ∣ c ∧ B ∣ m) =
      ((divs H).filter (fun B => B ∣ c)).filter (fun B => B ∣ m) := by
    ext B; simp [Finset.mem_filter, and_assoc]
  rw [hfilt_m]
  rw [Finset.sum_filter (s := (divs H).filter (fun B => B ∣ c)) (p := fun B => B ∣ m)]
  refine Finset.sum_congr rfl fun B hB => ?_
  rcases Finset.mem_filter.mp hB with ⟨hBH_mem, hBc⟩
  rcases (mem_divs_iff hH).mp hBH_mem with ⟨hB_monic, hBH⟩
  have hinner_B : (∑ x : Fin c.natDegree → F, ∑ y : Fin c.natDegree → F,
      if c ∣ mkV c.natDegree x * mkV c.natDegree y - H ∧ B ∣ mkV c.natDegree y
      then resChar c (m * mkV c.natDegree x + l * mkV c.natDegree y) else 0) =
      if B ∣ m then (q : ℂ) ^ B.natDegree * U (c /ₘ B) (H /ₘ B) (m /ₘ B) l else 0 :=
    inner_B_eval ψ hψ c H m l B hc hB_monic hBc hBH
  rw [hinner_B]
  by_cases hBm : B ∣ m
  · simp only [hBm, ↓reduceIte]
    ring
  · simp [hBm]

end OddspecUnitSieveAux

theorem Conjectures.TwinPrimes.OddspecUnitSieve : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ),
      Odd (Fintype.card F) → ψ ≠ 1 →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let resChar : Polynomial F → Polynomial F → ℂ := fun c A =>
        ψ ((A %ₘ c).coeff (c.natDegree - 1))
      let modInv : Polynomial F → Polynomial F → Polynomial F := fun x c =>
        if h : IsCoprime x c then h.choose else 0
      let Kl : Polynomial F → Polynomial F → Polynomial F → ℂ := fun c a b =>
        ∑ x ∈ (Finset.univ : Finset (Fin c.natDegree → F)).filter
          (fun x => IsCoprime (mkV c.natDegree x) c),
          resChar c (a * mkV c.natDegree x + b * modInv (mkV c.natDegree x) c)
      let U : Polynomial F → Polynomial F → Polynomial F → Polynomial F → ℂ := fun c H m l =>
        ∑ x : Fin c.natDegree → F, ∑ y : Fin c.natDegree → F,
          if c ∣ mkV _ x * mkV _ y - H then resChar c (m * mkV _ x + l * mkV _ y) else 0
      let mu : Polynomial F → ℤ := fun f => UniqueFactorizationMonoid.moebius f
      let divs := fun H : Polynomial F =>
        (Finset.range (H.natDegree + 1)).biUnion fun k =>
          ((Finset.univ : Finset (Fin k → F)).image (mkM k)).filter (fun B => B ∣ H)
      ∀ c H m l : Polynomial F, c.Monic → H ≠ 0 →
        Kl c (H*m) l =
          ∑ B ∈ (divs H).filter (fun B => B ∣ c ∧ B ∣ m),
            (mu B : ℂ) * (q : ℂ)^B.natDegree *
              U (c /ₘ B) (H /ₘ B) (m /ₘ B) l) := by
  classical
  intro F _ _ ψ _ hψ _q _mkV _mkM _resChar _modInv _Kl _U _mu _divs c H m l hc hH
  exact OddspecUnitSieveAux.unit_sieve ψ hψ c H m l hc hH
