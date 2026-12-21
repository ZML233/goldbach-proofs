import Mathlib

namespace OddspecLiftOrthogonalityAux

open Polynomial
open scoped Classical

private lemma mul_modByMonic_eq_zero {F : Type*} [Field F] {M Q : Polynomial F} (hM : M.Monic) :
    (M * Q) %ₘ M = 0 :=
  (Polynomial.modByMonic_eq_zero_iff_dvd hM).mpr (dvd_mul_right M Q)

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

end OddspecLiftOrthogonalityAux

theorem Conjectures.TwinPrimes.OddspecLiftOrthogonality : (by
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
      ∀ (B c x m : Polynomial F), B.Monic → c.Monic →
        (∑ z : Fin B.natDegree → F, resChar (B*c) (m * (x + c * mkV _ z))) =
          if B ∣ m then (q : ℂ)^B.natDegree * resChar c ((m /ₘ B)*x) else 0) := by
  classical
  intro F _ _ ψ _ hψ q mkV _mkM resChar B c x m hB hc
  have hsplit : ∀ z : Fin B.natDegree → F,
      resChar (B * c) (m * (x + c * mkV B.natDegree z)) =
        resChar (B * c) (m * x) * resChar B (m * mkV B.natDegree z) := by
    intro z
    have hmul : m * (x + c * mkV B.natDegree z) = m * x + c * (m * mkV B.natDegree z) := by ring
    rw [hmul]
    dsimp only [resChar]
    rw [OddspecLiftOrthogonalityAux.resChar_add ψ,
        OddspecLiftOrthogonalityAux.resChar_mul_left ψ hB hc]
  simp_rw [hsplit]
  rw [← Finset.mul_sum]
  by_cases hdvd : B ∣ m
  · simp only [hdvd, ↓reduceIte]
    have hinner : ∑ z : Fin B.natDegree → F, resChar B (m * mkV B.natDegree z) =
        (q : ℂ) ^ B.natDegree := by
      have hpt : ∀ z : Fin B.natDegree → F, resChar B (m * mkV B.natDegree z) = 1 := by
        intro z
        rcases hdvd with ⟨Q, rfl⟩
        dsimp only [resChar]
        rw [mul_assoc, OddspecLiftOrthogonalityAux.mul_modByMonic_eq_zero hB, Polynomial.coeff_zero,
          AddChar.map_zero_eq_one]
      simp_rw [hpt]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      dsimp only [q]
      push_cast
      rfl
    have houter : resChar (B * c) (m * x) = resChar c ((m /ₘ B) * x) := by
      rcases hdvd with ⟨Q, rfl⟩
      rw [Polynomial.mul_divByMonic_cancel_left Q hB, mul_assoc, mul_comm B c]
      dsimp only [resChar]
      exact OddspecLiftOrthogonalityAux.resChar_mul_left ψ hc hB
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
        intro i
        split_ifs <;> simp
      simp_rw [hpt]
      simp
    have hchi_mul : ∀ z₁ z₂ : Fin B.natDegree → F,
        resChar B (m * mkV B.natDegree (z₁ + z₂)) =
          resChar B (m * mkV B.natDegree z₁) * resChar B (m * mkV B.natDegree z₂) := by
      intro z₁ z₂
      have hadd : mkV B.natDegree (z₁ + z₂) = mkV B.natDegree z₁ + mkV B.natDegree z₂ :=
        OddspecLiftOrthogonalityAux.mkV_add B.natDegree z₁ z₂
      rw [hadd, mul_add]
      exact OddspecLiftOrthogonalityAux.resChar_add ψ
    have hchi_z₀ : resChar B (m * mkV B.natDegree z₀) = ψ a := by
      have hmod_eq : (m * mkV B.natDegree z₀) %ₘ B = r * mkV B.natDegree z₀ := by
        have hdiv := (Polynomial.modByMonic_add_div m B).symm
        have hdecomp : m * mkV B.natDegree z₀ =
            r * mkV B.natDegree z₀ + B * ((m /ₘ B) * mkV B.natDegree z₀) := by
          calc
            m * mkV B.natDegree z₀ = (r + B * (m /ₘ B)) * mkV B.natDegree z₀ := by rw [← hdiv]
            _ = r * mkV B.natDegree z₀ + B * ((m /ₘ B) * mkV B.natDegree z₀) := by ring
        rw [hdecomp, Polynomial.add_modByMonic,
          OddspecLiftOrthogonalityAux.mul_modByMonic_eq_zero hB, add_zero,
          Polynomial.modByMonic_eq_self_iff hB]
        rw [hmkV_z₀]
        by_cases ha0 : a * r.leadingCoeff⁻¹ = 0
        · rw [ha0, map_zero, zero_mul, mul_zero, Polynomial.degree_zero,
            Polynomial.degree_eq_natDegree hB.ne_zero]
          exact WithBot.bot_lt_coe _
        · have hdeg1 : (Polynomial.C (a * r.leadingCoeff⁻¹) * Polynomial.X ^ (idx : ℕ)).degree =
              ((idx : ℕ) : WithBot ℕ) := by
            rw [Polynomial.degree_C_mul_X_pow _ ha0]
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
      OddspecLiftOrthogonalityAux.sum_eq_zero_of_shift
        (fun z => resChar B (m * mkV B.natDegree z)) hchi_mul z₀ (hchi_z₀ ▸ ha)
    rw [hsum0, mul_zero]
