import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleSignBFibreResidues

/- SignBFibre -/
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
/-- Per-point core of unified odd/even-`m` `M`-twisted sub-fibre freezing. -/
lemma moebius_M_twisted_step' {F L : Type*} [Field F] [Finite F] [CharP F 2]
    {a : ℕ} (hcard : Nat.card F = 2 ^ a) [Field L] [Algebra F L] [IsAlgClosed L]
    {r M Q_good Q_bad Q_fr w0 v U4_0 : F[X]} {c C_1_F C_inf_F : F}
    (hr : r.Monic) (hM : M.Monic) (hcop : IsCoprime r M)
    (hlt : M.natDegree < r.natDegree)
    (hQu_ne : evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r) ≠ 0)
    (hc : c ≠ 0) (hQgood_mon : Q_good.Monic) (hQbad_mon : Q_bad.Monic)
    (hQT2_eq : M * Polynomial.derivative r + Polynomial.derivative M * r =
      C c * Q_good.comp (Polynomial.X ^ 2) * Q_bad.comp (Polynomial.X ^ 2))
    (hcop_gb : IsCoprime Q_good Q_bad)
    (hcop_gM : IsCoprime (Q_good.comp (Polynomial.X ^ 2)) M)
    (hcop_sqfM_b : IsCoprime (sqfPart M) (Q_bad.comp (Polynomial.X ^ 2)))
    (hP2_dvd : ∀ P ∈ primes F, P ∣ powPart M → P ^ 2 ∣ Q_bad.comp (Polynomial.X ^ 2))
    (hQ_dvd : Q_bad ∣ Q_fr)
    (hw0 : w0.degree < (((r.natDegree - M.natDegree + 3) / 4 : ℕ) : WithBot ℕ))
    (hcop0 : IsCoprime (r + M * fourPowComp w0) (Q_bad.comp (Polynomial.X ^ 2)))
    {rootsG : Finset L}
    (hsplitG : Q_good.map (algebraMap F L) = ∏ β ∈ rootsG, (Polynomial.X - C β))
    (hrootsG_frob : ∀ β ∈ rootsG, β ^ (2 ^ a) ∈ rootsG)
    {u_val γ_val : L → L}
    (hu : ∀ β, (u_val β) ^ 2 = r.eval₂ (algebraMap F L) (sqrtL β) / M.eval₂ (algebraMap F L) (sqrtL β))
    (hγ : ∀ β, (γ_val β) ^ 2 =
      ((Polynomial.hasseDeriv 2 (r * M ^ 3)).eval₂ (algebraMap F L) (sqrtL β)) ^ 3 /
        (((Polynomial.hasseDeriv 3 (r * M ^ 3)).eval₂ (algebraMap F L) (sqrtL β)) ^ 2 *
          (M.eval₂ (algebraMap F L) (sqrtL β)) ^ 4))
    (hM_ne_G : ∀ β ∈ rootsG, M.eval₂ (algebraMap F L) (sqrtL β) ≠ 0)
    (hU4_0_raw : C (c ^ 2) * powPart M ^ 7 * (Q_bad.comp (Polynomial.X ^ 2)) ^ 2 ∣
      (r + M * fourPowComp w0) * sqfPart M ^ 7 * (Q_good.comp (Polynomial.X ^ 2)) ^ 2 * U4_0 -
        Polynomial.X ^ 3 * (Polynomial.hasseDeriv 2 ((r + M * fourPowComp w0) * M ^ 3) ^ 3 +
          Polynomial.hasseDeriv 1 ((r + M * fourPowComp w0) * M ^ 3) *
            Polynomial.hasseDeriv 2 ((r + M * fourPowComp w0) * M ^ 3) *
            Polynomial.hasseDeriv 3 ((r + M * fourPowComp w0) * M ^ 3) +
          Polynomial.hasseDeriv 1 ((r + M * fourPowComp w0) * M ^ 3) ^ 2 *
            Polynomial.hasseDeriv 4 ((r + M * fourPowComp w0) * M ^ 3)))
    {γ_odd : Fin (oddMultPart M).natDegree → L}
    (hsplit_Modd : (oddMultPart M).map (algebraMap F L) =
      ∏ j : Fin (oddMultPart M).natDegree, (Polynomial.X - C (γ_odd j)))
    (hC1_F : algebraMap F L C_1_F =
      ((Nat.choose r.natDegree 2 +
          r.natDegree * ((oddMultPart M).map (algebraMap F L)).roots.toFinset.card : ℕ) : L) +
        delta2Roots γ_odd +
        (∑ γ ∈ ((sqfPart M).map (algebraMap F L)).roots.toFinset,
          ∑ γ' ∈ ((oddMultPart M).map (algebraMap F L)).roots.toFinset.erase γ, γ ^ 3 / (γ + γ') ^ 3) +
        (∑ γ ∈ ((powOddMultPart M).map (algebraMap F L)).roots.toFinset,
          γ ^ 3 * hasseP3 ((r + M * fourPowComp w0).map (algebraMap F L)) γ))
    (hCinf_eq : C_inf_F =
      ((Nat.choose (r.natDegree + 3 * M.natDegree) 4 : ℕ) : F) +
        resInfty (Polynomial.X ^ 3 * (Polynomial.hasseDeriv 2 (r * M ^ 3) ^ 3 +
          Polynomial.hasseDeriv 1 (r * M ^ 3) * Polynomial.hasseDeriv 2 (r * M ^ 3) *
            Polynomial.hasseDeriv 3 (r * M ^ 3)))
          ((r + M * fourPowComp w0) * M ^ 3 * Polynomial.hasseDeriv 1 (r * M ^ 3) ^ 2))
    (hv : (Q_fr * v).degree <
      ((((r.natDegree - M.natDegree + 3) / 4) -
        (if Even (r.natDegree - M.natDegree) then
          (r.natDegree + M.natDegree) / 2 - 1 -
            (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).natDegree + 1
        else 0) : ℕ) : WithBot ℕ)) :
    let w := w0 + Q_fr * v
    let f_w := r + M * fourPowComp w
    let const_F := C_1_F + C_inf_F + resInfty U4_0 (C (c ^ 2) * powPart M ^ 7 * (Q_bad.comp (Polynomial.X ^ 2)) ^ 2)
    let ε : ℤ := moebius (oddMultPart M) * (-1 : ℤ) ^ (r.natDegree + (oddMultPart M).natDegree) * psi2 a const_F
    (f_w.Monic ∧ f_w.natDegree = r.natDegree) ∧
    (f_w.Separable ↔ ∀ β ∈ rootsG, w.eval₂ (algebraMap F L) β + u_val β ≠ 0) ∧
    (f_w.Separable → ∃ sum_F : F,
      algebraMap F L sum_F = ∑ β ∈ rootsG, γ_val β / (w.eval₂ (algebraMap F L) β + u_val β) ∧
      moebius f_w = ε * psi2 a sum_F) := by
  have : CharP L 2 := charP_two_of_algebra' F
  let ι : F →+* L := algebraMap F L
  let Q_T2 := M * Polynomial.derivative r + Polynomial.derivative M * r
  let M_sqf := sqfPart M
  let M_pow := powPart M
  let M_odd := oddMultPart M
  let QgT := Q_good.comp (Polynomial.X ^ 2)
  let QbT := Q_bad.comp (Polynomial.X ^ 2)
  let A2 := M_sqf ^ 7
  let A3 := QgT ^ 2
  let A4 := C (c ^ 2) * M_pow ^ 7 * QbT ^ 2
  let N1 := Polynomial.hasseDeriv 1 (r * M ^ 3)
  let N2 := Polynomial.hasseDeriv 2 (r * M ^ 3)
  let N3 := Polynomial.hasseDeriv 3 (r * M ^ 3)
  let f0 := r + M * fourPowComp w0
  let w := w0 + Q_fr * v
  let f_w := r + M * fourPowComp w
  let const_F := C_1_F + C_inf_F + resInfty U4_0 A4
  let ε : ℤ := moebius M_odd * (-1 : ℤ) ^ (r.natDegree + M_odd.natDegree) * psi2 a const_F
  set D := (r.natDegree - M.natDegree + 3) / 4
  set e_inf := if Even (r.natDegree - M.natDegree) then
    (r.natDegree + M.natDegree) / 2 - 1 - (evenPart Q_T2).natDegree + 1 else 0
  have hw_deg : w.degree < (D : WithBot ℕ) := by
    have hle : ((D - e_inf : ℕ) : WithBot ℕ) ≤ (D : WithBot ℕ) := by exact_mod_cast Nat.sub_le D e_inf
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hw0 (hv.trans_le hle))
  have hMsqf_dvd_M : M_sqf ∣ M := ⟨M_pow, (sqfPart_mul_powPart hM).symm⟩
  have hMpow_dvd_M : M_pow ∣ M := ⟨M_sqf, by rw [mul_comm, sqfPart_mul_powPart hM]⟩
  obtain ⟨hModd_mon, hModd_sqf, _, hM_odd_half, _, _, _, _, _⟩ := oddMultPart_props hM
  have hModd_sep : M_odd.Separable := PerfectField.separable_iff_squarefree.mpr hModd_sqf
  have hfw_mon_deg : f_w.Monic ∧ f_w.natDegree = r.natDegree := monic_add_M_mul_fourPowComp hr hM hlt hw_deg
  have hcop_fw_M : IsCoprime f_w M := isCoprime_of_dvd_sub hcop ⟨fourPowComp w, by simp [f_w]⟩
  have hcop_fw_QbT : IsCoprime f_w QbT := by
    have hQb1 : QbT ∣ f_w - f0 := by
      rw [show f_w - f0 = M * (fourPowComp w - fourPowComp w0) by simp only [f_w, f0]; ring]
      exact ((dvd_pow_self QbT (by decide : 2 ≠ 0)).trans
        (comp_X_sq_sq_dvd_fourPowComp_sub hQ_dvd)).trans (dvd_mul_left _ _)
    exact isCoprime_of_dvd_sub hcop0 hQb1
  have hsep_iff : f_w.Separable ↔ ∀ β ∈ rootsG, w.eval₂ ι β + u_val β ≠ 0 := by
    rw [Polynomial.Separable]
    have h1 : IsCoprime f_w (Polynomial.derivative f_w) ↔ IsCoprime f_w (M * Polynomial.derivative f_w) := by
      rw [IsCoprime.mul_right_iff]; simp [hcop_fw_M]
    have h2 : IsCoprime f_w (M * Polynomial.derivative f_w) ↔ IsCoprime f_w Q_T2 := by
      have hQ_fw : M * Polynomial.derivative f_w + Polynomial.derivative M * f_w = Q_T2 :=
        Q_T2_add_M_mul_fourPowComp r M w
      exact ⟨fun h ↦ (isCoprime_of_dvd_sub h.symm ⟨Polynomial.derivative M, by linear_combination hQ_fw.symm⟩).symm,
        fun h ↦ (isCoprime_of_dvd_sub h.symm ⟨-(Polynomial.derivative M), by linear_combination hQ_fw⟩).symm⟩
    have h3 : IsCoprime f_w Q_T2 ↔ IsCoprime f_w QgT := by
      dsimp only [Q_T2, QgT]; dsimp only [QbT] at hcop_fw_QbT
      rw [hQT2_eq, IsCoprime.mul_right_iff, IsCoprime.mul_right_iff]
      simp [isCoprime_C_right hc f_w, hcop_fw_QbT]
    rw [h1, h2, h3, isCoprime_iff_map (L := L)]
    have hQg_comp_map : QgT.map ι = ∏ β ∈ rootsG, (Polynomial.X - C (sqrtL β)) ^ 2 := by
      dsimp only [QgT, ι]
      rw [Polynomial.map_comp, hsplitG, Polynomial.map_pow, Polynomial.map_X, Polynomial.prod_comp]
      refine Finset.prod_congr rfl fun β _ ↦ ?_
      rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, CharTwo.sub_eq_add,
        CharTwo.sub_eq_add, CharTwo.add_sq, ← map_pow, sqrtL_sq β]
    rw [hQg_comp_map, IsCoprime.prod_right_iff]
    refine forall₂_congr fun β hβ ↦ ?_
    rw [IsCoprime.pow_right_iff (by decide : 0 < 2), isCoprime_X_sub_C_iff_eval_ne_zero]
    have hMne := hM_ne_G β hβ
    have hfev : (f_w.map ι).eval (sqrtL β) = M.eval₂ ι (sqrtL β) * (w.eval₂ ι β + u_val β) ^ 2 := by
      dsimp only [f_w, ι]
      rw [Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_mul, eval₂_fourPowComp,
        sqrtL_sq β, CharTwo.add_sq, hu β]
      field_simp [hMne]; ring
    rw [hfev, mul_ne_zero_iff]; simp [hMne, sq, ι]
  refine ⟨hfw_mon_deg, hsep_iff, ?_⟩
  intro hsep
  have hw_ne : ∀ β ∈ rootsG, w.eval₂ ι β + u_val β ≠ 0 := hsep_iff.mp hsep
  let Ftw := f_w * M ^ 3
  let Nw := Polynomial.X ^ 3 * (Polynomial.hasseDeriv 2 Ftw ^ 3 +
    Polynomial.hasseDeriv 1 Ftw * Polynomial.hasseDeriv 2 Ftw * Polynomial.hasseDeriv 3 Ftw +
    Polynomial.hasseDeriv 1 Ftw ^ 2 * Polynomial.hasseDeriv 4 Ftw)
  have hcop_fw_QgT : IsCoprime f_w QgT := by
    have h1 : IsCoprime f_w Q_T2 := by
      have hQ_fw := Q_T2_add_M_mul_fourPowComp r M w
      have hm : IsCoprime f_w (M * Polynomial.derivative f_w) := hcop_fw_M.mul_right hsep
      exact (isCoprime_of_dvd_sub hm.symm ⟨Polynomial.derivative M, by linear_combination hQ_fw.symm⟩).symm
    dsimp only [Q_T2] at h1; rw [hQT2_eq, IsCoprime.mul_right_iff, IsCoprime.mul_right_iff] at h1; exact h1.1.2
  have hcop_12 : IsCoprime f_w A2 := (isCoprime_of_dvd_right' hcop_fw_M hMsqf_dvd_M).pow_right
  have hcop_13 : IsCoprime f_w A3 := hcop_fw_QgT.pow_right
  have hcop_14 : IsCoprime f_w A4 :=
    ((isCoprime_C_right (pow_ne_zero 2 hc) f_w).mul_right
      (isCoprime_of_dvd_right' hcop_fw_M hMpow_dvd_M).pow_right).mul_right hcop_fw_QbT.pow_right
  have hcop_23 : IsCoprime A2 A3 := (isCoprime_of_dvd_right' hcop_gM hMsqf_dvd_M).symm.pow_left.pow_right
  have hcop_24 : IsCoprime A2 A4 :=
    ((isCoprime_C_right (pow_ne_zero 2 hc) _).mul_right
      (isCoprime_sqfPart_powPart M).pow_left.pow_right).mul_right hcop_sqfM_b.pow_left.pow_right
  have hcop_34 : IsCoprime A3 A4 :=
    ((isCoprime_C_right (pow_ne_zero 2 hc) _).mul_right
      (isCoprime_of_dvd_right' hcop_gM hMpow_dvd_M).pow_left.pow_right).mul_right
      (isCoprime_comp_X_sq hcop_gb).pow_left.pow_right
  obtain ⟨U1, hU1⟩ : ∃ U1 : F[X], f_w ∣ (A2 * A3 * A4) * U1 - Nw := by
    obtain ⟨x, y, hxy⟩ := (hcop_12.mul_right hcop_13).mul_right hcop_14
    exact ⟨y * Nw, -(x * Nw), by have hm := congrArg (· * Nw) hxy; linear_combination hm⟩
  obtain ⟨U2, hU2⟩ : ∃ U2 : F[X], A2 ∣ (f_w * A3 * A4) * U2 - Nw := by
    obtain ⟨x, y, hxy⟩ := (hcop_12.symm.mul_right hcop_23).mul_right hcop_24
    exact ⟨y * Nw, -(x * Nw), by have hm := congrArg (· * Nw) hxy; linear_combination hm⟩
  obtain ⟨U3, hU3⟩ : ∃ U3 : F[X], A3 ∣ (f_w * A2 * A4) * U3 - Nw := by
    obtain ⟨x, y, hxy⟩ := (hcop_13.symm.mul_right hcop_23.symm).mul_right hcop_34
    exact ⟨y * Nw, -(x * Nw), by have hm := congrArg (· * Nw) hxy; linear_combination hm⟩
  obtain ⟨U4, hU4⟩ : ∃ U4 : F[X], A4 ∣ (f_w * A2 * A3) * U4 - Nw := by
    obtain ⟨x, y, hxy⟩ := (hcop_14.symm.mul_right hcop_24.symm).mul_right hcop_34.symm
    exact ⟨y * Nw, -(x * Nw), by have hm := congrArg (· * Nw) hxy; linear_combination hm⟩
  have hD_eq : Ftw * N1 ^ 2 = f_w * A2 * A3 * A4 := by
    have hN1_eq : N1 = M ^ 2 * (C c * QgT * QbT) := by
      dsimp only [N1, QgT, QbT]; rw [hasseDeriv_one_mul_cube, hQT2_eq]
    dsimp only [Ftw, A2, A3, A4]; rw [hN1_eq, (sqfPart_mul_powPart hM).symm, map_pow]; ring
  have hpf4 : resInfty Nw (Ftw * N1 ^ 2) =
      resInfty U1 f_w + resInfty U2 A2 + resInfty U3 A3 + resInfty U4 A4 := by
    let idxA : Fin 4 → F[X] := fun i ↦ match i with | 0 => f_w | 1 => A2 | 2 => A3 | 3 => A4
    let idxU : Fin 4 → F[X] := fun i ↦ match i with | 0 => U1 | 1 => U2 | 2 => U3 | 3 => U4
    have hA_ne : ∀ i : Fin 4, idxA i ≠ 0 := fun i ↦ by
      fin_cases i
      · exact hfw_mon_deg.1.ne_zero
      · exact ((sqfPart_monic M).pow 7).ne_zero
      · exact ((monic_comp_X_sq hQgood_mon).pow 2).ne_zero
      · exact mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero 2 hc))
          ((powPart_monic M).pow 7).ne_zero) ((monic_comp_X_sq hQbad_mon).pow 2).ne_zero
    have hA_cop : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).Pairwise
        (fun i j ↦ IsCoprime (idxA i) (idxA j)) := by
      intro i _ j _ hne
      fin_cases i <;> fin_cases j <;> simp only [idxA, ne_eq, not_true_eq_false] at hne ⊢
      · exact hcop_12
      · exact hcop_13
      · exact hcop_14
      · exact hcop_12.symm
      · exact hcop_23
      · exact hcop_24
      · exact hcop_13.symm
      · exact hcop_23.symm
      · exact hcop_34
      · exact hcop_14.symm
      · exact hcop_24.symm
      · exact hcop_34.symm
    have he0 : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
    have he1 : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
    have he2 : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
    have he3 : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
    have hA_dvd : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
        idxA i ∣ (∏ j ∈ (Finset.univ : Finset (Fin 4)).erase i, idxA j) * idxU i - Nw := by
      intro i _; fin_cases i
      · change idxA 0 ∣ (∏ j ∈ (Finset.univ : Finset (Fin 4)).erase 0, idxA j) * idxU 0 - Nw
        rw [he0]; simpa [idxA, idxU, mul_assoc] using hU1
      · change idxA 1 ∣ (∏ j ∈ (Finset.univ : Finset (Fin 4)).erase 1, idxA j) * idxU 1 - Nw
        rw [he1]; simpa [idxA, idxU, mul_assoc] using hU2
      · change idxA 2 ∣ (∏ j ∈ (Finset.univ : Finset (Fin 4)).erase 2, idxA j) * idxU 2 - Nw
        rw [he2]; simpa [idxA, idxU, mul_assoc] using hU3
      · change idxA 3 ∣ (∏ j ∈ (Finset.univ : Finset (Fin 4)).erase 3, idxA j) * idxU 3 - Nw
        rw [he3]; simpa [idxA, idxU, mul_assoc] using hU4
    have hpf := resInfty_partial_fraction_finset Finset.univ idxA idxU Nw (fun i _ ↦ hA_ne i) hA_cop hA_dvd
    rw [show (∏ i : Fin 4, idxA i) = Ftw * N1 ^ 2 by rw [hD_eq, Fin.prod_univ_four],
      Fin.sum_univ_four] at hpf
    simpa [idxA, idxU, add_assoc] using hpf
  -- (1) Infinity term (unified odd and even `m`!):
  have hInf_eq : resInfty Nw (Ftw * N1 ^ 2) = C_inf_F := by
    rw [hCinf_eq]
    have hNw_rw : Nw = Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * Polynomial.hasseDeriv 4 Ftw) := by
      simp only [Nw, Ftw, f_w, N1, N2, N3,
        hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inl rfl),
        hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inr (Or.inl rfl)),
        hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inr (Or.inr rfl))]
    rw [hNw_rw]
    by_cases heven : Even (r.natDegree - M.natDegree)
    · have hdiff : (w - w0).degree <
          ((((r.natDegree - M.natDegree + 3) / 4) -
            (((r.natDegree + M.natDegree) / 2 - 1 -
              (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).natDegree) + 1) : ℕ) :
            WithBot ℕ) := by
        have hwsub : w - w0 = Q_fr * v := by simp [w]
        rw [hwsub]
        simpa only [D, e_inf, heven, ↓reduceIte] using hv
      exact resInfty_twisted_const_even hr hM hlt heven hQu_ne hw0 hw_deg hdiff
    · have hodd : Odd (r.natDegree - M.natDegree) := Nat.not_even_iff_odd.mp heven
      have hw_res := resInfty_twisted_const hr hM hlt hodd hw_deg
      have hw0_res := resInfty_twisted_const hr hM hlt hodd hw0
      -- Compare both `f_w` and `f0` against `r` via `resInfty_twisted_const`!
      have h0_eq : resInfty (Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3)) (f0 * M ^ 3 * N1 ^ 2) =
          resInfty (Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3)) (r * M ^ 3 * N1 ^ 2) := by
        have hN1_ne : N1 ≠ 0 := by
          obtain ⟨hQT2_mon, _⟩ := Q_T2_monic_of_odd_sub hr hM hlt hodd
          rw [show N1 = M ^ 2 * Q_T2 from hasseDeriv_one_mul_cube r M]
          exact mul_ne_zero (hM.pow 2).ne_zero hQT2_mon.ne_zero
        have hf0_mon := (monic_add_M_mul_fourPowComp hr hM hlt hw0).1
        have hFt0_mon : (f0 * M ^ 3).Monic := hf0_mon.mul (hM.pow 3)
        have hFt0_deg : (f0 * M ^ 3).natDegree = r.natDegree + 3 * M.natDegree := by
          rw [Polynomial.natDegree_mul hf0_mon.ne_zero (hM.pow 3).ne_zero, Polynomial.natDegree_pow,
            (monic_add_M_mul_fourPowComp hr hM hlt hw0).2]
        have hsplit0 : Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * Polynomial.hasseDeriv 4 (f0 * M ^ 3)) =
            Polynomial.X ^ 3 * Polynomial.hasseDeriv 4 (f0 * M ^ 3) * N1 ^ 2 +
              Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3) := by ring
        have hres0 : resInfty (Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 +
              N1 ^ 2 * Polynomial.hasseDeriv 4 (f0 * M ^ 3))) (f0 * M ^ 3 * N1 ^ 2) =
            ((Nat.choose (r.natDegree + 3 * M.natDegree) 4 : ℕ) : F) +
              resInfty (Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3)) (f0 * M ^ 3 * N1 ^ 2) := by
          rw [hsplit0, resInfty_add_left, resInfty_mul_right_cancel (pow_ne_zero 2 hN1_ne),
            resInfty_X_cube_hasseDeriv_four hFt0_mon, hFt0_deg]
        exact add_left_cancel (hres0.symm.trans hw0_res)
      rw [h0_eq]; exact hw_res
  -- (2) `A4` freezing:
  have hA4_eq : resInfty U4 A4 = resInfty U4_0 A4 :=
    resInfty_A4_const' hM hc hcop hQT2_eq hcop_gb hcop_gM hcop_sqfM_b hP2_dvd hQ_dvd hcop0 hU4_0_raw hU4
  -- (3) `A3` local cube law + Frobenius descent:
  have hU3_eq : A3 ∣ f_w * M ^ 7 * (C c * QbT) ^ 2 * U3 - Nw := by
    have hfac : f_w * M ^ 7 * (C c * QbT) ^ 2 = f_w * A2 * A4 := by
      dsimp only [A2, A4]; rw [(sqfPart_mul_powPart hM).symm, mul_pow, map_pow]; ring
    rw [hfac]; exact hU3
  have hA3_local := resInfty_Q_good_twisted' hc hQT2_eq hcop_gb hcop_gM hsplitG
    (fun β _ ↦ sqrtL_sq β) (fun β _ ↦ hu β) (fun β _ ↦ hγ β) hw_ne hU3_eq
  let sum_L : L := ∑ β ∈ rootsG, γ_val β / (w.eval₂ ι β + u_val β)
  let y_S_L : L := ∑ β ∈ rootsG,
    sqrtL β * (N2.eval₂ ι (sqrtL β)) ^ 2 / (N3.eval₂ ι (sqrtL β) * Ftw.eval₂ ι (sqrtL β))
  have hpow_comm : ∀ (x : L) (k : ℕ), (x ^ k) ^ (2 ^ a) = (x ^ (2 ^ a)) ^ k := fun x k ↦ by
    rw [← pow_mul, mul_comm, pow_mul]
  have ht₀_frob : ∀ β : L, (sqrtL β) ^ (2 ^ a) = sqrtL (β ^ (2 ^ a)) := fun β ↦ sqrtL_pow_two_pow a β
  have hu_frob : ∀ β, (u_val β) ^ (2 ^ a) = u_val (β ^ (2 ^ a)) := fun β ↦ by
    apply sq_injective_char2
    rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, hu β, hu (β ^ (2 ^ a)),
      div_pow, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, ht₀_frob β]
  have hγ_frob : ∀ β, (γ_val β) ^ (2 ^ a) = γ_val (β ^ (2 ^ a)) := fun β ↦ by
    apply sq_injective_char2
    rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, hγ β, hγ (β ^ (2 ^ a)),
      div_pow, mul_pow, hpow_comm _ 3, hpow_comm _ 2, hpow_comm _ 4,
      ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, ht₀_frob β]
  have hsum_fixed : sum_L ^ (2 ^ a) = sum_L := by
    refine sum_pow_two_pow_eq_self_of_equivariant a hrootsG_frob _ fun β _ ↦ ?_
    rw [div_pow, add_pow_two_pow, hγ_frob β, ← eval₂_pow_two_pow hcard, hu_frob β]
  have hyS_fixed : y_S_L ^ (2 ^ a) = y_S_L := by
    refine sum_pow_two_pow_eq_self_of_equivariant a hrootsG_frob _ fun β _ ↦ ?_
    rw [div_pow, mul_pow, mul_pow, hpow_comm _ 2, ht₀_frob β,
      ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, ht₀_frob β]
  obtain ⟨sum_F, hsum_F⟩ := exists_algebraMap_of_pow_two_pow_eq' hcard hsum_fixed
  obtain ⟨y_S_F, hyS_F⟩ := exists_algebraMap_of_pow_two_pow_eq' hcard hyS_fixed
  have hA3_F : resInfty U3 A3 = sum_F ^ 2 + (y_S_F ^ 2 + y_S_F) := by
    apply ι.injective; change ι (resInfty U3 A3) = ι (sum_F ^ 2 + (y_S_F ^ 2 + y_S_F))
    rw [map_add, map_add, map_pow, map_pow, hsum_F, hyS_F]; exact hA3_local
  -- (4) `f_w` + `A2` term -> `delta2Roots (f_w * M_odd)` + `C_1_F` + `y_M ^ 2 + y_M`!
  have hf_roots_card : (f_w.map ι).roots.card = f_w.natDegree := by
    rw [← hfw_mon_deg.1.natDegree_map ι]
    exact (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _)).symm
  let l_f : List L := (f_w.map ι).roots.toList
  have hl_f_len : l_f.length = f_w.natDegree := by rw [Multiset.length_toList, hf_roots_card]
  let α : Fin f_w.natDegree → L := fun i ↦ l_f.get (i.cast hl_f_len.symm)
  have hsplit_f : f_w.map ι = ∏ i : Fin f_w.natDegree, (Polynomial.X - C (α i)) := by
    have hprod_ms : f_w.map ι = ((f_w.map ι).roots.map (fun r ↦ Polynomial.X - C r)).prod :=
      (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hfw_mon_deg.1.map ι)
        (by rw [hf_roots_card, hfw_mon_deg.1.natDegree_map])).symm
    rw [hprod_ms, show (f_w.map ι).roots = (l_f : Multiset L) from (Multiset.coe_toList _).symm,
      Multiset.map_coe, Multiset.prod_coe]
    have hfin : (l_f.map (fun r ↦ Polynomial.X - C r)).prod =
        ∏ i : Fin l_f.length, (Polynomial.X - C (l_f.get i)) := by
      rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem <;> simp
    rw [hfin]; exact Fintype.prod_equiv (finCongr hl_f_len) _ _ (fun i ↦ by simp [α])
  have hU1_rw : f_w ∣ M ^ 3 * (Polynomial.hasseDeriv 1 Ftw) ^ 2 * U1 - Nw := by
    have hfac : M ^ 3 * (Polynomial.hasseDeriv 1 Ftw) ^ 2 = A2 * A3 * A4 := by
      dsimp only [Ftw, f_w, A2, A3, A4]
      rw [hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inl rfl), hasseDeriv_one_mul_cube,
        hQT2_eq, (sqfPart_mul_powPart hM).symm, mul_pow, map_pow]; ring
    rw [hfac]; exact hU1
  have hU2_rw : M_sqf ^ 7 ∣
      f_w * M_pow ^ 7 * (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2 * U2 - Nw := by
    have hfac : f_w * M_pow ^ 7 * (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2 =
        f_w * A3 * A4 := by
      dsimp only [f_w, A3, A4]; rw [Q_T2_add_M_mul_fourPowComp r M w, hQT2_eq, mul_pow, map_pow]; ring
    rw [hfac]; exact hU2
  have hAB := resInfty_f_add_Msqf_twisted' hM hcop hP2_dvd hQ_dvd rfl hfw_mon_deg.1 hsep
    hsplit_f hsplit_Modd hU1_rw hU2_rw
  let rootsMsqf := (M_sqf.map ι).roots.toFinset
  let y_M_L : L := ∑ γ ∈ rootsMsqf,
    γ * ((Polynomial.hasseDeriv 1 f_w).eval₂ ι γ / f_w.eval₂ ι γ +
      (Polynomial.hasseDeriv 2 M).eval₂ ι γ / (Polynomial.hasseDeriv 1 M).eval₂ ι γ)
  have hyM_fixed : y_M_L ^ (2 ^ a) = y_M_L := by
    refine sum_pow_two_pow_eq_self_of_equivariant a
      (fun γ hγ ↦ frob_mem_roots_toFinset hcard (sqfPart_monic M).ne_zero hγ) _ fun γ _ ↦ ?_
    rw [mul_pow, add_pow_two_pow, div_pow, div_pow,
      ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard,
      ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard]
  obtain ⟨y_M_F, hyM_F⟩ := exists_algebraMap_of_pow_two_pow_eq' hcard hyM_fixed
  let G := f_w * M_odd
  have hG_mon : G.Monic := hfw_mon_deg.1.mul hModd_mon
  have hcop_fw_Modd : IsCoprime f_w M_odd :=
    isCoprime_of_dvd_right' hcop_fw_M ⟨halfPowPart M ^ 2, hM_odd_half.symm⟩
  have hG_sep : G.Separable := hsep.mul hModd_sep hcop_fw_Modd
  have hG_deg : G.natDegree = f_w.natDegree + M_odd.natDegree :=
    Polynomial.natDegree_mul hfw_mon_deg.1.ne_zero hModd_mon.ne_zero
  let β_G : Fin G.natDegree → L := fun k ↦ Fin.append α γ_odd (k.cast hG_deg)
  have hsplit_G : G.map ι = ∏ k : Fin G.natDegree, (Polynomial.X - C (β_G k)) := by
    conv_lhs => rw [show G = f_w * M_odd from rfl, Polynomial.map_mul, hsplit_f, hsplit_Modd]
    symm
    calc ∏ k : Fin G.natDegree, (Polynomial.X - C (β_G k))
        = ∏ k : Fin (f_w.natDegree + M_odd.natDegree), (Polynomial.X - C (Fin.append α γ_odd k)) :=
          Fintype.prod_equiv (finCongr hG_deg) _ _ (fun _ ↦ rfl)
      _ = (∏ i : Fin f_w.natDegree, (Polynomial.X - C (Fin.append α γ_odd (Fin.castAdd _ i)))) *
            (∏ j : Fin M_odd.natDegree, (Polynomial.X - C (Fin.append α γ_odd (Fin.natAdd _ j)))) :=
          Fin.prod_univ_add _
      _ = (∏ i : Fin f_w.natDegree, (Polynomial.X - C (α i))) *
            (∏ j : Fin M_odd.natDegree, (Polynomial.X - C (γ_odd j))) := by
          simp only [Fin.append_left, Fin.append_right]
  have hdelta_G : delta2Roots β_G = delta2Roots (Fin.append α γ_odd) := by
    unfold delta2Roots
    refine Finset.sum_bij (fun p _ ↦ (p.1.cast hG_deg, p.2.cast hG_deg))
      (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Fin.lt_def.mpr (Finset.mem_filter.mp hp).2)
      (fun p₁ _ p₂ _ heq ↦ by simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_cast] at heq; exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2))
      (fun q hq ↦ ⟨(q.1.cast hG_deg.symm, q.2.cast hG_deg.symm),
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Fin.lt_def.mpr (Finset.mem_filter.mp hq).2,
        by ext <;> simp⟩)
      (fun _ _ ↦ rfl)
  let d_G : F := const_F + sum_F ^ 2 + ((y_S_F + y_M_F) ^ 2 + (y_S_F + y_M_F))
  have hd_G : ι d_G = delta2Roots β_G := by
    have hpf_rearr : resInfty U1 f_w + resInfty U2 A2 =
        C_inf_F + resInfty U4_0 A4 + (sum_F ^ 2 + (y_S_F ^ 2 + y_S_F)) := by
      have h1 := hpf4; rw [hInf_eq, hA4_eq, hA3_F] at h1
      have h2F : (2 : F) = 0 := CharTwo.two_eq_zero
      linear_combination h1.symm - (resInfty U4_0 A4 + (sum_F ^ 2 + (y_S_F ^ 2 + y_S_F))) * h2F
    have hAB' : ι (resInfty U1 f_w + resInfty U2 A2) =
        delta2Roots (Fin.append α γ_odd) + ι C_1_F + (ι y_M_F ^ 2 + ι y_M_F) := by
      rw [hC1_F, hyM_F]; dsimp only [y_M_L, rootsMsqf, M_sqf, ι]
      have hdeg_raw : (r + M * fourPowComp (w0 + Q_fr * v)).natDegree = r.natDegree := hfw_mon_deg.2
      simpa only [hdeg_raw] using hAB
    rw [hpf_rearr] at hAB'; rw [hdelta_G]
    have h2L : (2 : L) = 0 := CharTwo.two_eq_zero
    simp only [d_G, const_F, map_add, map_pow] at hAB' ⊢
    linear_combination hAB' + (ι C_1_F + ι y_M_F ^ 2 + ι y_M_F + ι y_S_F * ι y_M_F) * h2L
  refine ⟨sum_F, hsum_F, ?_⟩
  have hmoeb_G := moebius_eq_neg_one_pow_mul_psi2 hcard hG_mon hG_sep hsplit_G hd_G
  have hmoeb_mul : moebius G = moebius f_w * moebius M_odd := hcop_fw_Modd.isRelPrime.moebius_mul
  have hModd_sq : moebius M_odd * moebius M_odd = 1 := by
    rcases moebius_eq_one_or_neg_one_of_squarefree hModd_mon hModd_sqf with h | h <;> simp [M_odd, h]
  have hpsi : psi2 a d_G = psi2 a const_F * psi2 a sum_F := by
    simp only [d_G]
    rw [psi2_add a (const_F + sum_F ^ 2) _ (pow_two_pow_eq_self_of_card hcard _)
        (pow_two_pow_eq_self_of_card hcard _),
      psi2_artin_schreier a (y_S_F + y_M_F) (pow_two_pow_eq_self_of_card hcard _), mul_one,
      psi2_add a const_F (sum_F ^ 2) (pow_two_pow_eq_self_of_card hcard _)
        (pow_two_pow_eq_self_of_card hcard _),
      psi2_sq a sum_F (pow_two_pow_eq_self_of_card hcard _)]
  have hG_deg' : G.natDegree = r.natDegree + M_odd.natDegree := by rw [hG_deg, hfw_mon_deg.2]
  rw [hmoeb_mul, hG_deg', hpsi] at hmoeb_G
  calc moebius f_w = (moebius f_w * moebius M_odd) * moebius M_odd := by rw [mul_assoc, hModd_sq, mul_one]
    _ = ((-1 : ℤ) ^ (r.natDegree + M_odd.natDegree) * (psi2 a const_F * psi2 a sum_F)) *
          moebius M_odd := by rw [hmoeb_G]
    _ = ε * psi2 a sum_F := by simp only [ε]; ring

set_option maxHeartbeats 4000000 in
/-- If coprimality with `Q_bad(X^2)` fails at `w0`, then `moebius (r + M * fourPowComp (w0 + Q_fr * v)) = 0`
for EVERY `v`. -/
lemma moebius_M_twisted_eq_zero_of_not_coprime_Qbad {F : Type*} [Field F] [Finite F] [CharP F 2]
    {r M Q_fr w0 v : F[X]} (hM : M.Monic) (hcop : IsCoprime r M)
    (hQu_ne : evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r) ≠ 0)
    (hQ_dvd :
      powPart (C (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).leadingCoeff⁻¹ *
          evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)) *
        normalize (EuclideanDomain.gcd
          (sqfPart (C (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).leadingCoeff⁻¹ *
            evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)))
          (evenPart ((powPart M) ^ 2))) ∣ Q_fr)
    (hnotcop0 : ¬ IsCoprime (r + M * fourPowComp w0)
      ((powPart (C (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).leadingCoeff⁻¹ *
          evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)) *
        normalize (EuclideanDomain.gcd
          (sqfPart (C (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).leadingCoeff⁻¹ *
            evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)))
          (evenPart ((powPart M) ^ 2)))).comp (Polynomial.X ^ 2))) :
    moebius (r + M * fourPowComp (w0 + Q_fr * v)) = 0 := by
  set Q_T2 := M * Polynomial.derivative r + Polynomial.derivative M * r
  set Q_u := evenPart Q_T2
  set c := Q_u.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQu_ne
  set Q_u_mon := C c⁻¹ * Q_u
  set Q_sqf := sqfPart Q_u_mon
  set Q_pow := powPart Q_u_mon
  set g := normalize (EuclideanDomain.gcd Q_sqf (evenPart ((powPart M) ^ 2)))
  set Q_bad := Q_pow * g
  set Q_good := Q_sqf / g
  have hQgb : Q_good * Q_bad = Q_u_mon := (isCoprime_Q_good_M_props hM hcop hQu_ne).1
  have hQT2_eq : Q_T2 = C c * Q_good.comp (Polynomial.X ^ 2) * Q_bad.comp (Polynomial.X ^ 2) := by
    have hQu_eq : Q_u = C c * Q_good * Q_bad := by
      rw [mul_assoc, hQgb, show Q_u_mon = C c⁻¹ * Q_u from rfl, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hc, map_one, one_mul]
    rw [show Q_T2 = M * Polynomial.derivative r + Polynomial.derivative M * r from rfl,
      Q_T2_eq_evenPart_comp_X_sq r M,
      show evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r) = Q_u from rfl,
      hQu_eq, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp]
  set f0 := r + M * fourPowComp w0
  set f_w := r + M * fourPowComp (w0 + Q_fr * v)
  have hQb_diff : Q_bad.comp (Polynomial.X ^ 2) ∣ f_w - f0 := by
    rw [show f_w - f0 = M * (fourPowComp (w0 + Q_fr * v) - fourPowComp w0) by simp only [f_w, f0]; ring]
    exact ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans
      (comp_X_sq_sq_dvd_fourPowComp_sub hQ_dvd)).trans (dvd_mul_left _ _)
  have hnotcop_w : ¬ IsCoprime f_w (Q_bad.comp (Polynomial.X ^ 2)) := by
    intro hcop_w
    exact hnotcop0 (isCoprime_of_dvd_sub hcop_w (by
      obtain ⟨q, hq⟩ := hQb_diff; exact ⟨-q, by linear_combination -hq⟩))
  apply moebius_eq_zero_of_not_separable
  intro hsep
  have hcop_fw_M : IsCoprime f_w M := isCoprime_of_dvd_sub hcop ⟨fourPowComp (w0 + Q_fr * v), by simp [f_w]⟩
  have h1 : IsCoprime f_w (M * Polynomial.derivative f_w) := hcop_fw_M.mul_right hsep
  have hQ_fw : M * Polynomial.derivative f_w + Polynomial.derivative M * f_w = Q_T2 :=
    Q_T2_add_M_mul_fourPowComp r M (w0 + Q_fr * v)
  have h2 : IsCoprime f_w Q_T2 :=
    (isCoprime_of_dvd_sub h1.symm ⟨Polynomial.derivative M, by linear_combination hQ_fw.symm⟩).symm
  rw [hQT2_eq, IsCoprime.mul_right_iff] at h2
  exact hnotcop_w h2.2

set_option maxHeartbeats 4000000 in
/-- **Unified Odd/Even-`m` Frobenius-Equivariant `M`-Twisted Sub-Fibre Freezing Theorem (for Sum 3)**:
works uniformly for BOTH odd and even `m = r.natDegree - M.natDegree` (only requiring `Q_u ≠ 0`),
uses canonical `sqrtL`, and exposes Frobenius equivariance of `u_val, γ_val` and `M(sqrtL β) ≠ 0`. -/
theorem moebius_M_twisted_subfibre_eq_psi2_equivariant
    {F L : Type*} [Field F] [Finite F] [CharP F 2]
    {a : ℕ} (hcard : Nat.card F = 2 ^ a) [Field L] [Algebra F L] [IsAlgClosed L]
    {r M Q_fr w0 : F[X]} (hr : r.Monic) (hM : M.Monic) (hcop : IsCoprime r M)
    (hlt : M.natDegree < r.natDegree)
    (hQu_ne : evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r) ≠ 0)
    (hQ_dvd :
      powPart (C (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).leadingCoeff⁻¹ *
          evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)) *
        normalize (EuclideanDomain.gcd
          (sqfPart (C (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).leadingCoeff⁻¹ *
            evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)))
          (evenPart ((powPart M) ^ 2))) ∣ Q_fr)
    (hw0 : w0.degree < (((r.natDegree - M.natDegree + 3) / 4 : ℕ) : WithBot ℕ))
    (hcop0 : IsCoprime (r + M * fourPowComp w0)
      ((powPart (C (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).leadingCoeff⁻¹ *
          evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)) *
        normalize (EuclideanDomain.gcd
          (sqfPart (C (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).leadingCoeff⁻¹ *
            evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)))
          (evenPart ((powPart M) ^ 2)))).comp (Polynomial.X ^ 2))) :
    let Q_T2 := M * Polynomial.derivative r + Polynomial.derivative M * r
    let Q_u := evenPart Q_T2
    let Q_u_mon := C Q_u.leadingCoeff⁻¹ * Q_u
    let M_pow_u := evenPart ((powPart M) ^ 2)
    let Q_sqf := sqfPart Q_u_mon
    let g := normalize (EuclideanDomain.gcd Q_sqf M_pow_u)
    let Q_good := Q_sqf / g
    let D := (r.natDegree - M.natDegree + 3) / 4
    let e_inf := if Even (r.natDegree - M.natDegree) then
      (r.natDegree + M.natDegree) / 2 - 1 - Q_u.natDegree + 1 else 0
    let rootsG := (Q_good.map (algebraMap F L)).roots.toFinset
    ∃ (ε : ℤ) (γ_val u_val : L → L),
      (ε = 1 ∨ ε = -1) ∧
      (Q_good.map (algebraMap F L) = ∏ β ∈ rootsG, (Polynomial.X - C β) ∧ rootsG.card = Q_good.natDegree) ∧
      (∀ β ∈ rootsG, M.eval₂ (algebraMap F L) (sqrtL β) ≠ 0) ∧
      (∀ β ∈ rootsG, (u_val β) ^ 2 =
        r.eval₂ (algebraMap F L) (sqrtL β) / M.eval₂ (algebraMap F L) (sqrtL β)) ∧
      (∀ β ∈ rootsG, (γ_val β = 0 ↔ (W2 r M).eval₂ (algebraMap F L) (sqrtL β) = 0)) ∧
      (∀ β ∈ rootsG, (u_val β) ^ (2 ^ a) = u_val (β ^ (2 ^ a))) ∧
      (∀ β ∈ rootsG, (γ_val β) ^ (2 ^ a) = γ_val (β ^ (2 ^ a))) ∧
      ∀ v : F[X], (Q_fr * v).degree < (((D - e_inf : ℕ) : WithBot ℕ)) →
        let w := w0 + Q_fr * v
        let f_w := r + M * fourPowComp w
        (f_w.Monic ∧ f_w.natDegree = r.natDegree) ∧
        (f_w.Separable ↔ ∀ β ∈ rootsG, w.eval₂ (algebraMap F L) β + u_val β ≠ 0) ∧
        (f_w.Separable → ∃ sum_F : F,
          algebraMap F L sum_F = ∑ β ∈ rootsG, γ_val β / (w.eval₂ (algebraMap F L) β + u_val β) ∧
          moebius f_w = ε * psi2 a sum_F) := by
  have : CharP L 2 := charP_two_of_algebra' F
  let ι : F →+* L := algebraMap F L
  set Q_T2 := M * Polynomial.derivative r + Polynomial.derivative M * r
  set Q_u := evenPart Q_T2
  set c : F := Q_u.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQu_ne
  set Q_u_mon := C c⁻¹ * Q_u
  set M_sqf := sqfPart M
  set M_pow := powPart M
  set M_odd := oddMultPart M
  set M_powOdd := powOddMultPart M
  set M_pow_u := evenPart (M_pow ^ 2)
  set Q_sqf := sqfPart Q_u_mon
  set Q_pow := powPart Q_u_mon
  set g := normalize (EuclideanDomain.gcd Q_sqf M_pow_u)
  set Q_bad := Q_pow * g
  set Q_good := Q_sqf / g
  have hprops := isCoprime_Q_good_M_props hM hcop hQu_ne
  have hQgb : Q_good * Q_bad = Q_u_mon := hprops.1
  have hQgood_mon : Q_good.Monic := hprops.2.1
  have hQbad_mon : Q_bad.Monic := hprops.2.2.1
  have hQgood_sqf : Squarefree Q_good := hprops.2.2.2.1
  have hcop_gb : IsCoprime Q_good Q_bad := hprops.2.2.2.2.1
  have hcop_gM : IsCoprime (Q_good.comp (Polynomial.X ^ 2)) M := hprops.2.2.2.2.2.1
  have hcop_sqfM_b : IsCoprime M_sqf (Q_bad.comp (Polynomial.X ^ 2)) := hprops.2.2.2.2.2.2.1
  have hP2_dvd : ∀ P ∈ primes F, P ∣ M_pow → P ^ 2 ∣ Q_bad.comp (Polynomial.X ^ 2) := hprops.2.2.2.2.2.2.2
  have hQT2_eq : Q_T2 = C c * Q_good.comp (Polynomial.X ^ 2) * Q_bad.comp (Polynomial.X ^ 2) := by
    have hQu_eq : Q_u = C c * Q_good * Q_bad := by
      rw [mul_assoc, hQgb, show Q_u_mon = C c⁻¹ * Q_u from rfl, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hc, map_one, one_mul]
    rw [show Q_T2 = M * Polynomial.derivative r + Polynomial.derivative M * r from rfl,
      Q_T2_eq_evenPart_comp_X_sq r M,
      show evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r) = Q_u from rfl,
      hQu_eq, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp]
  set rootsG := (Q_good.map ι).roots.toFinset
  have hsplit_card := monic_squarefree_splits_finset (L := L) hQgood_mon hQgood_sqf
  have hsplitG : Q_good.map ι = ∏ β ∈ rootsG, (Polynomial.X - C β) := hsplit_card.1
  let u_val : L → L := fun β ↦ sqrtL (r.eval₂ ι (sqrtL β) / M.eval₂ ι (sqrtL β))
  have hu : ∀ β, (u_val β) ^ 2 = r.eval₂ ι (sqrtL β) / M.eval₂ ι (sqrtL β) := fun β ↦ sqrtL_sq (L := L) _
  set N1 := Polynomial.hasseDeriv 1 (r * M ^ 3)
  set N2 := Polynomial.hasseDeriv 2 (r * M ^ 3)
  set N3 := Polynomial.hasseDeriv 3 (r * M ^ 3)
  let γ_val : L → L := fun β ↦
    sqrtL ((N2.eval₂ ι (sqrtL β)) ^ 3 / ((N3.eval₂ ι (sqrtL β)) ^ 2 * (M.eval₂ ι (sqrtL β)) ^ 4))
  have hγ : ∀ β, (γ_val β) ^ 2 =
      (N2.eval₂ ι (sqrtL β)) ^ 3 / ((N3.eval₂ ι (sqrtL β)) ^ 2 * (M.eval₂ ι (sqrtL β)) ^ 4) :=
    fun β ↦ sqrtL_sq (L := L) _
  have hpow_comm : ∀ (x : L) (k : ℕ), (x ^ k) ^ (2 ^ a) = (x ^ (2 ^ a)) ^ k := fun x k ↦ by
    rw [← pow_mul, mul_comm, pow_mul]
  have hu_frob : ∀ β, (u_val β) ^ (2 ^ a) = u_val (β ^ (2 ^ a)) := fun β ↦ by
    apply sq_injective_char2
    rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, hu β, hu (β ^ (2 ^ a)),
      div_pow, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, sqrtL_pow_two_pow a β]
  have hγ_frob : ∀ β, (γ_val β) ^ (2 ^ a) = γ_val (β ^ (2 ^ a)) := fun β ↦ by
    apply sq_injective_char2
    rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, hγ β, hγ (β ^ (2 ^ a)),
      div_pow, mul_pow, hpow_comm _ 3, hpow_comm _ 2, hpow_comm _ 4,
      ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard,
      sqrtL_pow_two_pow a β]
  have hM_ne_G : ∀ β ∈ rootsG, M.eval₂ ι (sqrtL β) ≠ 0 := by
    intro β hβ
    have hQg0 : (Q_good.comp (Polynomial.X ^ 2)).eval₂ ι (sqrtL β) = 0 := by
      rw [Polynomial.eval₂_comp, Polynomial.eval₂_pow, Polynomial.eval₂_X, sqrtL_sq β,
        ← Polynomial.eval_map, hsplitG, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hβ (by simp)
    obtain ⟨x, y, hxy⟩ := hcop_gM
    have hev := congrArg (Polynomial.eval₂ ι (sqrtL β)) hxy
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hQg0,
      mul_zero, zero_add] at hev
    intro h0; rw [h0, mul_zero] at hev; exact zero_ne_one hev
  have hQT2_zero_G : ∀ β ∈ rootsG, Q_T2.eval₂ ι (sqrtL β) = 0 := by
    intro β hβ
    have hQg0 : (Q_good.comp (Polynomial.X ^ 2)).eval₂ ι (sqrtL β) = 0 := by
      rw [Polynomial.eval₂_comp, Polynomial.eval₂_pow, Polynomial.eval₂_X, sqrtL_sq β,
        ← Polynomial.eval_map, hsplitG, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hβ (by simp)
    rw [hQT2_eq]; simp [hQg0]
  have hN3_ne_G : ∀ β ∈ rootsG, N3.eval₂ ι (sqrtL β) ≠ 0 := by
    intro β hβ
    have hQg0 : (Q_good.map ι).eval β = 0 := by
      rw [hsplitG, Polynomial.eval_prod]; exact Finset.prod_eq_zero hβ (by simp)
    have hQT2_comp : Q_T2 = (C c * Q_good * Q_bad).comp (Polynomial.X ^ 2) := by
      symm; rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp]; exact hQT2_eq.symm
    have hN3_ev : N3.eval₂ ι (sqrtL β) =
        (M.eval₂ ι (sqrtL β)) ^ 2 *
          (ι c * (Polynomial.derivative (Q_good.map ι)).eval β * Q_bad.eval₂ ι β) := by
      rw [show N3 = Polynomial.hasseDeriv 3 (r * M ^ 3) from rfl, hasseDeriv_three_mul_cube r M,
        Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        show M * Polynomial.derivative r + Polynomial.derivative M * r = Q_T2 from rfl,
        hQT2_zero_G β hβ, mul_zero, add_zero, hQT2_comp, hasseDeriv_two_comp_X_sq, Polynomial.eval₂_comp]
      simp only [Polynomial.eval₂_pow, Polynomial.eval₂_X, sqrtL_sq β]
      congr 1
      rw [← Polynomial.eval_map, ← Polynomial.derivative_map, Polynomial.map_mul,
        Polynomial.map_mul, Polynomial.map_C]
      simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hQg0, mul_zero, add_zero,
        Polynomial.eval_map]
    have hGd_ne : (Polynomial.derivative (Q_good.map ι)).eval β ≠ 0 := by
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
      obtain ⟨x, y, hxy⟩ := hcop_gb
      have hev := congrArg (Polynomial.eval₂ ι β) hxy
      have hQg0' : Q_good.eval₂ ι β = 0 := by rwa [← Polynomial.eval_map]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hQg0',
        mul_zero, zero_add] at hev
      intro h0; rw [h0, mul_zero] at hev; exact zero_ne_one hev
    rw [hN3_ev]
    exact mul_ne_zero (pow_ne_zero 2 (hM_ne_G β hβ))
      (mul_ne_zero (mul_ne_zero ((map_ne_zero ι).mpr hc) hGd_ne) hQb_ne)
  have hγ_zero_iff : ∀ β ∈ rootsG, γ_val β = 0 ↔ (W2 r M).eval₂ ι (sqrtL β) = 0 := by
    intro β hβ
    have hN2_ev : N2.eval₂ ι (sqrtL β) = (M.eval₂ ι (sqrtL β)) ^ 2 * (W2 r M).eval₂ ι (sqrtL β) := by
      rw [show N2 = Polynomial.hasseDeriv 2 (r * M ^ 3) from rfl, hasseDeriv_two_mul_cube r M,
        Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        show M * Polynomial.derivative r + Polynomial.derivative M * r = Q_T2 from rfl,
        hQT2_zero_G β hβ, mul_zero, add_zero]
    have hMne := hM_ne_G β hβ
    have hN3ne := hN3_ne_G β hβ
    constructor
    · intro h0
      have hsq := hγ β
      rw [h0, zero_pow (by decide : 2 ≠ 0), eq_comm, div_eq_zero_iff] at hsq
      rcases hsq with h3 | hden
      · have hN2_0 : N2.eval₂ ι (sqrtL β) = 0 := eq_zero_of_pow_eq_zero h3
        rw [hN2_ev] at hN2_0
        exact (mul_eq_zero.mp hN2_0).resolve_left (pow_ne_zero 2 hMne)
      · exact absurd hden (mul_ne_zero (pow_ne_zero 2 hN3ne) (pow_ne_zero 4 hMne))
    · intro hW0
      have hsq := hγ β
      rw [hN2_ev, hW0, mul_zero, zero_pow (by decide : 3 ≠ 0), zero_div] at hsq
      exact eq_zero_of_pow_eq_zero hsq
  set f0 := r + M * fourPowComp w0
  set QgT := Q_good.comp (Polynomial.X ^ 2)
  set QbT := Q_bad.comp (Polynomial.X ^ 2)
  set A2 := M_sqf ^ 7
  set A3 := QgT ^ 2
  set A4 := C (c ^ 2) * M_pow ^ 7 * QbT ^ 2
  have hMsqf_dvd_M : M_sqf ∣ M := ⟨M_pow, (sqfPart_mul_powPart hM).symm⟩
  have hMpow_dvd_M : M_pow ∣ M := ⟨M_sqf, by rw [mul_comm, sqfPart_mul_powPart hM]⟩
  have hcop_f0_M : IsCoprime f0 M := isCoprime_of_dvd_sub hcop ⟨fourPowComp w0, by simp [f0]⟩
  have hcop_A4_base : IsCoprime A4 (f0 * A2 * A3) := by
    have hcop_c : IsCoprime (C (c ^ 2)) (f0 * A2 * A3) := (isCoprime_C_right (pow_ne_zero 2 hc) _).symm
    have hcop_Mpow : IsCoprime (M_pow ^ 7) (f0 * A2 * A3) :=
      (((isCoprime_of_dvd_right' hcop_f0_M hMpow_dvd_M).symm.mul_right
        (isCoprime_sqfPart_powPart M).symm.pow_right).mul_right
        (isCoprime_of_dvd_right' hcop_gM hMpow_dvd_M).symm.pow_right).pow_left
    have hcop_QbT : IsCoprime (QbT ^ 2) (f0 * A2 * A3) :=
      ((hcop0.symm.mul_right hcop_sqfM_b.symm.pow_right).mul_right
        (isCoprime_comp_X_sq hcop_gb).symm.pow_right).pow_left
    exact (hcop_c.mul_left hcop_Mpow).mul_left hcop_QbT
  set N0 := Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * Polynomial.hasseDeriv 4 (f0 * M ^ 3))
  obtain ⟨U4_0, hU4_0⟩ : ∃ U4_0 : F[X], A4 ∣ f0 * A2 * A3 * U4_0 - N0 := by
    obtain ⟨x, y, hxy⟩ := hcop_A4_base
    exact ⟨y * N0, -(x * N0), by have hmul := congrArg (· * N0) hxy; linear_combination hmul⟩
  obtain ⟨hModd_mon, hModd_sqf, _, _, hMpowOdd_mon, _, _, _, _⟩ := oddMultPart_props hM
  have hModd_sep : M_odd.Separable := PerfectField.separable_iff_squarefree.mpr hModd_sqf
  have hModd_roots_card : (M_odd.map ι).roots.card = M_odd.natDegree := by
    rw [← hModd_mon.natDegree_map ι]
    exact (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _)).symm
  let l_odd : List L := (M_odd.map ι).roots.toList
  have hl_odd_len : l_odd.length = M_odd.natDegree := by rw [Multiset.length_toList, hModd_roots_card]
  let γ_odd : Fin M_odd.natDegree → L := fun j ↦ l_odd.get (j.cast hl_odd_len.symm)
  have hsplit_Modd : M_odd.map ι = ∏ j : Fin M_odd.natDegree, (Polynomial.X - C (γ_odd j)) := by
    have hprod_ms : M_odd.map ι = ((M_odd.map ι).roots.map (fun r ↦ Polynomial.X - C r)).prod :=
      (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hModd_mon.map ι)
        (by rw [hModd_roots_card, hModd_mon.natDegree_map])).symm
    rw [hprod_ms, show (M_odd.map ι).roots = (l_odd : Multiset L) from (Multiset.coe_toList _).symm,
      Multiset.map_coe, Multiset.prod_coe]
    have hfin : (l_odd.map (fun r ↦ Polynomial.X - C r)).prod =
        ∏ i : Fin l_odd.length, (Polynomial.X - C (l_odd.get i)) := by
      rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem <;> simp
    rw [hfin]; exact Fintype.prod_equiv (finCongr hl_odd_len) _ _ (fun i ↦ by simp [γ_odd])
  set rootsMsqf := (M_sqf.map ι).roots.toFinset
  set rootsModd := (M_odd.map ι).roots.toFinset
  set rootsMpowOdd := (M_powOdd.map ι).roots.toFinset
  set C_1_L : L :=
    ((Nat.choose r.natDegree 2 + r.natDegree * rootsModd.card : ℕ) : L) +
      delta2Roots γ_odd +
      (∑ γ ∈ rootsMsqf, ∑ γ' ∈ rootsModd.erase γ, γ ^ 3 / (γ + γ') ^ 3) +
      (∑ γ ∈ rootsMpowOdd, γ ^ 3 * hasseP3 (f0.map ι) γ)
  have hC1_fixed : C_1_L ^ (2 ^ a) = C_1_L := by
    obtain ⟨d_odd, hd_odd⟩ := exists_delta2_mem_base hcard hModd_mon hModd_sep hsplit_Modd
    have h1 : (((Nat.choose r.natDegree 2 + r.natDegree * rootsModd.card : ℕ) : L)) ^ (2 ^ a) =
        ((Nat.choose r.natDegree 2 + r.natDegree * rootsModd.card : ℕ) : L) := by
      rw [← map_natCast ι, ← map_pow, pow_two_pow_eq_self_of_card hcard]
    have h2 : (delta2Roots γ_odd) ^ (2 ^ a) = delta2Roots γ_odd := by
      rw [← hd_odd, ← map_pow, pow_two_pow_eq_self_of_card hcard]
    have hrootsMsqf_frob : ∀ γ ∈ rootsMsqf, γ ^ (2 ^ a) ∈ rootsMsqf := fun γ hγ ↦
      frob_mem_roots_toFinset hcard (sqfPart_monic M).ne_zero hγ
    have hrootsModd_frob : ∀ γ ∈ rootsModd, γ ^ (2 ^ a) ∈ rootsModd := fun γ hγ ↦
      frob_mem_roots_toFinset hcard hModd_mon.ne_zero hγ
    have hrootsMpowOdd_frob : ∀ γ ∈ rootsMpowOdd, γ ^ (2 ^ a) ∈ rootsMpowOdd := fun γ hγ ↦
      frob_mem_roots_toFinset hcard hMpowOdd_mon.ne_zero hγ
    have hfinj : Function.Injective (fun x : L ↦ x ^ (2 ^ a)) := fun _ _ h ↦
      iterateFrobenius_inj L 2 a h
    have h3 : (∑ γ ∈ rootsMsqf, ∑ γ' ∈ rootsModd.erase γ, γ ^ 3 / (γ + γ') ^ 3) ^ (2 ^ a) =
        ∑ γ ∈ rootsMsqf, ∑ γ' ∈ rootsModd.erase γ, γ ^ 3 / (γ + γ') ^ 3 := by
      refine sum_pow_two_pow_eq_self_of_equivariant a hrootsMsqf_frob _ fun γ _ ↦ ?_
      rw [sum_pow_two_pow]
      have himg : (rootsModd.erase γ).image (fun x ↦ x ^ (2 ^ a)) = rootsModd.erase (γ ^ (2 ^ a)) := by
        have himg_all : rootsModd.image (fun x ↦ x ^ (2 ^ a)) = rootsModd :=
          Finset.eq_of_subset_of_card_le
            (fun x hx ↦ by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact hrootsModd_frob y hy)
            (by rw [Finset.card_image_of_injective _ hfinj])
        rw [Finset.image_erase hfinj, himg_all]
      calc ∑ γ' ∈ rootsModd.erase γ, (γ ^ 3 / (γ + γ') ^ 3) ^ (2 ^ a)
          = ∑ γ' ∈ rootsModd.erase γ, (γ ^ (2 ^ a)) ^ 3 / (γ ^ (2 ^ a) + γ' ^ (2 ^ a)) ^ 3 :=
            Finset.sum_congr rfl fun γ' _ ↦ by rw [div_pow, hpow_comm _ 3, hpow_comm _ 3, add_pow_two_pow]
        _ = ∑ x ∈ (rootsModd.erase γ).image (fun y ↦ y ^ (2 ^ a)),
              (γ ^ (2 ^ a)) ^ 3 / (γ ^ (2 ^ a) + x) ^ 3 :=
            (Finset.sum_image (f := fun x ↦ (γ ^ (2 ^ a)) ^ 3 / (γ ^ (2 ^ a) + x) ^ 3)
              (fun _ _ _ _ h ↦ hfinj h)).symm
        _ = ∑ γ' ∈ rootsModd.erase (γ ^ (2 ^ a)), (γ ^ (2 ^ a)) ^ 3 / (γ ^ (2 ^ a) + γ') ^ 3 := by rw [himg]
    have h4 : (∑ γ ∈ rootsMpowOdd, γ ^ 3 * hasseP3 (f0.map ι) γ) ^ (2 ^ a) =
        ∑ γ ∈ rootsMpowOdd, γ ^ 3 * hasseP3 (f0.map ι) γ := by
      refine sum_pow_two_pow_eq_self_of_equivariant a hrootsMpowOdd_frob _ fun γ _ ↦ ?_
      unfold hasseP3
      simp only [ι, Polynomial.hasseDeriv_map, Polynomial.eval_map, mul_pow, add_pow_two_pow,
        div_pow, hpow_comm _ 3, ← eval₂_pow_two_pow hcard]
    simp only [C_1_L, add_pow_two_pow, h1, h2, h3, h4]
  obtain ⟨C_1_F, hC1_F⟩ := exists_algebraMap_of_pow_two_pow_eq' hcard hC1_fixed
  have hU4_0_raw : C (c ^ 2) * M_pow ^ 7 * QbT ^ 2 ∣
      f0 * M_sqf ^ 7 * QgT ^ 2 * U4_0 -
        Polynomial.X ^ 3 * (Polynomial.hasseDeriv 2 (f0 * M ^ 3) ^ 3 +
          Polynomial.hasseDeriv 1 (f0 * M ^ 3) * Polynomial.hasseDeriv 2 (f0 * M ^ 3) *
            Polynomial.hasseDeriv 3 (f0 * M ^ 3) +
          Polynomial.hasseDeriv 1 (f0 * M ^ 3) ^ 2 * Polynomial.hasseDeriv 4 (f0 * M ^ 3)) := by
    simpa only [A4, A2, A3, N0, N1, N2, N3, f0,
      hasseDeriv_mul_cube_add_fourPowComp r M w0 (Or.inl rfl),
      hasseDeriv_mul_cube_add_fourPowComp r M w0 (Or.inr (Or.inl rfl)),
      hasseDeriv_mul_cube_add_fourPowComp r M w0 (Or.inr (Or.inr rfl))] using hU4_0
  set C_inf_F : F :=
    ((Nat.choose (r.natDegree + 3 * M.natDegree) 4 : ℕ) : F) +
      resInfty (Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3)) (f0 * M ^ 3 * N1 ^ 2)
  set const_F : F := C_1_F + C_inf_F + resInfty U4_0 A4
  let ε : ℤ := moebius M_odd * (-1 : ℤ) ^ (r.natDegree + M_odd.natDegree) * psi2 a const_F
  have hrootsG_frob : ∀ β ∈ rootsG, β ^ (2 ^ a) ∈ rootsG := fun β hβ ↦
    frob_mem_roots_toFinset hcard hQgood_mon.ne_zero hβ
  refine ⟨ε, γ_val, u_val, ?_, hsplit_card, hM_ne_G, fun β _ ↦ hu β, hγ_zero_iff,
    fun β _ ↦ hu_frob β, fun β _ ↦ hγ_frob β, ?_⟩
  · have h1 := moebius_eq_one_or_neg_one_of_squarefree hModd_mon hModd_sqf
    have h2 : (-1 : ℤ) ^ (r.natDegree + M_odd.natDegree) = 1 ∨
        (-1 : ℤ) ^ (r.natDegree + M_odd.natDegree) = -1 := neg_one_pow_eq_or ℤ _
    have h3 := psi2_eq_one_or_neg_one a const_F
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      simp [ε, M_odd, h1, h2, h3]
  · intro v hv
    exact moebius_M_twisted_step' hcard hr hM hcop hlt hQu_ne hc hQgood_mon hQbad_mon hQT2_eq
      hcop_gb hcop_gM hcop_sqfM_b hP2_dvd hQ_dvd hw0 hcop0 hsplitG hrootsG_frob hu hγ hM_ne_G
      hU4_0_raw hsplit_Modd hC1_F rfl hv

end EquivariantMTwistedFreezing

set_option maxHeartbeats 4000000 in
theorem moebius_M_twisted_subfibre_eq_psi2 {F L : Type*} [Field F] [Finite F] [CharP F 2]
    {a : ℕ} (hcard : Nat.card F = 2 ^ a) [Field L] [Algebra F L] [IsAlgClosed L]
    {r M Q_fr w0 : F[X]} (hr : r.Monic) (hM : M.Monic) (hcop : IsCoprime r M)
    (hlt : M.natDegree < r.natDegree) (hodd : Odd (r.natDegree - M.natDegree))
    (hQ_dvd :
      powPart (C (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).leadingCoeff⁻¹ *
          evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)) *
        normalize (EuclideanDomain.gcd
          (sqfPart (C (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).leadingCoeff⁻¹ *
            evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)))
          (evenPart ((powPart M) ^ 2))) ∣ Q_fr)
    (hcop0 : IsCoprime (r + M * fourPowComp w0)
      ((powPart (C (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).leadingCoeff⁻¹ *
          evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)) *
        normalize (EuclideanDomain.gcd
          (sqfPart (C (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).leadingCoeff⁻¹ *
            evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)))
          (evenPart ((powPart M) ^ 2)))).comp (Polynomial.X ^ 2))) :
    let Q_T2 := M * Polynomial.derivative r + Polynomial.derivative M * r
    let Q_u := evenPart Q_T2
    let Q_u_mon := C Q_u.leadingCoeff⁻¹ * Q_u
    let M_pow_u := evenPart ((powPart M) ^ 2)
    let Q_sqf := sqfPart Q_u_mon
    let g := normalize (EuclideanDomain.gcd Q_sqf M_pow_u)
    let Q_good := Q_sqf / g
    let rootsG := (Q_good.map (algebraMap F L)).roots.toFinset
    ∃ (ε : ℤ) (t₀ γ_val u_val : L → L),
      (ε = 1 ∨ ε = -1) ∧
      (Q_good.map (algebraMap F L) = ∏ β ∈ rootsG, (X - C β) ∧ rootsG.card = Q_good.natDegree) ∧
      (∀ β ∈ rootsG, (t₀ β) ^ 2 = β) ∧
      (∀ β ∈ rootsG, (u_val β) ^ 2 =
        r.eval₂ (algebraMap F L) (t₀ β) / M.eval₂ (algebraMap F L) (t₀ β)) ∧
      (∀ β ∈ rootsG, (γ_val β = 0 ↔ (W2 r M).eval₂ (algebraMap F L) (t₀ β) = 0)) ∧
      ∀ v : F[X], (w0 + Q_fr * v).degree < (((r.natDegree - M.natDegree + 3) / 4 : ℕ) : WithBot ℕ) →
        let w := w0 + Q_fr * v
        let f_w := r + M * fourPowComp w
        (f_w.Monic ∧ f_w.natDegree = r.natDegree) ∧
        (f_w.Separable ↔ ∀ β ∈ rootsG, w.eval₂ (algebraMap F L) β + u_val β ≠ 0) ∧
        (f_w.Separable → ∃ sum_F : F,
          algebraMap F L sum_F = ∑ β ∈ rootsG, γ_val β / (w.eval₂ (algebraMap F L) β + u_val β) ∧
          moebius f_w = ε * psi2 a sum_F) := by
  have hQu : evenPart (M * derivative r + derivative M * r) ≠ 0 := by
    intro h0
    have he := Q_T2_eq_evenPart_comp_X_sq r M
    rw [h0,Polynomial.zero_comp] at he
    exact (Q_T2_monic_of_odd_sub hr hM hlt hodd).1.ne_zero he
  let D := (r.natDegree - M.natDegree + 3) / 4
  by_cases hex : ∃ b : F[X], (w0 + Q_fr*b).degree < (D : WithBot ℕ)
  · obtain ⟨b,hb⟩ := hex
    have hc := isCoprime_of_dvd_sub (B:=r+M*fourPowComp (w0+Q_fr*b)) hcop0 (by
      rw [add_sub_add_left_eq_sub,← mul_sub]
      exact dvd_mul_of_dvd_right ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans
        (comp_X_sq_sq_dvd_fourPowComp_sub hQ_dvd)) _)
    obtain ⟨ε,γ,u,hε,hS,_,hu,hγ,_,_,hw⟩ :=
      moebius_M_twisted_subfibre_eq_psi2_equivariant (L:=L) hcard hr hM hcop hlt
        hQu hQ_dvd hb hc
    refine ⟨ε,sqrtL,γ,u,hε,hS,fun β _ => sqrtL_sq β,hu,hγ,?_⟩
    intro v hv
    rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd),Nat.sub_zero] at hw
    have he : Q_fr*(v-b) = (w0+Q_fr*v) - (w0+Q_fr*b) := by ring
    have hd : (Q_fr*(v-b)).degree < (D : WithBot ℕ) := by
      rw [he]
      exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt hv hb)
    have ht := hw (v-b) hd
    rw [show w0+Q_fr*b+Q_fr*(v-b) = w0+Q_fr*v by ring] at ht
    exact ht
  · have hprops := isCoprime_Q_good_M_props hM hcop hQu
    let ι := algebraMap F L
    refine ⟨1,sqrtL,fun β => (W2 r M).eval₂ ι (sqrtL β),
      fun β => sqrtL (r.eval₂ ι (sqrtL β) / M.eval₂ ι (sqrtL β)),Or.inl rfl,?_,
      fun β _ => sqrtL_sq β,fun _ _ => sqrtL_sq _,fun _ _ => Iff.rfl,
      fun v hv => (hex ⟨v,hv⟩).elim⟩
    exact monic_squarefree_splits_finset hprops.2.1 hprops.2.2.2.1

set_option maxHeartbeats 4000000 in
/-- **Route (a) Even-`m` Split Helper Lemma**:
For `f = a₀ + M * g` with `g` monic of even degree `m ≥ 2`, splitting `g = C c₀ + X * g₁`
(with `c₀ = g.coeff 0`, `g₁ = g.divX`) expresses `f = (a₀ + C c₀ * M) + (X * M) * g₁`
where `g₁` is monic of odd degree `m - 1`. -/
theorem even_deg_split_odd {F : Type*} [Field F] {a₀ M g : F[X]} {m : ℕ}
    (hg : g.Monic) (hdeg : g.natDegree = m) (heven : Even m) (hm : 2 ≤ m) :
    let c₀ := g.coeff 0
    let g₁ := g.divX
    g₁.Monic ∧ g₁.natDegree = m - 1 ∧ Odd g₁.natDegree ∧
      a₀ + M * g = (a₀ + C c₀ * M) + (X * M) * g₁ := by
  set c₀ := g.coeff 0
  set g₁ := g.divX
  have hg_split : g = C c₀ + X * g₁ := by
    have h := Polynomial.X_mul_divX_add g
    linear_combination -h
  have hdeg_le : g₁.natDegree ≤ m - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [Polynomial.coeff_divX]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hcoeff : g₁.coeff (m - 1) = 1 := by
    rw [Polynomial.coeff_divX, show m - 1 + 1 = m by omega, ← hdeg]
    exact hg.coeff_natDegree
  have hdeg_eq : g₁.natDegree = m - 1 :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
  have hg₁_mon : g₁.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff]
  have hodd : Odd g₁.natDegree := by
    rcases heven with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  refine ⟨hg₁_mon, hdeg_eq, hodd, ?_⟩
  rw [hg_split]
  ring


end ChowlaAndTwinPrimeOverFqT
end
