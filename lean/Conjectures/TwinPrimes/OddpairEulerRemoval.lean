import Mathlib

open Polynomial Finset

namespace OddEulerRemoval
noncomputable section

def V {F : Type} [Field F] {n : ℕ} (x : Fin n → F) : Polynomial F :=
  ∑ i : Fin n, C (x i) * X ^ (i : ℕ)

def read {F : Type} [Field F] (n : ℕ) (P : Polynomial F) (i : Fin n) : F :=
  P.coeff i

lemma low {F : Type} [Field F] {n : ℕ} (x : Fin n → F) (i : Fin n) :
    (V x).coeff i = x i := by
  simp [V, Fin.val_inj]

lemma high {F : Type} [Field F] {n i : ℕ} (x : Fin n → F) (h : n ≤ i) :
    (V x).coeff i = 0 := by
  rw [V, finsetSum_coeff]
  exact sum_eq_zero fun j _ => by rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]

def M {F : Type} [Field F] {n : ℕ} (x : Fin n → F) : Polynomial F :=
  X ^ n + V x

lemma spec {F : Type} [Field F] {n : ℕ} (x : Fin n → F) :
    (M x).Monic ∧ (M x).natDegree = n := by
  have hl : (M x).natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    rw [M, coeff_add, high x hi.le, coeff_X_pow, ite_eq_right hi.ne', add_zero]
  have ht : (M x).coeff n = 1 := by
    rw [M, coeff_add, high x le_rfl, coeff_X_pow, ite_eq_left rfl, add_zero]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hl ht,
    natDegree_eq_of_le_of_coeff_ne_zero hl (ht.symm ▸ one_ne_zero)⟩

lemma recover {F : Type} [Field F] {n : ℕ} {P : Polynomial F} (hp : P.Monic)
    (hn : P.natDegree = n) : M (read n P) = P := by
  ext i
  rw [M, coeff_add, coeff_X_pow]
  rcases lt_trichotomy i n with h | rfl | h
  · rw [ite_eq_right h.ne, zero_add]
    exact low _ ⟨i, h⟩
  · rw [ite_eq_left rfl, high _ le_rfl, add_zero, ← hn, hp.coeff_natDegree]
  · rw [ite_eq_right h.ne', high _ h.le, zero_add, coeff_eq_zero_of_natDegree_lt (by omega)]

open Classical in
def divs {F : Type} [Field F] [Fintype F] (H : Polynomial F) : Finset (Polynomial F) :=
  (Finset.range (H.natDegree + 1)).biUnion fun k =>
    ((Finset.univ : Finset (Fin k → F)).image (M : (Fin k → F) → Polynomial F)).filter (fun B => B ∣ H)

open Classical in
lemma mem_divs_iff {F : Type} [Field F] [Fintype F] {H B : Polynomial F} (hH : H.Monic) :
    B ∈ divs H ↔ B.Monic ∧ B ∣ H := by
  constructor
  · intro hB
    rw [divs, mem_biUnion] at hB
    rcases hB with ⟨k, _, hB⟩
    rw [mem_filter, mem_image] at hB
    rcases hB with ⟨⟨c, _, rfl⟩, hBd⟩
    exact ⟨(spec c).1, hBd⟩
  · rintro ⟨hBm, hBd⟩
    rw [divs, mem_biUnion]
    refine ⟨B.natDegree, mem_range.mpr (Nat.lt_succ_of_le (natDegree_le_of_dvd hBd hH.ne_zero)), ?_⟩
    rw [mem_filter, mem_image]
    exact ⟨⟨read B.natDegree B, mem_univ _, recover hBm rfl⟩, hBd⟩

lemma mul_divByMonic_eq {F : Type} [Field F] {p q : Polynomial F} (hq : q.Monic)
    (hdvd : q ∣ p) : q * (p /ₘ q) = p := by
  have hmod : p %ₘ q = 0 := (modByMonic_eq_zero_iff_dvd hq).mpr hdvd
  rw [modByMonic_eq_sub_mul_div p q, sub_eq_zero] at hmod
  exact hmod.symm

lemma monic_divByMonic {F : Type} [Field F] {p q : Polynomial F} (hp : p.Monic) (hq : q.Monic)
    (hdvd : q ∣ p) : (p /ₘ q).Monic :=
  hq.of_mul_monic_left ((mul_divByMonic_eq hq hdvd).symm ▸ hp)

lemma monic_irreducible_of_dvd {F : Type} [Field F] {Q : Polynomial F} (hQ : Irreducible Q) :
    ∃ P : Polynomial F, P.Monic ∧ Irreducible P ∧ Associated Q P := by
  have hlc : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ.ne_zero
  have hu : IsUnit (C Q.leadingCoeff⁻¹) := isUnit_C.mpr (inv_ne_zero hlc).isUnit
  have hassoc : Associated (C Q.leadingCoeff⁻¹ * Q) Q := associated_unit_mul_left Q _ hu
  refine ⟨C Q.leadingCoeff⁻¹ * Q, ?_, hassoc.symm.irreducible hQ, hassoc.symm⟩
  rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]

lemma natDegree_pos_of_irreducible {F : Type} [Field F] {P : Polynomial F} (hP : Irreducible P) :
    0 < P.natDegree := by
  by_contra h0
  have hdeg : P.natDegree = 0 := by omega
  have hC : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
  have hc0 : P.coeff 0 ≠ 0 := fun hc => hP.ne_zero (by rw [hC, hc, C_0])
  exact hP.not_isUnit (hC ▸ isUnit_C.mpr hc0.isUnit)

lemma eq_one_of_monic_of_dvd_one {F : Type} [Field F] {P : Polynomial F} (hP : P.Monic)
    (h1 : P ∣ 1) : P = 1 :=
  eq_one_of_monic_natDegree_zero hP (Nat.eq_zero_of_le_zero
    ((natDegree_le_of_dvd h1 one_ne_zero).trans_eq natDegree_one))

lemma smooth_aux {F : Type} [Field F] {T : Polynomial F} :
    ∀ n : ℕ, ∀ K : Polynomial F, K.natDegree ≤ n → K.Monic →
      (∀ P : Polynomial F, Irreducible P → P ∣ K → P ∣ T) →
      K ∣ T ^ K.natDegree
  | 0, K, hn, hK, _ => by
    have hK1 : K = 1 := eq_one_of_monic_natDegree_zero hK (by omega)
    rw [hK1]
    exact one_dvd _
  | n + 1, K, hn, hK, hP => by
    by_cases hK0 : K.natDegree = 0
    · have hK1 : K = 1 := eq_one_of_monic_natDegree_zero hK hK0
      rw [hK1]
      exact one_dvd _
    · have hnu : ¬ IsUnit K := fun hu => hK0 (natDegree_eq_zero_of_isUnit hu)
      obtain ⟨Q, hQirr, hQK⟩ := WfDvdMonoid.exists_irreducible_factor hnu hK.ne_zero
      obtain ⟨P, hPm, hPirr, hQP⟩ := monic_irreducible_of_dvd hQirr
      have hPK : P ∣ K := hQP.symm.dvd.trans hQK
      rcases hPK with ⟨K', rfl⟩
      have hK'm : K'.Monic := hPm.of_mul_monic_left hK
      have hdeg : (P * K').natDegree = P.natDegree + K'.natDegree := hPm.natDegree_mul hK'm
      have hPpos : 0 < P.natDegree := natDegree_pos_of_irreducible hPirr
      have hK'deg : K'.natDegree ≤ n := by omega
      have hK'dvd : K' ∣ T ^ K'.natDegree :=
        smooth_aux n K' hK'deg hK'm fun R hRirr hRK' =>
          hP R hRirr (hRK'.trans (dvd_mul_left K' P))
      have hPT : P ∣ T := hP P hPirr (dvd_mul_right P K')
      have hmul : P * K' ∣ T ^ (K'.natDegree + 1) := by
        rw [pow_succ']
        exact mul_dvd_mul hPT hK'dvd
      exact hmul.trans (pow_dvd_pow T (by omega))

lemma smooth_iff {F : Type} [Field F] {T K : Polynomial F} (hK : K.Monic) :
    K ∣ T ^ K.natDegree ↔ ∀ P : Polynomial F, Irreducible P → P ∣ K → P ∣ T := by
  constructor
  · intro hKT P hPirr hPK
    exact hPirr.prime.dvd_of_dvd_pow (hPK.trans hKT)
  · intro hP
    exact smooth_aux K.natDegree K le_rfl hK hP

lemma extract_pow {F : Type} [Field F] {P : Polynomial F} (hP : P.Monic) (hPirr : Irreducible P) :
    ∀ n : ℕ, ∀ H : Polynomial F, H.natDegree ≤ n → H.Monic →
      ∃ (e : ℕ) (H' : Polynomial F), H'.Monic ∧ ¬ P ∣ H' ∧ H = P ^ e * H'
  | 0, H, hn, hH => by
    have hH1 : H = 1 := eq_one_of_monic_natDegree_zero hH (by omega)
    refine ⟨0, 1, monic_one, ?_, by simp [hH1]⟩
    intro hP1
    exact hPirr.not_isUnit (isUnit_of_dvd_one hP1)
  | n + 1, H, hn, hH => by
    classical
    by_cases hPH : P ∣ H
    · rcases hPH with ⟨H₁, rfl⟩
      have hH₁m : H₁.Monic := hP.of_mul_monic_left hH
      have hdeg : (P * H₁).natDegree = P.natDegree + H₁.natDegree := hP.natDegree_mul hH₁m
      have hPpos : 0 < P.natDegree := natDegree_pos_of_irreducible hPirr
      obtain ⟨e, H', hH'm, hnd, hEq⟩ := extract_pow hP hPirr n H₁ (by omega) hH₁m
      refine ⟨e + 1, H', hH'm, hnd, ?_⟩
      rw [hEq, pow_succ', mul_assoc]
    · exact ⟨0, H, hH, hPH, by simp⟩

lemma split_smooth {F : Type} [Field F] {T : Polynomial F} (hT : T.Monic) :
    ∀ n : ℕ, ∀ Y : Polynomial F, Y.natDegree ≤ n → Y.Monic →
      ∃ Y₁ Y₂ : Polynomial F,
        Y₁.Monic ∧ Y₂.Monic ∧ Y₁ ∣ T ^ Y₁.natDegree ∧ IsCoprime Y₂ T ∧ Y = Y₁ * Y₂
  | 0, Y, hn, hY => by
    have hY1 : Y = 1 := eq_one_of_monic_natDegree_zero hY (by omega)
    subst hY1
    exact ⟨1, 1, monic_one, monic_one, one_dvd _, isCoprime_one_left, by simp⟩
  | n + 1, Y, hn, hY => by
    classical
    by_cases hcop : IsCoprime Y T
    · exact ⟨1, Y, monic_one, hY, by simp, hcop, (one_mul Y).symm⟩
    · have hex : ∃ Q : Polynomial F, Irreducible Q ∧ Q ∣ Y ∧ Q ∣ T := by
        by_contra hno
        apply hcop
        refine isCoprime_of_irreducible_dvd (fun h => hT.ne_zero h.2) fun Q hQirr hQY hQT => ?_
        exact hno ⟨Q, hQirr, hQY, hQT⟩
      obtain ⟨Q, hQirr, hQY, hQT⟩ := hex
      obtain ⟨P, hPm, hPirr, hQP⟩ := monic_irreducible_of_dvd hQirr
      have hPY : P ∣ Y := hQP.symm.dvd.trans hQY
      have hPT : P ∣ T := hQP.symm.dvd.trans hQT
      rcases hPY with ⟨Y', rfl⟩
      have hY'm : Y'.Monic := hPm.of_mul_monic_left hY
      have hdeg : (P * Y').natDegree = P.natDegree + Y'.natDegree := hPm.natDegree_mul hY'm
      have hPpos : 0 < P.natDegree := natDegree_pos_of_irreducible hPirr
      obtain ⟨Y₁', Y₂', hY1'm, hY2'm, hsm', hcop', hEq'⟩ := split_smooth hT n Y' (by omega) hY'm
      refine ⟨P * Y₁', Y₂', hPm.mul hY1'm, hY2'm, ?_, hcop', ?_⟩
      · rw [smooth_iff (hPm.mul hY1'm)]
        intro R hRirr hRmul
        rcases hRirr.prime.dvd_or_dvd hRmul with hRP | hRY1'
        · exact hRP.trans hPT
        · exact (smooth_iff hY1'm).mp hsm' R hRirr hRY1'
      · rw [hEq', mul_assoc]

open Classical in
lemma sum_moebius_divs {F : Type} [Field F] [Fintype F] {H : Polynomial F} (hH : H.Monic) :
    (∑ D ∈ divs H, UniqueFactorizationMonoid.moebius D) = if H = 1 then 1 else 0 := by
  by_cases hH1 : H = 1
  · subst hH1
    have hd : divs (1 : Polynomial F) = {1} := by
      ext D
      rw [mem_divs_iff (monic_one : (1 : Polynomial F).Monic), mem_singleton]
      refine ⟨fun ⟨hDm, hDd⟩ => eq_one_of_monic_of_dvd_one hDm hDd, ?_⟩
      rintro rfl
      exact ⟨monic_one, dvd_refl 1⟩
    rw [hd, sum_singleton, UniqueFactorizationMonoid.moebius_one]
    simp only [↓reduceIte]
  · simp only [hH1, ↓reduceIte]
    have hHdeg : 0 < H.natDegree := by
      by_contra h0
      exact hH1 (eq_one_of_monic_natDegree_zero hH (by omega))
    have hnu : ¬ IsUnit H := fun hu => hHdeg.ne' (natDegree_eq_zero_of_isUnit hu)
    obtain ⟨Q, hQirr, hQH⟩ := WfDvdMonoid.exists_irreducible_factor hnu hH.ne_zero
    obtain ⟨P, hPm, hPirr, hQP⟩ := monic_irreducible_of_dvd hQirr
    have hPH : P ∣ H := hQP.symm.dvd.trans hQH
    obtain ⟨e, H', hH'm, hPnd, hHeq⟩ := extract_pow hPm hPirr H.natDegree H le_rfl hH
    have he0 : e ≠ 0 := by
      intro he
      rw [he, pow_zero, one_mul] at hHeq
      exact hPnd (hHeq ▸ hPH)
    have hcopPH' : IsCoprime P H' := hPirr.coprime_iff_not_dvd.mpr hPnd
    have hbij : (∑ D ∈ divs H, UniqueFactorizationMonoid.moebius D) =
        ∑ x ∈ (Finset.range (e + 1)) ×ˢ divs H',
          UniqueFactorizationMonoid.moebius (P ^ x.1) * UniqueFactorizationMonoid.moebius x.2 := by
      symm
      refine Finset.sum_bij (fun x _ => P ^ x.1 * x.2) ?_ ?_ ?_ ?_
      · intro ⟨j, D'⟩ hx
        rw [mem_product, mem_range, mem_divs_iff hH'm] at hx
        rw [mem_divs_iff hH]
        refine ⟨(hPm.pow j).mul hx.2.1, ?_⟩
        rw [hHeq]
        exact mul_dvd_mul (pow_dvd_pow P (by omega)) hx.2.2
      · intro ⟨j₁, D₁⟩ hx₁ ⟨j₂, D₂⟩ hx₂ hEq
        rw [mem_product, mem_range, mem_divs_iff hH'm] at hx₁ hx₂
        have aux : ∀ a b : ℕ, ∀ A B : Polynomial F, A ∣ H' → B ∣ H' → a ≤ b →
            P ^ a * A = P ^ b * B → a = b ∧ A = B := by
          intro a b A B hAH' _ hab heq
          have hc : A = P ^ (b - a) * B := by
            apply mul_left_cancel₀ (hPm.pow a).ne_zero
            rw [heq, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hab]
          by_cases hab' : a = b
          · subst hab'
            simp only [Nat.sub_self, pow_zero, one_mul] at hc
            exact ⟨rfl, hc⟩
          · exfalso
            have hba : 1 ≤ b - a := by omega
            have hPA : P ∣ A := by
              rw [hc, ← Nat.sub_add_cancel hba, pow_succ']
              exact dvd_mul_of_dvd_left (dvd_mul_right P _) B
            exact hPnd (hPA.trans hAH')
        rcases le_total j₁ j₂ with hle | hle
        · obtain ⟨rfl, rfl⟩ := aux j₁ j₂ D₁ D₂ hx₁.2.2 hx₂.2.2 hle hEq
          rfl
        · obtain ⟨hje, hDe⟩ := aux j₂ j₁ D₂ D₁ hx₂.2.2 hx₁.2.2 hle hEq.symm
          ext <;> simp [hje, hDe]
      · intro D hD
        rw [mem_divs_iff hH] at hD
        obtain ⟨j, D', hD'm, hPnd', hDeq⟩ := extract_pow hPm hPirr D.natDegree D le_rfl hD.1
        have hj : j ≤ e := by
          by_contra hlt
          have hje : e + 1 ≤ j := by omega
          have hd1 : P ^ (e + 1) ∣ P ^ e * H' := by
            have h1 : P ^ (e + 1) ∣ P ^ j * D' :=
              (pow_dvd_pow P hje).trans (dvd_mul_right _ D')
            rw [← hDeq] at h1
            exact h1.trans (hHeq ▸ hD.2)
          have hPH' : P ∣ H' := by
            rw [pow_succ] at hd1
            exact (mul_dvd_mul_iff_left (hPm.pow e).ne_zero).mp hd1
          exact hPnd hPH'
        have hcopD'P : IsCoprime D' P := (hPirr.coprime_iff_not_dvd.mpr hPnd').symm
        have hD'H' : D' ∣ H' := by
          have hd2 : D' ∣ P ^ e * H' :=
            (dvd_mul_left D' (P ^ j)).trans (hDeq ▸ (hHeq ▸ hD.2))
          exact (hcopD'P.pow_right).dvd_of_dvd_mul_left hd2
        refine ⟨(j, D'), mem_product.mpr ⟨mem_range.mpr (by omega),
          (mem_divs_iff hH'm).mpr ⟨hD'm, hD'H'⟩⟩, hDeq.symm⟩
      · intro ⟨j, D'⟩ hx
        rw [mem_product, mem_range, mem_divs_iff hH'm] at hx
        have hcopj : IsCoprime (P ^ j) D' :=
          (hcopPH'.pow_left).of_isCoprime_of_dvd_right hx.2.2
        exact hcopj.isRelPrime.moebius_mul.symm
    rw [hbij, sum_product]
    simp_rw [← mul_sum]
    rw [← sum_mul]
    have hpow0 : (∑ j ∈ Finset.range (e + 1), UniqueFactorizationMonoid.moebius (P ^ j)) = 0 := by
      have he1 : e + 1 = 2 + (e - 1) := by omega
      rw [he1, sum_range_add, sum_range_succ, sum_range_one]
      have h2 : ∑ j ∈ Finset.range (e - 1),
          UniqueFactorizationMonoid.moebius (P ^ (2 + j)) = 0 := by
        refine sum_eq_zero fun j _ => ?_
        apply UniqueFactorizationMonoid.moebius_of_not_squarefree
        intro hsf
        have hPP : P * P ∣ P ^ (2 + j) := by
          rw [← sq, add_comm, pow_add]
          exact dvd_mul_left (P ^ 2) (P ^ j)
        exact hPirr.not_isUnit (hsf P hPP)
      rw [h2, add_zero, pow_zero, pow_one, UniqueFactorizationMonoid.moebius_one,
        hPirr.moebius_eq]
      ring
    rw [hpow0, zero_mul]

end
end OddEulerRemoval

theorem Conjectures.TwinPrimes.OddpairEulerRemoval : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let mu : Polynomial F → ℤ := fun f => UniqueFactorizationMonoid.moebius f
      let divs := fun H : Polynomial F =>
        (Finset.range (H.natDegree + 1)).biUnion fun k =>
          ((Finset.univ : Finset (Fin k → F)).image (mkM k)).filter (fun B => B ∣ H)
      let smooth := fun (T K : Polynomial F) => K ∣ T^K.natDegree
      ∀ T Y : Polynomial F, T.Monic → Y.Monic →
        (if IsCoprime Y T then mu Y else 0) =
          ∑ K ∈ (divs Y).filter (smooth T), mu (Y /ₘ K)) := by
  classical
  intro F _ _ _ _q mkV mkM mu divs smooth T Y hT hY
  have hdivs_eq : ∀ H : Polynomial F, divs H = OddEulerRemoval.divs H := fun H => by
    ext B
    simp only [divs, OddEulerRemoval.divs, OddEulerRemoval.M, OddEulerRemoval.V,
      mkM, mkV, mem_biUnion, mem_filter, mem_image]
  rw [hdivs_eq Y]
  obtain ⟨Y₁, Y₂, hY1m, hY2m, hY1sm, hcop2, hYeq⟩ :=
    OddEulerRemoval.split_smooth hT Y.natDegree Y le_rfl hY
  have hfilt : (OddEulerRemoval.divs Y).filter (smooth T) = OddEulerRemoval.divs Y₁ := by
    ext K
    rw [mem_filter, OddEulerRemoval.mem_divs_iff hY, OddEulerRemoval.mem_divs_iff hY1m]
    constructor
    · rintro ⟨⟨hKm, hKY⟩, hKsm⟩
      refine ⟨hKm, ?_⟩
      have hcopKT : IsCoprime K Y₂ := by
        have h1 : IsCoprime (T ^ K.natDegree) Y₂ := (hcop2.symm).pow_left
        exact h1.of_isCoprime_of_dvd_left hKsm
      rw [hYeq] at hKY
      exact hcopKT.dvd_of_dvd_mul_right hKY
    · rintro ⟨hKm, hKY1⟩
      refine ⟨⟨hKm, hKY1.trans (hYeq ▸ dvd_mul_right Y₁ Y₂)⟩, ?_⟩
      change K ∣ T ^ K.natDegree
      rw [OddEulerRemoval.smooth_iff hKm]
      intro P hPirr hPK
      exact (OddEulerRemoval.smooth_iff hY1m).mp hY1sm P hPirr (hPK.trans hKY1)
  rw [hfilt]
  have hsum : (∑ K ∈ OddEulerRemoval.divs Y₁, mu (Y /ₘ K)) =
      (∑ K ∈ OddEulerRemoval.divs Y₁, mu (Y₁ /ₘ K)) * mu Y₂ := by
    rw [sum_mul]
    refine sum_congr rfl fun K hK => ?_
    rw [OddEulerRemoval.mem_divs_iff hY1m] at hK
    have hmul : Y = K * ((Y₁ /ₘ K) * Y₂) := by
      rw [hYeq, ← mul_assoc, OddEulerRemoval.mul_divByMonic_eq hK.1 hK.2]
    have hdiv : Y /ₘ K = (Y₁ /ₘ K) * Y₂ := by
      rw [hmul, mul_divByMonic_cancel_left _ hK.1]
    have hcopKY2 : IsCoprime (Y₁ /ₘ K) Y₂ := by
      have hdivY1 : Y₁ /ₘ K ∣ Y₁ :=
        ⟨K, by rw [mul_comm, OddEulerRemoval.mul_divByMonic_eq hK.1 hK.2]⟩
      have hcopY1Y2 : IsCoprime Y₁ Y₂ :=
        (hcop2.symm.pow_left (m := Y₁.natDegree)).of_isCoprime_of_dvd_left hY1sm
      exact hcopY1Y2.of_isCoprime_of_dvd_left hdivY1
    rw [hdiv]
    exact hcopKY2.isRelPrime.moebius_mul
  rw [hsum]
  have hinv : (∑ K ∈ OddEulerRemoval.divs Y₁, mu (Y₁ /ₘ K)) =
      ∑ D ∈ OddEulerRemoval.divs Y₁, mu D := by
    refine Finset.sum_bij (fun K _ => Y₁ /ₘ K) ?_ ?_ ?_ ?_
    · intro K hK
      rw [OddEulerRemoval.mem_divs_iff hY1m] at hK ⊢
      refine ⟨OddEulerRemoval.monic_divByMonic hY1m hK.1 hK.2, ?_⟩
      exact ⟨K, by rw [mul_comm, OddEulerRemoval.mul_divByMonic_eq hK.1 hK.2]⟩
    · intro K₁ hK₁ K₂ hK₂ hEq
      rw [OddEulerRemoval.mem_divs_iff hY1m] at hK₁ hK₂
      have hm1 : (Y₁ /ₘ K₁).Monic := OddEulerRemoval.monic_divByMonic hY1m hK₁.1 hK₁.2
      have hmulEq : K₁ * (Y₁ /ₘ K₁) = K₂ * (Y₁ /ₘ K₁) := by
        rw [OddEulerRemoval.mul_divByMonic_eq hK₁.1 hK₁.2, hEq,
          OddEulerRemoval.mul_divByMonic_eq hK₂.1 hK₂.2]
      exact mul_right_cancel₀ hm1.ne_zero hmulEq
    · intro D hD
      rw [OddEulerRemoval.mem_divs_iff hY1m] at hD
      have hKm : (Y₁ /ₘ D).Monic := OddEulerRemoval.monic_divByMonic hY1m hD.1 hD.2
      have hKd : Y₁ /ₘ D ∣ Y₁ := ⟨D, by rw [mul_comm, OddEulerRemoval.mul_divByMonic_eq hD.1 hD.2]⟩
      refine ⟨Y₁ /ₘ D, (OddEulerRemoval.mem_divs_iff hY1m).mpr ⟨hKm, hKd⟩, ?_⟩
      have hYeq' : Y₁ = (Y₁ /ₘ D) * D := by
        rw [mul_comm, OddEulerRemoval.mul_divByMonic_eq hD.1 hD.2]
      nth_rw 1 [hYeq']
      exact mul_divByMonic_cancel_left D hKm
    · intro _ _
      rfl
  rw [hinv, OddEulerRemoval.sum_moebius_divs hY1m]
  by_cases hcop : IsCoprime Y T
  · simp only [hcop, ↓reduceIte]
    have hY11 : Y₁ = 1 := by
      by_contra hne
      have hdeg : 0 < Y₁.natDegree := by
        by_contra h0
        exact hne (eq_one_of_monic_natDegree_zero hY1m (by omega))
      have hnu : ¬ IsUnit Y₁ := fun hu => hdeg.ne' (natDegree_eq_zero_of_isUnit hu)
      obtain ⟨P, hPirr, hPY1⟩ := WfDvdMonoid.exists_irreducible_factor hnu hY1m.ne_zero
      have hPT : P ∣ T := (OddEulerRemoval.smooth_iff hY1m).mp hY1sm P hPirr hPY1
      have hPY : P ∣ Y := hPY1.trans (hYeq ▸ dvd_mul_right Y₁ Y₂)
      exact hPirr.not_isUnit (hcop.isUnit_of_dvd' hPY hPT)
    simp only [hY11, ↓reduceIte, one_mul]
    rw [hY11, one_mul] at hYeq
    rw [hYeq]
  · simp only [hcop, ↓reduceIte]
    have hY1ne : Y₁ ≠ 1 := by
      intro h1
      rw [h1, one_mul] at hYeq
      exact hcop (hYeq ▸ hcop2)
    simp only [hY1ne, ↓reduceIte, zero_mul]
