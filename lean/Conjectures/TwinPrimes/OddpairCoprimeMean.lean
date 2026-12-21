import Mathlib

open Polynomial Finset UniqueFactorizationMonoid

section Helpers

open Classical

private noncomputable def mkVF (F : Type) [Field F] (k : ℕ) (c : Fin k → F) : Polynomial F :=
  ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

private noncomputable def mkMF (F : Type) [Field F] (k : ℕ) (c : Fin k → F) : Polynomial F :=
  Polynomial.X ^ k + mkVF F k c

private noncomputable def divsF (F : Type) [Field F] [Fintype F]
    (H : Polynomial F) : Finset (Polynomial F) :=
  (Finset.range (H.natDegree + 1)).biUnion fun k =>
    ((Finset.univ : Finset (Fin k → F)).image (mkMF F k)).filter (fun B => B ∣ H)

private def smoothF (F : Type) [Field F] (T K : Polynomial F) : Prop :=
  K ∣ T ^ K.natDegree

private noncomputable def countSmoothF (F : Type) [Field F] [Fintype F]
    (n : ℕ) (T : Polynomial F) : ℕ :=
  ∑ k ∈ Finset.range (n + 1),
    ((Finset.univ : Finset (Fin k → F)).filter (fun x => smoothF F T (mkMF F k x))).card

private theorem sum_eq_pair_of_zero {α β : Type*} [AddCommMonoid β] [DecidableEq α]
    (s : Finset α) (f : α → β) {a b : α} (hab : a ≠ b) (ha : a ∈ s) (hb : b ∈ s)
    (h0 : ∀ x ∈ s, x ≠ a → x ≠ b → f x = 0) :
    ∑ x ∈ s, f x = f a + f b := by
  rw [← Finset.add_sum_erase s f ha]
  have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  rw [← Finset.add_sum_erase (s.erase a) f hb', Finset.sum_eq_zero]
  · rw [add_zero]
  · intro x hx
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    exact h0 x hx.2.2 hx.2.1 hx.1

private theorem multiset_monic_prod {F : Type} [Field F] :
    ∀ s : Multiset (Polynomial F), (∀ x ∈ s, x.Monic) → s.prod.Monic := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _; exact monic_one
  | cons a s ih =>
    intro h
    rw [Multiset.prod_cons]
    exact (h a (Multiset.mem_cons_self _ _)).mul
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

private theorem multiset_prod_eq_finset_prod {α : Type*} [CommMonoid α] [DecidableEq α]
    (m : Multiset α) : m.prod = ∏ x ∈ m.toFinset, x ^ (Multiset.count x m) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, ih, Multiset.toFinset_cons]
    by_cases has : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem has, ← Finset.mul_prod_erase s.toFinset _ has,
        ← Finset.mul_prod_erase s.toFinset _ has]
      simp only [Multiset.count_cons_self, pow_succ', mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
      simp [Multiset.count_cons_of_ne hxa]
    · have hnot : Multiset.count a s = 0 :=
        Multiset.count_eq_zero.mpr (fun h => has (Multiset.mem_toFinset.mpr h))
      rw [Finset.prod_insert has, Multiset.count_cons_self, hnot, zero_add, pow_one]
      congr 1
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxa : x ≠ a := fun h => has (h ▸ hx)
      simp [Multiset.count_cons_of_ne hxa]

private theorem coeff_mkVF_of_ge {F : Type} [Field F] (k : ℕ) (c : Fin k → F)
    {m : ℕ} (hm : k ≤ m) : (mkVF F k c).coeff m = 0 := by
  unfold mkVF
  rw [finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_C_mul_X_pow]
  have hne : m ≠ (i : ℕ) := by omega
  simp [hne]

private theorem coeff_mkVF_of_lt {F : Type} [Field F] (k : ℕ) (c : Fin k → F)
    (i : Fin k) : (mkVF F k c).coeff (i : ℕ) = c i := by
  unfold mkVF
  rw [finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [coeff_C_mul_X_pow]
    have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_inj.ne.mpr hj.symm
    simp [hne]
  · intro him
    exact absurd (Finset.mem_univ i) him

private theorem coeff_mkMF_top {F : Type} [Field F] (k : ℕ) (c : Fin k → F) :
    (mkMF F k c).coeff k = 1 := by
  unfold mkMF
  rw [coeff_add, coeff_X_pow_self, coeff_mkVF_of_ge k c le_rfl, add_zero]

private theorem coeff_mkMF_of_gt {F : Type} [Field F] (k : ℕ) (c : Fin k → F)
    {m : ℕ} (hm : k < m) : (mkMF F k c).coeff m = 0 := by
  unfold mkMF
  rw [coeff_add, coeff_X_pow, ite_eq_right hm.ne', coeff_mkVF_of_ge k c hm.le, add_zero]

private theorem coeff_mkMF_of_lt {F : Type} [Field F] (k : ℕ) (c : Fin k → F)
    (i : Fin k) : (mkMF F k c).coeff (i : ℕ) = c i := by
  unfold mkMF
  rw [coeff_add, coeff_X_pow, ite_eq_right i.isLt.ne, zero_add, coeff_mkVF_of_lt]

private theorem natDegree_mkMF {F : Type} [Field F] (k : ℕ) (c : Fin k → F) :
    (mkMF F k c).natDegree = k := by
  apply le_antisymm
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun m hm => coeff_mkMF_of_gt k c hm
  · exact le_natDegree_of_ne_zero (by rw [coeff_mkMF_top]; exact one_ne_zero)

private theorem monic_mkMF {F : Type} [Field F] (k : ℕ) (c : Fin k → F) :
    (mkMF F k c).Monic := by
  unfold Monic
  rw [leadingCoeff, natDegree_mkMF, coeff_mkMF_top]

private theorem mkMF_inj {F : Type} [Field F] (k : ℕ) :
    Function.Injective (mkMF F k) := by
  intro c₁ c₂ h
  ext i
  have hi := congrArg (fun p : Polynomial F => p.coeff (i : ℕ)) h
  simpa only [coeff_mkMF_of_lt] using hi

private theorem mkMF_surj {F : Type} [Field F] {k : ℕ} {P : Polynomial F}
    (hPm : P.Monic) (hPd : P.natDegree = k) :
    ∃ c : Fin k → F, mkMF F k c = P := by
  refine ⟨fun i => P.coeff (i : ℕ), ?_⟩
  ext m
  rcases lt_trichotomy m k with hm | rfl | hm
  · exact coeff_mkMF_of_lt k (fun i => P.coeff (i : ℕ)) ⟨m, hm⟩
  · rw [coeff_mkMF_top, ← hPd, ← leadingCoeff]
    exact hPm.leadingCoeff.symm
  · rw [coeff_mkMF_of_gt k _ hm]
    exact (coeff_eq_zero_of_natDegree_lt (hPd ▸ hm)).symm

private theorem mem_divsF_iff {F : Type} [Field F] [Fintype F]
    {Y B : Polynomial F} (hYm : Y.Monic) :
    B ∈ divsF F Y ↔ B.Monic ∧ B ∣ Y := by
  unfold divsF
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, _, ⟨c, rfl⟩, hdvd⟩
    exact ⟨monic_mkMF k c, hdvd⟩
  · rintro ⟨hBm, hdvd⟩
    have hdeg : B.natDegree ≤ Y.natDegree := natDegree_le_of_dvd hdvd hYm.ne_zero
    obtain ⟨c, hc⟩ := mkMF_surj hBm rfl
    exact ⟨B.natDegree, Nat.lt_succ_of_le hdeg, ⟨c, hc⟩, hdvd⟩

private theorem monic_divByMonic_of_dvd {F : Type} [Field F]
    {Y K : Polynomial F} (hYm : Y.Monic) (hKm : K.Monic) (hdvd : K ∣ Y) :
    (Y /ₘ K).Monic ∧ (Y /ₘ K) * K = Y ∧ (Y /ₘ K).natDegree + K.natDegree = Y.natDegree := by
  have hmod : Y %ₘ K = 0 := (modByMonic_eq_zero_iff_dvd hKm).mpr hdvd
  have hmul : K * (Y /ₘ K) = Y := by
    have h := modByMonic_add_div Y K
    rw [hmod, zero_add] at h
    exact h
  have hmul' : (Y /ₘ K) * K = Y := by rw [mul_comm, hmul]
  have hDm : (Y /ₘ K).Monic := by
    have hlc : (Y /ₘ K).leadingCoeff * K.leadingCoeff = Y.leadingCoeff := by
      rw [← leadingCoeff_mul, hmul']
    rwa [hKm.leadingCoeff, mul_one, hYm.leadingCoeff] at hlc
  have hdeg : (Y /ₘ K).natDegree + K.natDegree = Y.natDegree := by
    rw [← natDegree_mul' (by rw [hDm.leadingCoeff, hKm.leadingCoeff]; norm_num), hmul']
  exact ⟨hDm, hmul', hdeg⟩

private theorem exists_monic_pow_factor {F : Type} [Field F] :
    ∀ (n : ℕ) (Y P : Polynomial F), Y.natDegree ≤ n →
      Y.Monic → P.Monic → Irreducible P → P ∣ Y →
      ∃ (e : ℕ) (Y' : Polynomial F), 1 ≤ e ∧ Y'.Monic ∧ ¬ P ∣ Y' ∧ Y = P ^ e * Y' := by
  intro n
  induction n with
  | zero =>
    intro Y P hn hYm _ hPi hdvd
    have hdeg0 : Y.natDegree = 0 := Nat.eq_zero_of_le_zero hn
    have hY1 : Y = 1 := eq_one_of_monic_natDegree_zero hYm hdeg0
    rw [hY1] at hdvd
    exact absurd hdvd hPi.not_dvd_one
  | succ n ih =>
    intro Y P hn hYm hPm hPi hdvd
    obtain ⟨hD1m, hD1mul, hD1deg⟩ := monic_divByMonic_of_dvd hYm hPm hdvd
    have hPdeg : 1 ≤ P.natDegree := Nat.succ_le_of_lt (Polynomial.natDegree_pos_iff_degree_pos.mpr
      (Polynomial.degree_pos_of_irreducible hPi))
    have hlt : (Y /ₘ P).natDegree ≤ n := by omega
    by_cases hdiv : P ∣ Y /ₘ P
    · obtain ⟨e, Y', he, hY'm, hndvd, hfac⟩ := ih (Y /ₘ P) P hlt hD1m hPm hPi hdiv
      refine ⟨e + 1, Y', by omega, hY'm, hndvd, ?_⟩
      rw [← hD1mul, mul_comm (Y /ₘ P) P, hfac, pow_succ', mul_assoc]
    · refine ⟨1, Y /ₘ P, le_rfl, hD1m, hdiv, ?_⟩
      rw [pow_one, mul_comm, hD1mul]

private theorem pow_factor_unique {F : Type} [Field F] {P D₁ D₂ : Polynomial F} {a₁ a₂ : ℕ}
    (hP0 : P ≠ 0) (hd1 : ¬ P ∣ D₁) (hd2 : ¬ P ∣ D₂)
    (heq : P ^ a₁ * D₁ = P ^ a₂ * D₂) : a₁ = a₂ ∧ D₁ = D₂ := by
  have hle : ∀ {x y : ℕ} {A B : Polynomial F}, ¬ P ∣ A → P ^ x * A = P ^ y * B → x ≤ y →
      x = y ∧ A = B := by
    intro x y A B hnd heqxy hxy
    have hpow : P ^ y = P ^ x * P ^ (y - x) := by rw [← pow_add, Nat.add_sub_of_le hxy]
    rw [hpow, mul_assoc] at heqxy
    have hAB : A = P ^ (y - x) * B := mul_left_cancel₀ (pow_ne_zero x hP0) heqxy
    have hyx : y - x = 0 := by
      by_contra hne
      have hdvd : P ∣ A := by
        rw [hAB, ← Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne)),
          pow_succ', mul_assoc]
        exact dvd_mul_right P _
      exact hnd hdvd
    have hxyeq : x = y := by omega
    subst hxyeq
    simp only [Nat.sub_self, pow_zero, one_mul] at hAB
    exact ⟨rfl, hAB⟩
  rcases le_total a₁ a₂ with h | h
  · exact hle hd1 heq h
  · obtain ⟨h1, h2⟩ := hle hd2 heq.symm h
    exact ⟨h1.symm, h2.symm⟩

private theorem divsF_pow_factor_mem {F : Type} [Field F] [Fintype F]
    {P Y' B : Polynomial F} {e : ℕ} (hPm : P.Monic) (hPi : Irreducible P)
    (hY'm : Y'.Monic) (hndY' : ¬ P ∣ Y') (hBm : B.Monic) (hdvd : B ∣ P ^ e * Y') :
    ∃ (a : ℕ) (D : Polynomial F), a ≤ e ∧ D ∈ divsF F Y' ∧ B = P ^ a * D := by
  have hex : ∃ (a : ℕ) (D : Polynomial F), D.Monic ∧ ¬ P ∣ D ∧ B = P ^ a * D := by
    by_cases hPB : P ∣ B
    · obtain ⟨a, D, _, hDm, hndD, hfac⟩ :=
        exists_monic_pow_factor B.natDegree B P le_rfl hBm hPm hPi hPB
      exact ⟨a, D, hDm, hndD, hfac⟩
    · exact ⟨0, B, hBm, hPB, by simp⟩
  obtain ⟨a, D, hDm, hndD, rfl⟩ := hex
  have hcop1 : IsCoprime (P ^ a) Y' := (hPi.coprime_iff_not_dvd.mpr hndY').pow_left
  have hcop2 : IsCoprime (P ^ e) D := (hPi.coprime_iff_not_dvd.mpr hndD).pow_left
  have ha_dvd : P ^ a ∣ P ^ e := hcop1.dvd_of_dvd_mul_right (dvd_of_mul_right_dvd hdvd)
  have hD_dvd : D ∣ Y' :=
    (hcop2.symm).dvd_of_dvd_mul_left (dvd_of_mul_left_dvd hdvd)
  have ha_le : a ≤ e := by
    have hdeg := natDegree_le_of_dvd ha_dvd (pow_ne_zero e hPm.ne_zero)
    rw [hPm.natDegree_pow, hPm.natDegree_pow] at hdeg
    have hPdeg : 1 ≤ P.natDegree := Nat.succ_le_of_lt (Polynomial.natDegree_pos_iff_degree_pos.mpr
      (Polynomial.degree_pos_of_irreducible hPi))
    nlinarith
  exact ⟨a, D, ha_le, (mem_divsF_iff hY'm).mpr ⟨hDm, hD_dvd⟩, rfl⟩

private theorem sum_divsF_moebius {F : Type} [Field F] [Fintype F]
    (Y : Polynomial F) (hYm : Y.Monic) :
    (∑ B ∈ divsF F Y, moebius B) = if Y = 1 then 1 else 0 := by
  by_cases hY1 : Y = 1
  · subst hY1
    have hdivs1 : divsF F (1 : Polynomial F) = {1} := by
      ext B
      rw [mem_divsF_iff monic_one, Finset.mem_singleton]
      constructor
      · rintro ⟨hBm, hdvd⟩
        exact eq_one_of_monic_natDegree_zero hBm
          (Nat.eq_zero_of_le_zero (by simpa using natDegree_le_of_dvd hdvd one_ne_zero))
      · rintro rfl
        exact ⟨monic_one, dvd_refl 1⟩
    rw [hdivs1, Finset.sum_singleton, moebius_one, ite_eq_left rfl]
  · rw [ite_eq_right hY1]
    have hnu : ¬ IsUnit Y := by
      intro hu
      have hdeg0 : Y.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      exact hY1 (eq_one_of_monic_natDegree_zero hYm hdeg0)
    obtain ⟨Q, hQi, hQdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hYm.ne_zero
    let P : Polynomial F := C (Q.leadingCoeff⁻¹) * Q
    have hQu : IsUnit (C Q.leadingCoeff⁻¹) :=
      isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hQi.ne_zero)).isUnit
    have hPm : P.Monic := by
      unfold Monic
      rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hQi.ne_zero)]
    have hQP : Associated Q P := ⟨hQu.unit, by simp [P, mul_comm]⟩
    have hPi : Irreducible P := hQP.irreducible hQi
    have hPdvd : P ∣ Y := hQP.symm.dvd.trans hQdvd
    obtain ⟨e, Y', he, hY'm, hndY', hfac⟩ :=
      exists_monic_pow_factor Y.natDegree Y P le_rfl hYm hPm hPi hPdvd
    have hsum : (∑ B ∈ divsF F Y, moebius B) =
        ∑ p ∈ (Finset.range (e + 1)) ×ˢ (divsF F Y'), moebius (P ^ p.1 * p.2) := by
      refine (Finset.sum_bij (fun p _ => P ^ p.1 * p.2) ?_ ?_ ?_ ?_).symm
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨ha, hD⟩
        rcases (mem_divsF_iff hY'm).mp hD with ⟨hDm, hDdvd⟩
        refine (mem_divsF_iff hYm).mpr ⟨(hPm.pow p.1).mul hDm, ?_⟩
        rw [hfac]
        exact mul_dvd_mul (pow_dvd_pow P (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))) hDdvd
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_product.mp hp₁ with ⟨_, hD₁⟩
        rcases Finset.mem_product.mp hp₂ with ⟨_, hD₂⟩
        have hnd1 : ¬ P ∣ p₁.2 := fun h => hndY' (h.trans ((mem_divsF_iff hY'm).mp hD₁).2)
        have hnd2 : ¬ P ∣ p₂.2 := fun h => hndY' (h.trans ((mem_divsF_iff hY'm).mp hD₂).2)
        obtain ⟨ha, hD⟩ := pow_factor_unique hPm.ne_zero hnd1 hnd2 heq
        exact Prod.ext ha hD
      · intro B hB
        rcases (mem_divsF_iff hYm).mp hB with ⟨hBm, hdvd⟩
        rw [hfac] at hdvd
        obtain ⟨a, D, ha, hD, rfl⟩ := divsF_pow_factor_mem hPm hPi hY'm hndY' hBm hdvd
        exact ⟨(a, D), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha), hD⟩, rfl⟩
      · intro _ _
        rfl
    rw [hsum, Finset.sum_product_right]
    refine Finset.sum_eq_zero fun D hD => ?_
    have hD_dvd : D ∣ Y' := ((mem_divsF_iff hY'm).mp hD).2
    have hndD : ¬ P ∣ D := fun h => hndY' (h.trans hD_dvd)
    have hterm2 : ∀ a ∈ Finset.range (e + 1), a ≠ 0 → a ≠ 1 → moebius (P ^ a * D) = 0 := by
      intro a _ ha0 ha1
      apply moebius_of_not_squarefree
      intro hsq
      have ha2 : 2 ≤ a := by omega
      have hP2 : P * P ∣ P ^ a * D := by
        rw [← pow_two]
        exact dvd_mul_of_dvd_left (pow_dvd_pow P ha2) D
      exact hPi.not_isUnit (hsq P hP2)
    rw [sum_eq_pair_of_zero (Finset.range (e + 1)) (fun a => moebius (P ^ a * D))
      (by decide) (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) hterm2]
    have hrel : IsRelPrime P D := (hPi.coprime_iff_not_dvd.mpr hndD).isRelPrime
    rw [pow_zero, one_mul, pow_one, hrel.moebius_mul, hPi.moebius_eq]
    ring

private theorem multiset_prod_dvd_pow_card {F : Type} [Field F] (T : Polynomial F) :
    ∀ m : Multiset (Polynomial F), (∀ x ∈ m, x ∣ T) → m.prod ∣ T ^ m.card := by
  intro m
  induction m using Multiset.induction_on with
  | empty => intro _; simp
  | cons a s ih =>
    intro h
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact mul_dvd_mul (h a (Multiset.mem_cons_self _ _))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

private theorem smoothF_iff_irred {F : Type} [Field F]
    {T K : Polynomial F} (hKm : K.Monic) :
    smoothF F T K ↔ ∀ Q : Polynomial F, Irreducible Q → Q ∣ K → Q ∣ T := by
  unfold smoothF
  constructor
  · intro hdvd Q hQi hQK
    exact hQi.prime.dvd_of_dvd_pow (hQK.trans hdvd)
  · intro hall
    have hK0 : K ≠ 0 := hKm.ne_zero
    have hcard : (normalizedFactors K).card ≤ K.natDegree := by
      have hprod : (normalizedFactors K).prod = K := by
        refine eq_of_monic_of_associated ?_ hKm (prod_normalizedFactors hK0)
        refine multiset_monic_prod _ fun x hx => ?_
        have hm := monic_normalize (irreducible_of_normalized_factor x hx).ne_zero
        rwa [normalize_normalized_factor x hx] at hm
      have hsum : (normalizedFactors K).prod.natDegree =
          ((normalizedFactors K).map natDegree).sum :=
        natDegree_multiset_prod _ fun h0 => (irreducible_of_normalized_factor 0 h0).ne_zero rfl
      rw [hprod] at hsum
      rw [hsum]
      calc (normalizedFactors K).card
          = ((normalizedFactors K).map (fun _ => 1)).sum := by simp
        _ ≤ ((normalizedFactors K).map natDegree).sum := by
            refine Multiset.sum_map_le_sum_map _ _ fun x hx => ?_
            exact Nat.succ_le_of_lt (Polynomial.natDegree_pos_iff_degree_pos.mpr
              (Polynomial.degree_pos_of_irreducible (irreducible_of_normalized_factor x hx)))
    have hprod_dvd : (normalizedFactors K).prod ∣ T ^ (normalizedFactors K).card :=
      multiset_prod_dvd_pow_card T (normalizedFactors K) fun x hx =>
        hall x (irreducible_of_normalized_factor x hx) (dvd_of_mem_normalizedFactors hx)
    exact (prod_normalizedFactors hK0).symm.dvd.trans
      (hprod_dvd.trans (pow_dvd_pow T hcard))

private theorem euler_removal {F : Type} [Field F] [Fintype F]
    (T Y : Polynomial F) (_hTm : T.Monic) (hYm : Y.Monic) :
    (if IsCoprime Y T then moebius Y else 0) =
      ∑ K ∈ (divsF F Y).filter (fun K => smoothF F T K), moebius (Y /ₘ K) := by
  by_cases hcop : IsCoprime Y T
  · rw [ite_eq_left hcop]
    have hfilt1 : (divsF F Y).filter (fun K => smoothF F T K) = {1} := by
      ext K
      rw [Finset.mem_filter, mem_divsF_iff hYm, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hKm, hKY⟩, hsm⟩
        have hcopK : IsCoprime K (T ^ K.natDegree) := by
          obtain ⟨u, v, huv⟩ := hcop
          obtain ⟨r, rfl⟩ := hKY
          exact IsCoprime.pow_right ⟨u * r, v, by linear_combination huv⟩
        have huK : IsUnit K := hcopK.isUnit_of_dvd' (dvd_refl K) hsm
        exact eq_one_of_monic_natDegree_zero hKm (Polynomial.natDegree_eq_zero_of_isUnit huK)
      · rintro rfl
        exact ⟨⟨monic_one, one_dvd Y⟩, by simp [smoothF]⟩
    rw [hfilt1, Finset.sum_singleton, divByMonic_one]
  · rw [ite_eq_right hcop]
    have hgcd_nu : ¬ IsUnit (EuclideanDomain.gcd Y T) := by
      intro hu
      apply hcop
      obtain ⟨u, hu_eq⟩ := hu
      let a := EuclideanDomain.gcdA Y T
      let b := EuclideanDomain.gcdB Y T
      have hgab : EuclideanDomain.gcd Y T = Y * a + T * b := EuclideanDomain.gcd_eq_gcd_ab Y T
      refine ⟨(u⁻¹ : (Polynomial F)ˣ) * a, (u⁻¹ : (Polynomial F)ˣ) * b, ?_⟩
      calc ((u⁻¹ : (Polynomial F)ˣ) * a) * Y + ((u⁻¹ : (Polynomial F)ˣ) * b) * T
          = (u⁻¹ : (Polynomial F)ˣ) * (Y * a + T * b) := by ring
        _ = (u⁻¹ : (Polynomial F)ˣ) * (u : Polynomial F) := by rw [← hgab, hu_eq]
        _ = 1 := Units.inv_mul u
    have hgcd_ne0 : EuclideanDomain.gcd Y T ≠ 0 := by
      intro h0
      rw [EuclideanDomain.gcd_eq_zero_iff] at h0
      exact hYm.ne_zero h0.1
    obtain ⟨Q, hQi, hQdvd⟩ := WfDvdMonoid.exists_irreducible_factor hgcd_nu hgcd_ne0
    let P : Polynomial F := C (Q.leadingCoeff⁻¹) * Q
    have hQu : IsUnit (C Q.leadingCoeff⁻¹) :=
      isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hQi.ne_zero)).isUnit
    have hPm : P.Monic := by
      unfold Monic
      rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hQi.ne_zero)]
    have hQP : Associated Q P := ⟨hQu.unit, by simp [P, mul_comm]⟩
    have hPi : Irreducible P := hQP.irreducible hQi
    have hPQ : P ∣ EuclideanDomain.gcd Y T := hQP.symm.dvd.trans hQdvd
    have hPY : P ∣ Y := hPQ.trans (EuclideanDomain.gcd_dvd_left Y T)
    have hPT : P ∣ T := hPQ.trans (EuclideanDomain.gcd_dvd_right Y T)
    obtain ⟨e, Y', he, hY'm, hndY', hfac⟩ :=
      exists_monic_pow_factor Y.natDegree Y P le_rfl hYm hPm hPi hPY
    have hsm_iff : ∀ (a : ℕ) (D : Polynomial F), D.Monic →
        (smoothF F T (P ^ a * D) ↔ smoothF F T D) := by
      intro a D hDm
      rw [smoothF_iff_irred ((hPm.pow a).mul hDm), smoothF_iff_irred hDm]
      constructor
      · intro h R hRi hRD
        exact h R hRi (hRD.trans (dvd_mul_left D (P ^ a)))
      · intro h R hRi hRmul
        rcases hRi.prime.dvd_or_dvd hRmul with hRa | hRD
        · have hRP : R ∣ P := hRi.prime.dvd_of_dvd_pow hRa
          have hP' : Associated R P := hRi.associated_of_dvd hPi hRP
          exact hP'.dvd.trans hPT
        · exact h R hRi hRD
    have hsum : (∑ K ∈ (divsF F Y).filter (fun K => smoothF F T K), moebius (Y /ₘ K)) =
        ∑ p ∈ (Finset.range (e + 1)) ×ˢ ((divsF F Y').filter (fun D => smoothF F T D)),
          moebius (P ^ (e - p.1) * (Y' /ₘ p.2)) := by
      refine (Finset.sum_bij (fun p _ => P ^ p.1 * p.2) ?_ ?_ ?_ ?_).symm
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨ha, hD⟩
        rcases Finset.mem_filter.mp hD with ⟨hDdiv, hDsm⟩
        rcases (mem_divsF_iff hY'm).mp hDdiv with ⟨hDm, hDdvd⟩
        rw [Finset.mem_filter]
        refine ⟨(mem_divsF_iff hYm).mpr ⟨(hPm.pow p.1).mul hDm, ?_⟩,
          (hsm_iff p.1 p.2 hDm).mpr hDsm⟩
        rw [hfac]
        exact mul_dvd_mul (pow_dvd_pow P (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))) hDdvd
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_product.mp hp₁ with ⟨_, hD₁⟩
        rcases Finset.mem_product.mp hp₂ with ⟨_, hD₂⟩
        have hnd1 : ¬ P ∣ p₁.2 :=
          fun h => hndY' (h.trans ((mem_divsF_iff hY'm).mp (Finset.mem_filter.mp hD₁).1).2)
        have hnd2 : ¬ P ∣ p₂.2 :=
          fun h => hndY' (h.trans ((mem_divsF_iff hY'm).mp (Finset.mem_filter.mp hD₂).1).2)
        obtain ⟨ha, hD⟩ := pow_factor_unique hPm.ne_zero hnd1 hnd2 heq
        exact Prod.ext ha hD
      · intro K hK
        rcases Finset.mem_filter.mp hK with ⟨hKdiv, hKsm⟩
        rcases (mem_divsF_iff hYm).mp hKdiv with ⟨hKm, hKY⟩
        rw [hfac] at hKY
        obtain ⟨a, D, ha, hD, rfl⟩ := divsF_pow_factor_mem hPm hPi hY'm hndY' hKm hKY
        have hDm : D.Monic := ((mem_divsF_iff hY'm).mp hD).1
        refine ⟨(a, D), Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha),
            Finset.mem_filter.mpr ⟨hD, (hsm_iff a D hDm).mp hKsm⟩⟩, rfl⟩
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨ha, hD⟩
        rcases (mem_divsF_iff hY'm).mp (Finset.mem_filter.mp hD).1 with ⟨hDm, hDY'⟩
        have ha_le : p.1 ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        obtain ⟨_, hDqmul, _⟩ := monic_divByMonic_of_dvd hY'm hDm hDY'
        have hKm : (P ^ p.1 * p.2).Monic := (hPm.pow p.1).mul hDm
        have hmul_eq : (P ^ (e - p.1) * (Y' /ₘ p.2)) * (P ^ p.1 * p.2) = Y := by
          calc (P ^ (e - p.1) * (Y' /ₘ p.2)) * (P ^ p.1 * p.2)
              = (P ^ (e - p.1) * P ^ p.1) * ((Y' /ₘ p.2) * p.2) := by ring
            _ = P ^ e * Y' := by rw [← pow_add, Nat.sub_add_cancel ha_le, hDqmul]
            _ = Y := hfac.symm
        have hdiv_eq : Y /ₘ (P ^ p.1 * p.2) = P ^ (e - p.1) * (Y' /ₘ p.2) := by
          have hdvd : (P ^ p.1 * p.2) ∣ Y := Dvd.intro_left (P ^ (e - p.1) * (Y' /ₘ p.2)) hmul_eq
          have hmod : Y %ₘ (P ^ p.1 * p.2) = 0 := (modByMonic_eq_zero_iff_dvd hKm).mpr hdvd
          have hadd := modByMonic_add_div Y (P ^ p.1 * p.2)
          rw [hmod, zero_add] at hadd
          have hmul2 : (P ^ p.1 * p.2) * (Y /ₘ (P ^ p.1 * p.2)) =
              (P ^ p.1 * p.2) * (P ^ (e - p.1) * (Y' /ₘ p.2)) := by
            rw [hadd, mul_comm, hmul_eq]
          exact mul_left_cancel₀ hKm.ne_zero hmul2
        rw [hdiv_eq]
    rw [hsum, Finset.sum_product_right]
    symm
    refine Finset.sum_eq_zero fun D hD => ?_
    rcases (mem_divsF_iff hY'm).mp (Finset.mem_filter.mp hD).1 with ⟨hDm, hDY'⟩
    obtain ⟨_, hDqmul, _⟩ := monic_divByMonic_of_dvd hY'm hDm hDY'
    have hndDq : ¬ P ∣ (Y' /ₘ D) := fun h => hndY' (h.trans (Dvd.intro D hDqmul))
    have hterm2 : ∀ a ∈ Finset.range (e + 1), a ≠ e → a ≠ e - 1 →
        moebius (P ^ (e - a) * (Y' /ₘ D)) = 0 := by
      intro a ha hae hae1
      have ha_le : a ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      apply moebius_of_not_squarefree
      intro hsq
      have hge2 : 2 ≤ e - a := by omega
      have hP2 : P * P ∣ P ^ (e - a) * (Y' /ₘ D) := by
        rw [← pow_two]
        exact dvd_mul_of_dvd_left (pow_dvd_pow P hge2) _
      exact hPi.not_isUnit (hsq P hP2)
    rw [sum_eq_pair_of_zero (Finset.range (e + 1)) (fun a => moebius (P ^ (e - a) * (Y' /ₘ D)))
      (by omega) (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) hterm2]
    have hrel : IsRelPrime P (Y' /ₘ D) := (hPi.coprime_iff_not_dvd.mpr hndDq).isRelPrime
    rw [Nat.sub_self, pow_zero, one_mul, show e - (e - 1) = 1 by omega, pow_one,
      hrel.moebius_mul, hPi.moebius_eq]
    ring

private noncomputable def muSumF (F : Type) [Field F] [Fintype F] (m : ℕ) : ℝ :=
  ∑ x : Fin m → F, (moebius (mkMF F m x) : ℝ)

private theorem muSumF_zero {F : Type} [Field F] [Fintype F] :
    muSumF F 0 = 1 := by
  unfold muSumF
  have h1 : ∀ x : Fin 0 → F, mkMF F 0 x = 1 := fun x =>
    eq_one_of_monic_natDegree_zero (monic_mkMF 0 x) (natDegree_mkMF 0 x)
  simp [h1]

private noncomputable def polyVec (F : Type) [Field F] (k : ℕ) (P : Polynomial F) : Fin k → F :=
  fun i => P.coeff (i : ℕ)

private theorem mkMF_polyVec {F : Type} [Field F] {k : ℕ} {P : Polynomial F}
    (hPm : P.Monic) (hPd : P.natDegree = k) : mkMF F k (polyVec F k P) = P := by
  ext m
  rcases lt_trichotomy m k with hm | rfl | hm
  · exact coeff_mkMF_of_lt k (polyVec F k P) ⟨m, hm⟩
  · rw [coeff_mkMF_top, ← hPd, ← leadingCoeff]
    exact hPm.leadingCoeff.symm
  · rw [coeff_mkMF_of_gt k _ hm]
    exact (coeff_eq_zero_of_natDegree_lt (hPd ▸ hm)).symm

private theorem polyVec_mkMF {F : Type} [Field F] (k : ℕ) (x : Fin k → F) :
    polyVec F k (mkMF F k x) = x := by
  ext i
  exact coeff_mkMF_of_lt k x i

private theorem mul_mkMF_monic {F : Type} [Field F] (a b : ℕ) (d : Fin a → F) (c : Fin b → F) :
    (mkMF F a d * mkMF F b c).Monic :=
  (monic_mkMF a d).mul (monic_mkMF b c)

private theorem mul_mkMF_natDegree {F : Type} [Field F] {j m : ℕ} (hjm : j ≤ m)
    (d : Fin (m - j) → F) (c : Fin j → F) :
    (mkMF F (m - j) d * mkMF F j c).natDegree = m := by
  rw [natDegree_mul' (by rw [(monic_mkMF _ _).leadingCoeff, (monic_mkMF _ _).leadingCoeff]; norm_num),
    natDegree_mkMF, natDegree_mkMF]
  omega

private theorem div_mkMF_mul {F : Type} [Field F] (a b : ℕ) (d : Fin a → F) (c : Fin b → F) :
    (mkMF F a d * mkMF F b c) /ₘ mkMF F b c = mkMF F a d := by
  have hKm := monic_mkMF (F := F) b c
  have hmod : (mkMF F a d * mkMF F b c) %ₘ mkMF F b c = 0 :=
    (modByMonic_eq_zero_iff_dvd hKm).mpr (dvd_mul_left _ _)
  have hadd := modByMonic_add_div (mkMF F a d * mkMF F b c) (mkMF F b c)
  rw [hmod, zero_add] at hadd
  have hmul2 : mkMF F b c * ((mkMF F a d * mkMF F b c) /ₘ mkMF F b c) =
      mkMF F b c * mkMF F a d := by
    rw [hadd, mul_comm]
  exact mul_left_cancel₀ hKm.ne_zero hmul2

private theorem sum_divsF_mkMF {F : Type} [Field F] [Fintype F] (m : ℕ)
    (P : Polynomial F → Prop) (f : Polynomial F → Polynomial F → ℝ) :
    (∑ x : Fin m → F, ∑ B ∈ (divsF F (mkMF F m x)).filter P, f (mkMF F m x /ₘ B) B) =
      ∑ j ∈ Finset.range (m + 1),
        ∑ c ∈ (Finset.univ : Finset (Fin j → F)).filter (fun c => P (mkMF F j c)),
          ∑ d : Fin (m - j) → F, f (mkMF F (m - j) d) (mkMF F j c) := by
  have hsigL : (∑ x : Fin m → F, ∑ B ∈ (divsF F (mkMF F m x)).filter P, f (mkMF F m x /ₘ B) B) =
      ∑ p ∈ (Finset.univ : Finset (Fin m → F)).sigma
          (fun x => (divsF F (mkMF F m x)).filter P),
        f (mkMF F m p.1 /ₘ p.2) p.2 := by
    rw [Finset.sum_sigma]
  have hsigR : (∑ j ∈ Finset.range (m + 1),
        ∑ c ∈ (Finset.univ : Finset (Fin j → F)).filter (fun c => P (mkMF F j c)),
          ∑ d : Fin (m - j) → F, f (mkMF F (m - j) d) (mkMF F j c)) =
      ∑ p ∈ (Finset.range (m + 1)).sigma (fun j =>
          ((Finset.univ : Finset (Fin j → F)).filter (fun c => P (mkMF F j c))) ×ˢ
            (Finset.univ : Finset (Fin (m - j) → F))),
        f (mkMF F (m - p.1) p.2.2) (mkMF F p.1 p.2.1) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_product]
  rw [hsigL, hsigR]
  refine (Finset.sum_bij (fun p _ =>
      (⟨polyVec F m (mkMF F (m - p.1) p.2.2 * mkMF F p.1 p.2.1),
        mkMF F p.1 p.2.1⟩ : Σ _x : Fin m → F, Polynomial F)) ?_ ?_ ?_ ?_).symm
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hj, hcd⟩
    rcases Finset.mem_product.mp hcd with ⟨hc, _⟩
    have hjm : p.1 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hP : P (mkMF F p.1 p.2.1) := (Finset.mem_filter.mp hc).2
    have hx := mkMF_polyVec (mul_mkMF_monic (m - p.1) p.1 p.2.2 p.2.1)
      (mul_mkMF_natDegree hjm p.2.2 p.2.1)
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨(mem_divsF_iff (monic_mkMF m _)).mpr
      ⟨monic_mkMF p.1 p.2.1, ?_⟩, hP⟩⟩
    rw [hx]
    exact dvd_mul_left _ _
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_sigma.mp hp₁ with ⟨hj₁, _⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨hj₂, _⟩
    have hjm₁ : p₁.1 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
    have hjm₂ : p₂.1 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
    have hB : mkMF F p₁.1 p₁.2.1 = mkMF F p₂.1 p₂.2.1 := congrArg Sigma.snd heq
    have hj_eq : p₁.1 = p₂.1 := by
      have hd := congrArg natDegree hB
      simpa only [natDegree_mkMF] using hd
    rcases p₁ with ⟨j₁, ⟨c₁, d₁⟩⟩
    rcases p₂ with ⟨j₂, ⟨c₂, d₂⟩⟩
    dsimp at hj_eq hjm₁ hjm₂ hB heq
    subst hj_eq
    have hc_eq : c₁ = c₂ := mkMF_inj j₁ hB
    subst hc_eq
    have hx1 := mkMF_polyVec (mul_mkMF_monic (m - j₁) j₁ d₁ c₁) (mul_mkMF_natDegree hjm₁ d₁ c₁)
    have hx2 := mkMF_polyVec (mul_mkMF_monic (m - j₁) j₁ d₂ c₁) (mul_mkMF_natDegree hjm₁ d₂ c₁)
    have hfst : polyVec F m (mkMF F (m - j₁) d₁ * mkMF F j₁ c₁) =
        polyVec F m (mkMF F (m - j₁) d₂ * mkMF F j₁ c₁) := congrArg Sigma.fst heq
    have hmul_eq : mkMF F (m - j₁) d₁ * mkMF F j₁ c₁ = mkMF F (m - j₁) d₂ * mkMF F j₁ c₁ := by
      rw [← hx1, ← hx2, hfst]
    have hd_eq : d₁ = d₂ := mkMF_inj (m - j₁)
      (mul_right_cancel₀ (monic_mkMF j₁ c₁).ne_zero hmul_eq)
    subst hd_eq
    rfl
  · rintro ⟨x, B⟩ hmem
    rw [Finset.mem_sigma, Finset.mem_filter] at hmem
    change _ ∧ (B ∈ divsF F (mkMF F m x) ∧ P B) at hmem
    rw [mem_divsF_iff (monic_mkMF m x)] at hmem
    rcases hmem with ⟨_, ⟨hBm, hBx⟩, hPB⟩
    let j := B.natDegree
    have hjm : j ≤ m := by
      have h := natDegree_le_of_dvd hBx (monic_mkMF m x).ne_zero
      rwa [natDegree_mkMF] at h
    let c := polyVec F j B
    have hc : mkMF F j c = B := mkMF_polyVec hBm rfl
    obtain ⟨hDm, hDmul, hDdeg⟩ := monic_divByMonic_of_dvd (monic_mkMF m x) hBm hBx
    rw [natDegree_mkMF] at hDdeg
    have hDdeg' : (mkMF F m x /ₘ B).natDegree = m - j := by omega
    let d := polyVec F (m - j) (mkMF F m x /ₘ B)
    have hd : mkMF F (m - j) d = mkMF F m x /ₘ B := mkMF_polyVec hDm hDdeg'
    refine ⟨⟨j, (c, d)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjm),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hc]⟩,
        Finset.mem_univ _⟩⟩, ?_⟩
    refine Sigma.ext ?_ (heq_of_eq hc)
    change polyVec F m (mkMF F (m - j) d * mkMF F j c) = x
    rw [hd, hc, hDmul, polyVec_mkMF]
  · intro p hp
    have hjm : p.1 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp).1)
    have hx := mkMF_polyVec (mul_mkMF_monic (m - p.1) p.1 p.2.2 p.2.1)
      (mul_mkMF_natDegree hjm p.2.2 p.2.1)
    dsimp
    rw [hx, div_mkMF_mul]

private theorem muSumF_conv {F : Type} [Field F] [Fintype F] (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), ((Fintype.card F : ℝ) ^ (m - j)) * muSumF F j) =
      if m = 0 then 1 else 0 := by
  have hlhs : (∑ x : Fin m → F, ∑ B ∈ (divsF F (mkMF F m x)).filter (fun _ => True),
        (moebius B : ℝ)) = if m = 0 then 1 else 0 := by
    have hpt : ∀ x : Fin m → F, (∑ B ∈ (divsF F (mkMF F m x)).filter (fun _ => True),
          (moebius B : ℝ)) = if m = 0 then 1 else 0 := by
      intro x
      rw [Finset.filter_true]
      have hint := sum_divsF_moebius (mkMF F m x) (monic_mkMF m x)
      have hr : (∑ B ∈ divsF F (mkMF F m x), (moebius B : ℝ)) =
          ((∑ B ∈ divsF F (mkMF F m x), moebius B : ℤ) : ℝ) := by push_cast; rfl
      rw [hr, hint]
      by_cases hm0 : m = 0
      · subst hm0
        have hx1 : mkMF F 0 x = 1 :=
          eq_one_of_monic_natDegree_zero (monic_mkMF 0 x) (natDegree_mkMF 0 x)
        simp [hx1]
      · have hxne1 : mkMF F m x ≠ 1 := by
          intro h1
          have hdeg := congrArg natDegree h1
          rw [natDegree_mkMF, natDegree_one] at hdeg
          exact hm0 hdeg
        simp [hm0, hxne1]
    simp_rw [hpt]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · simp [hm0]
  have hconv := sum_divsF_mkMF (F := F) m (fun _ => True) (fun _ B => (moebius B : ℝ))
  simp only [Finset.filter_true] at hconv
  have hrhs : (∑ j ∈ Finset.range (m + 1), ∑ c : Fin j → F, ∑ _d : Fin (m - j) → F,
        (moebius (mkMF F j c) : ℝ)) =
      ∑ j ∈ Finset.range (m + 1), ((Fintype.card F : ℝ) ^ (m - j)) * muSumF F j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    rw [← Finset.mul_sum]
    rfl
  rw [← hrhs, ← hconv]
  simpa only [Finset.filter_true] using hlhs

private theorem muSumF_one {F : Type} [Field F] [Fintype F] :
    muSumF F 1 = -(Fintype.card F : ℝ) := by
  have h := muSumF_conv (F := F) 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, pow_one, pow_zero, one_mul, one_ne_zero, ↓reduceIte] at h
  rw [muSumF_zero, mul_one] at h
  linarith

private theorem muSumF_ge_two {F : Type} [Field F] [Fintype F] :
    ∀ m : ℕ, 2 ≤ m → muSumF F m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have h := muSumF_conv (F := F) m
    rw [ite_eq_right (by omega), Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul] at h
    have hsub : (∑ j ∈ Finset.range m, ((Fintype.card F : ℝ) ^ (m - j)) * muSumF F j) = 0 := by
      have h01 : (∑ j ∈ Finset.range m, ((Fintype.card F : ℝ) ^ (m - j)) * muSumF F j) =
          ((Fintype.card F : ℝ) ^ (m - 0)) * muSumF F 0 +
          ((Fintype.card F : ℝ) ^ (m - 1)) * muSumF F 1 := by
        refine sum_eq_pair_of_zero (Finset.range m)
          (fun j => ((Fintype.card F : ℝ) ^ (m - j)) * muSumF F j)
          (by decide) (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) ?_
        intro j hj hj0 hj1
        have hj2 : 2 ≤ j := by omega
        rw [ih j (Finset.mem_range.mp hj) hj2, mul_zero]
      rw [h01, muSumF_zero, muSumF_one, Nat.sub_zero, mul_one]
      have hm1 : m = (m - 1) + 1 := by omega
      nth_rw 1 [hm1]
      rw [pow_succ]
      ring
    linarith

private theorem abs_muSumF_le {F : Type} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) (m : ℕ) :
    |muSumF F m| ≤ (Fintype.card F : ℝ) := by
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    have hp := Nat.pos_of_ne_zero (Odd.pos hodd).ne'
    exact_mod_cast hp
  rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | hm2
  · rw [muSumF_zero, abs_one]
    exact hq1
  · rw [muSumF_one, abs_neg, abs_of_nonneg (by positivity)]
  · rw [muSumF_ge_two m hm2, abs_zero]
    positivity

private theorem coprime_mean_le_mul_count {F : Type} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) (n k : ℕ) (g : Polynomial F)
    (hgm : g.Monic) (hkn : k ≤ n) :
    |∑ x : Fin k → F,
      if IsCoprime (mkMF F k x) g then (moebius (mkMF F k x) : ℝ) else 0| ≤
      (Fintype.card F : ℝ) * (countSmoothF F n g : ℝ) := by
  have hstep1 : (∑ x : Fin k → F,
      if IsCoprime (mkMF F k x) g then (moebius (mkMF F k x) : ℝ) else 0) =
      ∑ x : Fin k → F, ∑ K ∈ (divsF F (mkMF F k x)).filter (fun K => smoothF F g K),
        (moebius (mkMF F k x /ₘ K) : ℝ) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hrem := euler_removal g (mkMF F k x) hgm (monic_mkMF k x)
    have hr := congrArg (fun z : ℤ => (z : ℝ)) hrem
    push_cast at hr
    simpa only [apply_ite (Int.cast : ℤ → ℝ), Int.cast_zero] using hr
  have hstep2 : (∑ x : Fin k → F, ∑ K ∈ (divsF F (mkMF F k x)).filter (fun K => smoothF F g K),
        (moebius (mkMF F k x /ₘ K) : ℝ)) =
      ∑ j ∈ Finset.range (k + 1),
        (((Finset.univ : Finset (Fin j → F)).filter
          (fun c => smoothF F g (mkMF F j c))).card : ℝ) * muSumF F (k - j) := by
    rw [sum_divsF_mkMF (F := F) k (smoothF F g) (fun D _ => (moebius D : ℝ))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hstep1, hstep2]
  calc |∑ j ∈ Finset.range (k + 1),
          (((Finset.univ : Finset (Fin j → F)).filter
            (fun c => smoothF F g (mkMF F j c))).card : ℝ) * muSumF F (k - j)|
      ≤ ∑ j ∈ Finset.range (k + 1),
          |(((Finset.univ : Finset (Fin j → F)).filter
            (fun c => smoothF F g (mkMF F j c))).card : ℝ) * muSumF F (k - j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (k + 1),
          (((Finset.univ : Finset (Fin j → F)).filter
            (fun c => smoothF F g (mkMF F j c))).card : ℝ) * (Fintype.card F : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (abs_muSumF_le hodd (k - j)) (Nat.cast_nonneg _)
    _ ≤ ∑ j ∈ Finset.range (n + 1),
          (((Finset.univ : Finset (Fin j → F)).filter
            (fun c => smoothF F g (mkMF F j c))).card : ℝ) * (Fintype.card F : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.add_le_add_right hkn 1)) fun j _ _ => by positivity
    _ = (Fintype.card F : ℝ) * (countSmoothF F n g : ℝ) := by
        rw [← Finset.sum_mul, mul_comm]
        unfold countSmoothF
        push_cast
        rfl

private theorem support_budget {F : Type} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (g : Polynomial F), g.Monic → g.natDegree ≤ n →
      (countSmoothF F n g : ℝ) ≤ C * (Fintype.card F : ℝ) ^ (ε * (n : ℝ)) := by
  have hcard3 : 3 ≤ Fintype.card F := by
    have hcard2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    rcases Nat.eq_or_lt_of_le hcard2 with h2 | hgt2
    · exfalso
      rw [← h2] at hodd
      exact absurd hodd (by decide)
    · exact hgt2
  let q : ℝ := (Fintype.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hcard3
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by positivity
  have hqδ1 : 1 < q ^ δ := Real.one_lt_rpow hq1 hδ
  obtain ⟨D₀', hD₀'⟩ := pow_unbounded_of_one_lt 2 hqδ1
  let D₀ : ℕ := max 1 D₀'
  have hD₀_pow : 2 ≤ q ^ (δ * (D₀ : ℝ)) := by
    have h1 : 2 ≤ (q ^ δ) ^ D₀' := le_of_lt hD₀'
    have h2 : (q ^ δ) ^ D₀' ≤ (q ^ δ) ^ D₀ :=
      pow_le_pow_right₀ hqδ1.le (le_max_right 1 D₀')
    have h3 : (q ^ δ) ^ D₀ = q ^ (δ * (D₀ : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    linarith
  let allSmall : Finset (Polynomial F) :=
    ((Finset.range D₀).biUnion fun k =>
      (Finset.univ : Finset (Fin k → F)).image (mkMF F k)).filter (fun P => 1 ≤ P.natDegree)
  let fac : Polynomial F → ℝ := fun P => (1 - q ^ (-δ * (P.natDegree : ℝ)))⁻¹
  have hfac_ge1 : ∀ P : Polynomial F, 1 ≤ P.natDegree → 1 ≤ fac P := by
    intro P hP
    have hlt1 : q ^ (-δ * (P.natDegree : ℝ)) < 1 := by
      apply Real.rpow_lt_one_of_one_lt_of_neg hq1
      have hPpos : (0 : ℝ) < (P.natDegree : ℝ) := by exact_mod_cast hP
      nlinarith
    have hpos : 0 < q ^ (-δ * (P.natDegree : ℝ)) := Real.rpow_pos_of_pos hq0 _
    dsimp only [fac]
    rw [one_le_inv₀ (by linarith)]
    linarith
  have hfac_large : ∀ P : Polynomial F, D₀ ≤ P.natDegree → fac P ≤ q ^ (δ * (P.natDegree : ℝ)) := by
    intro P hP
    let y : ℝ := q ^ (δ * (P.natDegree : ℝ))
    have hy_ge : 2 ≤ y := by
      have hle : δ * (D₀ : ℝ) ≤ δ * (P.natDegree : ℝ) := by
        have : (D₀ : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hP
        nlinarith
      exact hD₀_pow.trans (Real.rpow_le_rpow_of_exponent_le hq1.le hle)
    have hneg : q ^ (-δ * (P.natDegree : ℝ)) = y⁻¹ := by
      rw [neg_mul, Real.rpow_neg hq0.le]
    dsimp only [fac]
    rw [hneg]
    have h1 : 1 - y⁻¹ = (y - 1) / y := by
      field_simp [show y ≠ 0 by linarith]
    rw [h1, inv_div]
    exact div_le_self (by linarith) (by linarith)
  let C₀ : ℝ := ∏ P ∈ allSmall, fac P
  have hC₀_pos : 0 < C₀ := by
    refine Finset.prod_pos fun P hP => ?_
    have hP1 : 1 ≤ P.natDegree := (Finset.mem_filter.mp hP).2
    linarith [hfac_ge1 P hP1]
  refine ⟨C₀, hC₀_pos, fun n g hgm hgn => ?_⟩
  let S : Finset (Polynomial F) := (normalizedFactors g).toFinset
  have hS_irred : ∀ P ∈ S, Irreducible P := fun P hP =>
    irreducible_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
  have hS_monic : ∀ P ∈ S, P.Monic := fun P hP => by
    have hnorm := normalize_normalized_factor P (Multiset.mem_toFinset.mp hP)
    exact (normalize_eq_self_iff_monic (hS_irred P hP).ne_zero).mp hnorm
  have hS_deg : ∀ P ∈ S, 1 ≤ P.natDegree := fun P hP =>
    Nat.succ_le_of_lt (Polynomial.natDegree_pos_iff_degree_pos.mpr
      (Polynomial.degree_pos_of_irreducible (hS_irred P hP)))
  have hS_sum_deg : (∑ P ∈ S, P.natDegree) ≤ g.natDegree := by
    have hdvd_multiset : S.val ≤ normalizedFactors g := Multiset.dedup_le (normalizedFactors g)
    have hprod_dvd : S.prod id ∣ g := by
      calc S.prod id = S.val.prod := by simp
        _ ∣ (normalizedFactors g).prod := Multiset.prod_dvd_prod_of_le hdvd_multiset
        _ ∣ g := (prod_normalizedFactors hgm.ne_zero).dvd
    have hdeg_le := natDegree_le_of_dvd hprod_dvd hgm.ne_zero
    have hdeg_prod : (S.prod id).natDegree = ∑ P ∈ S, P.natDegree :=
      natDegree_prod S id fun P hP => (hS_irred P hP).ne_zero
    rwa [hdeg_prod] at hdeg_le
  let E := (Finset.range (n + 1)).sigma fun k =>
    (Finset.univ : Finset (Fin k → F)).filter (fun c => smoothF F g (mkMF F k c))
  have hcount_eq : countSmoothF F n g = E.card := by
    unfold countSmoothF E
    rw [Finset.card_sigma]
  let box : Finset (S → ℕ) := Fintype.piFinset fun _ : S => Finset.range (n + 1)
  let toExp : (p : Σ k : ℕ, Fin k → F) → (S → ℕ) := fun p P =>
    factorization (mkMF F p.1 p.2) P.1
  have hE_inj : ∀ p₁ ∈ E, ∀ p₂ ∈ E, toExp p₁ = toExp p₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_sigma.mp hp₁ with ⟨_, hc₁⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨_, hc₂⟩
    have hsm1 := (Finset.mem_filter.mp hc₁).2
    have hsm2 := (Finset.mem_filter.mp hc₂).2
    have hK1m : (mkMF F p₁.1 p₁.2).Monic := monic_mkMF p₁.1 p₁.2
    have hK2m : (mkMF F p₂.1 p₂.2).Monic := monic_mkMF p₂.1 p₂.2
    have hsupp1 : (factorization (mkMF F p₁.1 p₁.2)).support ⊆ S := by
      intro P hP
      rw [support_factorization, Multiset.mem_toFinset] at hP
      have hPi := irreducible_of_normalized_factor P hP
      have hPK : P ∣ mkMF F p₁.1 p₁.2 := dvd_of_mem_normalizedFactors hP
      have hPg : P ∣ g := (smoothF_iff_irred hK1m).mp hsm1 P hPi hPK
      have hPnorm : normalize P = P := normalize_normalized_factor P hP
      rw [Multiset.mem_toFinset]
      obtain ⟨Q, hQmem, hQassoc⟩ := exists_mem_normalizedFactors_of_dvd hgm.ne_zero hPi hPg
      have hQeq : Q = P := by
        have h1 : normalize Q = Q := normalize_normalized_factor Q hQmem
        rw [← h1, ← hPnorm]
        exact normalize_eq_normalize_iff.mpr (dvd_dvd_iff_associated.mpr hQassoc.symm)
      rwa [← hQeq]
    have hsupp2 : (factorization (mkMF F p₂.1 p₂.2)).support ⊆ S := by
      intro P hP
      rw [support_factorization, Multiset.mem_toFinset] at hP
      have hPi := irreducible_of_normalized_factor P hP
      have hPK : P ∣ mkMF F p₂.1 p₂.2 := dvd_of_mem_normalizedFactors hP
      have hPg : P ∣ g := (smoothF_iff_irred hK2m).mp hsm2 P hPi hPK
      have hPnorm : normalize P = P := normalize_normalized_factor P hP
      rw [Multiset.mem_toFinset]
      obtain ⟨Q, hQmem, hQassoc⟩ := exists_mem_normalizedFactors_of_dvd hgm.ne_zero hPi hPg
      have hQeq : Q = P := by
        have h1 : normalize Q = Q := normalize_normalized_factor Q hQmem
        rw [← h1, ← hPnorm]
        exact normalize_eq_normalize_iff.mpr (dvd_dvd_iff_associated.mpr hQassoc.symm)
      rwa [← hQeq]
    have hfac_eq : factorization (mkMF F p₁.1 p₁.2) = factorization (mkMF F p₂.1 p₂.2) := by
      ext P
      by_cases hPS : P ∈ S
      · exact congrFun heq ⟨P, hPS⟩
      · have h1 : P ∉ (factorization (mkMF F p₁.1 p₁.2)).support := fun h => hPS (hsupp1 h)
        have h2 : P ∉ (factorization (mkMF F p₂.1 p₂.2)).support := fun h => hPS (hsupp2 h)
        rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]
    have hassoc := associated_of_factorization_eq _ _ hK1m.ne_zero hK2m.ne_zero hfac_eq
    have hKeq : mkMF F p₁.1 p₁.2 = mkMF F p₂.1 p₂.2 :=
      eq_of_monic_of_associated hK1m hK2m hassoc
    have hk_eq : p₁.1 = p₂.1 := by
      have hd := congrArg natDegree hKeq
      simpa only [natDegree_mkMF] using hd
    rcases p₁ with ⟨k₁, c₁⟩
    rcases p₂ with ⟨k₂, c₂⟩
    dsimp at hk_eq hKeq
    subst hk_eq
    exact congrArg (Sigma.mk k₁) (mkMF_inj k₁ hKeq)
  have hE_deg : ∀ p ∈ E, ∑ P : S, toExp p P * P.1.natDegree = p.1 := by
    intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨_, hc⟩
    have hsm := (Finset.mem_filter.mp hc).2
    have hKm : (mkMF F p.1 p.2).Monic := monic_mkMF p.1 p.2
    have hsupp : (factorization (mkMF F p.1 p.2)).support ⊆ S := by
      intro P hP
      rw [support_factorization, Multiset.mem_toFinset] at hP
      have hPi := irreducible_of_normalized_factor P hP
      have hPK : P ∣ mkMF F p.1 p.2 := dvd_of_mem_normalizedFactors hP
      have hPg : P ∣ g := (smoothF_iff_irred hKm).mp hsm P hPi hPK
      have hPnorm : normalize P = P := normalize_normalized_factor P hP
      rw [Multiset.mem_toFinset]
      obtain ⟨Q, hQmem, hQassoc⟩ := exists_mem_normalizedFactors_of_dvd hgm.ne_zero hPi hPg
      have hQeq : Q = P := by
        have h1 : normalize Q = Q := normalize_normalized_factor Q hQmem
        rw [← h1, ← hPnorm]
        exact normalize_eq_normalize_iff.mpr (dvd_dvd_iff_associated.mpr hQassoc.symm)
      rwa [← hQeq]
    have hprod_nf : (normalizedFactors (mkMF F p.1 p.2)).prod = mkMF F p.1 p.2 := by
      refine eq_of_monic_of_associated ?_ hKm (prod_normalizedFactors hKm.ne_zero)
      refine multiset_monic_prod _ fun x hx => ?_
      have hm := monic_normalize (irreducible_of_normalized_factor x hx).ne_zero
      rwa [normalize_normalized_factor x hx] at hm
    have hprod_fac : (normalizedFactors (mkMF F p.1 p.2)).prod =
        ∏ P ∈ S, P ^ (factorization (mkMF F p.1 p.2) P) := by
      have h1 : (normalizedFactors (mkMF F p.1 p.2)).prod =
          ∏ P ∈ (normalizedFactors (mkMF F p.1 p.2)).toFinset,
            P ^ (factorization (mkMF F p.1 p.2) P) := by
        simpa only [factorization_eq_count] using
          multiset_prod_eq_finset_prod (normalizedFactors (mkMF F p.1 p.2))
      rw [h1]
      exact Finset.prod_subset hsupp fun P _ hP => by
        rw [Finsupp.notMem_support_iff.mp hP, pow_zero]
    have hdeg_prod : (mkMF F p.1 p.2).natDegree =
        ∑ P ∈ S, factorization (mkMF F p.1 p.2) P * P.natDegree := by
      conv_lhs => rw [← hprod_nf, hprod_fac]
      rw [natDegree_prod _ _ fun P hP => pow_ne_zero _ (hS_irred P hP).ne_zero]
      refine Finset.sum_congr rfl fun P hP => (hS_monic P hP).natDegree_pow _
    rw [natDegree_mkMF] at hdeg_prod
    rw [hdeg_prod, ← Finset.sum_attach S]
    rfl
  have hE_maps : ∀ p ∈ E, toExp p ∈ box := by
    intro p hp
    have hdeg := hE_deg p hp
    have hpk : p.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp).1)
    refine Fintype.mem_piFinset.mpr fun P => ?_
    have hle_single : toExp p P * P.1.natDegree ≤ p.1 := by
      rw [← hdeg]
      exact Finset.single_le_sum (f := fun Q : S => toExp p Q * Q.1.natDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ P)
    have hP1 : 1 ≤ P.1.natDegree := hS_deg P.1 P.2
    have hle_n : toExp p P ≤ n := by nlinarith
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle_n)
  have hE_le_sum : (E.card : ℝ) ≤
      q ^ (δ * (n : ℝ)) * ∑ e ∈ box, ∏ P : S, (q ^ (-δ * (P.1.natDegree : ℝ))) ^ (e P) := by
    have hterm : ∀ p ∈ E, (1 : ℝ) ≤
        q ^ (δ * (n : ℝ)) * ∏ P : S, (q ^ (-δ * (P.1.natDegree : ℝ))) ^ (toExp p P) := by
      intro p hp
      have hdeg := hE_deg p hp
      have hpk : p.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp).1)
      have hprod_eq : (∏ P : S, (q ^ (-δ * (P.1.natDegree : ℝ))) ^ (toExp p P)) =
          q ^ (-δ * (p.1 : ℝ)) := by
        have h1 : ∀ P : S, (q ^ (-δ * (P.1.natDegree : ℝ))) ^ (toExp p P) =
            q ^ (-δ * (toExp p P : ℝ) * (P.1.natDegree : ℝ)) := fun P => by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
          ring_nf
        simp_rw [h1, ← Real.rpow_sum_of_pos hq0]
        congr 1
        have hsum_cast : (∑ P : S, -δ * (toExp p P : ℝ) * (P.1.natDegree : ℝ)) =
            -δ * ((∑ P : S, toExp p P * P.1.natDegree : ℕ) : ℝ) := by
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => by ring
        rw [hsum_cast, hdeg]
      rw [hprod_eq, ← Real.rpow_add hq0]
      apply Real.one_le_rpow hq1.le
      have hnp : (p.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpk
      nlinarith
    calc (E.card : ℝ)
        = ∑ _p ∈ E, (1 : ℝ) := by simp
      _ ≤ ∑ p ∈ E,
            q ^ (δ * (n : ℝ)) * ∏ P : S, (q ^ (-δ * (P.1.natDegree : ℝ))) ^ (toExp p P) :=
          Finset.sum_le_sum hterm
      _ = q ^ (δ * (n : ℝ)) *
            ∑ p ∈ E, ∏ P : S, (q ^ (-δ * (P.1.natDegree : ℝ))) ^ (toExp p P) :=
          (Finset.mul_sum _ _ _).symm
      _ = q ^ (δ * (n : ℝ)) *
            ∑ e ∈ E.image toExp, ∏ P : S, (q ^ (-δ * (P.1.natDegree : ℝ))) ^ (e P) := by
          rw [Finset.sum_image (fun a ha b hb => hE_inj a ha b hb)]
      _ ≤ q ^ (δ * (n : ℝ)) *
            ∑ e ∈ box, ∏ P : S, (q ^ (-δ * (P.1.natDegree : ℝ))) ^ (e P) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hq0.le _)
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hE_maps) (fun _ _ _ => by positivity)
  have hbox_sum : (∑ e ∈ box, ∏ P : S, (q ^ (-δ * (P.1.natDegree : ℝ))) ^ (e P)) =
      ∏ P : S, ∑ m ∈ Finset.range (n + 1), (q ^ (-δ * (P.1.natDegree : ℝ))) ^ m := by
    exact (Finset.prod_univ_sum (fun _ : S => Finset.range (n + 1))
      (fun P m => (q ^ (-δ * (P.1.natDegree : ℝ))) ^ m)).symm
  have hgeom : (∏ P : S, ∑ m ∈ Finset.range (n + 1), (q ^ (-δ * (P.1.natDegree : ℝ))) ^ m) ≤
      ∏ P ∈ S, fac P := by
    rw [← Finset.prod_attach S]
    refine Finset.prod_le_prod₀
      (fun P _ => Finset.sum_nonneg fun m _ => by positivity) fun P _ => ?_
    let r : ℝ := q ^ (-δ * (P.1.natDegree : ℝ))
    have hr0 : 0 ≤ r := Real.rpow_nonneg hq0.le _
    have hr1 : r < 1 := by
      apply Real.rpow_lt_one_of_one_lt_of_neg hq1
      have hPpos : (0 : ℝ) < (P.1.natDegree : ℝ) := by exact_mod_cast hS_deg P.1 P.2
      nlinarith
    have hgs := geom_sum_eq hr1.ne (n + 1)
    change ∑ m ∈ Finset.range (n + 1), r ^ m ≤ (1 - r)⁻¹
    rw [hgs]
    calc (r ^ (n + 1) - 1) / (r - 1)
        = (1 - r ^ (n + 1)) / (1 - r) := by
          rw [show r ^ (n + 1) - 1 = -(1 - r ^ (n + 1)) by ring,
            show r - 1 = -(1 - r) by ring, neg_div_neg_eq]
      _ ≤ 1 / (1 - r) := by
          refine div_le_div_of_nonneg_right ?_ (by linarith)
          have : 0 ≤ r ^ (n + 1) := pow_nonneg hr0 _
          linarith
      _ = (1 - r)⁻¹ := one_div _
  have hprod_S : (∏ P ∈ S, fac P) ≤ C₀ * q ^ (δ * (n : ℝ)) := by
    let S_small := S.filter (fun P => P.natDegree < D₀)
    let S_large := S.filter (fun P => D₀ ≤ P.natDegree)
    have hsplit : (∏ P ∈ S, fac P) = (∏ P ∈ S_small, fac P) * (∏ P ∈ S_large, fac P) := by
      have h := Finset.prod_filter_mul_prod_filter_not S (fun P => P.natDegree < D₀) fac
      simpa only [S_small, S_large, not_lt] using h.symm
    have hsmall_sub : S_small ⊆ allSmall := by
      intro P hP
      rcases Finset.mem_filter.mp hP with ⟨hPS, hPlt⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_range.mpr hPlt, ?_⟩, hS_deg P hPS⟩
      obtain ⟨c, hc⟩ := mkMF_surj (hS_monic P hPS) rfl
      exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩
    have hsmall_le : (∏ P ∈ S_small, fac P) ≤ C₀ := by
      refine Finset.prod_le_prod_of_subset_of_one_le₀ hsmall_sub ?_ ?_
      · intro P hP
        have hP1 := hS_deg P (Finset.mem_filter.mp hP).1
        linarith [hfac_ge1 P hP1]
      · intro P hP _
        exact hfac_ge1 P (Finset.mem_filter.mp hP).2
    have hlarge_le : (∏ P ∈ S_large, fac P) ≤ q ^ (δ * (n : ℝ)) := by
      calc (∏ P ∈ S_large, fac P)
          ≤ ∏ P ∈ S_large, q ^ (δ * (P.natDegree : ℝ)) :=
            Finset.prod_le_prod₀ (fun P hP => by
              have hP1 := hS_deg P (Finset.mem_filter.mp hP).1
              linarith [hfac_ge1 P hP1])
              (fun P hP => hfac_large P (Finset.mem_filter.mp hP).2)
        _ = q ^ (∑ P ∈ S_large, δ * (P.natDegree : ℝ)) := (Real.rpow_sum_of_pos hq0 _ _).symm
        _ = q ^ (δ * ((∑ P ∈ S_large, P.natDegree : ℕ) : ℝ)) := by
            congr 1
            push_cast
            exact (Finset.mul_sum _ _ _).symm
        _ ≤ q ^ (δ * (n : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
            have hsum_le : (∑ P ∈ S_large, P.natDegree) ≤ n := by
              calc (∑ P ∈ S_large, P.natDegree)
                  ≤ ∑ P ∈ S, P.natDegree := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
                _ ≤ g.natDegree := hS_sum_deg
                _ ≤ n := hgn
            have hsum_r : ((∑ P ∈ S_large, P.natDegree : ℕ) : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast hsum_le
            nlinarith
    rw [hsplit]
    exact mul_le_mul hsmall_le hlarge_le
      (Finset.prod_nonneg fun P hP => by
        have hP1 := hS_deg P (Finset.mem_filter.mp hP).1
        linarith [hfac_ge1 P hP1])
      hC₀_pos.le
  rw [hcount_eq]
  calc (E.card : ℝ)
      ≤ q ^ (δ * (n : ℝ)) * ∑ e ∈ box, ∏ P : S, (q ^ (-δ * (P.1.natDegree : ℝ))) ^ (e P) :=
        hE_le_sum
    _ = q ^ (δ * (n : ℝ)) *
          ∏ P : S, ∑ m ∈ Finset.range (n + 1), (q ^ (-δ * (P.1.natDegree : ℝ))) ^ m := by
        rw [hbox_sum]
    _ ≤ q ^ (δ * (n : ℝ)) * ∏ P ∈ S, fac P :=
        mul_le_mul_of_nonneg_left hgeom (Real.rpow_nonneg hq0.le _)
    _ ≤ q ^ (δ * (n : ℝ)) * (C₀ * q ^ (δ * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hprod_S (Real.rpow_nonneg hq0.le _)
    _ = C₀ * (q ^ (δ * (n : ℝ)) * q ^ (δ * (n : ℝ))) := by ring
    _ = C₀ * q ^ (ε * (n : ℝ)) := by
        rw [← Real.rpow_add hq0]
        congr 2
        dsimp only [δ]
        ring

end Helpers

theorem Conjectures.TwinPrimes.OddpairCoprimeMean : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let mu : Polynomial F → ℤ := fun f => UniqueFactorizationMonoid.moebius f
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (n k : ℕ) (g : Polynomial F), g.Monic → g.natDegree ≤ n → k ≤ n →
          |∑ x : Fin k → F, if IsCoprime (mkM _ x) g then (mu (mkM _ x) : ℝ) else 0| ≤
            C * q^(ε * (n : ℝ))) := by
  classical
  intro F _ _ hodd q mkV mkM mu ε hε
  obtain ⟨C₀, hC₀, hbud⟩ := support_budget (F := F) hodd ε hε
  have hqpos : 0 < q := by
    have hp := Nat.pos_of_ne_zero (Odd.pos hodd).ne'
    change 0 < (Fintype.card F : ℝ)
    exact_mod_cast hp
  refine ⟨q * C₀, mul_pos hqpos hC₀, fun n k g hgm hgn hkn => ?_⟩
  have hcm := coprime_mean_le_mul_count (F := F) hodd n k g hgm hkn
  have hsb := hbud n g hgm hgn
  calc |∑ x : Fin k → F, if IsCoprime (mkM k x) g then (mu (mkM k x) : ℝ) else 0|
      ≤ q * (countSmoothF F n g : ℝ) := hcm
    _ ≤ q * (C₀ * q ^ (ε * (n : ℝ))) := mul_le_mul_of_nonneg_left hsb hqpos.le
    _ = (q * C₀) * q ^ (ε * (n : ℝ)) := by ring
