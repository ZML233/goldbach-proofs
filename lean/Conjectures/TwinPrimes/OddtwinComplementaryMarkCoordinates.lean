import Mathlib

namespace OddtwinComplementaryMarkCoordinatesAux

open Polynomial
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

private lemma enc_monic {F : Type*} [Field F] (k : ℕ) (r : Fin k → F) :
    (X ^ k + ∑ i : Fin k, C (r i) * X ^ (i : ℕ)).Monic := by
  have hdeg : (∑ i : Fin k, C (r i) * X ^ (i : ℕ)).degree < (X ^ k : Polynomial F).degree := by
    rw [degree_X_pow]
    exact mkV_degree_lt k r
  exact (monic_X_pow k).add_of_left hdeg

private lemma enc_natDegree {F : Type*} [Field F] (k : ℕ) (r : Fin k → F) :
    (X ^ k + ∑ i : Fin k, C (r i) * X ^ (i : ℕ)).natDegree = k := by
  have hdeg : (∑ i : Fin k, C (r i) * X ^ (i : ℕ)).degree < (X ^ k : Polynomial F).degree := by
    rw [degree_X_pow]
    exact mkV_degree_lt k r
  rw [natDegree_add_eq_left_of_degree_lt hdeg, natDegree_X_pow]

private lemma enc_coeff_eq {F : Type*} [Field F] {n : ℕ} {Q : Polynomial F}
    (hQ : Q.Monic) (hdeg : Q.natDegree = n) :
    X ^ n + ∑ i : Fin n, C (Q.coeff (i : ℕ)) * X ^ (i : ℕ) = Q := by
  subst hdeg
  rw [Fin.sum_univ_eq_sum_range (fun i => C (Q.coeff i) * X ^ i)]
  have hsum := (as_sum_range_C_mul_X_pow Q).symm
  rw [Finset.sum_range_succ] at hsum
  have hlead : C (Q.coeff Q.natDegree) * X ^ Q.natDegree = X ^ Q.natDegree := by
    have h1 : Q.coeff Q.natDegree = 1 := hQ.leadingCoeff
    rw [h1, map_one, one_mul]
  rw [hlead, add_comm] at hsum
  exact hsum

private lemma enc_inj {F : Type*} [Field F] (k : ℕ) {r₁ r₂ : Fin k → F}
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
      by_cases hi : i = j
      · subst hi; simp
      · have hne : (j : ℕ) ≠ (i : ℕ) := fun h => hi (Fin.ext h.symm)
        simp [hi, hne]
    simp_rw [hpt]; simp
  rw [h1 r₁, h1 r₂] at hc
  exact hc

end OddtwinComplementaryMarkCoordinatesAux

theorem Conjectures.TwinPrimes.OddtwinComplementaryMarkCoordinates : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let μ := fun Y : Polynomial F => UniqueFactorizationMonoid.moebius Y
    ∀ (N d : ℕ) (Y : Polynomial F), d ≤ N → Y.Monic → Y.natDegree=N →
      (∑ x : Fin (N-d) → F, if enc _ x ∣ Y then μ (enc _ x) else 0) =
      ∑ z : Fin d → F, if enc _ z ∣ Y then μ (Y / enc _ z) else 0) := by
  classical
  intro F _ _ _ enc μ N d Y hdN hY_monic hY_deg
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hdiv_props : ∀ {k : ℕ} (v : Fin k → F), enc k v ∣ Y →
      let Q := Y / enc k v
      enc k v * Q = Y ∧ Q.Monic ∧ Q.natDegree = N - k := by
    intro k v hdvd
    have hv_monic : (enc k v).Monic := OddtwinComplementaryMarkCoordinatesAux.enc_monic k v
    have hv_deg : (enc k v).natDegree = k := OddtwinComplementaryMarkCoordinatesAux.enc_natDegree k v
    rcases hdvd with ⟨Q', hQ'⟩
    have hQ_eq : Y / enc k v = Q' := by
      rw [hQ', mul_div_cancel_left₀ Q' hv_monic.ne_zero]
    rw [hQ_eq]
    have hQ'_ne : Q' ≠ 0 := by intro h0; rw [h0, mul_zero] at hQ'; exact hY_monic.ne_zero hQ'
    have hQ'_monic : Q'.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hQ'
      rw [hY_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hv_monic.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hQ'_deg : Q'.natDegree = N - k := by
      have hdeg := congrArg Polynomial.natDegree hQ'
      rw [hY_deg, Polynomial.natDegree_mul hv_monic.ne_zero hQ'_ne, hv_deg] at hdeg
      omega
    exact ⟨hQ'.symm, hQ'_monic, hQ'_deg⟩
  refine Finset.sum_bij
    (fun (x : Fin (N - d) → F) _ => fun i : Fin d => (Y / enc (N - d) x).coeff (i : ℕ))
    ?_ ?_ ?_ ?_
  · intro x hx
    have hdp := hdiv_props x (Finset.mem_filter.mp hx).2
    have hdeg : (Y / enc (N - d) x).natDegree = d := by omega
    have heq : enc d (fun i => (Y / enc (N - d) x).coeff (i : ℕ)) = Y / enc (N - d) x :=
      OddtwinComplementaryMarkCoordinatesAux.enc_coeff_eq hdp.2.1 hdeg
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [heq]
    exact ⟨enc (N - d) x, by rw [mul_comm, hdp.1]⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have hdp₁ := hdiv_props x₁ (Finset.mem_filter.mp hx₁).2
    have hdp₂ := hdiv_props x₂ (Finset.mem_filter.mp hx₂).2
    have h1 := OddtwinComplementaryMarkCoordinatesAux.enc_coeff_eq hdp₁.2.1 (by omega : (Y / enc (N - d) x₁).natDegree = d)
    have h2 := OddtwinComplementaryMarkCoordinatesAux.enc_coeff_eq hdp₂.2.1 (by omega : (Y / enc (N - d) x₂).natDegree = d)
    have hq_eq : Y / enc (N - d) x₁ = Y / enc (N - d) x₂ := by
      rw [← h1, ← h2]
      exact congrArg (enc d) heq
    have hmul : enc (N - d) x₁ * (Y / enc (N - d) x₁) = enc (N - d) x₂ * (Y / enc (N - d) x₁) := by
      rw [hdp₁.1, hq_eq, hdp₂.1]
    exact OddtwinComplementaryMarkCoordinatesAux.enc_inj (N - d) (mul_right_cancel₀ hdp₁.2.1.ne_zero hmul)
  · intro z hz
    have hdp := hdiv_props z (Finset.mem_filter.mp hz).2
    let x : Fin (N - d) → F := fun i => (Y / enc d z).coeff (i : ℕ)
    have hx_eq : enc (N - d) x = Y / enc d z :=
      OddtwinComplementaryMarkCoordinatesAux.enc_coeff_eq hdp.2.1 hdp.2.2
    have hx_dvd : enc (N - d) x ∣ Y := ⟨enc d z, by rw [hx_eq, mul_comm, hdp.1]⟩
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_dvd⟩, ?_⟩
    have hdiv_x : Y / enc (N - d) x = enc d z := by
      have hmul : enc (N - d) x * enc d z = Y := by rw [hx_eq, mul_comm, hdp.1]
      rw [← hmul, mul_div_cancel_left₀ _ (OddtwinComplementaryMarkCoordinatesAux.enc_monic _ x).ne_zero]
    apply OddtwinComplementaryMarkCoordinatesAux.enc_inj d
    rw [hdiv_x]
    exact OddtwinComplementaryMarkCoordinatesAux.enc_coeff_eq
      (OddtwinComplementaryMarkCoordinatesAux.enc_monic d z)
      (OddtwinComplementaryMarkCoordinatesAux.enc_natDegree d z)
  · intro x hx
    have hdp := hdiv_props x (Finset.mem_filter.mp hx).2
    have hdeg : (Y / enc (N - d) x).natDegree = d := by omega
    have heq : enc d (fun i => (Y / enc (N - d) x).coeff (i : ℕ)) = Y / enc (N - d) x :=
      OddtwinComplementaryMarkCoordinatesAux.enc_coeff_eq hdp.2.1 hdeg
    rw [heq]
    have hdiv2 : Y / (Y / enc (N - d) x) = enc (N - d) x := by
      set Q := Y / enc (N - d) x
      have hmul : Q * enc (N - d) x = Y := by rw [mul_comm, hdp.1]
      rw [← hmul, mul_div_cancel_left₀ _ hdp.2.1.ne_zero]
    rw [hdiv2]
