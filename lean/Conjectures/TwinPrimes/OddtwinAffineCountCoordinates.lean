import Mathlib

namespace OddtwinAffineCountCoordinatesAux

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

end OddtwinAffineCountCoordinatesAux

theorem Conjectures.TwinPrimes.OddtwinAffineCountCoordinates : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    ∀ (n : ℕ) (s : Fˣ) (h : Polynomial F), good n s h →
      let affine := fun X : Polynomial F => Polynomial.C (s:F)*X+h
      let P := fun X : Polynomial F => X.Monic ∧ X.natDegree=n ∧ Irreducible X
      ((Finset.univ : Finset (Fin n → F)).filter
        (fun x => Irreducible (enc n x) ∧ Irreducible (affine (enc n x)))).card =
      Nat.card {X : Polynomial F // P X ∧ P (affine X)}) := by
  classical
  intro F _ _ _ enc good n s h hgood affine P
  have hrem_deg : (h - Polynomial.C (1 - (s : F)) * Polynomial.X ^ n).degree < (n : WithBot ℕ) :=
    Polynomial.mem_degreeLT.mp hgood.2
  have haff_monic_deg : ∀ x : Fin n → F,
      (affine (enc n x)).Monic ∧ (affine (enc n x)).natDegree = n := by
    intro x
    set R := Polynomial.C (s : F) * (∑ i : Fin n, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)) +
      (h - Polynomial.C (1 - (s : F)) * Polynomial.X ^ n)
    have hR_eq : affine (enc n x) = Polynomial.X ^ n + R := by
      dsimp only [affine, enc, R]
      rw [map_sub, map_one]
      ring
    have hR_deg : R.degree < (Polynomial.X ^ n : Polynomial F).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ hrem_deg)
      refine (Polynomial.degree_mul_le _ _).trans_lt ?_
      have hC : (Polynomial.C (s : F)).degree ≤ 0 := Polynomial.degree_C_le
      have hV := OddtwinAffineCountCoordinatesAux.mkV_degree_lt n x
      calc
        (Polynomial.C (s : F)).degree + (∑ i : Fin n, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)).degree
            ≤ 0 + (∑ i : Fin n, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)).degree := by gcongr
        _ = (∑ i : Fin n, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)).degree := zero_add _
        _ < (n : WithBot ℕ) := hV
    rw [hR_eq]
    exact ⟨(Polynomial.monic_X_pow n).add_of_left hR_deg,
      by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hR_deg, Polynomial.natDegree_X_pow]⟩
  set S := (Finset.univ : Finset (Fin n → F)).filter
    (fun x => Irreducible (enc n x) ∧ Irreducible (affine (enc n x)))
  let e : {x : Fin n → F // x ∈ S} ≃ {X : Polynomial F // P X ∧ P (affine X)} :=
    { toFun := fun x =>
        ⟨enc n x.1,
          ⟨⟨OddtwinAffineCountCoordinatesAux.enc_monic n x.1,
            OddtwinAffineCountCoordinatesAux.enc_natDegree n x.1,
            (Finset.mem_filter.mp x.2).2.1⟩,
           ⟨(haff_monic_deg x.1).1, (haff_monic_deg x.1).2,
            (Finset.mem_filter.mp x.2).2.2⟩⟩⟩
      invFun := fun X =>
        ⟨fun i => X.1.coeff (i : ℕ), by
          have heq : enc n (fun i => X.1.coeff (i : ℕ)) = X.1 :=
            OddtwinAffineCountCoordinatesAux.enc_coeff_eq X.2.1.1 X.2.1.2.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm ▸ X.2.1.2.2, heq.symm ▸ X.2.2.2.2⟩⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply OddtwinAffineCountCoordinatesAux.enc_inj n
        exact OddtwinAffineCountCoordinatesAux.enc_coeff_eq
          (OddtwinAffineCountCoordinatesAux.enc_monic n x.1)
          (OddtwinAffineCountCoordinatesAux.enc_natDegree n x.1)
      right_inv := fun X => by
        apply Subtype.ext
        exact OddtwinAffineCountCoordinatesAux.enc_coeff_eq X.2.1.1 X.2.1.2.1 }
  rw [← Fintype.card_coe S, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr e
