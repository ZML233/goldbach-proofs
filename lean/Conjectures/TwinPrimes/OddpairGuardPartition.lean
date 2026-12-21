import Mathlib

namespace OddpairGuardPartitionAux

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

private lemma divByMonic_mul_eq {F : Type*} [Field F] {A B : Polynomial F}
    (hB : B.Monic) (hdvd : B ∣ A) : B * (A /ₘ B) = A := by
  rcases hdvd with ⟨Q, rfl⟩
  rw [Polynomial.mul_divByMonic_cancel_left Q hB]

private lemma isCoprime_of_no_irred_dvd {F : Type*} [Field F] {A B : Polynomial F}
    (hA : A ≠ 0) (h : ∀ P : Polynomial F, Irreducible P → P ∣ A → ¬ P ∣ B) :
    IsCoprime A B := by
  have hunit : IsUnit (EuclideanDomain.gcd A B) := by
    by_contra hnu
    have hne : EuclideanDomain.gcd A B ≠ 0 := by
      intro h0
      exact hA (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    obtain ⟨P, hP_irred, hPdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hne
    exact h P hP_irred (hPdvd.trans (EuclideanDomain.gcd_dvd_left A B))
      (hPdvd.trans (EuclideanDomain.gcd_dvd_right A B))
  rcases hunit with ⟨u, hu⟩
  refine ⟨EuclideanDomain.gcdA A B * ((u⁻¹ : (Polynomial F)ˣ) : Polynomial F),
          EuclideanDomain.gcdB A B * ((u⁻¹ : (Polynomial F)ˣ) : Polynomial F), ?_⟩
  have h1 := EuclideanDomain.gcd_eq_gcd_ab A B
  rw [← hu] at h1
  calc
    EuclideanDomain.gcdA A B * ((u⁻¹ : (Polynomial F)ˣ) : Polynomial F) * A +
        EuclideanDomain.gcdB A B * ((u⁻¹ : (Polynomial F)ˣ) : Polynomial F) * B
        = (A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B) *
            ((u⁻¹ : (Polynomial F)ˣ) : Polynomial F) := by ring
    _ = (u : Polynomial F) * ((u⁻¹ : (Polynomial F)ˣ) : Polynomial F) := by rw [← h1]
    _ = 1 := u.mul_inv

private lemma isCoprime_of_dvd_left {F : Type*} [Field F] {A B C : Polynomial F}
    (h : IsCoprime A B) (hd : C ∣ A) : IsCoprime C B := by
  rcases hd with ⟨k, rfl⟩
  exact h.of_mul_left_left

private lemma squarefree_mul_of_isCoprime {F : Type*} [Field F] {A B : Polynomial F}
    (hA : Squarefree A) (hB : Squarefree B) (hcop : IsCoprime A B) :
    Squarefree (A * B) := by
  intro x hx
  by_contra hnu
  have hAB_ne : A * B ≠ 0 := mul_ne_zero hA.ne_zero hB.ne_zero
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_dvd_iff] at hx
    exact hAB_ne hx
  obtain ⟨P, hP_irred, hPx⟩ := WfDvdMonoid.exists_irreducible_factor hnu hx_ne
  have hP_prime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_irred
  have hP2 : P * P ∣ A * B := (mul_dvd_mul hPx hPx).trans hx
  have hP1 : P ∣ A * B := (dvd_mul_right P P).trans hP2
  rcases hP_prime.dvd_or_dvd hP1 with hPA | hPB
  · have hcopPB : IsCoprime P B := isCoprime_of_dvd_left hcop hPA
    have hcop2 : IsCoprime (P * P) B := hcopPB.mul_left hcopPB
    exact hP_irred.not_isUnit (hA P (hcop2.dvd_of_dvd_mul_right hP2))
  · have hcopPA : IsCoprime P A := isCoprime_of_dvd_left hcop.symm hPB
    have hcop2 : IsCoprime (P * P) A := hcopPA.mul_left hcopPA
    exact hP_irred.not_isUnit (hB P (hcop2.dvd_of_dvd_mul_left hP2))

end OddpairGuardPartitionAux

theorem Conjectures.TwinPrimes.OddpairGuardPartition : (by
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
      ∀ (T J C : Polynomial F), T.Monic → Squarefree T → J.Monic → C.Monic →
        (if T ∣ J*C then mu C else 0) =
          ∑ D ∈ divs T,
            if D ∣ C ∧ T /ₘ D ∣ J ∧ IsCoprime (C /ₘ D) T
            then mu D * mu (C /ₘ D) else 0) := by
  classical
  intro F _ _ _ _q mkV mkM mu divs T J C hT_monic hT_sf hJ_monic hC_monic
  have hmem_divs : ∀ D : Polynomial F, D ∈ divs T ↔ D.Monic ∧ D ∣ T := by
    intro D
    dsimp only [divs]
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, _, ⟨r, rfl⟩, hdvd⟩
      exact ⟨OddpairGuardPartitionAux.mkM_monic k r, hdvd⟩
    · rintro ⟨hD_monic, hdvd⟩
      have hdeg_le : D.natDegree ≤ T.natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hT_monic.ne_zero
      refine ⟨D.natDegree, by omega, ⟨fun i => D.coeff (i : ℕ), ?_⟩, hdvd⟩
      exact OddpairGuardPartitionAux.mkM_coeff_eq hD_monic
  by_cases hC_sf : Squarefree C
  · set g0 := EuclideanDomain.gcd T C
    have hg0_ne : g0 ≠ 0 := fun h0 => hT_monic.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    let G : Polynomial F := normalize g0
    have hG_monic : G.Monic := Polynomial.monic_normalize hg0_ne
    have hG_assoc : Associated G g0 := normalize_associated g0
    have hG_dvd_T : G ∣ T := hG_assoc.dvd.trans (EuclideanDomain.gcd_dvd_left T C)
    have hG_dvd_C : G ∣ C := hG_assoc.dvd.trans (EuclideanDomain.gcd_dvd_right T C)
    have hG_mem : G ∈ divs T := (hmem_divs G).mpr ⟨hG_monic, hG_dvd_T⟩
    have hdvd_G_iff : ∀ X : Polynomial F, X ∣ G ↔ X ∣ T ∧ X ∣ C := fun X => by
      constructor
      · intro hXG
        exact ⟨hXG.trans hG_dvd_T, hXG.trans hG_dvd_C⟩
      · rintro ⟨hXT, hXC⟩
        exact (EuclideanDomain.dvd_gcd hXT hXC).trans hG_assoc.symm.dvd
    have hCG_eq : G * (C /ₘ G) = C := OddpairGuardPartitionAux.divByMonic_mul_eq hG_monic hG_dvd_C
    have hTG_eq : G * (T /ₘ G) = T := OddpairGuardPartitionAux.divByMonic_mul_eq hG_monic hG_dvd_T
    have hCG_ne : C /ₘ G ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hCG_eq; exact hC_monic.ne_zero hCG_eq.symm
    have hCG_cop_T : IsCoprime (C /ₘ G) T := by
      refine OddpairGuardPartitionAux.isCoprime_of_no_irred_dvd hCG_ne fun P hP hPCG hPT => ?_
      have hPC : P ∣ C := by rw [← hCG_eq]; exact hPCG.trans (dvd_mul_left _ _)
      have hPG : P ∣ G := (hdvd_G_iff P).mpr ⟨hPT, hPC⟩
      have hP2 : P * P ∣ C := by rw [← hCG_eq]; exact mul_dvd_mul hPG hPCG
      exact hP.not_isUnit (hC_sf P hP2)
    have hunique : ∀ D ∈ divs T,
        (D ∣ C ∧ IsCoprime (C /ₘ D) T) ↔ D = G := by
      intro D hD
      rcases (hmem_divs D).mp hD with ⟨hD_monic, hDT⟩
      constructor
      · rintro ⟨hDC, hcop⟩
        have hDG : D ∣ G := (hdvd_G_iff D).mpr ⟨hDT, hDC⟩
        rcases hDG with ⟨K, hK⟩
        have hCD_eq : D * (C /ₘ D) = C := OddpairGuardPartitionAux.divByMonic_mul_eq hD_monic hDC
        have hK_dvd_CD : K ∣ C /ₘ D := by
          have h1 : D * K ∣ D * (C /ₘ D) := by rw [← hK, hCD_eq]; exact hG_dvd_C
          exact (mul_dvd_mul_iff_left hD_monic.ne_zero).mp h1
        have hK_dvd_T : K ∣ T := by
          have : K ∣ G := ⟨D, by rw [mul_comm, ← hK]⟩
          exact this.trans hG_dvd_T
        have hK_unit : IsUnit K := hcop.isUnit_of_dvd' hK_dvd_CD hK_dvd_T
        have hassoc : Associated D G := ⟨hK_unit.unit, by simp [← hK]⟩
        exact OddpairGuardPartitionAux.associated_monic_eq hD_monic hG_monic hassoc
      · rintro rfl
        exact ⟨hG_dvd_C, hCG_cop_T⟩
    have hdvd_J_iff : T /ₘ G ∣ J ↔ T ∣ J * C := by
      constructor
      · intro hTJ
        rw [← hTG_eq, mul_comm J C]
        exact mul_dvd_mul hG_dvd_C hTJ
      · intro hTJC
        have h1 : G * (T /ₘ G) ∣ G * (J * (C /ₘ G)) := by
          rw [hTG_eq, show G * (J * (C /ₘ G)) = J * (G * (C /ₘ G)) by ring, hCG_eq]
          exact hTJC
        have h2 : T /ₘ G ∣ J * (C /ₘ G) := (mul_dvd_mul_iff_left hG_monic.ne_zero).mp h1
        have hcop_TG : IsCoprime (T /ₘ G) (C /ₘ G) :=
          OddpairGuardPartitionAux.isCoprime_of_dvd_left hCG_cop_T.symm ⟨G, by rw [mul_comm, hTG_eq]⟩
        exact hcop_TG.dvd_of_dvd_mul_right h2
    have hmu_split : mu G * mu (C /ₘ G) = mu C := by
      have hrel : IsRelPrime G (C /ₘ G) :=
        (OddpairGuardPartitionAux.isCoprime_of_dvd_left hCG_cop_T.symm hG_dvd_T).isRelPrime
      dsimp only [mu]
      rw [← hrel.moebius_mul, hCG_eq]
    have hrhs_rew : ∀ D ∈ divs T,
        (if D ∣ C ∧ T /ₘ D ∣ J ∧ IsCoprime (C /ₘ D) T then mu D * mu (C /ₘ D) else 0) =
        if D = G then (if T ∣ J * C then mu C else 0) else 0 := by
      intro D hD
      by_cases hDG : D = G
      · subst hDG
        simp only [hG_dvd_C, hCG_cop_T, true_and, and_true, hdvd_J_iff, hmu_split, ↓reduceIte]
      · have hnot : ¬ (D ∣ C ∧ T /ₘ D ∣ J ∧ IsCoprime (C /ₘ D) T) := fun h =>
          hDG ((hunique D hD).mp ⟨h.1, h.2.2⟩)
        simp only [hnot, hDG, ↓reduceIte]
    rw [Finset.sum_congr rfl hrhs_rew, Finset.sum_ite_eq']
    simp [hG_mem]
  · have hmuC0 : mu C = 0 := UniqueFactorizationMonoid.moebius_of_not_squarefree hC_sf
    rw [hmuC0, ite_self]
    symm
    refine Finset.sum_eq_zero fun D hD => ?_
    rcases (hmem_divs D).mp hD with ⟨hD_monic, hDT⟩
    split_ifs with hcond
    · rcases hcond with ⟨hDC, _, hcopT⟩
      have hD_sf : Squarefree D := hT_sf.squarefree_of_dvd hDT
      have hCD_eq : D * (C /ₘ D) = C := OddpairGuardPartitionAux.divByMonic_mul_eq hD_monic hDC
      have hcopD : IsCoprime D (C /ₘ D) :=
        OddpairGuardPartitionAux.isCoprime_of_dvd_left hcopT.symm hDT
      have hCD_nsf : ¬ Squarefree (C /ₘ D) := fun hCD_sf =>
        hC_sf (hCD_eq ▸ OddpairGuardPartitionAux.squarefree_mul_of_isCoprime hD_sf hCD_sf hcopD)
      have hmu0 : mu (C /ₘ D) = 0 := UniqueFactorizationMonoid.moebius_of_not_squarefree hCD_nsf
      rw [hmu0, mul_zero]
    · rfl
