import Conjectures.Goldbach.DswCubic.Prop26Bridge

/- The coefficient parametrization and pair sum follow OddtwinTernaryFourMargins
   in CGandGameEngineLearner/goldbach-proofs, revision d45676f54. -/
open scoped Classical Polynomial
open Polynomial Finset UniqueFactorizationMonoid
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.RoughDiscrepancy

namespace HalfDiagAux

def good {F : Type} [Field F] (n : ℕ) (s : Fˣ) (h : F[X]) : Prop :=
  h ≠ 0 ∧ h - C (1 - (s : F)) * X ^ n ∈ degreeLT F n

lemma good_iff {F : Type} [Field F] (n : ℕ) (s : Fˣ) (h : F[X]) :
    good n s h ↔ h ∈ admissibleShift F n s := Iff.rfl

private noncomputable def encPoly {F : Type} [Field F] (n : ℕ) (x : Fin n → F) : F[X] :=
  Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)

private theorem coeff_encPoly {F : Type} [Field F] (n : ℕ) (x : Fin n → F) (k : ℕ) :
    (encPoly n x).coeff k =
      if k = n then 1 else if hk : k < n then x ⟨k, hk⟩ else 0 := by
  unfold encPoly
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
  have hcoeff_sum : (∑ i : Fin n, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)).coeff k =
      ∑ i : Fin n, (Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)).coeff k := by
    simp
  rw [hcoeff_sum]
  have hsum : (∑ i : Fin n, (Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)).coeff k) =
      if hk : k < n then x ⟨k, hk⟩ else 0 := by
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
      · simp
      · intro i _ hne
        have hne' : k ≠ (i : ℕ) := fun h => hne (Fin.ext h.symm)
        simp [hne']
      · simp
    · simp only [hk, ↓reduceDIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne' : k ≠ (i : ℕ) := fun h => hk (h ▸ i.2)
      simp [hne']
  rw [hsum]
  by_cases hkn : k = n
  · subst hkn
    simp
  · simp [hkn]

private theorem encPoly_mem_M {F : Type} [Field F] (n : ℕ) (x : Fin n → F) :
    encPoly n x ∈ DswCubicOT.M F n := by
  have hle : (encPoly n x).natDegree ≤ n := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [coeff_encPoly]
    have h1 : k ≠ n := Nat.ne_of_gt hk
    have h2 : ¬ k < n := not_lt.mpr hk.le
    simp [h1, h2]
  have hcoeffn : (encPoly n x).coeff n = 1 := by
    rw [coeff_encPoly]; simp
  have hdeg : (encPoly n x).natDegree = n :=
    le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeffn]; exact one_ne_zero))
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeffn], hdeg⟩

private noncomputable def encEquivM {F : Type} [Field F] (n : ℕ) :
    (Fin n → F) ≃ DswCubicOT.M F n where
  toFun x := ⟨encPoly n x, encPoly_mem_M n x⟩
  invFun A i := A.1.coeff (i : ℕ)
  left_inv x := by
    funext i
    dsimp only
    rw [coeff_encPoly]
    have h1 : (i : ℕ) ≠ n := Nat.ne_of_lt i.2
    simp [h1, i.2]
  right_inv A := by
    apply Subtype.ext
    ext k
    rw [coeff_encPoly]
    by_cases hkn : k = n
    · subst hkn
      have hc : A.1.coeff k = 1 := by
        have hlc : A.1.coeff A.1.natDegree = 1 := A.2.1.leadingCoeff
        rwa [A.2.2] at hlc
      simp [hc]
    · simp only [hkn, ↓reduceIte]
      by_cases hk : k < n
      · simp [hk]
      · simp only [hk, ↓reduceDIte]
        have hgt : A.1.natDegree < k := by rw [A.2.2]; omega
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm

private theorem rough_iff_typ_gt {F : Type} [Field F] {n y : ℕ} {X : F[X]}
    (hXm : X ∈ DswCubicOT.M F n) (hXsq : Squarefree X) :
    X ∈ DswCubicOT.Rough F n y ↔
      ∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree, y < j := by
  rw [AsymmetricRough.mem_rough_iff_factors]
  constructor
  · rintro ⟨_, _, h⟩ j hj
    rcases Multiset.mem_map.mp hj with ⟨p, hp, rfl⟩
    exact h p (Multiset.mem_toFinset.mpr hp)
  · intro h
    refine ⟨hXm, hXsq, fun p hp => h p.natDegree (Multiset.mem_map.mpr ⟨p, Multiset.mem_toFinset.mp hp, rfl⟩)⟩

private theorem singularSeries_eq_tprod {F : Type} [Field F] [Fintype F] (h : F[X]) :
    (∏' π : {P : F[X] // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - ((Fintype.card F : ℝ) ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - (((Fintype.card F : ℝ) ^ π.val.natDegree) - 1)⁻¹ ^ 2) =
      singularSeries F h := by
  unfold singularSeries singularLocalFactor polyNorm
  refine tprod_congr fun π => ?_
  have hne : π.val ≠ 0 := π.2.2.ne_zero
  simp [hne]

noncomputable def emp {F : Type} [Field F] [Fintype F]
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : F[X]) (f g : Multiset ℕ → ℝ) : ℝ :=
    ((n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n *
      (∏' π : {P : F[X] // P.Monic ∧ Irreducible P},
        if π.val ∣ h then (1 - ((Fintype.card F : ℝ) ^ π.val.natDegree)⁻¹)⁻¹
        else 1 - (((Fintype.card F : ℝ) ^ π.val.natDegree) - 1)⁻¹ ^ 2)) *
      ∑ x : Fin n → F,
        let X := encPoly n x
        let Y := Polynomial.C (s : F) * X + h
        if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
            (∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree,
              roughCutoff κ n < j) ∧
            (∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors Y).map Polynomial.natDegree,
              roughCutoff κ n < j)
        then f ((UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree) *
             g ((UniqueFactorizationMonoid.normalizedFactors Y).map Polynomial.natDegree)
        else 0)

lemma emp_eq {F : Type} [Field F] [Fintype F] (κ : ℝ) (n : ℕ) (s : Fˣ) (h : F[X])
    (f g : Multiset ℕ → ℝ) : emp κ n s h f g =
      empiricalPairMeasure F κ n s h f g := by
  unfold emp
  rw [singularSeries_eq_tprod]
  unfold empiricalPairMeasure AsymmetricRough.pairSum
  congr 1
  rw [← (encEquivM (F := F) n).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only [encEquivM, affine, AsymmetricRough.factorDegreeType]
  have hXm : encPoly n x ∈ DswCubicOT.M F n := encPoly_mem_M n x
  have hiff :
      ((Polynomial.C (s : F) * encPoly n x + h).Monic ∧
        (Polynomial.C (s : F) * encPoly n x + h).natDegree = n ∧
        Squarefree (encPoly n x * (Polynomial.C (s : F) * encPoly n x + h)) ∧
        (∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors (encPoly n x)).map Polynomial.natDegree,
          roughCutoff κ n < j) ∧
        (∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors
          (Polynomial.C (s : F) * encPoly n x + h)).map Polynomial.natDegree,
          roughCutoff κ n < j)) ↔
      (encPoly n x ∈ DswCubicOT.Rough F n (roughCutoff κ n) ∧
        Polynomial.C (s : F) * encPoly n x + h ∈ DswCubicOT.Rough F n (roughCutoff κ n) ∧
        Squarefree (encPoly n x * (Polynomial.C (s : F) * encPoly n x + h))) := by
    constructor
    · rintro ⟨hYm, hYd, hsq, hXt, hYt⟩
      have hXsq : Squarefree (encPoly n x) := hsq.squarefree_of_dvd (dvd_mul_right _ _)
      have hYsq : Squarefree (Polynomial.C (s : F) * encPoly n x + h) :=
        hsq.squarefree_of_dvd (dvd_mul_left _ _)
      exact ⟨(rough_iff_typ_gt hXm hXsq).mpr hXt,
        (rough_iff_typ_gt ⟨hYm, hYd⟩ hYsq).mpr hYt, hsq⟩
    · rintro ⟨hXr, hYr, hsq⟩
      exact ⟨hYr.1.1, hYr.1.2, hsq,
        (rough_iff_typ_gt hXr.1 hXr.2.1).mp hXr,
        (rough_iff_typ_gt hYr.1 hYr.2.1).mp hYr⟩
  simp only [hiff]
  rfl

theorem model_eq (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) :
    (∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter
        (fun a => ∀ j ∈ a.parts, roughCutoff κ n < j),
      ((n : ℝ) * ∏ j ∈ a.parts.toFinset,
        ((j : ℝ) ^ (a.parts.count j) * ((a.parts.count j).factorial : ℝ))⁻¹) * f a.parts) =
      modelMeasure κ n f := by
  unfold modelMeasure lambdaWeight
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  simp [roughPartitions, Nat.Partition.restricted]

end HalfDiagAux
