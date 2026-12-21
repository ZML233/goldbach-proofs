import Mathlib
import Conjectures.Goldbach.DswCubic.Prop26Bridge

open scoped BigOperators Classical Polynomial
open Polynomial Finset Filter UniqueFactorizationMonoid
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.Mark DswCubicOT.Certs.Char3
open DswCubicOT.Char3ClosureAssembly DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure
open Conjectures.Goldbach.DswCubic.Prop26Bridge

section Helpers

private theorem vanishesUniformly_add {F : Type*} [Field F] [Fintype F]
    {T₁ T₂ : ℝ → ℕ → Fˣ → F[X] → ℝ}
    (h₁ : VanishesUniformly T₁) (h₂ : VanishesUniformly T₂) :
    VanishesUniformly (fun κ n slope h => T₁ κ n slope h + T₂ κ n slope h) := by
  intro ε hε
  obtain ⟨κ₁, hκ₁, H₁⟩ := h₁ (ε / 2) (by linarith)
  obtain ⟨κ₂, hκ₂, H₂⟩ := h₂ (ε / 2) (by linarith)
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun κ hκ0 hκle => ?_⟩
  filter_upwards [H₁ κ hκ0 (hκle.trans (min_le_left _ _)),
    H₂ κ hκ0 (hκle.trans (min_le_right _ _))] with n hn₁ hn₂ slope h hh
  exact (abs_add_le _ _).trans (by linarith [hn₁ slope h hh, hn₂ slope h hh])



private theorem mass_partWeight_mem_Icc {n : ℕ} {m : Multiset ℕ} (hn : 0 < n)
    (hsum : m.sum = n) (hpos : ∀ d ∈ m, 0 < d) (s : Finset ↥(partLabels m)) :
    0 ≤ mass (partWeight n m) s ∧ mass (partWeight n m) s ≤ 1 := by
  have hw : ∀ x : ↥(partLabels m), 0 ≤ partWeight n m x :=
    fun x => (partWeight_pos hn hpos x).le
  refine ⟨Finset.sum_nonneg fun x _ => hw x, ?_⟩
  calc
    mass (partWeight n m) s = ∑ x ∈ s, partWeight n m x := rfl
    _ ≤ ∑ x : ↥(partLabels m), partWeight n m x :=
        Finset.sum_le_univ_sum_of_nonneg hw
    _ = 1 := sum_partWeight hn hsum

private theorem mass_partWeight_compl {n : ℕ} {m : Multiset ℕ} (hn : 0 < n)
    (hsum : m.sum = n) (s : Finset ↥(partLabels m)) :
    mass (partWeight n m) sᶜ = 1 - mass (partWeight n m) s := by
  have h := Finset.sum_compl_add_sum s (partWeight n m)
  rw [sum_partWeight hn hsum] at h
  unfold mass
  linarith

private theorem ZRawType_split_three_quarters {n : ℕ} {m : Multiset ℕ} (hn : 0 < n)
    (hsum : m.sum = n) (hpos : ∀ d ∈ m, 0 < d) (I : Set ℝ) (f : ℝ → ℝ) :
    ZRawType n I f m =
      ZRawType n (I ∩ Set.Icc (0 : ℝ) (3 / 4)) f m +
      ZRawType n (I ∩ Set.Ioc (3 / 4 : ℝ) 1) f m := by
  unfold ZRawType ZRaw
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨h0, h1⟩ := mass_partWeight_mem_Icc hn hsum hpos s
  by_cases hmI : mass (partWeight n m) s ∈ I
  · by_cases h34 : mass (partWeight n m) s ≤ 3 / 4
    · have hmem1 : mass (partWeight n m) s ∈ I ∩ Set.Icc (0 : ℝ) (3 / 4) := ⟨hmI, h0, h34⟩
      have hmem2 : mass (partWeight n m) s ∉ I ∩ Set.Ioc (3 / 4 : ℝ) 1 :=
        fun h => not_lt.mpr h34 h.2.1
      simp [hmI, hmem1, hmem2]
    · have hgt : 3 / 4 < mass (partWeight n m) s := lt_of_not_ge h34
      have hmem1 : mass (partWeight n m) s ∉ I ∩ Set.Icc (0 : ℝ) (3 / 4) :=
        fun h => h34 h.2.2
      have hmem2 : mass (partWeight n m) s ∈ I ∩ Set.Ioc (3 / 4 : ℝ) 1 := ⟨hmI, hgt, h1⟩
      simp [hmI, hmem1, hmem2]
  · have hmem1 : mass (partWeight n m) s ∉ I ∩ Set.Icc (0 : ℝ) (3 / 4) := fun h => hmI h.1
    have hmem2 : mass (partWeight n m) s ∉ I ∩ Set.Ioc (3 / 4 : ℝ) 1 := fun h => hmI h.1
    simp [hmI, hmem1, hmem2]

private theorem ZRawType_hi_eq_unsignedMarkType {n : ℕ} {m : Multiset ℕ} (hn : 0 < n)
    (hsum : m.sum = n) (I : Set ℝ) (f : ℝ → ℝ) :
    ZRawType n (I ∩ Set.Ioc (3 / 4 : ℝ) 1) f m =
      unsignedMarkType n (1 / 4)
        (fun t => if 1 - t ∈ I ∩ Set.Ioc (3 / 4 : ℝ) 1 then f (1 - t) else 0) m := by
  unfold ZRawType ZRaw unsignedMarkType
  let e : Finset ↥(partLabels m) ≃ Finset ↥(partLabels m) :=
    ⟨compl, compl, compl_compl, compl_compl⟩
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  have he : e s = sᶜ := rfl
  rw [he, mass_partWeight_compl hn hsum s, compl_compl]
  by_cases hmem : 1 - mass (partWeight n m) s ∈ I ∩ Set.Ioc (3 / 4 : ℝ) 1
  · have hle : mass (partWeight n m) s ≤ 1 / 4 := by linarith [hmem.2.1]
    simp only [hmem, hle, ↓reduceIte, mul_comm]
  · simp [hmem]

private theorem abs_ZRawType_le_two_pow {n : ℕ} (I : Set ℝ) (f : ℝ → ℝ)
    (hf : ∀ t ∈ I, |f t| ≤ 1) (m : Multiset ℕ) :
    |ZRawType n I f m| ≤ 0 + 1 * (2 : ℝ) ^ m.card := by
  unfold ZRawType ZRaw
  have h1 : |∑ s : Finset ↥(partLabels m),
      if mass (partWeight n m) s ∈ I then f (mass (partWeight n m) s) * mobiusSign sᶜ else 0| ≤
      ∑ s : Finset ↥(partLabels m),
        |if mass (partWeight n m) s ∈ I then f (mass (partWeight n m) s) * mobiusSign sᶜ else 0| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : (∑ s : Finset ↥(partLabels m),
        |if mass (partWeight n m) s ∈ I then f (mass (partWeight n m) s) * mobiusSign sᶜ else 0|) ≤
      ∑ _s : Finset ↥(partLabels m), (1 : ℝ) := by
    refine Finset.sum_le_sum fun s _ => ?_
    split_ifs with hm
    · rw [abs_mul, mobiusSign, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      exact hf _ hm
    · norm_num
  have h3 : (∑ _s : Finset ↥(partLabels m), (1 : ℝ)) = (2 : ℝ) ^ m.card := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_coe,
      card_partLabels, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  linarith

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

private theorem empiricalPairMeasure_eq_fin_sum {F : Type} [Field F] [Fintype F]
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : F[X]) (f g : Multiset ℕ → ℝ) :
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
        else 0) =
      empiricalPairMeasure F κ n s h f g := by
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

private theorem modelMeasure_eq_filter_sum (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) :
    (∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter
        (fun a => ∀ j ∈ a.parts, roughCutoff κ n < j),
      ((n : ℝ) * ∏ j ∈ a.parts.toFinset,
        ((j : ℝ) ^ (a.parts.count j) * ((a.parts.count j).factorial : ℝ))⁻¹) * f a.parts) =
      modelMeasure κ n f := by
  unfold modelMeasure lambdaWeight
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  simp [roughPartitions, Nat.Partition.restricted]

end Helpers

theorem Conjectures.TwinPrimes.OddtwinTernaryFourMargins : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] [CharP F 3],
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ I then f t * (-1:ℝ)^Sᶜ.card else 0
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    ∀ (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ), 0 < δ → (∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) → (∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ)) → (∀ t ∈ I, |f t| ≤ 1) → (∀ t ∈ J, |g t| ≤ 1) → (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi → δ ≤ 2*v+3*u-2 ∧ δ ≤ 4*v+3*u-3 ∧ δ ≤ 9*v+2*u-5 ∧ δ ≤ 1-3*v+2*u) → vanish (fun κ n slope h => dir κ n slope h (Z n J g) (Z n I f))) := by
  classical
  intro F _ _ _ q sing enc good labels wt Z y typ emp vanish model dir
    uLo uHi vLo vHi δ I J f g hδ hI hJ hf hg hM
  have hq3 : 3 ≤ Fintype.card F := char3_two_lt_card F
  let I_lo : Set ℝ := I ∩ Set.Icc (0 : ℝ) (3 / 4)
  let I_hi : Set ℝ := I ∩ Set.Ioc (3 / 4 : ℝ) 1
  let J_lo : Set ℝ := J ∩ Set.Icc (0 : ℝ) (3 / 4)
  let J_hi : Set ℝ := J ∩ Set.Ioc (3 / 4 : ℝ) 1
  let φ_I : ℝ → ℝ := fun t => if 1 - t ∈ I_hi then f (1 - t) else 0
  let φ_J : ℝ → ℝ := fun t => if 1 - t ∈ J_hi then g (1 - t) else 0
  -- Term 1: (J_lo, I_lo) via Prop26Bridge.prop26_weighted_vanish
  have hT1 : VanishesUniformly (F := F) (fun κ n slope h =>
      directedRoughDiscrepancy F κ n slope h (ZRawType n J_lo g) (ZRawType n I_lo f)) := by
    refine prop26_weighted_vanish uLo (min uHi (3 / 4)) vLo (min vHi (3 / 4)) δ I_lo J_lo f g
      hδ (min_le_right _ _) (min_le_right _ _) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      refine ⟨(hI t ht.1).1, ?_⟩
      rw [Rat.cast_min]
      exact le_min (hI t ht.1).2 (by simpa using ht.2.2)
    · intro t ht
      refine ⟨(hJ t ht.1).1, ?_⟩
      rw [Rat.cast_min]
      exact le_min (hJ t ht.1).2 (by simpa using ht.2.2)
    · exact fun t ht => hf t ht.1
    · exact fun t ht => hg t ht.1
    · intro u v hu1 hu2 hv1 hv2
      exact hM u v hu1 (hu2.trans (min_le_left _ _)) hv1 (hv2.trans (min_le_left _ _))
  -- Term 2: (J_lo, unsignedMark(1/4, φ_I)) via swap + unsigned closure
  have hT2 : VanishesUniformly (F := F) (fun κ n slope h =>
      directedRoughDiscrepancy F κ n slope h (ZRawType n J_lo g) (unsignedMarkType n (1 / 4) φ_I)) := by
    refine vanishesUniformly_directed_swap ?_
    refine vanishesUniformly_unsignedMark_of_bounded hq3 (c := 1 / 4) (M_φ := 1) (C₁ := 0) (C₂ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) φ_I ?_
      (fun n => ZRawType n J_lo g) ?_
    · intro t
      dsimp only [φ_I]
      split_ifs with ht
      · exact hf (1 - t) ht.1
      · norm_num
    · intro n _ m _ _
      exact abs_ZRawType_le_two_pow J_lo g (fun t ht => hg t ht.1) m
  -- Term 3: (unsignedMark(1/4, φ_J), ZRawType n I f) via unsigned closure
  have hT3 : VanishesUniformly (F := F) (fun κ n slope h =>
      directedRoughDiscrepancy F κ n slope h (unsignedMarkType n (1 / 4) φ_J) (ZRawType n I f)) := by
    refine vanishesUniformly_unsignedMark_of_bounded hq3 (c := 1 / 4) (M_φ := 1) (C₁ := 0) (C₂ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) φ_J ?_
      (fun n => ZRawType n I f) ?_
    · intro t
      dsimp only [φ_J]
      split_ifs with ht
      · exact hg (1 - t) ht.1
      · norm_num
    · intro n _ m _ _
      exact abs_ZRawType_le_two_pow I f hf m
  have hMain : VanishesUniformly (F := F) (fun κ n slope h =>
      directedRoughDiscrepancy F κ n slope h (ZRawType n J g) (ZRawType n I f)) := by
    have hsum := vanishesUniformly_add (vanishesUniformly_add hT1 hT2) hT3
    intro ε hε
    obtain ⟨κ₀, hκ₀, H⟩ := hsum ε hε
    refine ⟨κ₀, hκ₀, fun κ hκ0 hκle => ?_⟩
    filter_upwards [H κ hκ0 hκle] with n hn slope h hh
    have hsplit : directedRoughDiscrepancy F κ n slope h (ZRawType n J g) (ZRawType n I f) =
        (directedRoughDiscrepancy F κ n slope h (ZRawType n J_lo g) (ZRawType n I_lo f) +
         directedRoughDiscrepancy F κ n slope h (ZRawType n J_lo g) (unsignedMarkType n (1 / 4) φ_I)) +
        directedRoughDiscrepancy F κ n slope h (unsignedMarkType n (1 / 4) φ_J) (ZRawType n I f) := by
      have hJeq : directedRoughDiscrepancy F κ n slope h (ZRawType n J g) (ZRawType n I f) =
          directedRoughDiscrepancy F κ n slope h
            (fun m => ZRawType n J_lo g m + unsignedMarkType n (1 / 4) φ_J m) (ZRawType n I f) := by
        refine directedRoughDiscrepancy_congr_left F fun hn0 m hsum hgt => ?_
        rw [ZRawType_split_three_quarters hn0 hsum
          (fun d hd => Nat.lt_of_le_of_lt (Nat.zero_le _) (hgt d hd)) J g,
          ZRawType_hi_eq_unsignedMarkType hn0 hsum J g]
      have hIeq : directedRoughDiscrepancy F κ n slope h (ZRawType n J_lo g) (ZRawType n I f) =
          directedRoughDiscrepancy F κ n slope h (ZRawType n J_lo g)
            (fun m => ZRawType n I_lo f m + unsignedMarkType n (1 / 4) φ_I m) := by
        refine directedRoughDiscrepancy_congr_right F fun hn0 m hsum hgt => ?_
        rw [ZRawType_split_three_quarters hn0 hsum
          (fun d hd => Nat.lt_of_le_of_lt (Nat.zero_le _) (hgt d hd)) I f,
          ZRawType_hi_eq_unsignedMarkType hn0 hsum I f]
      rw [hJeq, directedRoughDiscrepancy_add_left, hIeq, directedRoughDiscrepancy_add_right]
    rw [hsplit]
    exact hn slope h hh
  -- Bridge from `directedRoughDiscrepancy` to the local `dir` / `vanish`
  intro ε hε
  obtain ⟨κ₀, hκ₀, H⟩ := hMain ε hε
  refine ⟨κ₀, hκ₀, fun κ hκ0 hκle => ?_⟩
  filter_upwards [H κ hκ0 hκle] with n hn slope h hh
  have hdir_eq : dir κ n slope h (Z n J g) (Z n I f) =
      directedRoughDiscrepancy F κ n slope h (ZRawType n J g) (ZRawType n I f) := by
    have hZeq : ∀ (S : Set ℝ) (w : ℝ → ℝ), Z n S w = ZRawType n S w := fun _ _ => rfl
    rw [hZeq, hZeq]
    have hemp : emp κ n slope h (ZRawType n J g) (ZRawType n I f) =
        empiricalPairMeasure F κ n slope h (ZRawType n J g) (ZRawType n I f) :=
      empiricalPairMeasure_eq_fin_sum (F := F) κ n slope h (ZRawType n J g) (ZRawType n I f)
    have hmod1 : model κ n (ZRawType n J g) = modelMeasure κ n (ZRawType n J g) :=
      modelMeasure_eq_filter_sum κ n (ZRawType n J g)
    have hmod2 : model κ n (ZRawType n I f) = modelMeasure κ n (ZRawType n I f) :=
      modelMeasure_eq_filter_sum κ n (ZRawType n I f)
    dsimp only [dir]
    rw [hemp, hmod1, hmod2]
    rfl
  rw [hdir_eq]
  exact hn slope h hh
