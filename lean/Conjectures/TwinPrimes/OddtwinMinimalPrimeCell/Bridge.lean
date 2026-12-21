import Conjectures.TwinPrimes.OddtwinMinimalPrimeCell.Peel
import Conjectures.Goldbach.DswCubic.ModelDecay
import Mathlib
import Conjectures.Goldbach.DswCubic.Prop26Bridge

open scoped BigOperators Classical Polynomial
open Polynomial Finset Filter UniqueFactorizationMonoid
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.Mark DswCubicOT.Certs.Char3
open DswCubicOT.Char3ClosureAssembly DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure
open Conjectures.Goldbach.DswCubic.Prop26Bridge
namespace MinimalCell
noncomputable section
private theorem mass_partWeight_compl {n : ℕ} {m : Multiset ℕ} (hn : 0 < n)
    (hsum : m.sum = n) (s : Finset ↥(partLabels m)) :
    mass (partWeight n m) sᶜ = 1 - mass (partWeight n m) s := by
  have h := Finset.sum_compl_add_sum s (partWeight n m)
  rw [sum_partWeight hn hsum] at h
  unfold mass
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

def w (c t : ℝ) := (if t = 1/2 then (1:ℝ)/2 else 1) * (t-c)
def tag (l e c t : ℝ) := if l ≤ t ∧ t < e then w c t else 0

lemma w_le {a b c t : ℝ} (ha : 0 < a) (hb : b < 1/2) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (ht : t ∈ Set.Ico a b) : |w c t| ≤ 1 := by
  have hne : t ≠ 1/2 := by linarith [ht.2]
  rw [w, ite_eq_right hne, one_mul, abs_le]
  constructor <;> linarith [ht.1, ht.2]

lemma aeq (a b c : ℝ) (n : ℕ) : scaledA a b c n = ZRawType n (Set.Ico a b) (w c) := by
  funext m
  unfold scaledA ZRawType ZRaw
  refine Finset.sum_congr rfl fun S _ => ?_
  dsimp only
  simp only [div_one, Set.mem_Ico, mass, partWeight, w, mobiusSign]
  rfl

lemma veq (l e z : ℝ) (n : ℕ) : scaledV l e z n = unsignedMarkType n e (tag l e z) := by
  funext m
  unfold scaledV unsignedMarkType
  refine Finset.sum_congr rfl fun S _ => ?_
  dsimp only
  let t := mass (partWeight n m) S
  simp only [div_one]
  change (if l ≤ t ∧ t < e then w z t * mobiusSign S else 0) =
      if t ≤ e then mobiusSign S * tag l e z t else 0
  by_cases ht : l ≤ t ∧ t < e
  · simp only [tag, ht, ht.2.le, and_self, ↓reduceIte, mul_comm]
  · simp [tag, ht]

lemma vcompl (l e z : ℝ) {n : ℕ} {m : Multiset ℕ} (hn : 0 < n) (hs : m.sum = n) :
    ZRawType n (Set.Ioc (1-e) (1-l)) (fun t => w z (1-t)) m = scaledV l e z n m := by
  rw [veq]
  unfold ZRawType ZRaw unsignedMarkType
  let u : Finset ↥(partLabels m) ≃ Finset ↥(partLabels m) :=
    ⟨compl, compl, compl_compl, compl_compl⟩
  rw [← u.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hu : u s = sᶜ := rfl
  rw [hu, mass_partWeight_compl hn hs s, compl_compl]
  simp only [sub_sub_cancel]
  have hiff : 1 - mass (partWeight n m) s ∈ Set.Ioc (1-e) (1-l) ↔
      l ≤ mass (partWeight n m) s ∧ mass (partWeight n m) s < e := by
    rw [Set.mem_Ioc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  by_cases hmem : l ≤ mass (partWeight n m) s ∧ mass (partWeight n m) s < e
  · simp only [hiff, hmem, hmem.2.le, tag, and_self, ↓reduceIte, mul_comm]
  · simp [hiff, tag, hmem]

lemma small (I : Set ℝ) (f : ℝ → ℝ) (hI : ∀ t ∈ I, t ≤ 1 - 1/4)
    (hf : ∀ t ∈ I, |f t| ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in atTop, |modelMeasure κ n (ZRawType n I f)| ≤ ε := by
  obtain ⟨B,hB,k,hk,H⟩ := Conjectures.Goldbach.DswCubic.ModelDecay.abs_modelMeasure_ZRawType_le
    (by norm_num : (0:ℝ) < 1/4) I f hI hf 1
  refine ⟨min k (ε/B), by positivity, fun κ hk0 hle => ?_⟩
  filter_upwards [H κ hk0 (hle.trans (min_le_left _ _))] with n hn
  rw [pow_one, mul_comm B] at hn
  exact hn.trans ((le_div_iff₀ hB).mp (hle.trans (min_le_right _ _)))

lemma raw_bridge {F : Type} [Field F] [Fintype F]
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : F[X]) (f g : Multiset ℕ → ℝ) :
    empRaw κ n s h f g = empiricalPairMeasure F κ n s h f g :=
  empiricalPairMeasure_eq_fin_sum κ n s h f g

lemma model_bridge (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) :
    (∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter
        (fun a => ∀ j ∈ a.parts, roughCutoff κ n < j),
      ((n : ℝ) * ∏ j ∈ a.parts.toFinset,
        ((j : ℝ) ^ (a.parts.count j) * ((a.parts.count j).factorial : ℝ))⁻¹) * f a.parts) =
      modelMeasure κ n f := modelMeasure_eq_filter_sum κ n f

end
end MinimalCell
