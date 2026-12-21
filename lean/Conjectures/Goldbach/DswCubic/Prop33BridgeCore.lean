import Conjectures.Goldbach.DswCubic.ModelDecay
import Conjectures.Goldbach.DswCubicCartierWideRows
import Conjectures.Goldbach.DswRoughEmptyMarkTwist
import Conjectures.Goldbach.DswLeastPrimeSignedBand.SingleRow
import Mathlib.Tactic

open scoped BigOperators Classical Polynomial
open Polynomial Finset Filter UniqueFactorizationMonoid
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.Mark
open DswCubicOT.Char3ClosureAssembly DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure
open DswCubicOT.ExactIdentities
open Conjectures.Goldbach.DswCubic.ModelDecay
open OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound

namespace Conjectures.Goldbach.DswCubic.Prop33Bridge

noncomputable section

/-! ## Section 1: Notation Bridges & Elementary Squareful Drop for `y`-Rough Pairs -/

theorem mem_dswV_iff_V {K : Type} [Field K] [Fintype K] {d : ℕ} {f : K[X]} :
    f ∈ (Finset.univ : Finset (Fin d → K)).image
      (fun a => ∑ i : Fin d, Polynomial.C (a i) * (Polynomial.X : Polynomial K) ^ i.val) ↔
      f ∈ DswCubicOT.V K d := by
  rw [Finset.mem_image, DswCubicOT.V, Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  constructor
  · rintro ⟨a, _, rfl⟩ m hm
    change (Polynomial.lcoeff K m) (∑ i : Fin d, C (a i) * (X : K[X]) ^ i.val) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    change (C (a i) * (X : K[X]) ^ i.val).coeff m = 0
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]
  · intro hdeg
    refine ⟨fun i => f.coeff i.val, Finset.mem_univ _, ?_⟩
    ext m
    change (Polynomial.lcoeff K m) (∑ i : Fin d, C (f.coeff i.val) * (X : K[X]) ^ i.val) = f.coeff m
    rw [map_sum]
    have hterm : ∀ i : Fin d, (Polynomial.lcoeff K m) (C (f.coeff i.val) * (X : K[X]) ^ i.val) =
        if m = i.val then f.coeff i.val else 0 := fun i => by
      change (C (f.coeff i.val) * (X : K[X]) ^ i.val).coeff m = _
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp_rw [hterm]
    by_cases hm : m < d
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro i _ hne
        exact ite_eq_right fun h => hne (Fin.ext h.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hdeg m (by omega)]
      exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

theorem mem_dswM_iff_M {K : Type} [Field K] [Fintype K] {d : ℕ} {f : K[X]} :
    f ∈ ((Finset.univ : Finset (Fin d → K)).image
      (fun a => ∑ i : Fin d, Polynomial.C (a i) * (Polynomial.X : Polynomial K) ^ i.val)).image
      (fun x => (Polynomial.X : Polynomial K) ^ d + x) ↔
      f ∈ DswCubicOT.M K d := by
  constructor
  · intro hf
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hf
    have hxV : x ∈ DswCubicOT.V K d := mem_dswV_iff_V.mp hx
    exact (DswCubicOT.mem_M_iff_sub_X_pow_mem_V K).mpr (by simpa using hxV)
  · intro hf
    have hxV : f - Polynomial.X ^ d ∈ DswCubicOT.V K d :=
      (DswCubicOT.mem_M_iff_sub_X_pow_mem_V K).mp hf
    exact Finset.mem_image.mpr ⟨f - Polynomial.X ^ d, mem_dswV_iff_V.mpr hxV, by ring⟩

theorem mem_dswUpto_iff {K : Type} [Field K] [Fintype K] {d : ℕ} {f : K[X]} :
    f ∈ (Finset.range (d + 1)).biUnion (fun k =>
      ((Finset.univ : Finset (Fin k → K)).image
        (fun a => ∑ i : Fin k, Polynomial.C (a i) * (Polynomial.X : Polynomial K) ^ i.val)).image
        (fun x => (Polynomial.X : Polynomial K) ^ k + x)) ↔
      f.Monic ∧ f.natDegree ≤ d := by
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_dswM_iff_M]
  constructor
  · rintro ⟨k, hk, hm, hd⟩
    exact ⟨hm, by omega⟩
  · rintro ⟨hm, hd⟩
    exact ⟨f.natDegree, by omega, hm, rfl⟩

theorem dswDensity_eq_roughDensity {K : Type} [Field K] [Fintype K] (y : ℕ) (h : K[X]) :
    (∏ P ∈ ((Finset.range (y + 1)).biUnion (fun k =>
      ((Finset.univ : Finset (Fin k → K)).image
        (fun a => ∑ i : Fin k, Polynomial.C (a i) * (Polynomial.X : Polynomial K) ^ i.val)).image
        (fun x => (Polynomial.X : Polynomial K) ^ k + x))).filter Irreducible,
      (1 - (if P ∣ h then 1 else 2 : ℝ) / (Fintype.card K : ℝ) ^ P.natDegree)) =
    roughDensity K y h := by
  unfold roughDensity
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext P
  simp only [Finset.mem_filter, mem_dswUpto_iff, DswCubicOT.AsymmetricRough.mem_smallPrimes]
  tauto

theorem oddAvoid_eq_roughDensity (K : Type) [Field K] [Fintype K] [CharP K 3]
    (y : ℕ) (h : K[X]) :
    letI : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 K 3 (by decide)
    OddGoldbach.avoid y h = roughDensity K y h := by
  let _ : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 K 3 (by decide)
  unfold OddGoldbach.avoid roughDensity
  refine Finset.prod_congr ?_ fun P _ => ?_
  · ext P
    simp only [OddGoldbach.mem_primeSet, DswCubicOT.AsymmetricRough.mem_smallPrimes]
  · unfold OddGoldbach.localWeight
    rfl

/-- Elementary upper bound on the number of degree-`n` monic polynomials divisible by `P^2`
for some monic irreducible `P` of degree `> y`: at most `q^{n - y}` (when `q ≥ 3`). -/
private theorem card_large_squareful_le {K : Type} [Field K] [Fintype K]
    (hq : 3 ≤ Fintype.card K) (n y : ℕ) :
    (((Finset.univ : Finset (DswCubicOT.M K n)).filter fun F =>
        ∃ P : K[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ^ 2 ∣ F.1).card : ℝ) ≤
      (Fintype.card K : ℝ) ^ (n - y) := by
  let q : ℝ := (Fintype.card K : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  by_cases hyn : n < 2 * (y + 1)
  · have hemp : ((Finset.univ : Finset (DswCubicOT.M K n)).filter fun F =>
        ∃ P : K[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ^ 2 ∣ F.1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro F _ ⟨P, hPm, _, hPd, hP2⟩
      have hdeg := Polynomial.natDegree_le_of_dvd hP2 F.2.1.ne_zero
      rw [Polynomial.natDegree_pow, F.2.2] at hdeg
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  · push Not at hyn
    let Big := (Finset.Icc (y + 1) (n / 2)).sigma fun d =>
      (DswCubicOT.DoubleEmptyUnsharedPrime.primesAtDegree (F := K) d) ×ˢ
        (Finset.univ : Finset (DswCubicOT.M K (n - 2 * d)))
    have hcard_le : ((Finset.univ : Finset (DswCubicOT.M K n)).filter fun F =>
        ∃ P : K[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ^ 2 ∣ F.1).card ≤ Big.card := by
      refine Finset.card_le_card_of_injOn (fun F =>
        if h : ∃ P : K[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ^ 2 ∣ F.1 then
          let P := Classical.choose h
          let hP := Classical.choose_spec h
          let d := P.natDegree
          ⟨d, P, ⟨F.1 / P ^ 2,
            by
              have hmul := EuclideanDomain.mul_div_cancel' (hP.1.pow 2).ne_zero hP.2.2.2
              have hlc := congrArg Polynomial.leadingCoeff hmul
              rw [Polynomial.leadingCoeff_mul, (hP.1.pow 2).leadingCoeff, one_mul, F.2.1.leadingCoeff] at hlc
              exact hlc,
            by
              have hmul := EuclideanDomain.mul_div_cancel' (hP.1.pow 2).ne_zero hP.2.2.2
              have hne : F.1 / P ^ 2 ≠ 0 := fun h0 => F.2.1.ne_zero (by rw [← hmul, h0, mul_zero])
              have hdeg := congrArg Polynomial.natDegree hmul
              rw [Polynomial.natDegree_mul (hP.1.pow 2).ne_zero hne, Polynomial.natDegree_pow, F.2.2] at hdeg
              dsimp only [d, P] at *
              omega⟩⟩
        else ⟨y + 1, 1, ⟨X ^ (n - 2 * (y + 1)), Polynomial.monic_X_pow _, Polynomial.natDegree_X_pow _⟩⟩) ?_ ?_
      · intro F hF
        have h := (Finset.mem_filter.mp hF).2
        simp only [dite_eq_left h]
        set P := Classical.choose h
        have hP := Classical.choose_spec h
        have hdeg_le : 2 * P.natDegree ≤ n := by
          have := Polynomial.natDegree_le_of_dvd hP.2.2.2 F.2.1.ne_zero
          rw [Polynomial.natDegree_pow, F.2.2] at this
          exact this
        have hPy : y < P.natDegree := hP.2.2.1
        refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ?_,
          Finset.mem_product.mpr ⟨DswCubicOT.DoubleEmptyUnsharedPrime.mem_primesAtDegree_iff.mpr
            ⟨hP.1, rfl, hP.2.1⟩, Finset.mem_univ _⟩⟩
        change y + 1 ≤ P.natDegree ∧ P.natDegree ≤ n / 2
        omega
      · intro F₁ hF₁ F₂ hF₂ heq
        have h1 := (Finset.mem_filter.mp hF₁).2
        have h2 := (Finset.mem_filter.mp hF₂).2
        simp only [dite_eq_left h1, dite_eq_left h2] at heq
        set P₁ := Classical.choose h1
        set P₂ := Classical.choose h2
        have hP1 := Classical.choose_spec h1
        have hP2 := Classical.choose_spec h2
        have hP_eq : P₁ = P₂ :=
          congrArg (fun z : (d : ℕ) × K[X] × DswCubicOT.M K (n - 2 * d) => z.2.1) heq
        have hQ_eq : F₁.1 / P₁ ^ 2 = F₂.1 / P₂ ^ 2 :=
          congrArg (fun z : (d : ℕ) × K[X] × DswCubicOT.M K (n - 2 * d) => z.2.2.1) heq
        apply Subtype.ext
        rw [← EuclideanDomain.mul_div_cancel' (hP1.1.pow 2).ne_zero hP1.2.2.2,
            ← EuclideanDomain.mul_div_cancel' (hP2.1.pow 2).ne_zero hP2.2.2.2]
        change P₁ ^ 2 * (F₁.1 / P₁ ^ 2) = P₂ ^ 2 * (F₂.1 / P₂ ^ 2)
        rw [hQ_eq, hP_eq]
    have hBig : (Big.card : ℝ) ≤ q ^ (n - y) := by
      rw [Finset.card_sigma, Nat.cast_sum]
      calc
        ∑ d ∈ Finset.Icc (y + 1) (n / 2),
            (((DswCubicOT.DoubleEmptyUnsharedPrime.primesAtDegree (F := K) d) ×ˢ
              (Finset.univ : Finset (DswCubicOT.M K (n - 2 * d)))).card : ℝ)
          = ∑ d ∈ Finset.Icc (y + 1) (n / 2),
              ((DswCubicOT.DoubleEmptyUnsharedPrime.primesAtDegree (F := K) d).card : ℝ) *
                q ^ (n - 2 * d) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.card_product, Finset.card_univ, DswCubicOT.card_M, Nat.cast_mul, Nat.cast_pow]
        _ ≤ ∑ d ∈ Finset.Icc (y + 1) (n / 2), q ^ d * q ^ (n - 2 * d) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 : 1 ≤ d := by have := (Finset.mem_Icc.mp hd).1; omega
            have hp := DswCubicOT.DoubleEmptyBoundedRoughCRT.primeDegreeMass_le (F := K) d hd1
            have hle : ((DswCubicOT.DoubleEmptyUnsharedPrime.primesAtDegree (F := K) d).card : ℝ) ≤ q ^ d := by
              have h1 : (DswCubicOT.DoubleEmptyUnsharedPrime.primesAtDegree (F := K) d).card ≤
                  (DswCubicOT.DoubleEmptyUnsharedPrime.primesAtDegree (F := K) d).card * d :=
                Nat.le_mul_of_pos_right _ (by omega)
              dsimp only [q]
              exact_mod_cast h1.trans hp
            exact mul_le_mul_of_nonneg_right hle (by positivity)
        _ = ∑ d ∈ Finset.Icc (y + 1) (n / 2), q ^ (n - d) := by
            refine Finset.sum_congr rfl fun d hd => ?_
            have hd_le : 2 * d ≤ n := by have := (Finset.mem_Icc.mp hd).2; omega
            rw [← pow_add, show d + (n - 2 * d) = n - d by omega]
        _ ≤ ∑ k ∈ Finset.range (n - y), q ^ k := by
            have hinj : Set.InjOn (fun d => n - d) (Finset.Icc (y + 1) (n / 2) : Set ℕ) := by
              intro a ha b hb heq
              have ha2 := (Finset.mem_Icc.mp ha).2
              have hb2 := (Finset.mem_Icc.mp hb).2
              dsimp only at heq
              omega
            rw [← Finset.sum_image hinj]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => by positivity)
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
            have hd1 := (Finset.mem_Icc.mp hd).1
            exact Finset.mem_range.mpr (by omega)
        _ ≤ q ^ (n - y) := by
            have hgeom := geom_sum_eq (by linarith : q ≠ 1) (n - y)
            rw [hgeom]
            have hq1 : (1 : ℝ) ≤ q - 1 := by linarith
            rw [div_le_iff₀ (by linarith : (0 : ℝ) < q - 1)]
            nlinarith [pow_nonneg hqpos.le (n - y)]
    exact (Nat.cast_le.mpr hcard_le).trans hBig

/-- Any monic `y`-rough polynomial `F` of degree `n` has at most `2^(n / (y + 1))`
squarefree monic divisors (because every prime factor has degree `≥ y + 1`). -/
private theorem card_squarefreeMonicDivisors_le_of_rough {K : Type} [Field K] [Fintype K]
    {n y : ℕ} {F : K[X]} (hFm : F.Monic) (hFd : F.natDegree = n)
    (hrough : ∀ P ∈ smallPrimes (F := K) y, ¬ P ∣ F) :
    (squarefreeMonicDivisors F).card ≤ 2 ^ (n / (y + 1)) := by
  have hcard_nf : (normalizedFactors F).toFinset.card ≤ n / (y + 1) := by
    have hmul : (normalizedFactors F).toFinset.card * (y + 1) ≤ n := by
      have hsum_le : (normalizedFactors F).toFinset.card * (y + 1) ≤
          ∑ P ∈ (normalizedFactors F).toFinset, P.natDegree := by
        calc
          (normalizedFactors F).toFinset.card * (y + 1)
            = ∑ _P ∈ (normalizedFactors F).toFinset, (y + 1) := by simp
          _ ≤ ∑ P ∈ (normalizedFactors F).toFinset, P.natDegree := by
              refine Finset.sum_le_sum fun P hP => ?_
              have hPm := (Polynomial.mem_normalizedFactors_iff hFm.ne_zero).mp (Multiset.mem_toFinset.mp hP)
              by_contra hlt
              exact hrough P (mem_smallPrimes.mpr ⟨hPm.2.1, hPm.1, by omega⟩) hPm.2.2
      have hprod_dvd : (∏ P ∈ (normalizedFactors F).toFinset, P) ∣ F := by
        refine (dvd_iff_normalizedFactors_le_normalizedFactors ?_ hFm.ne_zero).mpr ?_
        · exact (Polynomial.monic_prod_of_monic _ id fun P hP =>
            ((Polynomial.mem_normalizedFactors_iff hFm.ne_zero).mp (Multiset.mem_toFinset.mp hP)).2.1).ne_zero
        · have hnf : normalizedFactors (∏ P ∈ (normalizedFactors F).toFinset, P) =
              (normalizedFactors F).toFinset.val := by
            rw [show (∏ P ∈ (normalizedFactors F).toFinset, P) = (normalizedFactors F).toFinset.val.prod
              by simp [Finset.prod_val]]
            rw [normalizedFactors_prod_eq _ fun P hP =>
              ((Polynomial.mem_normalizedFactors_iff hFm.ne_zero).mp (Multiset.mem_toFinset.mp hP)).1]
            calc
              _ = (normalizedFactors F).toFinset.val.map id :=
                Multiset.map_congr rfl fun P hP =>
                  ((Polynomial.mem_normalizedFactors_iff hFm.ne_zero).mp (Multiset.mem_toFinset.mp hP)).2.1.normalize_eq_self
              _ = _ := Multiset.map_id _
          rw [hnf]
          exact Multiset.dedup_le (normalizedFactors F)
      have hdeg_le : (∏ P ∈ (normalizedFactors F).toFinset, P).natDegree ≤ n :=
        (Polynomial.natDegree_le_of_dvd hprod_dvd hFm.ne_zero).trans_eq hFd
      rw [Polynomial.natDegree_prod_of_monic _ (fun P => P) fun P hP =>
        ((Polynomial.mem_normalizedFactors_iff hFm.ne_zero).mp (Multiset.mem_toFinset.mp hP)).2.1] at hdeg_le
      exact hsum_le.trans hdeg_le
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos y)).mpr hmul
  calc
    (squarefreeMonicDivisors F).card
      ≤ ((normalizedFactors F).toFinset.powerset).card := Finset.card_image_le
    _ = 2 ^ (normalizedFactors F).toFinset.card := Finset.card_powerset _
    _ ≤ 2 ^ (n / (y + 1)) := Nat.pow_le_pow_right (by decide : 0 < 2) hcard_nf

/-! ## Section 2: Fixed-Degree `(v, u)` Slice-to-Wide Comparison & Near-Diagonal Sieve Bound -/

/-- Exact fixed-degree `(v, u)` slice of `pairSum` with `v` on `X` and `u` on `Y`. -/
def sliceSum {K : Type} [Field K] [Fintype K] (n y : ℕ) (slope : Kˣ) (h : K[X]) (v u : ℕ) : ℝ :=
  ∑ A : DswCubicOT.M K n,
    let X : K[X] := A.1
    let Y := DswCubicOT.affine K slope h X
    if X ∈ DswCubicOT.Rough K n y ∧ Y ∈ DswCubicOT.Rough K n y ∧ Squarefree (X * Y) then
      (∑ D ∈ squarefreeMonicDivisors X,
          if D.natDegree = v then (-1 : ℝ) ^ (normalizedFactors (X / D)).card else 0) *
      (∑ E ∈ squarefreeMonicDivisors Y,
          if E.natDegree = u then (-1 : ℝ) ^ (normalizedFactors (Y / E)).card else 0)
    else 0

theorem squarefree_mul_of_coprime_aux {K : Type} [Field K] {a b : K[X]}
    (ha : Squarefree a) (hb : Squarefree b) (hab : IsCoprime a b) : Squarefree (a * b) :=
  squarefree_mul_iff.mpr ⟨hab.isRelPrime, ha, hb⟩

/-- Every squarefree monic divisor `D ∣ F` lies in `squarefreeMonicDivisors F`, even if `F` is not squarefree. -/
private theorem mem_squarefreeMonicDivisors_of_squarefree_dvd {K : Type} [Field K]
    {F D : K[X]} (hF0 : F ≠ 0) (hDm : D.Monic) (hDsq : Squarefree D) (hDF : D ∣ F) :
    D ∈ squarefreeMonicDivisors F := by
  have hle := (dvd_iff_normalizedFactors_le_normalizedFactors hDm.ne_zero hF0).mp hDF
  have hnd := (squarefree_iff_nodup_normalizedFactors hDm.ne_zero).mp hDsq
  refine Finset.mem_image.mpr ⟨(normalizedFactors D).toFinset, Finset.mem_powerset.mpr ?_, ?_⟩
  · intro p hp
    exact Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hp))
  · rw [show factorProduct (normalizedFactors D).toFinset = (normalizedFactors D).toFinset.val.prod
          by simp [factorProduct, Finset.prod_val],
        Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd,
        prod_normalizedFactors_eq hDm.ne_zero, hDm.normalize_eq_self]

/-- Near-diagonal unsigned rough count bound using `OddGoldbach.sifted_count` (adapted from `SingleRow.near_inner_bound`). -/
theorem near_rough_card_le (K : Type) [Field K] [Fintype K] [CharP K 3]
    {m y : ℕ} {a : K} (ha : a ≠ 0) {h E J A₀ C₀ : K[X]}
    (hy : 1 ≤ y) (hm : 3 + 8 * y ≤ m)
    (heq : J * C₀ = C a * E * A₀ + h) :
    letI : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 K 3 (by decide)
    OddGoldbach.rough y E → OddGoldbach.rough y J →
    (((OddGoldbach.vectors m).filter fun x =>
        OddGoldbach.rough y (A₀ + J * x) ∧ OddGoldbach.rough y (C₀ + C a * E * x)).card : ℝ) ≤
      (Fintype.card K : ℝ) ^ m * roughDensity K y h * (1 + rate 2 0) := by
  let _ : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 K 3 (by decide)
  intro hrE hrJ
  have hna : -a ≠ 0 := neg_ne_zero.mpr ha
  have hcard_eq :
      ((OddGoldbach.vectors m).filter fun x =>
        OddGoldbach.rough y (A₀ + J * x) ∧ OddGoldbach.rough y (C₀ + C a * E * x)).card =
      (OddGoldbach.sifted m y h (C (-a) * E * A₀) (E * J)).card := by
    refine Finset.card_bij (fun x _ => C (-a) * x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxm, hrA, hrC⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨scale_mem_vectors (-a) hxm, ?_, ?_⟩
      · have h1 : C (-a) * E * A₀ + E * J * (C (-a) * x) = C (-a) * (E * (A₀ + J * x)) := by ring
        rw [h1, rough_C_mul hna, rough_unit_factor hrE]
        exact hrA
      · have h2 : h - (C (-a) * E * A₀ + E * J * (C (-a) * x)) = J * (C₀ + C a * E * x) := by
          rw [C_neg]; linear_combination -heq
        rw [h2, rough_unit_factor hrJ]
        exact hrC
    · intro x₁ _ x₂ _ he
      exact mul_left_cancel₀ (C_ne_zero.mpr hna) he
    · intro x' hx'
      obtain ⟨hx'm, hr1, hr2⟩ := Finset.mem_filter.mp hx'
      have hxinv : C (-a) * (C (-a⁻¹) * x') = x' := by
        rw [← mul_assoc, ← C_mul, neg_mul_neg, mul_inv_cancel₀ ha, C_1, one_mul]
      refine ⟨C (-a⁻¹) * x', Finset.mem_filter.mpr ⟨scale_mem_vectors (-a⁻¹) hx'm, ?_, ?_⟩, hxinv⟩
      · have h1 : C (-a) * E * A₀ + E * J * x' = C (-a) * (E * (A₀ + J * (C (-a⁻¹) * x'))) := by
          calc
            C (-a) * E * A₀ + E * J * x'
              = C (-a) * E * A₀ + E * J * (C (-a) * (C (-a⁻¹) * x')) := by rw [hxinv]
            _ = C (-a) * (E * (A₀ + J * (C (-a⁻¹) * x'))) := by ring
        rw [h1, rough_C_mul hna, rough_unit_factor hrE] at hr1
        exact hr1
      · have h2 : h - (C (-a) * E * A₀ + E * J * x') = J * (C₀ + C a * E * (C (-a⁻¹) * x')) := by
          calc
            h - (C (-a) * E * A₀ + E * J * x')
              = h - (C (-a) * E * A₀ + E * J * (C (-a) * (C (-a⁻¹) * x'))) := by rw [hxinv]
            _ = J * (C₀ + C a * E * (C (-a⁻¹) * x')) := by rw [C_neg]; linear_combination -heq
        rw [h2, rough_unit_factor hrJ] at hr2
        exact hr2
  rw [hcard_eq, ← oddAvoid_eq_roughDensity K y h]
  have hsift := (le_abs_self _).trans
    (OddGoldbach.sifted_count m y 0 h (C (-a) * E * A₀) (E * J) hy hm (OddGoldbach.rough_mul.mpr ⟨hrE, hrJ⟩))
  change _ ≤ (OddCarrier.𝓺 : ℝ) ^ m * OddGoldbach.avoid y h * (1 + rate 2 0)
  linarith [hsift]

/-- Uniform bound on `|sliceSum n y slope h v u - wideSum|` via the `y`-rough large-squareful drop! -/
theorem sliceSum_sub_wideSum_le (K : Type) [Field K] [Fintype K] [CharP K 3]
    {n y v u : ℕ} {slope : Kˣ} {h : K[X]} (hh : h ∈ admissibleShift K n slope)
    (huv : u + v ≤ n) :
    letI : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 K 3 (by decide)
    let R := (Slice.marks y v h ×ˢ Slice.marks y u h).filter
      fun r => IsCoprime r.1 r.2 ∧ (DswLeastPrime.originA (slope : K) h r.1 r.2 (n - v) (n - u)).Nonempty
    ∀ (A₀ C₀ : K[X] × K[X] → K[X]),
      (∀ r ∈ R, (A₀ r, C₀ r) ∈ DswLeastPrime.originA (slope : K) h r.1 r.2 (n - v) (n - u)) →
      |sliceSum n y slope h v u -
        ∑ r ∈ R, ∑ x ∈ OddGoldbach.vectors (n - u - v),
          let A := A₀ r + r.2 * x
          let C_val := C₀ r + C (slope : K) * r.1 * x
          if Squarefree (A * C_val) ∧ OddGoldbach.rough y (A * C_val) then
            (-1 : ℝ) ^ (normalizedFactors A).card * (-1 : ℝ) ^ (normalizedFactors C_val).card
          else 0| ≤
        (2 ^ (n / (y + 1)) : ℝ) ^ 2 * (2 * (Fintype.card K : ℝ) ^ (n - y)) := by
  let _ : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 K 3 (by decide)
  intro R A₀ C₀ hAC
  have hq3 : 3 ≤ Fintype.card K := char3_two_lt_card K
  -- Step 1: Rewrite `sliceSum` as a sum over `r ∈ R`, `p ∈ originA`, with the extra `Squarefree ((r.1 * p.1) * (r.2 * p.2))` condition.
  have hrough_iff : ∀ f : K[X], (∀ P ∈ smallPrimes (F := K) y, ¬ P ∣ f) ↔ OddGoldbach.rough y f := fun f => by
    unfold OddGoldbach.rough
    constructor
    · intro hf P hP; exact hf P (mem_smallPrimes.mpr (by have := OddGoldbach.mem_primeSet.mp hP; exact ⟨this.1, this.2.1, this.2.2⟩))
    · intro hf P hP; exact hf P (OddGoldbach.mem_primeSet.mpr (by have := mem_smallPrimes.mp hP; exact ⟨this.1, this.2.1, this.2.2⟩))
  have hslice_eq :
      sliceSum n y slope h v u =
        ∑ r ∈ R, ∑ p ∈ DswLeastPrime.originA (slope : K) h r.1 r.2 (n - v) (n - u),
          if Squarefree ((r.1 * p.1) * (r.2 * p.2)) ∧ OddGoldbach.rough y (p.1 * p.2) then
            (-1 : ℝ) ^ (normalizedFactors p.1).card * (-1 : ℝ) ^ (normalizedFactors p.2).card
          else 0 := by
    unfold sliceSum
    -- Expand `sliceSum` into a sum over `(F, D, E)` triples, then biject with `(r = (D, E), p = (F/D, G/E))`!
    let SL := ((Finset.univ : Finset (DswCubicOT.M K n)).sigma fun F =>
      (squarefreeMonicDivisors F.1).filter (fun D => D.natDegree = v) ×ˢ
      (squarefreeMonicDivisors (DswCubicOT.affine K slope h F.1)).filter (fun E => E.natDegree = u)).filter
      fun t => t.1.1 ∈ DswCubicOT.Rough K n y ∧
        DswCubicOT.affine K slope h t.1.1 ∈ DswCubicOT.Rough K n y ∧
        Squarefree (t.1.1 * DswCubicOT.affine K slope h t.1.1)
    let SR := (R.sigma fun r => DswLeastPrime.originA (slope : K) h r.1 r.2 (n - v) (n - u)).filter
      fun t => Squarefree ((t.1.1 * t.2.1) * (t.1.2 * t.2.2)) ∧ OddGoldbach.rough y (t.2.1 * t.2.2)
    have hL :
        (∑ A : DswCubicOT.M K n,
          let X : K[X] := A.1
          let Y := DswCubicOT.affine K slope h X
          if X ∈ DswCubicOT.Rough K n y ∧ Y ∈ DswCubicOT.Rough K n y ∧ Squarefree (X * Y) then
            (∑ D ∈ squarefreeMonicDivisors X,
                if D.natDegree = v then (-1 : ℝ) ^ (normalizedFactors (X / D)).card else 0) *
            (∑ E ∈ squarefreeMonicDivisors Y,
                if E.natDegree = u then (-1 : ℝ) ^ (normalizedFactors (Y / E)).card else 0)
          else 0) =
        ∑ t ∈ SL,
          (-1 : ℝ) ^ (normalizedFactors (t.1.1 / t.2.1)).card *
          (-1 : ℝ) ^ (normalizedFactors (DswCubicOT.affine K slope h t.1.1 / t.2.2)).card := by
      rw [Finset.sum_filter, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun A _ => ?_
      dsimp only
      rw [Finset.sum_product]
      by_cases hr : A.1 ∈ DswCubicOT.Rough K n y ∧
          DswCubicOT.affine K slope h A.1 ∈ DswCubicOT.Rough K n y ∧
          Squarefree (A.1 * DswCubicOT.affine K slope h A.1)
      · rw [ite_eq_left hr]
        simp_rw [ite_eq_left hr, ← Finset.sum_filter]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun D _ => ?_
        rw [Finset.mul_sum]
      · rw [ite_eq_right hr]
        exact (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right hr]).symm
    have hR :
        (∑ r ∈ R, ∑ p ∈ DswLeastPrime.originA (slope : K) h r.1 r.2 (n - v) (n - u),
          if Squarefree ((r.1 * p.1) * (r.2 * p.2)) ∧ OddGoldbach.rough y (p.1 * p.2) then
            (-1 : ℝ) ^ (normalizedFactors p.1).card * (-1 : ℝ) ^ (normalizedFactors p.2).card
          else 0) =
        ∑ t ∈ SR, (-1 : ℝ) ^ (normalizedFactors t.2.1).card * (-1 : ℝ) ^ (normalizedFactors t.2.2).card := by
      conv_rhs =>
        dsimp only [SR]
        rw [Finset.sum_filter, Finset.sum_sigma]
    rw [hL, hR]
    refine Finset.sum_bij
      (fun t _ => ⟨(t.2.1, t.2.2), (t.1.1 / t.2.1, DswCubicOT.affine K slope h t.1.1 / t.2.2)⟩)
      ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨hmem, hXr, hYr, hsq⟩ := Finset.mem_filter.mp ht
      obtain ⟨_, hDE⟩ := Finset.mem_sigma.mp hmem
      obtain ⟨hD, hE⟩ := Finset.mem_product.mp hDE
      obtain ⟨hDdiv, hDv⟩ := Finset.mem_filter.mp hD
      obtain ⟨hEdiv, hEu⟩ := Finset.mem_filter.mp hE
      have hXsq : Squarefree t.1.1 := hsq.squarefree_of_dvd (dvd_mul_right _ _)
      have hYsq : Squarefree (DswCubicOT.affine K slope h t.1.1) := hsq.squarefree_of_dvd (dvd_mul_left _ _)
      obtain ⟨hDm, hDX⟩ := (mem_squarefreeMonicDivisors hXsq).mp hDdiv
      obtain ⟨hEm, hEY⟩ := (mem_squarefreeMonicDivisors hYsq).mp hEdiv
      have hMulX := EuclideanDomain.mul_div_cancel' hDm.ne_zero hDX
      have hMulY := EuclideanDomain.mul_div_cancel' hEm.ne_zero hEY
      have hYm := (DswCubicOT.affine_mem_M_iff K hh).mpr t.1.2
      have hAm : (t.1.1 / t.2.1).Monic := by
        have hlc := congrArg Polynomial.leadingCoeff hMulX
        rw [Polynomial.leadingCoeff_mul, hDm.leadingCoeff, one_mul, t.1.2.1.leadingCoeff] at hlc
        exact hlc
      have hCm : (DswCubicOT.affine K slope h t.1.1 / t.2.2).Monic := by
        have hlc := congrArg Polynomial.leadingCoeff hMulY
        rw [Polynomial.leadingCoeff_mul, hEm.leadingCoeff, one_mul, hYm.1.leadingCoeff] at hlc
        exact hlc
      have hAd : (t.1.1 / t.2.1).natDegree = n - v := by
        have hd := congrArg Polynomial.natDegree hMulX
        rw [Polynomial.natDegree_mul hDm.ne_zero hAm.ne_zero, hDv, t.1.2.2] at hd; omega
      have hCd : (DswCubicOT.affine K slope h t.1.1 / t.2.2).natDegree = n - u := by
        have hd := congrArg Polynomial.natDegree hMulY
        rw [Polynomial.natDegree_mul hEm.ne_zero hCm.ne_zero, hEu, hYm.2] at hd; omega
      have heq_orig : t.2.2 * (DswCubicOT.affine K slope h t.1.1 / t.2.2) =
          C (slope : K) * t.2.1 * (t.1.1 / t.2.1) + h := by
        rw [hMulY, mul_assoc, hMulX]; rfl
      have hcopXY : IsCoprime t.1.1 (DswCubicOT.affine K slope h t.1.1) :=
        isRelPrime_iff_isCoprime.mp (squarefree_mul_iff.mp hsq).1
      have hcopDE : IsCoprime t.2.1 t.2.2 := by
        obtain ⟨u₁, u₂, hu⟩ := hcopXY
        obtain ⟨q₁, hq₁⟩ := hDX
        obtain ⟨q₂, hq₂⟩ := hEY
        exact ⟨u₁ * q₁, u₂ * q₂, by rw [hq₂, hq₁] at hu; linear_combination hu⟩
      have hcopDh : IsCoprime t.2.1 h := by
        obtain ⟨u₁, u₂, hu⟩ := hcopXY
        obtain ⟨q₁, hq₁⟩ := hDX
        exact ⟨(u₁ + u₂ * C (slope : K)) * q₁, u₂, by
          have : u₁ * t.1.1 + u₂ * (C (slope : K) * t.1.1 + h) = 1 := hu
          rw [hq₁] at this; linear_combination this⟩
      have hcopEh : IsCoprime t.2.2 h := by
        obtain ⟨u₁, u₂, hu⟩ := hcopXY
        obtain ⟨q₂, hq₂⟩ := hEY
        refine ⟨(u₂ + u₁ * C ((slope⁻¹ : Kˣ) : K)) * q₂, -u₁ * C ((slope⁻¹ : Kˣ) : K), ?_⟩
        have hs : C ((slope⁻¹ : Kˣ) : K) * C (slope : K) = 1 := by
          rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
        have h1 : u₁ * t.1.1 + u₂ * (C (slope : K) * t.1.1 + h) = 1 := hu
        have h2 : t.2.2 * q₂ = C (slope : K) * t.1.1 + h := hq₂.symm
        calc
          (u₂ + u₁ * C ((slope⁻¹ : Kˣ) : K)) * q₂ * t.2.2 + (-u₁ * C ((slope⁻¹ : Kˣ) : K)) * h
            = (u₂ + u₁ * C ((slope⁻¹ : Kˣ) : K)) * (t.2.2 * q₂) + (-u₁ * C ((slope⁻¹ : Kˣ) : K)) * h := by ring
          _ = (u₂ + u₁ * C ((slope⁻¹ : Kˣ) : K)) * (C (slope : K) * t.1.1 + h) + (-u₁ * C ((slope⁻¹ : Kˣ) : K)) * h := by rw [h2]
          _ = u₂ * (C (slope : K) * t.1.1 + h) + u₁ * ((C ((slope⁻¹ : Kˣ) : K) * C (slope : K)) * t.1.1) := by ring
          _ = u₁ * t.1.1 + u₂ * (C (slope : K) * t.1.1 + h) := by rw [hs, one_mul]; ring
          _ = 1 := h1
      have hDrough : OddGoldbach.rough y t.2.1 :=
        (hrough_iff _).mp fun P hP hPD =>
          not_lt.mpr (mem_smallPrimes.mp hP).2.2
            (hXr.2.2 P ⟨(mem_smallPrimes.mp hP).1, (mem_smallPrimes.mp hP).2.1⟩ (hPD.trans hDX))
      have hErough : OddGoldbach.rough y t.2.2 :=
        (hrough_iff _).mp fun P hP hPE =>
          not_lt.mpr (mem_smallPrimes.mp hP).2.2
            (hYr.2.2 P ⟨(mem_smallPrimes.mp hP).1, (mem_smallPrimes.mp hP).2.1⟩ (hPE.trans hEY))
      have hACrough : OddGoldbach.rough y ((t.1.1 / t.2.1) * (DswCubicOT.affine K slope h t.1.1 / t.2.2)) := by
        refine OddGoldbach.rough_mul.mpr ⟨?_, ?_⟩
        · exact (hrough_iff _).mp fun P hP hPA =>
            not_lt.mpr (mem_smallPrimes.mp hP).2.2
              (hXr.2.2 P ⟨(mem_smallPrimes.mp hP).1, (mem_smallPrimes.mp hP).2.1⟩
                (hPA.trans ⟨t.2.1, by rw [mul_comm]; exact hMulX.symm⟩))
        · exact (hrough_iff _).mp fun P hP hPC =>
            not_lt.mpr (mem_smallPrimes.mp hP).2.2
              (hYr.2.2 P ⟨(mem_smallPrimes.mp hP).1, (mem_smallPrimes.mp hP).2.1⟩
                (hPC.trans ⟨t.2.2, by rw [mul_comm]; exact hMulY.symm⟩))
      have horig_mem : (t.1.1 / t.2.1, DswCubicOT.affine K slope h t.1.1 / t.2.2) ∈
          DswLeastPrime.originA (slope : K) h t.2.1 t.2.2 (n - v) (n - u) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨OddGoldbach.mem_monics.mpr ⟨hAm, hAd⟩, OddGoldbach.mem_monics.mpr ⟨hCm, hCd⟩⟩, heq_orig⟩
      have hD_marks : t.2.1 ∈ Slice.marks y v h := by
        refine Finset.mem_filter.mpr ⟨OddGoldbach.Pattern.Degree.mem_modelSet.mpr ⟨hDm, hDv, hDrough,
          (squarefree_iff_nodup_normalizedFactors hDm.ne_zero).mp (hXsq.squarefree_of_dvd hDX)⟩, hcopDh⟩
      have hE_marks : t.2.2 ∈ Slice.marks y u h := by
        refine Finset.mem_filter.mpr ⟨OddGoldbach.Pattern.Degree.mem_modelSet.mpr ⟨hEm, hEu, hErough,
          (squarefree_iff_nodup_normalizedFactors hEm.ne_zero).mp (hYsq.squarefree_of_dvd hEY)⟩, hcopEh⟩
      have hR_mem : (t.2.1, t.2.2) ∈ R :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hD_marks, hE_marks⟩, hcopDE, ⟨_, horig_mem⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hR_mem, horig_mem⟩, ?_, hACrough⟩
      rw [hMulX, hMulY]; exact hsq
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 := Finset.mem_filter.mp ht₁
      have h2 := Finset.mem_filter.mp ht₂
      have hf1 : (t₁.2.1, t₁.2.2) = (t₂.2.1, t₂.2.2) := congrArg Sigma.fst heq
      have hD_eq : t₁.2.1 = t₂.2.1 := congrArg Prod.fst hf1
      have hE_eq : t₁.2.2 = t₂.2.2 := congrArg Prod.snd hf1
      have hQ_eq : t₁.1.1 / t₁.2.1 = t₂.1.1 / t₂.2.1 :=
        congrArg (fun z : (_ : K[X] × K[X]) × K[X] × K[X] => z.2.1) heq
      have hXsq1 : Squarefree t₁.1.1 := h1.2.2.2.squarefree_of_dvd (dvd_mul_right _ _)
      have hXsq2 : Squarefree t₂.1.1 := h2.2.2.2.squarefree_of_dvd (dvd_mul_right _ _)
      have hD1' := (mem_squarefreeMonicDivisors hXsq1).mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp h1.1).2).1).1
      have hD2' := (mem_squarefreeMonicDivisors hXsq2).mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp h2.1).2).1).1
      have hX_eq : t₁.1 = t₂.1 := Subtype.ext (by
        rw [← EuclideanDomain.mul_div_cancel' hD1'.1.ne_zero hD1'.2,
            ← EuclideanDomain.mul_div_cancel' hD2'.1.ne_zero hD2'.2, hQ_eq, hD_eq])
      rcases t₁ with ⟨X₁, D₁, E₁⟩
      rcases t₂ with ⟨X₂, D₂, E₂⟩
      dsimp only at hX_eq hD_eq hE_eq
      subst hX_eq; subst hD_eq; subst hE_eq; rfl
    · intro z hz
      obtain ⟨hzm, hsq, hACrough⟩ := Finset.mem_filter.mp hz
      obtain ⟨hr, hp⟩ := Finset.mem_sigma.mp hzm
      obtain ⟨hr_prod, _, _⟩ := Finset.mem_filter.mp hr
      obtain ⟨hD_m, hE_m⟩ := Finset.mem_product.mp hr_prod
      obtain ⟨hp_prod, heq_orig⟩ := Finset.mem_filter.mp hp
      obtain ⟨hA_m, hC_m⟩ := Finset.mem_product.mp hp_prod
      have hDm := Slice.marks_monic hD_m
      have hEm := Slice.marks_monic hE_m
      have hAm := OddGoldbach.mem_monics.mp hA_m
      have hCm := OddGoldbach.mem_monics.mp hC_m
      have hXm : z.1.1 * z.2.1 ∈ DswCubicOT.M K n :=
        ⟨hDm.1.mul hAm.1, by rw [hDm.1.natDegree_mul hAm.1, hDm.2, hAm.2]; omega⟩
      have hY_eq : DswCubicOT.affine K slope h (z.1.1 * z.2.1) = z.1.2 * z.2.2 := by
        unfold DswCubicOT.affine; linear_combination -heq_orig
      have hYm : z.1.2 * z.2.2 ∈ DswCubicOT.M K n := hY_eq ▸ (DswCubicOT.affine_mem_M_iff K hh).mpr hXm
      have hXsq : Squarefree (z.1.1 * z.2.1) := hsq.squarefree_of_dvd (dvd_mul_right _ _)
      have hYsq : Squarefree (z.1.2 * z.2.2) := hsq.squarefree_of_dvd (dvd_mul_left _ _)
      have hXr : z.1.1 * z.2.1 ∈ DswCubicOT.Rough K n y := by
        refine ⟨hXm, hXsq, fun P ⟨hPm, hPi⟩ hP => lt_of_not_ge fun hPd => ?_⟩
        exact ((hrough_iff _).mpr ((Slice.marks_rough hD_m).mul (OddGoldbach.rough_mul.mp hACrough).1))
          P (mem_smallPrimes.mpr ⟨hPm, hPi, hPd⟩) hP
      have hYr : z.1.2 * z.2.2 ∈ DswCubicOT.Rough K n y := by
        refine ⟨hYm, hYsq, fun P ⟨hPm, hPi⟩ hP => lt_of_not_ge fun hPd => ?_⟩
        exact ((hrough_iff _).mpr ((Slice.marks_rough hE_m).mul (OddGoldbach.rough_mul.mp hACrough).2))
          P (mem_smallPrimes.mpr ⟨hPm, hPi, hPd⟩) hP
      refine ⟨⟨⟨z.1.1 * z.2.1, hXm⟩, (z.1.1, z.1.2)⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩,
          hXr, hY_eq.symm ▸ hYr, hY_eq.symm ▸ hsq⟩
        · exact Finset.mem_filter.mpr ⟨(mem_squarefreeMonicDivisors hXsq).mpr ⟨hDm.1, dvd_mul_right _ _⟩, hDm.2⟩
        · rw [hY_eq]
          exact Finset.mem_filter.mpr ⟨(mem_squarefreeMonicDivisors hYsq).mpr ⟨hEm.1, dvd_mul_right _ _⟩, hEm.2⟩
      · refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
        · exact mul_left_cancel₀ hDm.1.ne_zero (EuclideanDomain.mul_div_cancel' hDm.1.ne_zero (dvd_mul_right _ _))
        · rw [hY_eq]
          exact mul_left_cancel₀ hEm.1.ne_zero (EuclideanDomain.mul_div_cancel' hEm.1.ne_zero (dvd_mul_right _ _))
    · intro _ _; rfl
  -- Step 2: Rewrite `wideSum` back to `originA` via `DswLeastPrime.originA_bij`!
  have hwide_eq :
      (∑ r ∈ R, ∑ x ∈ OddGoldbach.vectors (n - u - v),
          let A := A₀ r + r.2 * x
          let C_val := C₀ r + C (slope : K) * r.1 * x
          if Squarefree (A * C_val) ∧ OddGoldbach.rough y (A * C_val) then
            (-1 : ℝ) ^ (normalizedFactors A).card * (-1 : ℝ) ^ (normalizedFactors C_val).card
          else 0) =
      ∑ r ∈ R, ∑ p ∈ DswLeastPrime.originA (slope : K) h r.1 r.2 (n - v) (n - u),
        if Squarefree (p.1 * p.2) ∧ OddGoldbach.rough y (p.1 * p.2) then
          (-1 : ℝ) ^ (normalizedFactors p.1).card * (-1 : ℝ) ^ (normalizedFactors p.2).card
        else 0 := by
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨hr_prod, hcop, _⟩ := Finset.mem_filter.mp hr
    obtain ⟨hDm, hEm⟩ := Finset.mem_product.mp hr_prod
    exact (DswLeastPrime.originA_bij slope.ne_zero huv (Slice.marks_monic hDm)
      (Slice.marks_monic hEm) hcop (hAC r hr)
      (fun A C_val => if Squarefree (A * C_val) ∧ OddGoldbach.rough y (A * C_val) then
        (-1 : ℝ) ^ (normalizedFactors A).card * (-1 : ℝ) ^ (normalizedFactors C_val).card else 0)).symm
  rw [hslice_eq, hwide_eq]
  -- Step 3: Take difference — only terms with `Squarefree (p.1 * p.2) ∧ rough y (p.1 * p.2) ∧ ¬ Squarefree ((r.1 * p.1) * (r.2 * p.2))` survive!
  let Bad := (R.sigma fun r => DswLeastPrime.originA (slope : K) h r.1 r.2 (n - v) (n - u)).filter
    fun t => Squarefree (t.2.1 * t.2.2) ∧ OddGoldbach.rough y (t.2.1 * t.2.2) ∧
      ¬ Squarefree ((t.1.1 * t.2.1) * (t.1.2 * t.2.2))
  have hdiff_le :
      |∑ r ∈ R, ∑ p ∈ DswLeastPrime.originA (slope : K) h r.1 r.2 (n - v) (n - u),
          (if Squarefree ((r.1 * p.1) * (r.2 * p.2)) ∧ OddGoldbach.rough y (p.1 * p.2) then
            (-1 : ℝ) ^ (normalizedFactors p.1).card * (-1 : ℝ) ^ (normalizedFactors p.2).card
          else 0) -
        ∑ r ∈ R, ∑ p ∈ DswLeastPrime.originA (slope : K) h r.1 r.2 (n - v) (n - u),
          (if Squarefree (p.1 * p.2) ∧ OddGoldbach.rough y (p.1 * p.2) then
            (-1 : ℝ) ^ (normalizedFactors p.1).card * (-1 : ℝ) ^ (normalizedFactors p.2).card
          else 0)| ≤ (Bad.card : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ r ∈ R,
        |∑ p ∈ DswLeastPrime.originA (slope : K) h r.1 r.2 (n - v) (n - u),
            (if Squarefree ((r.1 * p.1) * (r.2 * p.2)) ∧ OddGoldbach.rough y (p.1 * p.2) then
              (-1 : ℝ) ^ (normalizedFactors p.1).card * (-1 : ℝ) ^ (normalizedFactors p.2).card
            else 0) -
          ∑ p ∈ DswLeastPrime.originA (slope : K) h r.1 r.2 (n - v) (n - u),
            (if Squarefree (p.1 * p.2) ∧ OddGoldbach.rough y (p.1 * p.2) then
              (-1 : ℝ) ^ (normalizedFactors p.1).card * (-1 : ℝ) ^ (normalizedFactors p.2).card
            else 0)| ≤
        ∑ p ∈ DswLeastPrime.originA (slope : K) h r.1 r.2 (n - v) (n - u),
          if Squarefree (p.1 * p.2) ∧ OddGoldbach.rough y (p.1 * p.2) ∧
              ¬ Squarefree ((r.1 * p.1) * (r.2 * p.2)) then (1 : ℝ) else 0 := by
      intro r _
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      by_cases hsq1 : Squarefree ((r.1 * p.1) * (r.2 * p.2))
      · have hsq2 : Squarefree (p.1 * p.2) :=
          hsq1.squarefree_of_dvd ⟨r.1 * r.2, by ring⟩
        by_cases hr : OddGoldbach.rough y (p.1 * p.2)
        · simp [hsq1, hsq2, hr]
        · simp [hsq1, hsq2, hr]
      · by_cases hsq2 : Squarefree (p.1 * p.2)
        · by_cases hr : OddGoldbach.rough y (p.1 * p.2)
          · simp [hsq1, hsq2, hr]
          · simp [hsq1, hsq2, hr]
        · simp [hsq1, hsq2]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_sigma (R) (fun r => DswLeastPrime.originA (slope : K) h r.1 r.2 (n - v) (n - u))
      (fun t => if Squarefree (t.2.1 * t.2.2) ∧ OddGoldbach.rough y (t.2.1 * t.2.2) ∧
        ¬ Squarefree ((t.1.1 * t.2.1) * (t.1.2 * t.2.2)) then (1 : ℝ) else 0),
      ← Finset.sum_filter]
    simp [Bad]
  refine hdiff_le.trans ?_
  -- Step 4: Map `Bad` injectively into `(SF_X ∪ SF_Y) × (divisors of F) × (divisors of G)`!
  let SF_X := ((Finset.univ : Finset (DswCubicOT.M K n)).filter fun F =>
      (∃ P : K[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ^ 2 ∣ F.1) ∧
      (∀ P ∈ smallPrimes (F := K) y, ¬ P ∣ F.1) ∧
      (∀ P ∈ smallPrimes (F := K) y, ¬ P ∣ DswCubicOT.affine K slope h F.1))
  let SF_Y := ((Finset.univ : Finset (DswCubicOT.M K n)).filter fun F =>
      (∃ P : K[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ^ 2 ∣ DswCubicOT.affine K slope h F.1) ∧
      (∀ P ∈ smallPrimes (F := K) y, ¬ P ∣ F.1) ∧
      (∀ P ∈ smallPrimes (F := K) y, ¬ P ∣ DswCubicOT.affine K slope h F.1))
  let Target := (SF_X ∪ SF_Y).sigma fun F =>
    squarefreeMonicDivisors F.1 ×ˢ squarefreeMonicDivisors (DswCubicOT.affine K slope h F.1)
  have hBad_le : Bad.card ≤ Target.card := by
    refine Finset.card_le_card_of_injOn
      (fun t =>
        let F := t.1.1 * t.2.1
        if hF : F ∈ DswCubicOT.M K n then ⟨⟨F, hF⟩, (t.1.1, t.1.2)⟩
        else ⟨⟨X ^ n, Polynomial.monic_X_pow n, Polynomial.natDegree_X_pow n⟩, (1, 1)⟩) ?_ ?_
    · intro t ht
      obtain ⟨htm, hsqAC, hroughAC, hnsq⟩ := Finset.mem_filter.mp ht
      obtain ⟨hr, hp⟩ := Finset.mem_sigma.mp htm
      obtain ⟨hr_prod, hcopDE, _⟩ := Finset.mem_filter.mp hr
      obtain ⟨hD_m, hE_m⟩ := Finset.mem_product.mp hr_prod
      obtain ⟨hp_prod, heq_orig⟩ := Finset.mem_filter.mp hp
      obtain ⟨hA_m, hC_m⟩ := Finset.mem_product.mp hp_prod
      have hDm := Slice.marks_monic hD_m
      have hEm := Slice.marks_monic hE_m
      have hAm := OddGoldbach.mem_monics.mp hA_m
      have hCm := OddGoldbach.mem_monics.mp hC_m
      have hFm : t.1.1 * t.2.1 ∈ DswCubicOT.M K n :=
        ⟨hDm.1.mul hAm.1, by rw [hDm.1.natDegree_mul hAm.1, hDm.2, hAm.2]; omega⟩
      have hG_eq : DswCubicOT.affine K slope h (t.1.1 * t.2.1) = t.1.2 * t.2.2 := by
        unfold DswCubicOT.affine; linear_combination -heq_orig
      have hD_ms := OddGoldbach.Pattern.Degree.mem_modelSet.mp (Finset.mem_filter.mp hD_m).1
      have hE_ms := OddGoldbach.Pattern.Degree.mem_modelSet.mp (Finset.mem_filter.mp hE_m).1
      have hDsq : Squarefree t.1.1 := (squarefree_iff_nodup_normalizedFactors hDm.1.ne_zero).mpr hD_ms.2.2.2
      have hEsq : Squarefree t.1.2 := (squarefree_iff_nodup_normalizedFactors hEm.1.ne_zero).mpr hE_ms.2.2.2
      have hF_rough : ∀ P ∈ smallPrimes (F := K) y, ¬ P ∣ t.1.1 * t.2.1 :=
        (hrough_iff _).mpr ((Slice.marks_rough hD_m).mul (OddGoldbach.rough_mul.mp hroughAC).1)
      have hG_rough : ∀ P ∈ smallPrimes (F := K) y, ¬ P ∣ DswCubicOT.affine K slope h (t.1.1 * t.2.1) := by
        rw [hG_eq]
        exact (hrough_iff _).mpr ((Slice.marks_rough hE_m).mul (OddGoldbach.rough_mul.mp hroughAC).2)
      -- Deduce that some monic irred `P` with `y < deg P` satisfies `P^2 ∣ F` or `P^2 ∣ G`!
      have hsqDE : Squarefree (t.1.1 * t.1.2) := squarefree_mul_of_coprime_aux hDsq hEsq hcopDE
      have hncop : ¬ IsCoprime (t.1.1 * t.1.2) (t.2.1 * t.2.2) := by
        intro hcop_all
        apply hnsq
        have hre : (t.1.1 * t.2.1) * (t.1.2 * t.2.2) = (t.1.1 * t.1.2) * (t.2.1 * t.2.2) := by ring
        rw [hre]
        exact squarefree_mul_of_coprime_aux hsqDE hsqAC hcop_all
      have hP_exists : ∃ P : K[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧
          (P ^ 2 ∣ t.1.1 * t.2.1 ∨ P ^ 2 ∣ DswCubicOT.affine K slope h (t.1.1 * t.2.1)) := by
        have hg_nu : ¬ IsUnit (EuclideanDomain.gcd (t.1.1 * t.1.2) (t.2.1 * t.2.2)) :=
          fun hu => hncop (EuclideanDomain.gcd_isUnit_iff.mp hu)
        have hg_ne0 : EuclideanDomain.gcd (t.1.1 * t.1.2) (t.2.1 * t.2.2) ≠ 0 := fun h0 =>
          (hDm.1.mul hEm.1).ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left _ _))
        obtain ⟨r0, hr0_ir, hr0_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hg_nu hg_ne0
        let P : K[X] := normalize r0
        have hPm : P.Monic := Polynomial.monic_normalize hr0_ir.ne_zero
        have hPi : Irreducible P := (associated_normalize r0).irreducible hr0_ir
        have hP_DE : P ∣ t.1.1 * t.1.2 := (associated_normalize r0).dvd_iff_dvd_left.mp
          (dvd_trans hr0_dvd (EuclideanDomain.gcd_dvd_left _ _))
        have hP_AC : P ∣ t.2.1 * t.2.2 := (associated_normalize r0).dvd_iff_dvd_left.mp
          (dvd_trans hr0_dvd (EuclideanDomain.gcd_dvd_right _ _))
        have hPy : y < P.natDegree := by
          by_contra hle
          exact ((hrough_iff _).mpr ((Slice.marks_rough hD_m).mul (Slice.marks_rough hE_m)))
            P (mem_smallPrimes.mpr ⟨hPm, hPi, by omega⟩) hP_DE
        have hDh : IsCoprime t.1.1 h := (Finset.mem_filter.mp hD_m).2
        have hEh : IsCoprime t.1.2 h := (Finset.mem_filter.mp hE_m).2
        refine ⟨P, hPm, hPi, hPy, ?_⟩
        rcases hPi.prime.dvd_mul.mp hP_DE with hPD | hPE
        · rcases hPi.prime.dvd_mul.mp hP_AC with hPA | hPC
          · left; rw [sq]; exact mul_dvd_mul hPD hPA
          · exfalso
            have hPh : P ∣ h := by
              have hh_eq : h = t.1.2 * t.2.2 - C (slope : K) * t.1.1 * t.2.1 := by linear_combination -heq_orig
              rw [hh_eq]
              exact dvd_sub (dvd_mul_of_dvd_right hPC _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hPD _) _)
            exact hPi.not_isUnit (hDh.isUnit_of_dvd' hPD hPh)
        · rcases hPi.prime.dvd_mul.mp hP_AC with hPA | hPC
          · exfalso
            have hPh : P ∣ h := by
              have hh_eq : h = t.1.2 * t.2.2 - C (slope : K) * t.1.1 * t.2.1 := by linear_combination -heq_orig
              rw [hh_eq]
              exact dvd_sub (dvd_mul_of_dvd_left hPE _) (dvd_mul_of_dvd_right hPA _)
            exact hPi.not_isUnit (hEh.isUnit_of_dvd' hPE hPh)
          · right; rw [hG_eq, sq]; exact mul_dvd_mul hPE hPC
      simp only [dite_eq_left hFm]
      refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · rcases hP_exists with ⟨P, hPm, hPi, hPy, hP2 | hP2⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨P, hPm, hPi, hPy, hP2⟩, hF_rough, hG_rough⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨P, hPm, hPi, hPy, hP2⟩, hF_rough, hG_rough⟩)
      · exact mem_squarefreeMonicDivisors_of_squarefree_dvd hFm.1.ne_zero hDm.1 hDsq (dvd_mul_right _ _)
      · rw [hG_eq]
        exact mem_squarefreeMonicDivisors_of_squarefree_dvd (hEm.1.mul hCm.1).ne_zero hEm.1 hEsq (dvd_mul_right _ _)
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 := Finset.mem_filter.mp ht₁
      have h2 := Finset.mem_filter.mp ht₂
      obtain ⟨hr1, hp1⟩ := Finset.mem_sigma.mp h1.1
      obtain ⟨hr2, hp2⟩ := Finset.mem_sigma.mp h2.1
      have hDm1 := Slice.marks_monic (Finset.mem_product.mp (Finset.mem_filter.mp hr1).1).1
      have hEm1 := Slice.marks_monic (Finset.mem_product.mp (Finset.mem_filter.mp hr1).1).2
      have hAm1 := OddGoldbach.mem_monics.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1
      have hDm2 := Slice.marks_monic (Finset.mem_product.mp (Finset.mem_filter.mp hr2).1).1
      have hEm2 := Slice.marks_monic (Finset.mem_product.mp (Finset.mem_filter.mp hr2).1).2
      have hAm2 := OddGoldbach.mem_monics.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).1
      have hFm1 : t₁.1.1 * t₁.2.1 ∈ DswCubicOT.M K n :=
        ⟨hDm1.1.mul hAm1.1, by rw [hDm1.1.natDegree_mul hAm1.1, hDm1.2, hAm1.2]; omega⟩
      have hFm2 : t₂.1.1 * t₂.2.1 ∈ DswCubicOT.M K n :=
        ⟨hDm2.1.mul hAm2.1, by rw [hDm2.1.natDegree_mul hAm2.1, hDm2.2, hAm2.2]; omega⟩
      simp only [dite_eq_left hFm1, dite_eq_left hFm2] at heq
      have hF_eq : t₁.1.1 * t₁.2.1 = t₂.1.1 * t₂.2.1 := congrArg (fun z : (_ : DswCubicOT.M K n) × K[X] × K[X] => z.1.1) heq
      have hD_eq : t₁.1.1 = t₂.1.1 := congrArg (fun z : (_ : DswCubicOT.M K n) × K[X] × K[X] => z.2.1) heq
      have hE_eq : t₁.1.2 = t₂.1.2 := congrArg (fun z : (_ : DswCubicOT.M K n) × K[X] × K[X] => z.2.2) heq
      have hA_eq : t₁.2.1 = t₂.2.1 := mul_left_cancel₀ hDm1.1.ne_zero (hF_eq.trans (by rw [hD_eq]))
      have hG_eq : t₁.1.2 * t₁.2.2 = t₂.1.2 * t₂.2.2 := by
        rw [(Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2, mul_assoc, mul_assoc, hF_eq]
      have hC_eq : t₁.2.2 = t₂.2.2 := mul_left_cancel₀ hEm1.1.ne_zero (hG_eq.trans (by rw [hE_eq]))
      rcases t₁ with ⟨⟨D₁, E₁⟩, ⟨A₁, C₁⟩⟩
      rcases t₂ with ⟨⟨D₂, E₂⟩, ⟨A₂, C₂⟩⟩
      dsimp only at hD_eq hE_eq hA_eq hC_eq
      subst hD_eq; subst hE_eq; subst hA_eq; subst hC_eq; rfl
  have hTarget_le : (Target.card : ℝ) ≤ (2 ^ (n / (y + 1)) : ℝ) ^ 2 * (2 * (Fintype.card K : ℝ) ^ (n - y)) := by
    rw [Finset.card_sigma, Nat.cast_sum]
    have hpt : ∀ F ∈ SF_X ∪ SF_Y,
        (((squarefreeMonicDivisors F.1 ×ˢ squarefreeMonicDivisors (DswCubicOT.affine K slope h F.1)).card : ℕ) : ℝ) ≤
        (2 ^ (n / (y + 1)) : ℝ) ^ 2 := by
      intro F hF
      have hrough_both : (∀ P ∈ smallPrimes (F := K) y, ¬ P ∣ F.1) ∧
          (∀ P ∈ smallPrimes (F := K) y, ¬ P ∣ DswCubicOT.affine K slope h F.1) := by
        rcases Finset.mem_union.mp hF with h1 | h2
        · exact (Finset.mem_filter.mp h1).2.2
        · exact (Finset.mem_filter.mp h2).2.2
      have hGm := (DswCubicOT.affine_mem_M_iff K hh).mpr F.2
      have h1 := card_squarefreeMonicDivisors_le_of_rough F.2.1 F.2.2 hrough_both.1
      have h2 := card_squarefreeMonicDivisors_le_of_rough hGm.1 hGm.2 hrough_both.2
      rw [Finset.card_product, Nat.cast_mul, sq]
      exact mul_le_mul (by exact_mod_cast h1) (by exact_mod_cast h2) (Nat.cast_nonneg _) (by positivity)
    calc
      ∑ F ∈ SF_X ∪ SF_Y, _
        ≤ ∑ _F ∈ SF_X ∪ SF_Y, (2 ^ (n / (y + 1)) : ℝ) ^ 2 := Finset.sum_le_sum hpt
      _ = ((SF_X ∪ SF_Y).card : ℝ) * (2 ^ (n / (y + 1)) : ℝ) ^ 2 := by simp
      _ = (2 ^ (n / (y + 1)) : ℝ) ^ 2 * ((SF_X ∪ SF_Y).card : ℝ) := by ring
      _ ≤ (2 ^ (n / (y + 1)) : ℝ) ^ 2 * (2 * (Fintype.card K : ℝ) ^ (n - y)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hcard_u : ((SF_X ∪ SF_Y).card : ℝ) ≤ (SF_X.card : ℝ) + (SF_Y.card : ℝ) := by
            exact_mod_cast Finset.card_union_le SF_X SF_Y
          have hX_le : (SF_X.card : ℝ) ≤ (Fintype.card K : ℝ) ^ (n - y) := by
            refine (Nat.cast_le.mpr (Finset.card_le_card fun F hF =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2.1⟩)).trans
                (card_large_squareful_le hq3 n y)
          have hY_le : (SF_Y.card : ℝ) ≤ (Fintype.card K : ℝ) ^ (n - y) := by
            let e := DswCubicOT.affineMonicEquiv K hh
            have hle : SF_Y.card ≤ ((Finset.univ : Finset (DswCubicOT.M K n)).filter fun G =>
                ∃ P : K[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ^ 2 ∣ G.1).card := by
              refine Finset.card_le_card_of_injOn e (fun F hF =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2.1⟩)
                (fun _ _ _ _ h => e.injective h)
            exact (Nat.cast_le.mpr hle).trans (card_large_squareful_le hq3 n y)
          linarith
  exact (Nat.cast_le.mpr hBad_le).trans hTarget_le


end

end Conjectures.Goldbach.DswCubic.Prop33Bridge
