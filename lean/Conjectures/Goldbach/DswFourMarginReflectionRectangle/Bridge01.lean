import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Basic
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Engine
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure01
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Sieve
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.AnalyticCore
import Mathlib.Tactic

/-
Copyright (c) 2026 Changlong Du and Contributors. All rights reserved.
Released under the MIT License (Proposition 2.6 rectangle reduction,
squareful elimination, and 4-way prime-event expansion).
-/

open scoped BigOperators Classical Polynomial
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin OddTwin.AsymmetricRough
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open Conjectures.Goldbach.DswProp26Sieve Conjectures.Goldbach.DswProp26Analytic

namespace Conjectures.Goldbach.DswProp26Bridge

noncomputable section

variable {K : Type} [Field K] [Fintype K]

/-! ## Section 1: Exact Equivalence with the Target Statement Definitions -/

def dswV (K : Type) [Field K] [Fintype K] (d : ℕ) : Finset (Polynomial K) :=
  (Finset.univ : Finset (Fin d → K)).image
    (fun a => ∑ i : Fin d, Polynomial.C (a i) * (Polynomial.X : Polynomial K) ^ i.val)

def dswM (K : Type) [Field K] [Fintype K] (d : ℕ) : Finset (Polynomial K) :=
  (dswV K d).image (fun x => (Polynomial.X : Polynomial K) ^ d + x)

def dswUpto (K : Type) [Field K] [Fintype K] (d : ℕ) : Finset (Polynomial K) :=
  (Finset.range (d + 1)).biUnion (dswM K)

def dswRough (K : Type) [Field K] [Fintype K] (y : ℕ) (F : Polynomial K) : Prop :=
  Squarefree F ∧ ∀ P ∈ dswUpto K y, Irreducible P → ¬ P ∣ F

def dswMu (K : Type) [Field K] (F : Polynomial K) : ℂ :=
  (-1 : ℂ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card

def dswDensity (K : Type) [Field K] [Fintype K] (y : ℕ) (h : Polynomial K) : ℝ :=
  ∏ P ∈ (dswUpto K y).filter Irreducible,
    (1 - (if P ∣ h then 1 else 2 : ℝ) / (Fintype.card K : ℝ) ^ P.natDegree)

def dswZ (K : Type) [Field K] [Fintype K] (n : ℕ) (l r : ℝ) (F : Polynomial K) : ℂ :=
  ∑ D ∈ (dswUpto K n).filter (fun D => D ∣ F ∧ l * n ≤ (D.natDegree : ℝ) ∧ (D.natDegree : ℝ) ≤ r * n),
    (if 2 * D.natDegree = n then (1 / 2 : ℂ) else 1) * dswMu K (F / D)

theorem mem_dswV_iff {d : ℕ} {f : K[X]} : f ∈ dswV K d ↔ f ∈ OddTwin.V K d := by
  rw [dswV, mem_image, OddTwin.V, Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  constructor
  · rintro ⟨a, _, rfl⟩ m hm
    change (Polynomial.lcoeff K m) (∑ i : Fin d, C (a i) * (X : K[X]) ^ i.val) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    change (C (a i) * (X : K[X]) ^ i.val).coeff m = 0
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  · intro hdeg
    refine ⟨fun i => f.coeff i.val, mem_univ _, ?_⟩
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
        exact if_neg fun h => hne (Fin.ext h.symm)
      · intro h; exact absurd (mem_univ _) h
    · rw [hdeg m (by omega)]
      exact Finset.sum_eq_zero fun i _ => if_neg (by omega)

theorem mem_dswM_iff {d : ℕ} {f : K[X]} : f ∈ dswM K d ↔ f ∈ OddTwin.M K d := by
  rw [dswM, mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxV : x.degree < (d : WithBot ℕ) := Polynomial.mem_degreeLT.mp (mem_dswV_iff.mp hx)
    have hlt : x.degree < ((X : K[X]) ^ d).degree := by
      rwa [Polynomial.degree_X_pow]
    refine ⟨(Polynomial.monic_X_pow d).add_of_left hlt, ?_⟩
    have he := Polynomial.degree_add_eq_left_of_degree_lt hlt
    rw [Polynomial.degree_eq_natDegree ((Polynomial.monic_X_pow d).add_of_left hlt).ne_zero,
      Polynomial.degree_X_pow] at he
    exact WithBot.coe_injective he
  · rintro ⟨hfm, hfd⟩
    let x : K[X] := f - X ^ d
    have hxV : x ∈ OddTwin.V K d := by
      rw [OddTwin.V, Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
      by_cases hmd : m = d
      · subst hmd; rw [if_pos rfl, ← hfd, Polynomial.coeff_natDegree, hfm.leadingCoeff, sub_self]
      · rw [if_neg hmd, sub_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    exact ⟨x, mem_dswV_iff.mpr hxV, by dsimp only [x]; ring⟩

theorem mem_dswUpto_iff {d : ℕ} {f : K[X]} : f ∈ dswUpto K d ↔ f.Monic ∧ f.natDegree ≤ d := by
  simp only [dswUpto, mem_biUnion, mem_range, mem_dswM_iff]
  constructor
  · rintro ⟨k, hk, hfm, hfd⟩; exact ⟨hfm, by omega⟩
  · rintro ⟨hfm, hfd⟩; exact ⟨f.natDegree, by omega, hfm, rfl⟩

theorem dswUpto_filter_irred_eq_smallPrimes (y : ℕ) :
    (dswUpto K y).filter Irreducible = smallPrimes (F := K) y := by
  ext P
  simp only [mem_filter, mem_dswUpto_iff, mem_smallPrimes]
  tauto

theorem dswDensity_eq_smallPrimes (y : ℕ) (h : K[X]) :
    dswDensity K y h =
      ∏ P ∈ smallPrimes (F := K) y,
        (1 - (if P ∣ h then 1 else 2 : ℝ) / (Fintype.card K : ℝ) ^ P.natDegree) := by
  unfold dswDensity
  rw [dswUpto_filter_irred_eq_smallPrimes]

theorem dswRough_iff {y : ℕ} {f : K[X]} :
    dswRough K y f ↔ Squarefree f ∧ ∀ P ∈ smallPrimes (F := K) y, ¬ P ∣ f := by
  unfold dswRough
  constructor
  · rintro ⟨hsq, hno⟩
    exact ⟨hsq, fun P hP => hno P (mem_dswUpto_iff.mpr ⟨(mem_smallPrimes.mp hP).1, (mem_smallPrimes.mp hP).2.2⟩)
      (mem_smallPrimes.mp hP).2.1⟩
  · rintro ⟨hsq, hno⟩
    exact ⟨hsq, fun P hPu hPi => hno P (mem_smallPrimes.mpr
      ⟨(mem_dswUpto_iff.mp hPu).1, hPi, (mem_dswUpto_iff.mp hPu).2⟩)⟩

theorem dswMu_eq_moebius_of_squarefree {f : K[X]} (hsq : Squarefree f) :
    dswMu K f = (OddTwin.moebius K f : ℂ) := by
  unfold dswMu OddTwin.moebius
  rw [hsq.moebius_eq]
  have hcard : (UniqueFactorizationMonoid.normalizedFactors f).card =
      (UniqueFactorizationMonoid.factors f).card := by
    simp [UniqueFactorizationMonoid.normalizedFactors]
  rw [hcard]; push_cast; rfl

theorem affine_mem_M {n : ℕ} {a : K} {h : K[X]} (hh : h - C (1 - a) * X ^ n ∈ dswV K n)
    {F : K[X]} (hF : F ∈ OddTwin.M K n) :
    C a * F + h ∈ OddTwin.M K n := by
  have hF_sub : F - X ^ n ∈ OddTwin.V K n := by
    obtain ⟨x, hx, rfl⟩ := (mem_image.mp (mem_dswM_iff.mpr hF))
    simpa only [add_sub_cancel_left] using mem_dswV_iff.mp hx
  have hhV : h - C (1 - a) * X ^ n ∈ OddTwin.V K n := mem_dswV_iff.mp hh
  have hG_sub : (C a * F + h) - X ^ n ∈ OddTwin.V K n := by
    have heq : (C a * F + h) - X ^ n = a • (F - X ^ n) + (h - C (1 - a) * X ^ n) := by
      rw [Polynomial.smul_eq_C_mul, map_sub, map_one]; ring
    rw [heq]
    exact (OddTwin.V K n).add_mem ((OddTwin.V K n).smul_mem a hF_sub) hhV
  have hG_eq : C a * F + h = X ^ n + ((C a * F + h) - X ^ n) := by ring
  rw [hG_eq]
  exact mem_dswM_iff.mp (mem_image.mpr ⟨_, mem_dswV_iff.mpr hG_sub, rfl⟩)

theorem inv_affine_mem_M {n : ℕ} {a : K} (ha : a ≠ 0) {h : K[X]}
    (hh : h - C (1 - a) * X ^ n ∈ dswV K n) {G : K[X]} (hG : G ∈ OddTwin.M K n) :
    C a⁻¹ * (G - h) ∈ OddTwin.M K n := by
  have hG_sub : G - X ^ n ∈ OddTwin.V K n := by
    obtain ⟨x, hx, rfl⟩ := (mem_image.mp (mem_dswM_iff.mpr hG))
    simpa only [add_sub_cancel_left] using mem_dswV_iff.mp hx
  have hhV : h - C (1 - a) * X ^ n ∈ OddTwin.V K n := mem_dswV_iff.mp hh
  have hF_sub : C a⁻¹ * (G - h) - X ^ n ∈ OddTwin.V K n := by
    have heq : C a⁻¹ * (G - h) - X ^ n = a⁻¹ • ((G - X ^ n) - (h - C (1 - a) * X ^ n)) := by
      rw [Polynomial.smul_eq_C_mul, map_sub, map_one]
      have h1 : C a⁻¹ * C a = 1 := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]
      calc
        C a⁻¹ * (G - h) - X ^ n = C a⁻¹ * (G - h) - (C a⁻¹ * C a) * X ^ n := by rw [h1, one_mul]
        _ = C a⁻¹ * (G - X ^ n - (h - (1 - C a) * X ^ n)) := by ring
    rw [heq]
    exact (OddTwin.V K n).smul_mem a⁻¹ ((OddTwin.V K n).sub_mem hG_sub hhV)
  have hF_eq : C a⁻¹ * (G - h) = X ^ n + (C a⁻¹ * (G - h) - X ^ n) := by ring
  rw [hF_eq]
  exact mem_dswM_iff.mp (mem_image.mpr ⟨_, mem_dswV_iff.mpr hF_sub, rfl⟩)

theorem sub_h_ne_zero_and_deg {n : ℕ} {a : K} (ha : a ≠ 0) {h : K[X]}
    (hh : h - C (1 - a) * X ^ n ∈ dswV K n) {G : K[X]} (hG : G ∈ OddTwin.M K n) :
    G - h ≠ 0 ∧ (G - h).natDegree = n := by
  have hFm := inv_affine_mem_M ha hh hG
  have heq : G - h = C a * (C a⁻¹ * (G - h)) := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
  rw [heq]
  refine ⟨mul_ne_zero (Polynomial.C_ne_zero.mpr ha) hFm.1.ne_zero, ?_⟩
  rw [Polynomial.natDegree_C_mul ha, hFm.2]

theorem dswRough_C_mul_iff {y : ℕ} {a : K} (ha : a ≠ 0) (f : K[X]) :
    dswRough K y (C a * f) ↔ dswRough K y f := by
  have hu : IsUnit (C a : K[X]) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)
  have hassoc : Associated f (C a * f) := ⟨hu.unit, by rw [IsUnit.unit_spec, mul_comm]⟩
  simp only [dswRough_iff]
  constructor
  · rintro ⟨hsq, hno⟩
    exact ⟨hassoc.squarefree_iff.mpr hsq, fun P hP hd => hno P hP (hd.trans (dvd_mul_left f _))⟩
  · rintro ⟨hsq, hno⟩
    exact ⟨hassoc.squarefree_iff.mp hsq, fun P hP hd => hno P hP (hassoc.dvd_iff_dvd_right.mpr hd)⟩

/-! ## Section 2: Fixed-Degree `(d₁, d₂)` Rewrite and Squareful Drop -/

/-- For fixed `n, y, u, U, v, W, a, h`, decompose the target sum over `(d₁, d₂)` and biject
each slice `(F, D, E)` to `(A₀ ∈ M K (n - d₁), J ∈ M K d₂, C ∈ M K (n - d₂))` with `A₀ ∣ J * C - h`. -/
theorem target_sum_eq_deg_slices {n y : ℕ} {u U v W : ℝ}
    {a : K} (ha : a ≠ 0) {h : K[X]} (hh : h - C (1 - a) * X ^ n ∈ dswV K n) :
    (∑ F ∈ dswM K n,
        let G := C a * F + h
        if dswRough K y (F * G) then dswZ K n v W F * dswZ K n u U G else 0) =
      ∑ d₁ ∈ (Finset.range (n + 1)).filter (fun d : ℕ => v * n ≤ (d : ℝ) ∧ (d : ℝ) ≤ W * n),
        ∑ d₂ ∈ (Finset.range (n + 1)).filter (fun d : ℕ => u * n ≤ (d : ℝ) ∧ (d : ℝ) ≤ U * n),
          ((if 2 * d₁ = n then (1 / 2 : ℂ) else 1) * (if 2 * d₂ = n then (1 / 2 : ℂ) else 1)) *
            ∑ A₀ : OddTwin.M K (n - d₁), ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K (n - d₂),
              if A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val)) then
                (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)
              else 0 := by
  let D1 := (Finset.range (n + 1)).filter (fun d : ℕ => v * n ≤ (d : ℝ) ∧ (d : ℝ) ≤ W * n)
  let D2 := (Finset.range (n + 1)).filter (fun d : ℕ => u * n ≤ (d : ℝ) ∧ (d : ℝ) ≤ U * n)
  have hZ_split : ∀ (l r : ℝ) (F : K[X]), F ∈ OddTwin.M K n → Squarefree F →
      dswZ K n l r F =
        ∑ d ∈ (Finset.range (n + 1)).filter (fun d : ℕ => l * n ≤ (d : ℝ) ∧ (d : ℝ) ≤ r * n),
          (if 2 * d = n then (1 / 2 : ℂ) else 1) *
            ∑ D : OddTwin.M K d, if D.val ∣ F then (OddTwin.moebius K (F / D.val) : ℂ) else 0 := by
    intro l r F hFm hFsq
    unfold dswZ
    let S := (dswUpto K n).filter (fun D => D ∣ F ∧ l * n ≤ (D.natDegree : ℝ) ∧ (D.natDegree : ℝ) ≤ r * n)
    have hmap : ∀ D ∈ S, D.natDegree ∈ (Finset.range (n + 1)).filter (fun d : ℕ => l * n ≤ (d : ℝ) ∧ (d : ℝ) ≤ r * n) := by
      intro D hD
      obtain ⟨hDu, _, hl, hr⟩ := mem_filter.mp hD
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_dswUpto_iff.mp hDu).2), hl, hr⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mul_sum]
    have hfilt : S.filter (fun D => D.natDegree = d) =
        ((Finset.univ : Finset (OddTwin.M K d)).filter (fun D => D.val ∣ F)).image Subtype.val := by
      ext D
      simp only [S, mem_filter, mem_dswUpto_iff, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨⟨⟨hDm, _⟩, hDF, _, _⟩, hDd⟩
        exact ⟨⟨D, hDm, hDd⟩, hDF, rfl⟩
      · rintro ⟨⟨D, hDm, hDd⟩, hDF, rfl⟩
        obtain ⟨hdn, hl, hr⟩ := mem_filter.mp hd
        have hd_le : d ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hdn)
        exact ⟨⟨⟨hDm, hDd ▸ hd_le⟩, hDF, by rw [hDd]; exact hl, by rw [hDd]; exact hr⟩, hDd⟩
    rw [hfilt, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun D _ => ?_
    by_cases hDF : D.val ∣ F
    · have hqsq : Squarefree (F / D.val) := hFsq.squarefree_of_dvd
        ⟨D.val, by rw [mul_comm]; exact (EuclideanDomain.mul_div_cancel' D.2.1.ne_zero hDF).symm⟩
      simp only [if_pos hDF, D.2.2, dswMu_eq_moebius_of_squarefree hqsq]
    · simp only [if_neg hDF, mul_zero]
  -- Expand LHS using `hZ_split` on `F` and `G = C a * F + h`, then swap `(d₁, d₂)` outside!
  have hLHS :
      (∑ F ∈ dswM K n,
          let G := C a * F + h
          if dswRough K y (F * G) then dswZ K n v W F * dswZ K n u U G else 0) =
        ∑ d₁ ∈ D1, ∑ d₂ ∈ D2,
          ((if 2 * d₁ = n then (1 / 2 : ℂ) else 1) * (if 2 * d₂ = n then (1 / 2 : ℂ) else 1)) *
            ∑ F : OddTwin.M K n,
              if dswRough K y (F.val * (C a * F.val + h)) then
                (∑ D : OddTwin.M K d₁, if D.val ∣ F.val then (OddTwin.moebius K (F.val / D.val) : ℂ) else 0) *
                (∑ J : OddTwin.M K d₂, if J.val ∣ C a * F.val + h then
                  (OddTwin.moebius K ((C a * F.val + h) / J.val) : ℂ) else 0)
              else 0 := by
    have hM_bij : (∑ F ∈ dswM K n,
        if dswRough K y (F * (C a * F + h)) then dswZ K n v W F * dswZ K n u U (C a * F + h) else 0) =
        ∑ F : OddTwin.M K n,
          if dswRough K y (F.val * (C a * F.val + h)) then
            dswZ K n v W F.val * dswZ K n u U (C a * F.val + h) else 0 := by
      refine Finset.sum_bij (fun F hF => ⟨F, mem_dswM_iff.mp hF⟩)
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun F _ => ⟨F.val, mem_dswM_iff.mpr F.2, Subtype.ext rfl⟩) fun _ _ => rfl
    change (∑ F ∈ dswM K n,
        if dswRough K y (F * (C a * F + h)) then dswZ K n v W F * dswZ K n u U (C a * F + h) else 0) = _
    rw [hM_bij]
    have hF_exp : ∀ F : OddTwin.M K n,
        (if dswRough K y (F.val * (C a * F.val + h)) then
          dswZ K n v W F.val * dswZ K n u U (C a * F.val + h) else 0) =
          ∑ d₁ ∈ D1, ∑ d₂ ∈ D2,
            ((if 2 * d₁ = n then (1 / 2 : ℂ) else 1) * (if 2 * d₂ = n then (1 / 2 : ℂ) else 1)) *
              if dswRough K y (F.val * (C a * F.val + h)) then
                (∑ D : OddTwin.M K d₁, if D.val ∣ F.val then (OddTwin.moebius K (F.val / D.val) : ℂ) else 0) *
                (∑ J : OddTwin.M K d₂, if J.val ∣ C a * F.val + h then
                  (OddTwin.moebius K ((C a * F.val + h) / J.val) : ℂ) else 0)
              else 0 := fun F => by
      by_cases hr : dswRough K y (F.val * (C a * F.val + h))
      · rw [if_pos hr]
        have hFsq : Squarefree F.val := hr.1.squarefree_of_dvd (dvd_mul_right _ _)
        have hGsq : Squarefree (C a * F.val + h) := hr.1.squarefree_of_dvd (dvd_mul_left _ _)
        have hGm : C a * F.val + h ∈ OddTwin.M K n := affine_mem_M hh F.2
        rw [hZ_split v W F.val F.2 hFsq, hZ_split u U (C a * F.val + h) hGm hGsq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d₂ _ => by rw [if_pos hr]; ring
      · rw [if_neg hr]
        exact (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [if_neg hr, mul_zero]).symm
    rw [Finset.sum_congr rfl fun F _ => hF_exp F, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => (Finset.mul_sum ..).symm
  rw [hLHS]
  refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
  congr 1
  have hd₁n : d₁ ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hd₁).1)
  have hd₂n : d₂ ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hd₂).1)
  -- Biject `{(F, D, J) : D ∣ F ∧ J ∣ G ∧ rough y (F * G)}` with `{(A₀, J, C) : A₀ ∣ J * C - h ∧ rough y ((J*C - h)*(J*C))}`!
  let S_L := ((Finset.univ : Finset (OddTwin.M K n × OddTwin.M K d₁ × OddTwin.M K d₂))).filter
    fun t => t.2.1.val ∣ t.1.val ∧ t.2.2.val ∣ C a * t.1.val + h ∧ dswRough K y (t.1.val * (C a * t.1.val + h))
  let S_R := ((Finset.univ : Finset (OddTwin.M K (n - d₁) × OddTwin.M K d₂ × OddTwin.M K (n - d₂)))).filter
    fun t => t.1.val ∣ t.2.1.val * t.2.2.val - h ∧
      dswRough K y ((t.2.1.val * t.2.2.val - h) * (t.2.1.val * t.2.2.val))
  have hL_eq :
      (∑ F : OddTwin.M K n,
          if dswRough K y (F.val * (C a * F.val + h)) then
            (∑ D : OddTwin.M K d₁, if D.val ∣ F.val then (OddTwin.moebius K (F.val / D.val) : ℂ) else 0) *
            (∑ J : OddTwin.M K d₂, if J.val ∣ C a * F.val + h then
              (OddTwin.moebius K ((C a * F.val + h) / J.val) : ℂ) else 0)
          else 0) =
        ∑ t ∈ S_L, (OddTwin.moebius K (t.1.val / t.2.1.val) : ℂ) *
          (OddTwin.moebius K ((C a * t.1.val + h) / t.2.2.val) : ℂ) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [Fintype.sum_prod_type]
    by_cases hr : dswRough K y (F.val * (C a * F.val + h))
    · rw [if_pos hr, Finset.sum_mul]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => by by_cases h1 : D.val ∣ F.val <;> by_cases h2 : J.val ∣ C a * F.val + h <;> simp [hr, h1, h2]
    · rw [if_neg hr]
      exact (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hr]).symm
  have hR_eq :
      (∑ A₀ : OddTwin.M K (n - d₁), ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K (n - d₂),
          if A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val)) then
            (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)
          else 0) =
        ∑ t ∈ S_R, (OddTwin.moebius K t.1.val : ℂ) * (OddTwin.moebius K t.2.2.val : ℂ) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
  rw [hL_eq, hR_eq]
  refine Finset.sum_bij
    (fun t ht =>
      have hDF : t.2.1.val ∣ t.1.val := (mem_filter.mp ht).2.1
      have hJG : t.2.2.val ∣ C a * t.1.val + h := (mem_filter.mp ht).2.2.1
      have hGm : C a * t.1.val + h ∈ OddTwin.M K n := affine_mem_M hh t.1.2
      (⟨t.1.val / t.2.1.val,
        by
          have hmul := EuclideanDomain.mul_div_cancel' t.2.1.2.1.ne_zero hDF
          have hlc : (t.2.1.val * (t.1.val / t.2.1.val)).leadingCoeff = 1 := by rw [hmul]; exact t.1.2.1.leadingCoeff
          rw [Polynomial.leadingCoeff_mul, t.2.1.2.1.leadingCoeff, one_mul] at hlc; exact hlc,
        by
          have hmul := EuclideanDomain.mul_div_cancel' t.2.1.2.1.ne_zero hDF
          have hne : t.1.val / t.2.1.val ≠ 0 := fun hz => t.1.2.1.ne_zero (by rw [← hmul, hz, mul_zero])
          have hd := congrArg natDegree hmul
          rw [natDegree_mul t.2.1.2.1.ne_zero hne, t.1.2.2, t.2.1.2.2] at hd; omega⟩,
       t.2.2,
       ⟨(C a * t.1.val + h) / t.2.2.val,
        by
          have hmul := EuclideanDomain.mul_div_cancel' t.2.2.2.1.ne_zero hJG
          have hlc : (t.2.2.val * ((C a * t.1.val + h) / t.2.2.val)).leadingCoeff = 1 := by rw [hmul]; exact hGm.1.leadingCoeff
          rw [Polynomial.leadingCoeff_mul, t.2.2.2.1.leadingCoeff, one_mul] at hlc; exact hlc,
        by
          have hmul := EuclideanDomain.mul_div_cancel' t.2.2.2.1.ne_zero hJG
          have hne : (C a * t.1.val + h) / t.2.2.val ≠ 0 := fun hz => hGm.1.ne_zero (by rw [← hmul, hz, mul_zero])
          have hd := congrArg natDegree hmul
          rw [natDegree_mul t.2.2.2.1.ne_zero hne, hGm.2, t.2.2.2.2] at hd; omega⟩))
    ?_ ?_ ?_ ?_
  · intro ⟨F, D, J⟩ ht
    obtain ⟨_, hDF, hJG, hrough⟩ := mem_filter.mp ht
    have hJC : J.val * ((C a * F.val + h) / J.val) = C a * F.val + h :=
      EuclideanDomain.mul_div_cancel' J.2.1.ne_zero hJG
    have hFmul : D.val * (F.val / D.val) = F.val := EuclideanDomain.mul_div_cancel' D.2.1.ne_zero hDF
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · change F.val / D.val ∣ J.val * ((C a * F.val + h) / J.val) - h
      rw [hJC, add_sub_cancel_right]
      exact ⟨C a * D.val, by calc C a * F.val = C a * (D.val * (F.val / D.val)) := by rw [hFmul]
        _ = (F.val / D.val) * (C a * D.val) := by ring⟩
    · change dswRough K y ((J.val * ((C a * F.val + h) / J.val) - h) * (J.val * ((C a * F.val + h) / J.val)))
      rw [hJC, add_sub_cancel_right, show C a * F.val * (C a * F.val + h) = C a * (F.val * (C a * F.val + h)) by ring]
      exact (dswRough_C_mul_iff ha _).mpr hrough
  · intro ⟨F₁, D₁, J₁⟩ h₁ ⟨F₂, D₂, J₂⟩ h₂ heq
    have hJ : J₁ = J₂ := congrArg (fun p => p.2.1) heq
    subst hJ
    have hC : (C a * F₁.val + h) / J₁.val = (C a * F₂.val + h) / J₁.val := congrArg (fun p => p.2.2.val) heq
    have hA : F₁.val / D₁.val = F₂.val / D₂.val := congrArg (fun p => p.1.val) heq
    have hG1 := EuclideanDomain.mul_div_cancel' J₁.2.1.ne_zero (mem_filter.mp h₁).2.2.1
    have hG2 := EuclideanDomain.mul_div_cancel' J₁.2.1.ne_zero (mem_filter.mp h₂).2.2.1
    have hGeq : C a * F₁.val + h = C a * F₂.val + h := by rw [← hG1, ← hG2, hC]
    have hFeq : F₁.val = F₂.val := mul_left_cancel₀ (Polynomial.C_ne_zero.mpr ha) (by linear_combination hGeq)
    have hF1 := EuclideanDomain.mul_div_cancel' D₁.2.1.ne_zero (mem_filter.mp h₁).2.1
    have hF2 := EuclideanDomain.mul_div_cancel' D₂.2.1.ne_zero (mem_filter.mp h₂).2.1
    have hA_ne : F₁.val / D₁.val ≠ 0 := fun hz => F₁.2.1.ne_zero (by rw [← hF1, hz, mul_zero])
    have hDeq : D₁.val = D₂.val := mul_right_cancel₀ hA_ne (by rw [hF1, hA, hF2, hFeq])
    exact Prod.ext (Subtype.ext hFeq) (Prod.ext (Subtype.ext hDeq) rfl)
  · intro ⟨A₀, J, C₀⟩ ht
    obtain ⟨_, hA_dvd, hrough⟩ := mem_filter.mp ht
    have hJCm : J.val * C₀.val ∈ OddTwin.M K n :=
      ⟨J.2.1.mul C₀.2.1, by rw [J.2.1.natDegree_mul C₀.2.1, J.2.2, C₀.2.2]; omega⟩
    let F : OddTwin.M K n := ⟨C a⁻¹ * (J.val * C₀.val - h), inv_affine_mem_M ha hh hJCm⟩
    have hAF : A₀.val ∣ F.val := dvd_mul_of_dvd_right hA_dvd _
    have hF_mul := EuclideanDomain.mul_div_cancel' A₀.2.1.ne_zero hAF
    let D : OddTwin.M K d₁ := ⟨F.val / A₀.val,
      by
        have hlc : (A₀.val * (F.val / A₀.val)).leadingCoeff = 1 := by rw [hF_mul]; exact F.2.1.leadingCoeff
        rw [Polynomial.leadingCoeff_mul, A₀.2.1.leadingCoeff, one_mul] at hlc; exact hlc,
      by
        have hne : F.val / A₀.val ≠ 0 := fun hz => F.2.1.ne_zero (by rw [← hF_mul, hz, mul_zero])
        have hd := congrArg natDegree hF_mul
        rw [natDegree_mul A₀.2.1.ne_zero hne, F.2.2, A₀.2.2] at hd; omega⟩
    have hG_eq : C a * F.val + h = J.val * C₀.val := by
      dsimp only [F]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul, sub_add_cancel]
    have hDF : D.val ∣ F.val := ⟨A₀.val, by rw [mul_comm]; exact hF_mul.symm⟩
    have hJG : J.val ∣ C a * F.val + h := by rw [hG_eq]; exact dvd_mul_right J.val C₀.val
    have hFr : dswRough K y (F.val * (C a * F.val + h)) := by
      rw [hG_eq]
      dsimp only [F]
      rw [mul_assoc]
      exact (dswRough_C_mul_iff (inv_ne_zero ha) _).mpr hrough
    refine ⟨(F, D, J), mem_filter.mpr ⟨mem_univ _, hDF, hJG, hFr⟩, ?_⟩
    have hA_eq : F.val / D.val = A₀.val := mul_left_cancel₀ D.2.1.ne_zero (by
      rw [EuclideanDomain.mul_div_cancel' D.2.1.ne_zero hDF, mul_comm]; exact hF_mul.symm)
    have hC_eq : (C a * F.val + h) / J.val = C₀.val := mul_left_cancel₀ J.2.1.ne_zero (by
      rw [EuclideanDomain.mul_div_cancel' J.2.1.ne_zero hJG, hG_eq])
    exact Prod.ext (Subtype.ext hA_eq) (Prod.ext rfl (Subtype.ext hC_eq))
  · intro _ _; rfl

/-! ## Section 3: Small-Prime Avoidance and Squareful Error Drop -/

def smallAvoid (K : Type) [Field K] [Fintype K] (y : ℕ) (f : K[X]) : Prop :=
  ∀ P ∈ smallPrimes (F := K) y, ¬ P ∣ f

def badAt {d₂ c₀ : ℕ} (h : K[X]) (p : OddTwin.M K d₂ × OddTwin.M K c₀) (P : K[X]) : Prop :=
  P ∣ p.2.val ∨ P ∣ p.1.val ∨ (¬ P ∣ h ∧ P ∣ p.1.val * p.2.val - h)

def A0Good (K : Type) [Field K] [Fintype K] (R₀ y : ℕ) (h : K[X]) : Finset (OddTwin.M K R₀) :=
  (Finset.univ : Finset (OddTwin.M K R₀)).filter fun A₀ =>
    Squarefree A₀.val ∧ smallAvoid K y A₀.val ∧ IsCoprime A₀.val h

set_option maxHeartbeats 1200000 in
/-- Replacing `dswRough y ((J*C - h)*(J*C))` by `A₀ ∈ A0Good ∧ ∀ P ∈ smallPrimes y, ¬ badAt h (J, C) P`
incurs an error bounded by `(n + 4) * Cdiv^2 * q^(n - y + 2 ε₁ n)`. -/
theorem drop_squareful_error {n y d₁ d₂ : ℕ} (hd₁ : d₁ ≤ n) (hd₂ : d₂ ≤ n)
    {a : K} (ha : a ≠ 0) {h : K[X]} (hh_ne : h ≠ 0) (hh : h - C (1 - a) * X ^ n ∈ dswV K n)
    {Cdiv ε₁ : ℝ} (hCdiv : 1 ≤ Cdiv) (hε₁ : 0 ≤ ε₁)
    (hdiv : ∀ f : K[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card K : ℝ) ^ (ε₁ * (f.natDegree : ℝ))) :
    let R₀ := n - d₁
    let c₀ := n - d₂
    ‖(∑ A₀ : OddTwin.M K R₀, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
        if A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val)) then
          (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)
        else 0) -
      (∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
        if A₀.val ∣ J.val * C.val - h ∧ (∀ P ∈ smallPrimes (F := K) y, ¬ badAt h (J, C) P) then
          (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)
        else 0)‖ ≤
      ((n : ℝ) + 4) * Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ)) *
        (Fintype.card K : ℝ) ^ (n - y) := by
  dsimp only
  let R₀ := n - d₁
  let c₀ := n - d₂
  have hq_ge1 : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hq_pos : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  -- First note: for every `(A₀, J, C)`, the left predicate IMPLIES the right predicate, and the difference
  -- is supported on triples where `A₀ ∣ J*C - h`, `smallAvoid y ((J*C-h)*(J*C))`, and `¬ Squarefree ((J*C-h)*(J*C))`!
  have himp : ∀ (A₀ : OddTwin.M K R₀) (J : OddTwin.M K d₂) (C : OddTwin.M K c₀),
      A₀.val ∣ J.val * C.val - h → dswRough K y ((J.val * C.val - h) * (J.val * C.val)) →
        A₀ ∈ A0Good K R₀ y h ∧ ∀ P ∈ smallPrimes (F := K) y, ¬ badAt h (J, C) P := by
    intro A₀ J C hAdvd hrough
    obtain ⟨hsq, hno⟩ := dswRough_iff.mp hrough
    have hA_dvd_prod : A₀.val ∣ (J.val * C.val - h) * (J.val * C.val) := hAdvd.trans (dvd_mul_right _ _)
    refine ⟨mem_filter.mpr ⟨mem_univ _, hsq.squarefree_of_dvd hA_dvd_prod,
      fun P hP hPA => hno P hP (hPA.trans hA_dvd_prod), ?_⟩, ?_⟩
    · by_contra hnc
      have hg_nu : ¬ IsUnit (EuclideanDomain.gcd A₀.val h) := by
        rintro ⟨u, hu⟩
        apply hnc
        refine ⟨EuclideanDomain.gcdA A₀.val h * (u⁻¹ : K[X]ˣ), EuclideanDomain.gcdB A₀.val h * (u⁻¹ : K[X]ˣ), ?_⟩
        calc
          EuclideanDomain.gcdA A₀.val h * ↑u⁻¹ * A₀.val + EuclideanDomain.gcdB A₀.val h * ↑u⁻¹ * h
            = (A₀.val * EuclideanDomain.gcdA A₀.val h + h * EuclideanDomain.gcdB A₀.val h) * ↑u⁻¹ := by ring
          _ = EuclideanDomain.gcd A₀.val h * ↑u⁻¹ := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
          _ = ↑u * ↑u⁻¹ := by rw [hu]
          _ = 1 := u.mul_inv
      have hg_ne : EuclideanDomain.gcd A₀.val h ≠ 0 := fun h0 =>
        A₀.2.1.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left A₀.val h))
      obtain ⟨P, hPi, hPg⟩ := WfDvdMonoid.exists_irreducible_factor hg_nu hg_ne
      have hPA : P ∣ A₀.val := hPg.trans (EuclideanDomain.gcd_dvd_left A₀.val h)
      have hPh : P ∣ h := hPg.trans (EuclideanDomain.gcd_dvd_right A₀.val h)
      have hP_sub : P ∣ J.val * C.val - h := hPA.trans hAdvd
      have hP_JC : P ∣ J.val * C.val := by
        have : J.val * C.val = (J.val * C.val - h) + h := by ring
        rw [this]; exact dvd_add hP_sub hPh
      have hP2 : P * P ∣ (J.val * C.val - h) * (J.val * C.val) := mul_dvd_mul hP_sub hP_JC
      exact hPi.not_isUnit (hsq P hP2)
    · intro P hP hbad
      rcases hbad with hPC | hPJ | ⟨_, hPsub⟩
      · exact hno P hP (hPC.trans ((dvd_mul_left C.val J.val).trans (dvd_mul_left _ _)))
      · exact hno P hP (hPJ.trans ((dvd_mul_right J.val C.val).trans (dvd_mul_left _ _)))
      · exact hno P hP (hPsub.trans (dvd_mul_right _ _))
  have hsmall_of_nobad : ∀ (J : OddTwin.M K d₂) (C : OddTwin.M K c₀),
      (∀ P ∈ smallPrimes (F := K) y, ¬ badAt h (J, C) P) →
        smallAvoid K y ((J.val * C.val - h) * (J.val * C.val)) := by
    intro J C hno P hP hdvd
    have hPp := UniqueFactorizationMonoid.irreducible_iff_prime.mp (mem_smallPrimes.mp hP).2.1
    rcases hPp.dvd_or_dvd hdvd with hsub | hJC
    · by_cases hPh : P ∣ h
      · have hPJC : P ∣ J.val * C.val := by
          have : J.val * C.val = (J.val * C.val - h) + h := by ring
          rw [this]; exact dvd_add hsub hPh
        rcases hPp.dvd_or_dvd hPJC with hPJ | hPC
        · exact hno P hP (Or.inr (Or.inl hPJ))
        · exact hno P hP (Or.inl hPC)
      · exact hno P hP (Or.inr (Or.inr ⟨hPh, hsub⟩))
    · rcases hPp.dvd_or_dvd hJC with hPJ | hPC
      · exact hno P hP (Or.inr (Or.inl hPJ))
      · exact hno P hP (Or.inl hPC)
  -- Express difference as sum over `BadSet` of `(A₀, J, C)` with `A₀ ∣ J*C - h`, `smallAvoid y ((J*C - h)*(J*C))`,
  -- and `¬ Squarefree ((J*C - h)*(J*C))`.
  let BadTriples := (Finset.univ : Finset (OddTwin.M K R₀ × OddTwin.M K d₂ × OddTwin.M K c₀)).filter fun t =>
    t.1.val ∣ t.2.1.val * t.2.2.val - h ∧
    smallAvoid K y ((t.2.1.val * t.2.2.val - h) * (t.2.1.val * t.2.2.val)) ∧
    ¬ Squarefree ((t.2.1.val * t.2.2.val - h) * (t.2.1.val * t.2.2.val))
  have hdiff_le :
      ‖(∑ A₀ : OddTwin.M K R₀, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
          if A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val)) then
            (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)
          else 0) -
        (∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
          if A₀.val ∣ J.val * C.val - h ∧ (∀ P ∈ smallPrimes (F := K) y, ¬ badAt h (J, C) P) then
            (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)
          else 0)‖ ≤ (BadTriples.card : ℝ) := by
    have hA0_sum : (∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
          if A₀.val ∣ J.val * C.val - h ∧ (∀ P ∈ smallPrimes (F := K) y, ¬ badAt h (J, C) P) then
            (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)
          else 0) =
        ∑ A₀ : OddTwin.M K R₀,
          if Squarefree A₀.val ∧ smallAvoid K y A₀.val ∧ IsCoprime A₀.val h then
            ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
              if A₀.val ∣ J.val * C.val - h ∧ (∀ P ∈ smallPrimes (F := K) y, ¬ badAt h (J, C) P) then
                (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)
              else 0
          else 0 := by
      unfold A0Good; rw [Finset.sum_filter]
    rw [hA0_sum, ← Finset.sum_sub_distrib]
    have hcard_eq : (∑ A₀ : OddTwin.M K R₀, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
        if (A₀, J, C) ∈ BadTriples then (1 : ℝ) else 0) = (BadTriples.card : ℝ) := by
      have hrw : (∑ t : OddTwin.M K R₀ × OddTwin.M K d₂ × OddTwin.M K c₀, if t ∈ BadTriples then (1 : ℝ) else 0) =
          (BadTriples.card : ℝ) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [← hrw, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun A₀ _ => ?_)).trans_eq hcard_eq
    have hsub_in :
        (∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
            if A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val)) then
              (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ) else 0) -
          (if Squarefree A₀.val ∧ smallAvoid K y A₀.val ∧ IsCoprime A₀.val h then
            ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
              if A₀.val ∣ J.val * C.val - h ∧ (∀ P ∈ smallPrimes (F := K) y, ¬ badAt h (J, C) P) then
                (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ) else 0 else 0) =
          ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
            ((if A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val)) then
                (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ) else 0) -
              (if A₀ ∈ A0Good K R₀ y h ∧ A₀.val ∣ J.val * C.val - h ∧ (∀ P ∈ smallPrimes (F := K) y, ¬ badAt h (J, C) P) then
                (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ) else 0)) := by
      simp_rw [Finset.sum_sub_distrib]
      congr 1
      by_cases hAg : Squarefree A₀.val ∧ smallAvoid K y A₀.val ∧ IsCoprime A₀.val h
      · have hAm : A₀ ∈ A0Good K R₀ y h := mem_filter.mpr ⟨mem_univ _, hAg⟩
        rw [if_pos hAg]
        refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun C _ => by simp [hAm]
      · have hAm : A₀ ∉ A0Good K R₀ y h := fun h => hAg (mem_filter.mp h).2
        rw [if_neg hAg]
        exact (Finset.sum_eq_zero fun J _ => Finset.sum_eq_zero fun C _ => by simp [hAm]).symm
    rw [hsub_in]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun C _ => ?_))
    by_cases h1 : A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val))
    · have h2 := himp A₀ J C h1.1 h1.2
      rw [if_pos h1, if_pos ⟨h2.1, h1.1, h2.2⟩, sub_self, norm_zero]
      split_ifs <;> norm_num
    · rw [if_neg h1, zero_sub, norm_neg]
      by_cases h2 : A₀ ∈ A0Good K R₀ y h ∧ A₀.val ∣ J.val * C.val - h ∧ (∀ P ∈ smallPrimes (F := K) y, ¬ badAt h (J, C) P)
      · rw [if_pos h2]
        have hsm := hsmall_of_nobad J C h2.2.2
        have hnsq : ¬ Squarefree ((J.val * C.val - h) * (J.val * C.val)) := fun hsq =>
          h1 ⟨h2.2.1, dswRough_iff.mpr ⟨hsq, hsm⟩⟩
        have hmem : (A₀, J, C) ∈ BadTriples := mem_filter.mpr ⟨mem_univ _, h2.2.1, hsm, hnsq⟩
        rw [if_pos hmem, norm_mul]
        have hmuA : ‖(OddTwin.moebius K A₀.val : ℂ)‖ ≤ 1 := by
          by_cases hsq : Squarefree A₀.val
          · unfold OddTwin.moebius; rw [hsq.moebius_eq]; simp
          · simp [hsq, OddTwin.moebius, UniqueFactorizationMonoid.moebius]
        have hmuC : ‖(OddTwin.moebius K C.val : ℂ)‖ ≤ 1 := by
          by_cases hsq : Squarefree C.val
          · unfold OddTwin.moebius; rw [hsq.moebius_eq]; simp
          · simp [hsq, OddTwin.moebius, UniqueFactorizationMonoid.moebius]
        exact (mul_le_mul hmuA hmuC (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
      · rw [if_neg h2, norm_zero]; split_ifs <;> norm_num
  -- Bound `BadTriples.card` by fiberwise projection `t ↦ G := t.2.1.val * t.2.2.val ∈ OddTwin.M K n`!
  let BadG : Finset (OddTwin.M K n) := (Finset.univ : Finset (OddTwin.M K n)).filter fun G =>
    smallAvoid K y ((G.val - h) * G.val) ∧ ¬ Squarefree ((G.val - h) * G.val)
  -- Each fiber over `G ∈ BadG` has `≤ τ(G - h) * τ(G) ≤ Cdiv^2 * q^(2 ε₁ n)` triples `(A₀, J, C)`!
  have hfiber : ∀ G ∈ BadG,
      ((BadTriples.filter (fun t => t.2.1.val * t.2.2.val = G.val)).card : ℝ) ≤
        Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ)) := by
    intro G _
    obtain ⟨hGsub_ne, hGsub_deg⟩ := sub_h_ne_zero_and_deg ha hh G.2
    let S := BadTriples.filter (fun t => t.2.1.val * t.2.2.val = G.val)
    let T := monicDivisors (G.val - h) ×ˢ monicDivisors G.val
    have hmaps : Set.MapsTo (fun t : OddTwin.M K R₀ × OddTwin.M K d₂ × OddTwin.M K c₀ => (t.1.val, t.2.1.val))
        (S : Set _) (T : Set _) := by
      intro t ht
      obtain ⟨hbt, hJC⟩ := mem_filter.mp ht
      have hAdvd : t.1.val ∣ G.val - h := hJC ▸ (mem_filter.mp hbt).2.1
      have hJdvd : t.2.1.val ∣ G.val := hJC ▸ dvd_mul_right t.2.1.val t.2.2.val
      exact mem_product.mpr ⟨(mem_monicDivisors_iff hGsub_ne).mpr ⟨t.1.2.1, hAdvd⟩,
        (mem_monicDivisors_iff G.2.1.ne_zero).mpr ⟨t.2.1.2.1, hJdvd⟩⟩
    have hinj : Set.InjOn (fun t : OddTwin.M K R₀ × OddTwin.M K d₂ × OddTwin.M K c₀ => (t.1.val, t.2.1.val))
        (S : Set _) := by
      intro t₁ h₁ t₂ h₂ heq
      have hA : t₁.1 = t₂.1 := Subtype.ext (congrArg Prod.fst heq)
      have hJ : t₁.2.1 = t₂.2.1 := Subtype.ext (congrArg Prod.snd heq)
      have hJC1 : t₁.2.1.val * t₁.2.2.val = G.val := (mem_filter.mp h₁).2
      have hJC2 : t₂.2.1.val * t₂.2.2.val = G.val := (mem_filter.mp h₂).2
      have hC : t₁.2.2 = t₂.2.2 := Subtype.ext (mul_left_cancel₀ t₁.2.1.2.1.ne_zero (by rw [hJC1, ← hJC2, hJ]))
      exact Prod.ext hA (Prod.ext hJ hC)
    have hcard : S.card ≤ (monicDivisors (G.val - h)).card * (monicDivisors G.val).card :=
      (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq (Finset.card_product _ _)
    have h1 : ((monicDivisors (G.val - h)).card : ℝ) ≤ Cdiv * (Fintype.card K : ℝ) ^ (ε₁ * (n : ℝ)) := by
      simpa only [hGsub_deg] using hdiv (G.val - h) hGsub_ne
    have h2 : ((monicDivisors G.val).card : ℝ) ≤ Cdiv * (Fintype.card K : ℝ) ^ (ε₁ * (n : ℝ)) := by
      simpa only [G.2.2] using hdiv G.val G.2.1.ne_zero
    calc
      (S.card : ℝ) ≤ ((monicDivisors (G.val - h)).card : ℝ) * ((monicDivisors G.val).card : ℝ) := by exact_mod_cast hcard
      _ ≤ (Cdiv * (Fintype.card K : ℝ) ^ (ε₁ * (n : ℝ))) * (Cdiv * (Fintype.card K : ℝ) ^ (ε₁ * (n : ℝ))) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      _ = Cdiv ^ 2 * ((Fintype.card K : ℝ) ^ (ε₁ * (n : ℝ)) * (Fintype.card K : ℝ) ^ (ε₁ * (n : ℝ))) := by ring
      _ = Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ)) := by
          rw [← Real.rpow_add hq_pos]; congr 2; ring
  -- Bound `BadG.card ≤ (n + 4) * q^(n - y)`!
  have hBadG_card : (BadG.card : ℝ) ≤ ((n : ℝ) + 4) * (Fintype.card K : ℝ) ^ (n - y) := by
    -- Every `G ∈ BadG` has a monic irreducible `P` of degree `d > y` such that:
    -- (1) `P^2 ∣ G` (`d ≤ n/2`), or (2) `P^2 ∣ G - h` (`d ≤ n/2`), or (3) `P ∣ h ∧ P ∣ G` (`P ∈ factorSet h`, `d ≤ n`).
    let B1 := (Finset.Icc (y + 1) (n / 2)).biUnion fun d =>
      (primesAtDegree K d).biUnion fun P => (Finset.univ : Finset (OddTwin.M K n)).filter (fun G => P ^ 2 ∣ G.val)
    let B2 := (Finset.Icc (y + 1) (n / 2)).biUnion fun d =>
      (primesAtDegree K d).biUnion fun P => (Finset.univ : Finset (OddTwin.M K n)).filter (fun G => P ^ 2 ∣ G.val - h)
    let B3 := ((factorSet h).filter (fun P => y < P.natDegree ∧ P.natDegree ≤ n)).biUnion fun P =>
      (Finset.univ : Finset (OddTwin.M K n)).filter (fun G => P ∣ G.val)
    have hsub : BadG ⊆ B1 ∪ B2 ∪ B3 := by
      intro G hG
      obtain ⟨_, hsm, hnsq⟩ := mem_filter.mp hG
      obtain ⟨hGsub_ne, hGsub_deg⟩ := sub_h_ne_zero_and_deg ha hh G.2
      have hprod_ne : (G.val - h) * G.val ≠ 0 := mul_ne_zero hGsub_ne G.2.1.ne_zero
      -- `¬ Squarefree` in a UFD implies `∃ P` monic irreducible with `P * P ∣ (G - h) * G`!
      have hexP : ∃ P : K[X], P.Monic ∧ Irreducible P ∧ P ^ 2 ∣ (G.val - h) * G.val := by
        rw [squarefree_iff_nodup_normalizedFactors hprod_ne] at hnsq
        -- `¬ Nodup` gives an element `P` with count ≥ 2 in `normalizedFactors`!
        have hex : ∃ P, 2 ≤ (normalizedFactors ((G.val - h) * G.val)).count P := by
          by_contra hall; push Not at hall
          apply hnsq
          rw [Multiset.nodup_iff_count_le_one]
          intro P; have := hall P; omega
        obtain ⟨P, hP2⟩ := hex
        have hPmem : P ∈ normalizedFactors ((G.val - h) * G.val) := Multiset.count_pos.mp (by omega)
        have hPinfo := (Polynomial.mem_normalizedFactors_iff hprod_ne).mp hPmem
        have hP2_dvd : P ^ 2 ∣ (G.val - h) * G.val := by
          have hsub_m : Multiset.replicate 2 P ≤ normalizedFactors ((G.val - h) * G.val) :=
            Multiset.le_iff_count.mpr fun q => by
              rw [Multiset.count_replicate]; split_ifs with hq
              · subst hq; exact hP2
              · exact Nat.zero_le _
          have hpd := Multiset.prod_dvd_prod_of_le hsub_m
          rw [Multiset.prod_replicate] at hpd
          exact hpd.trans (UniqueFactorizationMonoid.prod_normalizedFactors hprod_ne).dvd
        exact ⟨P, hPinfo.2.1, hPinfo.1, hP2_dvd⟩
      obtain ⟨P, hPm, hPi, hP2⟩ := hexP
      have hP_gt : y < P.natDegree := by
        by_contra hle; push Not at hle
        exact hsm P (mem_smallPrimes.mpr ⟨hPm, hPi, hle⟩) ((dvd_pow_self P (by decide : 2 ≠ 0)).trans hP2)
      have hPp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi
      -- Check if `P^2 ∣ G`, `P^2 ∣ G - h`, or `P ∣ G ∧ P ∣ G - h`!
      by_cases h1 : P ^ 2 ∣ G.val
      · have hd : P.natDegree ≤ n / 2 := by
          have := Polynomial.natDegree_le_of_dvd h1 G.2.1.ne_zero
          rw [Polynomial.natDegree_pow, G.2.2] at this; omega
        exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨P.natDegree, mem_Icc.mpr ⟨by omega, hd⟩,
          mem_biUnion.mpr ⟨P, mem_primesAtDegree_iff.mpr ⟨hPm, rfl, hPi⟩, mem_filter.mpr ⟨mem_univ _, h1⟩⟩⟩))
      · by_cases h2 : P ^ 2 ∣ G.val - h
        · have hd : P.natDegree ≤ n / 2 := by
            have := Polynomial.natDegree_le_of_dvd h2 hGsub_ne
            rw [Polynomial.natDegree_pow, hGsub_deg] at this; omega
          exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨P.natDegree, mem_Icc.mpr ⟨by omega, hd⟩,
            mem_biUnion.mpr ⟨P, mem_primesAtDegree_iff.mpr ⟨hPm, rfl, hPi⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩⟩))
        · -- Otherwise `P` divides BOTH `G - h` and `G`, so `P ∣ h`!
          have hP_both : P ∣ G.val - h ∧ P ∣ G.val := by
            have hP1 : P ∣ (G.val - h) * G.val := (dvd_pow_self P (by decide : 2 ≠ 0)).trans hP2
            rcases hPp.dvd_or_dvd hP1 with hA | hB
            · refine ⟨hA, ?_⟩
              obtain ⟨q, hq⟩ := hA
              have hP_qG : P ∣ q * G.val := by
                obtain ⟨r, hr⟩ := hP2
                refine ⟨r, mul_left_cancel₀ hPm.ne_zero ?_⟩
                calc P * (q * G.val) = (P * q) * G.val := by ring
                  _ = (G.val - h) * G.val := by rw [← hq]
                  _ = P ^ 2 * r := hr
                  _ = P * (P * r) := by ring
              rcases hPp.dvd_or_dvd hP_qG with hPq | hPG
              · exfalso; apply h2; obtain ⟨s, hs⟩ := hPq; exact ⟨s, by rw [hq, hs]; ring⟩
              · exact hPG
            · refine ⟨?_, hB⟩
              obtain ⟨q, hq⟩ := hB
              have hP_qA : P ∣ (G.val - h) * q := by
                obtain ⟨r, hr⟩ := hP2
                refine ⟨r, mul_left_cancel₀ hPm.ne_zero ?_⟩
                calc P * ((G.val - h) * q) = (G.val - h) * (P * q) := by ring
                  _ = (G.val - h) * G.val := by rw [← hq]
                  _ = P ^ 2 * r := hr
                  _ = P * (P * r) := by ring
              rcases hPp.dvd_or_dvd hP_qA with hPA | hPq
              · exact hPA
              · exfalso; apply h1; obtain ⟨s, hs⟩ := hPq; exact ⟨s, by rw [hq, hs]; ring⟩
          have hPh : P ∣ h := by
            have : h = G.val - (G.val - h) := by ring
            rw [this]; exact dvd_sub hP_both.2 hP_both.1
          have hPd_le : P.natDegree ≤ n := by
            have := Polynomial.natDegree_le_of_dvd hP_both.2 G.2.1.ne_zero; rwa [G.2.2] at this
          exact mem_union_right _ (mem_biUnion.mpr ⟨P, mem_filter.mpr
            ⟨(mem_factorSet hh_ne).mpr ⟨hPi, hPm, hPh⟩, hP_gt, hPd_le⟩, mem_filter.mpr ⟨mem_univ _, hP_both.2⟩⟩)
    -- Bound `B1.card`, `B2.card`, `B3.card`!
    have hq2 : (2 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.one_lt_card (α := K)
    have hB1 : (B1.card : ℝ) ≤ 2 * (Fintype.card K : ℝ) ^ (n - y) := by
      have h1 : B1.card ≤ ∑ d ∈ Finset.Icc (y + 1) (n / 2), (Fintype.card K) ^ (n - d) := by
        calc
          B1.card ≤ ∑ d ∈ Finset.Icc (y + 1) (n / 2),
              ((primesAtDegree K d).biUnion fun P => (Finset.univ : Finset (OddTwin.M K n)).filter (fun G => P ^ 2 ∣ G.val)).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ d ∈ Finset.Icc (y + 1) (n / 2), ∑ P ∈ primesAtDegree K d,
              ((Finset.univ : Finset (OddTwin.M K n)).filter (fun G => P ^ 2 ∣ G.val)).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
          _ ≤ ∑ d ∈ Finset.Icc (y + 1) (n / 2), (Fintype.card K) ^ (n - d) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd_pos : 0 < d := by have := (mem_Icc.mp hd).1; omega
            have hd_half : 2 * d ≤ n := by have := (mem_Icc.mp hd).2; omega
            have hpt : ∀ P ∈ primesAtDegree K d,
                ((Finset.univ : Finset (OddTwin.M K n)).filter (fun G => P ^ 2 ∣ G.val)).card =
                  (Fintype.card K) ^ (n - 2 * d) := fun P hP => by
              obtain ⟨hPm, hPd, _⟩ := mem_primesAtDegree_iff.mp hP
              have hP2m : (P ^ 2).Monic := hPm.pow 2
              have hP2d : (P ^ 2).natDegree = 2 * d := by rw [Polynomial.natDegree_pow, hPd]
              rw [card_M_dvd_eq hP2m (by omega), hP2d]
            rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul]
            have hpi : (primesAtDegree K d).card ≤ (Fintype.card K) ^ d := by
              have hsub_M : primesAtDegree K d ⊆ (Finset.univ : Finset (OddTwin.M K d)).image Subtype.val :=
                Finset.filter_subset _ _
              calc
                (primesAtDegree K d).card ≤ ((Finset.univ : Finset (OddTwin.M K d)).image Subtype.val).card :=
                  Finset.card_le_card hsub_M
                _ ≤ (Finset.univ : Finset (OddTwin.M K d)).card := Finset.card_image_le
                _ = (Fintype.card K) ^ d := by rw [Finset.card_univ, OddTwin.card_M K d]
            calc
              (primesAtDegree K d).card * (Fintype.card K) ^ (n - 2 * d)
                ≤ (Fintype.card K) ^ d * (Fintype.card K) ^ (n - 2 * d) := Nat.mul_le_mul_right _ hpi
              _ = (Fintype.card K) ^ (n - d) := by rw [← pow_add]; congr 1; omega
      have hgeom : (∑ d ∈ Finset.Icc (y + 1) (n / 2), ((Fintype.card K : ℝ) ^ (n - d))) ≤
          2 * (Fintype.card K : ℝ) ^ (n - y) := by
        have hstep : ∀ d ∈ Finset.Icc (y + 1) (n / 2),
            (Fintype.card K : ℝ) ^ (n - d) ≤ (Fintype.card K : ℝ) ^ (n - y) * ((1 / 2 : ℝ) ^ (d - y)) := fun d hd => by
          have hdy : y < d := by have := (mem_Icc.mp hd).1; omega
          have hdn : d ≤ n := by have := (mem_Icc.mp hd).2; omega
          have hq_pow : (2 : ℝ) ^ (d - y) ≤ (Fintype.card K : ℝ) ^ (d - y) := pow_le_pow_left₀ (by norm_num) hq2 _
          rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          calc
            (Fintype.card K : ℝ) ^ (n - d) * (2 : ℝ) ^ (d - y)
              ≤ (Fintype.card K : ℝ) ^ (n - d) * (Fintype.card K : ℝ) ^ (d - y) :=
                mul_le_mul_of_nonneg_left hq_pow (by positivity)
            _ = (Fintype.card K : ℝ) ^ (n - y) := by rw [← pow_add]; congr 1; omega
        calc
          ∑ d ∈ Finset.Icc (y + 1) (n / 2), (Fintype.card K : ℝ) ^ (n - d)
            ≤ ∑ d ∈ Finset.Icc (y + 1) (n / 2), (Fintype.card K : ℝ) ^ (n - y) * (1 / 2 : ℝ) ^ (d - y) :=
              Finset.sum_le_sum hstep
          _ = (Fintype.card K : ℝ) ^ (n - y) * ∑ d ∈ Finset.Icc (y + 1) (n / 2), (1 / 2 : ℝ) ^ (d - y) :=
              (Finset.mul_sum ..).symm
          _ ≤ (Fintype.card K : ℝ) ^ (n - y) * ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ k := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hbij : (∑ d ∈ Finset.Icc (y + 1) (n / 2), (1 / 2 : ℝ) ^ (d - y)) ≤
                  ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ k := by
                have hinj : (Finset.Icc (y + 1) (n / 2)).image (fun d => d - y) ⊆ Finset.range (n + 1) := by
                  intro k hk; obtain ⟨d, hd, rfl⟩ := mem_image.mp hk
                  have := (mem_Icc.mp hd).2; exact mem_range.mpr (by omega)
                have heq : (∑ d ∈ Finset.Icc (y + 1) (n / 2), (1 / 2 : ℝ) ^ (d - y)) =
                    ∑ k ∈ (Finset.Icc (y + 1) (n / 2)).image (fun d => d - y), (1 / 2 : ℝ) ^ k := by
                  rw [Finset.sum_image]
                  intro d₁ h₁ d₂ h₂ h
                  simp only [Finset.mem_coe, Finset.mem_Icc] at h₁ h₂
                  dsimp only at h
                  omega
                rw [heq]
                exact Finset.sum_le_sum_of_subset_of_nonneg hinj fun _ _ _ => by positivity
              exact hbij
          _ ≤ (Fintype.card K : ℝ) ^ (n - y) * 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
              have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
              have hrew : ((1 / 2 : ℝ) ^ (n + 1) - 1) / ((1 / 2 : ℝ) - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (n + 1) := by ring
              linarith
          _ = 2 * (Fintype.card K : ℝ) ^ (n - y) := mul_comm _ _
      exact (by exact_mod_cast h1 : (B1.card : ℝ) ≤ _).trans hgeom
    have hB2 : (B2.card : ℝ) ≤ 2 * (Fintype.card K : ℝ) ^ (n - y) := by
      -- Biject `G ↦ F := C a⁻¹ * (G - h)` on `OddTwin.M K n`, which maps `B2` onto `B1`!
      have hcard_eq : B2.card = B1.card := by
        refine Finset.card_bij (fun G _ => ⟨C a⁻¹ * (G.val - h), inv_affine_mem_M ha hh G.2⟩) ?_ ?_ ?_
        · intro G hG
          obtain ⟨d, hd, hG1⟩ := mem_biUnion.mp hG
          obtain ⟨P, hP, hfilt⟩ := mem_biUnion.mp hG1
          have hP2 : P ^ 2 ∣ G.val - h := (mem_filter.mp hfilt).2
          exact mem_biUnion.mpr ⟨d, hd, mem_biUnion.mpr ⟨P, hP, mem_filter.mpr ⟨mem_univ _, dvd_mul_of_dvd_right hP2 _⟩⟩⟩
        · intro G₁ _ G₂ _ heq
          have hval : C a⁻¹ * (G₁.val - h) = C a⁻¹ * (G₂.val - h) := congrArg Subtype.val heq
          have hsub : G₁.val - h = G₂.val - h := mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (inv_ne_zero ha)) hval
          exact Subtype.ext (by linear_combination hsub)
        · intro F hF
          obtain ⟨d, hd, hF1⟩ := mem_biUnion.mp hF
          obtain ⟨P, hP, hfilt⟩ := mem_biUnion.mp hF1
          have hP2 : P ^ 2 ∣ F.val := (mem_filter.mp hfilt).2
          refine ⟨⟨C a * F.val + h, affine_mem_M hh F.2⟩,
            mem_biUnion.mpr ⟨d, hd, mem_biUnion.mpr ⟨P, hP, mem_filter.mpr ⟨mem_univ _, by
              rw [add_sub_cancel_right]; exact dvd_mul_of_dvd_right hP2 _⟩⟩⟩, Subtype.ext ?_⟩
          show C a⁻¹ * (C a * F.val + h - h) = F.val
          rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
      rw [hcard_eq]; exact hB1
    have hB3 : (B3.card : ℝ) ≤ (n : ℝ) * (Fintype.card K : ℝ) ^ (n - y) := by
      have hfac_card : ((factorSet h).filter (fun P => y < P.natDegree ∧ P.natDegree ≤ n)).card ≤ n := by
        -- Actually `h.natDegree ≤ n` (since `h - C (1-a) X^n ∈ V K n`), so `(factorSet h).card ≤ h.natDegree ≤ n`!
        have hh_deg : h.natDegree ≤ n := by
          have hhV : (h - C (1 - a) * X ^ n).degree < (n : WithBot ℕ) := Polynomial.mem_degreeLT.mp (mem_dswV_iff.mp hh)
          have hdeg_le : h.degree ≤ (n : WithBot ℕ) := by
            have : h = (h - C (1 - a) * X ^ n) + C (1 - a) * X ^ n := by ring
            rw [this]
            refine (Polynomial.degree_add_le _ _).trans (max_le hhV.le ?_)
            exact (Polynomial.degree_C_mul_X_pow_le n (1 - a))
          exact Polynomial.natDegree_le_of_degree_le hdeg_le
        have hsum_deg : (∑ P ∈ factorSet h, P.natDegree) ≤ h.natDegree := by
          have hprod_dvd : (∏ P ∈ factorSet h, P) ∣ h := by
            have hsub_m : (factorSet h).val ≤ normalizedFactors h := by
              unfold factorSet; rw [Multiset.toFinset_val]; exact Multiset.dedup_le _
            have hpd := Multiset.prod_dvd_prod_of_le hsub_m
            rw [show (∏ P ∈ factorSet h, P) = (factorSet h).val.prod by simp [Finset.prod_val]]
            exact hpd.trans (UniqueFactorizationMonoid.prod_normalizedFactors hh_ne).dvd
          have hmon : ∀ P ∈ factorSet h, P.Monic := fun P hP => ((mem_factorSet hh_ne).mp hP).2.1
          rw [← Polynomial.natDegree_prod_of_monic _ _ hmon]
          exact Polynomial.natDegree_le_of_dvd hprod_dvd hh_ne
        have hcard_le_sum : (factorSet h).card ≤ ∑ P ∈ factorSet h, P.natDegree := by
          calc
            (factorSet h).card = ∑ _P ∈ factorSet h, 1 := by simp
            _ ≤ ∑ P ∈ factorSet h, P.natDegree := Finset.sum_le_sum fun P hP =>
                ((mem_factorSet hh_ne).mp hP).1.natDegree_pos
        exact (Finset.card_filter_le _ _).trans (hcard_le_sum.trans (hsum_deg.trans hh_deg))
      have h1 : B3.card ≤ ((factorSet h).filter (fun P => y < P.natDegree ∧ P.natDegree ≤ n)).card *
          (Fintype.card K) ^ (n - y) := by
        calc
          B3.card ≤ ∑ P ∈ (factorSet h).filter (fun P => y < P.natDegree ∧ P.natDegree ≤ n),
              ((Finset.univ : Finset (OddTwin.M K n)).filter (fun G => P ∣ G.val)).card := Finset.card_biUnion_le
          _ ≤ ∑ _P ∈ (factorSet h).filter (fun P => y < P.natDegree ∧ P.natDegree ≤ n),
              (Fintype.card K) ^ (n - y) := by
            refine Finset.sum_le_sum fun P hP => ?_
            obtain ⟨hPf, hPgt, hPle⟩ := mem_filter.mp hP
            have hPm := ((mem_factorSet hh_ne).mp hPf).2.1
            rw [card_M_dvd_eq hPm hPle]
            exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
          _ = _ := by simp
      have h2 : B3.card ≤ n * (Fintype.card K) ^ (n - y) := h1.trans (Nat.mul_le_mul_right _ hfac_card)
      exact_mod_cast h2
    have hcard_tot : BadG.card ≤ B1.card + B2.card + B3.card :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hR : (BadG.card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) := by exact_mod_cast hcard_tot
    linarith
  -- Sum fiber bounds over `G ∈ BadG`!
  have hBadT_card : (BadTriples.card : ℝ) ≤
      ((n : ℝ) + 4) * Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ)) * (Fintype.card K : ℝ) ^ (n - y) := by
    let proj : OddTwin.M K R₀ × OddTwin.M K d₂ × OddTwin.M K c₀ → OddTwin.M K n := fun t =>
      ⟨t.2.1.val * t.2.2.val, t.2.1.2.1.mul t.2.2.2.1,
        by rw [t.2.1.2.1.natDegree_mul t.2.2.2.1, t.2.1.2.2, t.2.2.2.2]; omega⟩
    have hmaps : ∀ t ∈ BadTriples, proj t ∈ BadG := fun t ht => by
      obtain ⟨_, _, hsm, hnsq⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_univ _, hsm, hnsq⟩
    have hpart : (BadTriples.card : ℝ) = ∑ G ∈ BadG, ((BadTriples.filter (fun t => proj t = G)).card : ℝ) := by
      have hnat : BadTriples.card = ∑ G ∈ BadG, (BadTriples.filter (fun t => proj t = G)).card := by
        rw [← Finset.card_biUnion (fun G₁ _ G₂ _ hne => Finset.disjoint_left.mpr fun t h1 h2 =>
          hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
        congr 1; ext t; simp only [mem_biUnion, mem_filter]
        exact ⟨fun ht => ⟨proj t, hmaps t ht, ht, rfl⟩, fun ⟨_, _, ht, _⟩ => ht⟩
      exact_mod_cast hnat
    rw [hpart]
    calc
      ∑ G ∈ BadG, ((BadTriples.filter (fun t => proj t = G)).card : ℝ)
        ≤ ∑ _G ∈ BadG, Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ)) := by
          refine Finset.sum_le_sum fun G hG => ?_
          have hfeq : BadTriples.filter (fun t => proj t = G) = BadTriples.filter (fun t => t.2.1.val * t.2.2.val = G.val) := by
            ext t; simp [proj, Subtype.ext_iff]
          rw [hfeq]; exact hfiber G hG
      _ = (BadG.card : ℝ) * (Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ))) := by simp
      _ ≤ (((n : ℝ) + 4) * (Fintype.card K : ℝ) ^ (n - y)) * (Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hBadG_card (by positivity)
      _ = ((n : ℝ) + 4) * Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ)) * (Fintype.card K : ℝ) ^ (n - y) := by ring
  exact hdiff_le.trans hBadT_card

/-! ## Section 4: Exact 4-Way Prime-Event Expansion and Local Hit Probabilities -/

/-- Valid 4-way event labels for a prime `P`:
- `0`: `P ∣ C` (sign `+1`, enters `D₀`)
- `1`: `P ∣ J` (sign `+1`, enters `D₀'`)
- `2`: `P ∣ C ∧ P ∣ J` (sign `-1`, enters both `D₀` and `D₀'`)
- `3`: `P ∣ J * C - h` (sign `+1`, enters `W₀`, only present when `¬ P ∣ h`). -/
def primeChoices (h P : K[X]) : Finset (Fin 4) :=
  if P ∣ h then {0, 1, 2} else {0, 1, 2, 3}

def choiceSign (c : Fin 4) : ℝ :=
  if c = 2 then -1 else 1

def choiceCond {d₂ c₀ : ℕ} (h : K[X]) (p : OddTwin.M K d₂ × OddTwin.M K c₀) (P : K[X]) (c : Fin 4) : Prop :=
  match c.val with
  | 0 => P ∣ p.2.val
  | 1 => P ∣ p.1.val
  | 2 => P ∣ p.2.val ∧ P ∣ p.1.val
  | _ => P ∣ p.1.val * p.2.val - h

def choiceProb (K : Type) [Field K] [Fintype K] (P : K[X]) (c : Fin 4) : ℝ :=
  let N : ℝ := (Fintype.card K : ℝ) ^ P.natDegree
  match c.val with
  | 0 => N⁻¹
  | 1 => N⁻¹
  | 2 => (N ^ 2)⁻¹
  | _ => (1 - N⁻¹) * N⁻¹

def hitProb (K : Type) [Field K] [Fintype K] (h P : K[X]) : ℝ :=
  let N : ℝ := (Fintype.card K : ℝ) ^ P.natDegree
  if P ∣ h then 1 - (1 - N⁻¹) ^ 2 else 1 - (1 - N⁻¹) * (1 - 2 / N)

theorem hitProb_eq_sum_choiceProb (h P : K[X]) :
    hitProb K h P = ∑ c ∈ primeChoices h P, choiceSign c * choiceProb K P c := by
  unfold hitProb primeChoices choiceSign choiceProb
  by_cases hPh : P ∣ h
  · rw [if_pos hPh, if_pos hPh]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton]
    norm_num
    ring
  · rw [if_neg hPh, if_neg hPh]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton]
    norm_num
    ring

theorem hitProb_bounds (hq : 3 ≤ Fintype.card K) {y : ℕ} {h P : K[X]} (hP : P ∈ smallPrimes (F := K) y) :
    0 ≤ hitProb K h P ∧ hitProb K h P ≤ 1 ∧
      (2 ≤ P.natDegree → hitProb K h P ≤ 3 / (Fintype.card K : ℝ) ^ P.natDegree) := by
  let N : ℝ := (Fintype.card K : ℝ) ^ P.natDegree
  have hPd : 1 ≤ P.natDegree := (mem_smallPrimes.mp hP).2.1.natDegree_pos
  have hN3 : (3 : ℝ) ≤ N := by
    have hq3 : (3 : ℝ) ≤ Fintype.card K := by exact_mod_cast hq
    exact hq3.trans (by simpa only [pow_one] using pow_le_pow_right₀ (by linarith) hPd)
  have hNpos : 0 < N := by linarith
  have hinv_pos : 0 < N⁻¹ := inv_pos.mpr hNpos
  have hinv_le : N⁻¹ ≤ 1 / 3 := by rw [inv_le_comm₀ hNpos (by norm_num)]; linarith
  unfold hitProb; dsimp only
  refine ⟨?_, ?_, ?_⟩
  · split_ifs
    · nlinarith
    · rw [div_eq_mul_inv]; nlinarith
  · split_ifs
    · nlinarith
    · rw [div_eq_mul_inv]; nlinarith
  · intro _
    split_ifs
    · have h1 : 1 - (1 - N⁻¹) ^ 2 = 2 * N⁻¹ - N⁻¹ ^ 2 := by ring
      rw [h1, div_eq_mul_inv]; nlinarith
    · have h1 : 1 - (1 - N⁻¹) * (1 - 2 / N) = 3 * N⁻¹ - 2 * N⁻¹ ^ 2 := by rw [div_eq_mul_inv]; ring
      rw [h1, div_eq_mul_inv]; nlinarith

theorem prod_one_sub_hitProb_eq (y : ℕ) (h : K[X]) :
    (∏ P ∈ smallPrimes (F := K) y, (1 - hitProb K h P)) =
      (∏ P ∈ smallPrimes (F := K) y, (1 - ((Fintype.card K : ℝ) ^ P.natDegree)⁻¹)) * dswDensity K y h := by
  rw [dswDensity_eq_smallPrimes, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun P _ => ?_
  unfold hitProb
  by_cases hPh : P ∣ h
  · rw [if_pos hPh, if_pos hPh, one_div]; ring
  · rw [if_neg hPh, if_neg hPh]; ring

/-- Pointwise exact 4-way identity for `if badAt h p P then 1 else 0`. -/
theorem badAt_ind_eq_sum_choices {d₂ c₀ : ℕ} (h : K[X]) (p : OddTwin.M K d₂ × OddTwin.M K c₀) (P : K[X]) :
    (if badAt h p P then (1 : ℝ) else 0) =
      ∑ c ∈ primeChoices h P, choiceSign c * (if choiceCond h p P c then (1 : ℝ) else 0) := by
  unfold badAt primeChoices choiceSign choiceCond
  by_cases hPh : P ∣ h
  · rw [if_pos hPh]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    by_cases hC : P ∣ p.2.val <;> by_cases hJ : P ∣ p.1.val <;> simp [hPh, hC, hJ]
  · rw [if_neg hPh]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    by_cases hC : P ∣ p.2.val
    · have hnsub : ¬ P ∣ p.1.val * p.2.val - h := fun hsub => hPh (by
        have : h = p.1.val * p.2.val - (p.1.val * p.2.val - h) := by ring
        rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hC _) hsub)
      by_cases hJ : P ∣ p.1.val <;> simp [hPh, hC, hJ, hnsub]
    · by_cases hJ : P ∣ p.1.val
      · have hnsub : ¬ P ∣ p.1.val * p.2.val - h := fun hsub => hPh (by
          have : h = p.1.val * p.2.val - (p.1.val * p.2.val - h) := by ring
          rw [this]; exact dvd_sub (dvd_mul_of_dvd_left hJ _) hsub)
        simp [hPh, hC, hJ, hnsub]
      · by_cases hsub : P ∣ p.1.val * p.2.val - h <;> simp [hPh, hC, hJ, hsub]

/-- Given `L ⊆ smallPrimes K y` and a label choice `f : ∀ P ∈ L, Fin 4`, extract the three
squarefree monic moduli `(D₀, D₀', W₀)`. -/
def tripleD0 (L : Finset K[X]) (f : ∀ P ∈ L, Fin 4) : K[X] :=
  ∏ P ∈ L.attach.filter (fun P => f P.1 P.2 = 0 ∨ f P.1 P.2 = 2), P.1

def tripleD0' (L : Finset K[X]) (f : ∀ P ∈ L, Fin 4) : K[X] :=
  ∏ P ∈ L.attach.filter (fun P => f P.1 P.2 = 1 ∨ f P.1 P.2 = 2), P.1

def tripleW0 (L : Finset K[X]) (f : ∀ P ∈ L, Fin 4) : K[X] :=
  ∏ P ∈ L.attach.filter (fun P => f P.1 P.2 = 3), P.1

theorem card_pi_primeChoices_le {y D_max : ℕ} {L : Finset K[X]}
    (hLsub : L ⊆ smallPrimes (F := K) y) (hLdeg : (∏ P ∈ L, P).natDegree ≤ D_max)
    (hq : 3 ≤ Fintype.card K) (h : K[X]) :
    ((L.pi (primeChoices h)).card : ℝ) ≤ (Fintype.card K : ℝ) ^ (2 * D_max) := by
  have hcard_le : (L.pi (primeChoices h)).card ≤ 4 ^ L.card := by
    rw [Finset.card_pi]
    calc
      ∏ P ∈ L, (primeChoices h P).card ≤ ∏ _P ∈ L, 4 := Finset.prod_le_prod' fun P _ => by
        unfold primeChoices; split_ifs <;> decide
      _ = 4 ^ L.card := by simp
  have hLcard_le_deg : L.card ≤ D_max := by
    have hmon : ∀ P ∈ L, P.Monic := fun P hP => (mem_smallPrimes.mp (hLsub hP)).1
    have hdeg_eq : (∏ P ∈ L, P).natDegree = ∑ P ∈ L, P.natDegree := Polynomial.natDegree_prod_of_monic _ _ hmon
    calc
      L.card = ∑ _P ∈ L, 1 := by simp
      _ ≤ ∑ P ∈ L, P.natDegree := Finset.sum_le_sum fun P hP => (mem_smallPrimes.mp (hLsub hP)).2.1.natDegree_pos
      _ = (∏ P ∈ L, P).natDegree := hdeg_eq.symm
      _ ≤ D_max := hLdeg
  have h4q2 : 4 ≤ (Fintype.card K) ^ 2 := by nlinarith
  have hnat : (L.pi (primeChoices h)).card ≤ (Fintype.card K) ^ (2 * D_max) := by
    calc
      (L.pi (primeChoices h)).card ≤ 4 ^ L.card := hcard_le
      _ ≤ ((Fintype.card K) ^ 2) ^ L.card := Nat.pow_le_pow_left h4q2 _
      _ = (Fintype.card K) ^ (2 * L.card) := by rw [← pow_mul]
      _ ≤ (Fintype.card K) ^ (2 * D_max) := Nat.pow_le_pow_right Fintype.card_pos (by omega)
  exact_mod_cast hnat

private theorem prod_attach_filter_monic {y : ℕ} {L : Finset K[X]} (hLsub : L ⊆ smallPrimes (F := K) y)
    (p : {P // P ∈ L} → Prop) [DecidablePred p] :
    (∏ P ∈ L.attach.filter p, P.1).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun P hP => (mem_smallPrimes.mp (hLsub P.2)).1

private theorem isCoprime_of_monic_irred_ne {P Q : K[X]}
    (hPm : P.Monic) (hPi : Irreducible P) (hQm : Q.Monic) (hQi : Irreducible Q) (hne : P ≠ Q) :
    IsCoprime P Q :=
  hPi.coprime_iff_not_dvd.mpr fun hd =>
    hne (Polynomial.eq_of_monic_of_associated hPm hQm (hPi.associated_of_dvd hQi hd))

private theorem squarefree_prod_of_monic_irred {S : Finset K[X]}
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) :
    Squarefree (∏ P ∈ S, P) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert P T hPT ih =>
    rw [Finset.prod_insert hPT]
    have hPm := (hS P (mem_insert_self P T)).1
    have hPi := (hS P (mem_insert_self P T)).2
    have hT : ∀ Q ∈ T, Q.Monic ∧ Irreducible Q := fun Q hQ => hS Q (mem_insert_of_mem hQ)
    have hcop : IsCoprime P (∏ Q ∈ T, Q) := IsCoprime.prod_right fun Q hQ =>
      isCoprime_of_monic_irred_ne hPm hPi (hT Q hQ).1 (hT Q hQ).2 (fun heq => hPT (heq ▸ hQ))
    have hPne : P ≠ 0 := hPm.ne_zero
    have hTne : (∏ Q ∈ T, Q) ≠ 0 := (Polynomial.monic_prod_of_monic _ _ fun Q hQ => (hT Q hQ).1).ne_zero
    intro r hr
    by_contra hru
    have hrne : r ≠ 0 := fun h0 => mul_ne_zero hPne hTne (zero_dvd_iff.mp (by rw [h0, zero_mul] at hr; exact hr))
    obtain ⟨q, hqi, hqr⟩ := WfDvdMonoid.exists_irreducible_factor hru hrne
    have hqp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hqi
    have hq2 : q * q ∣ P * ∏ Q ∈ T, Q := (mul_dvd_mul hqr hqr).trans hr
    rcases hqp.dvd_or_dvd ((dvd_mul_right q q).trans hq2) with hqP | hqT
    · have hqnd : ¬ q ∣ ∏ Q ∈ T, Q := fun hqT => hqi.not_isUnit (hcop.isUnit_of_dvd' hqP hqT)
      have hcop_q2T : IsCoprime (q * q) (∏ Q ∈ T, Q) :=
        (hqi.coprime_iff_not_dvd.mpr hqnd).mul_left (hqi.coprime_iff_not_dvd.mpr hqnd)
      have hq2P : q * q ∣ P := hcop_q2T.dvd_of_dvd_mul_right hq2
      exact hqi.not_isUnit (hPi.squarefree q hq2P)
    · have hqnd : ¬ q ∣ P := fun hqP => hqi.not_isUnit (hcop.isUnit_of_dvd' hqP hqT)
      have hcop_q2P : IsCoprime (q * q) P :=
        (hqi.coprime_iff_not_dvd.mpr hqnd).mul_left (hqi.coprime_iff_not_dvd.mpr hqnd)
      have hq2T : q * q ∣ ∏ Q ∈ T, Q := hcop_q2P.dvd_of_dvd_mul_left hq2
      exact hqi.not_isUnit ((ih hT) q hq2T)

private theorem prod_attach_filter_squarefree {y : ℕ} {L : Finset K[X]} (hLsub : L ⊆ smallPrimes (F := K) y)
    (p : {P // P ∈ L} → Prop) [DecidablePred p] :
    Squarefree (∏ P ∈ L.attach.filter p, P.1) := by
  have hrew : (∏ P ∈ L.attach.filter p, P.1) = ∏ P ∈ (L.attach.filter p).image Subtype.val, P := by
    rw [Finset.prod_image]
    intro a _ b _ h; exact Subtype.ext h
  rw [hrew]
  refine squarefree_prod_of_monic_irred ?_
  intro P hP
  obtain ⟨Q, _, rfl⟩ := mem_image.mp hP
  exact ⟨(mem_smallPrimes.mp (hLsub Q.2)).1, (mem_smallPrimes.mp (hLsub Q.2)).2.1⟩

private theorem prod_attach_filter_natDegree_le {y : ℕ} {L : Finset K[X]} (hLsub : L ⊆ smallPrimes (F := K) y)
    (p : {P // P ∈ L} → Prop) [DecidablePred p] :
    (∏ P ∈ L.attach.filter p, P.1).natDegree ≤ (∏ P ∈ L, P).natDegree := by
  have hmon1 : ∀ P ∈ L.attach.filter p, P.1.Monic := fun P _ => (mem_smallPrimes.mp (hLsub P.2)).1
  have hmon2 : ∀ P ∈ L, P.Monic := fun P hP => (mem_smallPrimes.mp (hLsub hP)).1
  rw [Polynomial.natDegree_prod_of_monic _ _ hmon1, Polynomial.natDegree_prod_of_monic _ _ hmon2]
  have hrew : (∑ P ∈ L, P.natDegree) = ∑ P ∈ L.attach, P.1.natDegree := by
    rw [← Finset.sum_attach (s := L) (f := fun P => P.natDegree)]
  rw [hrew]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

private theorem prod_attach_filter_dvd_iff {y : ℕ} {L : Finset K[X]} (hLsub : L ⊆ smallPrimes (F := K) y)
    (p : {P // P ∈ L} → Prop) [DecidablePred p] (g : K[X]) :
    (∏ P ∈ L.attach.filter p, P.1) ∣ g ↔ ∀ P ∈ L.attach.filter p, P.1 ∣ g := by
  have hrew : (∏ P ∈ L.attach.filter p, P.1) = ∏ P ∈ (L.attach.filter p).image Subtype.val, P := by
    rw [Finset.prod_image]
    intro a _ b _ h; exact Subtype.ext h
  rw [hrew]
  have hcop : ((L.attach.filter p).image Subtype.val : Set K[X]).Pairwise IsCoprime := by
    intro P hP Q hQ hne
    obtain ⟨P', _, rfl⟩ := mem_image.mp hP
    obtain ⟨Q', _, rfl⟩ := mem_image.mp hQ
    exact isCoprime_of_monic_irred_ne
      (mem_smallPrimes.mp (hLsub P'.2)).1 (mem_smallPrimes.mp (hLsub P'.2)).2.1
      (mem_smallPrimes.mp (hLsub Q'.2)).1 (mem_smallPrimes.mp (hLsub Q'.2)).2.1 hne
  constructor
  · intro hdvd P hP
    exact (Finset.dvd_prod_of_mem _ (mem_image.mpr ⟨P, hP, rfl⟩)).trans hdvd
  · intro hall
    exact Finset.prod_dvd_of_coprime hcop fun P hP => by
      obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hP; exact hall Q hQ

theorem tripleD0_monic {y : ℕ} {L : Finset K[X]} (hLsub : L ⊆ smallPrimes (F := K) y) (f : ∀ P ∈ L, Fin 4) :
    (tripleD0 L f).Monic := prod_attach_filter_monic hLsub _

theorem tripleD0'_monic {y : ℕ} {L : Finset K[X]} (hLsub : L ⊆ smallPrimes (F := K) y) (f : ∀ P ∈ L, Fin 4) :
    (tripleD0' L f).Monic := prod_attach_filter_monic hLsub _

theorem tripleW0_monic {y : ℕ} {L : Finset K[X]} (hLsub : L ⊆ smallPrimes (F := K) y) (f : ∀ P ∈ L, Fin 4) :
    (tripleW0 L f).Monic := prod_attach_filter_monic hLsub _

theorem tripleD0_squarefree {y : ℕ} {L : Finset K[X]} (hLsub : L ⊆ smallPrimes (F := K) y) (f : ∀ P ∈ L, Fin 4) :
    Squarefree (tripleD0 L f) := prod_attach_filter_squarefree hLsub _

theorem tripleD0'_squarefree {y : ℕ} {L : Finset K[X]} (hLsub : L ⊆ smallPrimes (F := K) y) (f : ∀ P ∈ L, Fin 4) :
    Squarefree (tripleD0' L f) := prod_attach_filter_squarefree hLsub _

theorem tripleW0_squarefree {y : ℕ} {L : Finset K[X]} (hLsub : L ⊆ smallPrimes (F := K) y) (f : ∀ P ∈ L, Fin 4) :
    Squarefree (tripleW0 L f) := prod_attach_filter_squarefree hLsub _

theorem tripleD0_natDegree_le {y : ℕ} {L : Finset K[X]} (hLsub : L ⊆ smallPrimes (F := K) y) (f : ∀ P ∈ L, Fin 4) :
    (tripleD0 L f).natDegree ≤ (∏ P ∈ L, P).natDegree := prod_attach_filter_natDegree_le hLsub _

theorem tripleD0'_natDegree_le {y : ℕ} {L : Finset K[X]} (hLsub : L ⊆ smallPrimes (F := K) y) (f : ∀ P ∈ L, Fin 4) :
    (tripleD0' L f).natDegree ≤ (∏ P ∈ L, P).natDegree := prod_attach_filter_natDegree_le hLsub _

theorem tripleW0_natDegree_le {y : ℕ} {L : Finset K[X]} (hLsub : L ⊆ smallPrimes (F := K) y) (f : ∀ P ∈ L, Fin 4) :
    (tripleW0 L f).natDegree ≤ (∏ P ∈ L, P).natDegree := prod_attach_filter_natDegree_le hLsub _

theorem tripleW0_isCoprime_D0_mul_D0' {y : ℕ} {L : Finset K[X]} (hLsub : L ⊆ smallPrimes (F := K) y)
    (f : ∀ P ∈ L, Fin 4) :
    IsCoprime (tripleW0 L f) (tripleD0 L f * tripleD0' L f) := by
  unfold tripleW0 tripleD0 tripleD0'
  refine IsCoprime.prod_left fun P hP => ?_
  have hP3 : f P.1 P.2 = 3 := (mem_filter.mp hP).2
  have hPm := (mem_smallPrimes.mp (hLsub P.2)).1
  have hPi := (mem_smallPrimes.mp (hLsub P.2)).2.1
  refine IsCoprime.mul_right ?_ ?_
  · refine IsCoprime.prod_right fun Q hQ => ?_
    have hQ02 : f Q.1 Q.2 = 0 ∨ f Q.1 Q.2 = 2 := (mem_filter.mp hQ).2
    have hne : P.1 ≠ Q.1 := fun heq => by
      have hPQ : P = Q := Subtype.ext heq; subst hPQ
      rcases hQ02 with h0 | h2 <;> rw [hP3] at * <;> simp at *
    exact isCoprime_of_monic_irred_ne hPm hPi
      (mem_smallPrimes.mp (hLsub Q.2)).1 (mem_smallPrimes.mp (hLsub Q.2)).2.1 hne
  · refine IsCoprime.prod_right fun Q hQ => ?_
    have hQ12 : f Q.1 Q.2 = 1 ∨ f Q.1 Q.2 = 2 := (mem_filter.mp hQ).2
    have hne : P.1 ≠ Q.1 := fun heq => by
      have hPQ : P = Q := Subtype.ext heq; subst hPQ
      rcases hQ12 with h1 | h2 <;> rw [hP3] at * <;> simp at *
    exact isCoprime_of_monic_irred_ne hPm hPi
      (mem_smallPrimes.mp (hLsub Q.2)).1 (mem_smallPrimes.mp (hLsub Q.2)).2.1 hne

theorem tripleW0_isCoprime_h {y : ℕ} {L : Finset K[X]} (hLsub : L ⊆ smallPrimes (F := K) y)
    {h : K[X]} {f : ∀ P ∈ L, Fin 4} (hf : f ∈ L.pi (primeChoices h)) :
    IsCoprime (tripleW0 L f) h := by
  unfold tripleW0
  refine IsCoprime.prod_left fun P hP => ?_
  have hP3 : f P.1 P.2 = 3 := (mem_filter.mp hP).2
  have hPi := (mem_smallPrimes.mp (hLsub P.2)).2.1
  have hmem : f P.1 P.2 ∈ primeChoices h P.1 := (Finset.mem_pi.mp hf) P.1 P.2
  have hndvd : ¬ P.1 ∣ h := by
    intro hPh
    rw [hP3] at hmem
    unfold primeChoices at hmem
    rw [if_pos hPh] at hmem
    simp at hmem
  exact hPi.coprime_iff_not_dvd.mpr hndvd

theorem tripleW0_isCoprime_of_smallAvoid {y : ℕ} {L : Finset K[X]} (hLsub : L ⊆ smallPrimes (F := K) y)
    (f : ∀ P ∈ L, Fin 4) {g : K[X]} (hg : smallAvoid K y g) :
    IsCoprime (tripleW0 L f) g := by
  unfold tripleW0
  refine IsCoprime.prod_left fun P _ =>
    (mem_smallPrimes.mp (hLsub P.2)).2.1.coprime_iff_not_dvd.mpr (hg P.1 (hLsub P.2))

theorem factorSet_tripleW0 {y : ℕ} {L : Finset K[X]} (hLsub : L ⊆ smallPrimes (F := K) y)
    (f : ∀ P ∈ L, Fin 4) :
    factorSet (tripleW0 L f) = (L.attach.filter (fun P => f P.1 P.2 = 3)).image Subtype.val := by
  have hW_ne : tripleW0 L f ≠ 0 := (tripleW0_monic hLsub f).ne_zero
  ext P
  rw [mem_factorSet hW_ne, mem_image]
  constructor
  · rintro ⟨hPi, hPm, hPdvd⟩
    have hPp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi
    unfold tripleW0 at hPdvd
    have hprime_finset : ∀ (S : Finset {Q // Q ∈ L}), P ∣ ∏ Q ∈ S, Q.1 → ∃ Q ∈ S, P ∣ Q.1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro hd; rw [Finset.prod_empty] at hd; exact absurd (isUnit_of_dvd_one hd) hPi.not_isUnit
      | insert a T haT ih =>
        intro hd
        rw [Finset.prod_insert haT] at hd
        rcases hPp.dvd_or_dvd hd with h1 | h2
        · exact ⟨a, mem_insert_self a T, h1⟩
        · obtain ⟨Q, hQT, hPQ⟩ := ih h2
          exact ⟨Q, mem_insert_of_mem hQT, hPQ⟩
    obtain ⟨Q, hQ, hPQ⟩ := hprime_finset _ hPdvd
    have hQm := (mem_smallPrimes.mp (hLsub Q.2)).1
    have hQi := (mem_smallPrimes.mp (hLsub Q.2)).2.1
    have hassoc : Associated P Q.1 := hPi.associated_of_dvd hQi hPQ
    have heq : Q.1 = P := (Polynomial.eq_of_monic_of_associated hPm hQm hassoc).symm
    exact ⟨Q, hQ, heq⟩
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨(mem_smallPrimes.mp (hLsub Q.2)).2.1, (mem_smallPrimes.mp (hLsub Q.2)).1,
      Finset.dvd_prod_of_mem _ hQ⟩

theorem prod_choiceProb_eq {y : ℕ} {L : Finset K[X]} (hLsub : L ⊆ smallPrimes (F := K) y)
    (f : ∀ P ∈ L, Fin 4) :
    (∏ P ∈ L.attach, choiceProb K P.1 (f P.1 P.2)) =
      ((Fintype.card K : ℝ) ^ ((tripleD0 L f).natDegree + (tripleD0' L f).natDegree + (tripleW0 L f).natDegree))⁻¹ *
        ∏ P ∈ factorSet (tripleW0 L f), (1 - ((Fintype.card K : ℝ) ^ P.natDegree)⁻¹) := by
  let q : ℝ := Fintype.card K
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hfactor : ∀ P ∈ L.attach,
      choiceProb K P.1 (f P.1 P.2) =
        (q ^ (if f P.1 P.2 = 0 ∨ f P.1 P.2 = 2 then P.1.natDegree else 0))⁻¹ *
        (q ^ (if f P.1 P.2 = 1 ∨ f P.1 P.2 = 2 then P.1.natDegree else 0))⁻¹ *
        (q ^ (if f P.1 P.2 = 3 then P.1.natDegree else 0))⁻¹ *
        (if f P.1 P.2 = 3 then 1 - (q ^ P.1.natDegree)⁻¹ else 1) := by
    intro P _
    unfold choiceProb
    generalize hc : f P.1 P.2 = c
    fin_cases c <;> simp [q, pow_two] <;> ring
  rw [Finset.prod_congr rfl hfactor]
  simp only [Finset.prod_mul_distrib]
  have hmonD0 : ∀ P ∈ L.attach.filter (fun P => f P.1 P.2 = 0 ∨ f P.1 P.2 = 2), P.1.Monic :=
    fun P _ => (mem_smallPrimes.mp (hLsub P.2)).1
  have hmonD0' : ∀ P ∈ L.attach.filter (fun P => f P.1 P.2 = 1 ∨ f P.1 P.2 = 2), P.1.Monic :=
    fun P _ => (mem_smallPrimes.mp (hLsub P.2)).1
  have hmonW0 : ∀ P ∈ L.attach.filter (fun P => f P.1 P.2 = 3), P.1.Monic :=
    fun P _ => (mem_smallPrimes.mp (hLsub P.2)).1
  have hdegD0 : (tripleD0 L f).natDegree = ∑ P ∈ L.attach, if f P.1 P.2 = 0 ∨ f P.1 P.2 = 2 then P.1.natDegree else 0 := by
    rw [tripleD0, Polynomial.natDegree_prod_of_monic _ _ hmonD0, Finset.sum_filter]
  have hdegD0' : (tripleD0' L f).natDegree = ∑ P ∈ L.attach, if f P.1 P.2 = 1 ∨ f P.1 P.2 = 2 then P.1.natDegree else 0 := by
    rw [tripleD0', Polynomial.natDegree_prod_of_monic _ _ hmonD0', Finset.sum_filter]
  have hdegW0 : (tripleW0 L f).natDegree = ∑ P ∈ L.attach, if f P.1 P.2 = 3 then P.1.natDegree else 0 := by
    rw [tripleW0, Polynomial.natDegree_prod_of_monic _ _ hmonW0, Finset.sum_filter]
  have hprod_inv : ∀ (g : {P // P ∈ L} → ℕ),
      (∏ P ∈ L.attach, (q ^ g P)⁻¹) = (q ^ (∑ P ∈ L.attach, g P))⁻¹ := fun g => by
    rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod_inv, hprod_inv, hprod_inv, ← hdegD0, ← hdegD0', ← hdegW0]
  have hW_euler : (∏ P ∈ L.attach, if f P.1 P.2 = 3 then 1 - (q ^ P.1.natDegree)⁻¹ else 1) =
      ∏ P ∈ factorSet (tripleW0 L f), (1 - (q ^ P.natDegree)⁻¹) := by
    rw [← Finset.prod_filter, factorSet_tripleW0 hLsub f, Finset.prod_image]
    intro a _ b _ h; exact Subtype.ext h
  rw [hW_euler]
  have hpow : (q ^ (tripleD0 L f).natDegree)⁻¹ * (q ^ (tripleD0' L f).natDegree)⁻¹ * (q ^ (tripleW0 L f).natDegree)⁻¹ =
      (q ^ ((tripleD0 L f).natDegree + (tripleD0' L f).natDegree + (tripleW0 L f).natDegree))⁻¹ := by
    rw [pow_add, pow_add, mul_inv, mul_inv]
  rw [hpow]

theorem prod_hitProb_eq_sum_pi {L : Finset K[X]} (h : K[X]) :
    (∏ P ∈ L, hitProb K h P) =
      ∑ f ∈ L.pi (primeChoices h),
        (∏ P ∈ L.attach, choiceSign (f P.1 P.2)) * (∏ P ∈ L.attach, choiceProb K P.1 (f P.1 P.2)) := by
  have h1 : (∏ P ∈ L, hitProb K h P) = ∏ P ∈ L, ∑ c ∈ primeChoices h P, choiceSign c * choiceProb K P c :=
    Finset.prod_congr rfl fun P _ => hitProb_eq_sum_choiceProb h P
  rw [h1, Finset.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib]

theorem prod_badAt_eq_sum_triples {y d₂ c₀ : ℕ} {L : Finset K[X]} (hLsub : L ⊆ smallPrimes (F := K) y)
    (h : K[X]) (p : OddTwin.M K d₂ × OddTwin.M K c₀) :
    (if ∀ P ∈ L, badAt h p P then (1 : ℝ) else 0) =
      ∑ f ∈ L.pi (primeChoices h),
        (∏ P ∈ L.attach, choiceSign (f P.1 P.2)) *
          (if tripleD0 L f ∣ p.2.val ∧ tripleD0' L f ∣ p.1.val ∧ tripleW0 L f ∣ p.1.val * p.2.val - h
           then (1 : ℝ) else 0) := by
  have hprod_ind : (if ∀ P ∈ L, badAt h p P then (1 : ℝ) else 0) =
      ∏ P ∈ L, if badAt h p P then (1 : ℝ) else 0 := by
    by_cases hall : ∀ P ∈ L, badAt h p P
    · rw [if_pos hall]; exact (Finset.prod_eq_one fun P hP => if_pos (hall P hP)).symm
    · rw [if_neg hall]; push Not at hall
      obtain ⟨P, hP, hnb⟩ := hall
      exact (Finset.prod_eq_zero hP (if_neg hnb)).symm
  rw [hprod_ind]
  have h1 : (∏ P ∈ L, if badAt h p P then (1 : ℝ) else 0) =
      ∏ P ∈ L, ∑ c ∈ primeChoices h P, choiceSign c * (if choiceCond h p P c then (1 : ℝ) else 0) :=
    Finset.prod_congr rfl fun P _ => badAt_ind_eq_sum_choices h p P
  rw [h1, Finset.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  have hiff : (∀ P ∈ L.attach, choiceCond h p P.1 (f P.1 P.2)) ↔
      (tripleD0 L f ∣ p.2.val ∧ tripleD0' L f ∣ p.1.val ∧ tripleW0 L f ∣ p.1.val * p.2.val - h) := by
    rw [tripleD0, prod_attach_filter_dvd_iff hLsub,
      tripleD0', prod_attach_filter_dvd_iff hLsub,
      tripleW0, prod_attach_filter_dvd_iff hLsub]
    constructor
    · intro hall
      refine ⟨fun P hP => ?_, fun P hP => ?_, fun P hP => ?_⟩
      · have hc := hall P (mem_attach _ _)
        rcases (mem_filter.mp hP).2 with h0 | h2
        · rw [h0] at hc; exact hc
        · rw [h2] at hc; exact hc.1
      · have hc := hall P (mem_attach _ _)
        rcases (mem_filter.mp hP).2 with h1 | h2
        · rw [h1] at hc; exact hc
        · rw [h2] at hc; exact hc.2
      · have hc := hall P (mem_attach _ _)
        have h3 := (mem_filter.mp hP).2
        rw [h3] at hc; exact hc
    · rintro ⟨hD0, hD0', hW0⟩ P _
      generalize hc : f P.1 P.2 = c
      fin_cases c <;> simp only [choiceCond]
      · exact hD0 P (mem_filter.mpr ⟨mem_attach _ _, Or.inl hc⟩)
      · exact hD0' P (mem_filter.mpr ⟨mem_attach _ _, Or.inl hc⟩)
      · exact ⟨hD0 P (mem_filter.mpr ⟨mem_attach _ _, Or.inr hc⟩),
               hD0' P (mem_filter.mpr ⟨mem_attach _ _, Or.inr hc⟩)⟩
      · exact hW0 P (mem_filter.mpr ⟨mem_attach _ _, hc⟩)
  by_cases hall : ∀ P ∈ L.attach, choiceCond h p P.1 (f P.1 P.2)
  · rw [if_pos (hiff.mp hall)]
    exact Finset.prod_eq_one fun P hP => if_pos (hall P hP)
  · rw [if_neg (fun h => hall (hiff.mpr h))]; push Not at hall
    obtain ⟨P, hP, hnc⟩ := hall
    exact Finset.prod_eq_zero hP (if_neg hnc)

end

end Conjectures.Goldbach.DswProp26Bridge

