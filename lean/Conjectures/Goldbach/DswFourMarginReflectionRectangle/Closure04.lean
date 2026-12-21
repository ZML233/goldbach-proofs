import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Basic
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.ExactIdentities
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Helpers
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Engine
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure01
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure02
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure03

/-
Copyright (c) 2026 Changlong Du. All rights reserved.
Released under the MIT License (adapted from 429349613/fq-char3-two-point-chowla,
commit d994ebab3f4e2baceafb299592dad49486b52fb1).
-/

set_option maxHeartbeats 2000000 in
section
open scoped BigOperators Classical Polynomial ComplexConjugate
open Polynomial Finset Filter UniqueFactorizationMonoid
open OddTwin OddTwin.ExactIdentities OddTwin.Char3SingleRowAndReflection OddTwin.Char3ReflectionEngine
open Cslib.NumberTheory

namespace OddTwin.Char3Prop26Closure
noncomputable section
variable {F : Type*} [Field F]

/-! ### Section 3: Polynomial Kloosterman Sums, CRT Multiplicativity, Squarefree Weil Bound & Type-I Completion -/

section PolynomialKloostermanWeil

open Cslib.NumberTheory

variable {F : Type*} [Field F]

/-- Every complex additive character on a finite field takes values on the unit circle. -/
lemma norm_addChar_eq_one [Fintype F] (ψ : AddChar F ℂ) (x : F) : ‖ψ x‖ = 1 := by
  have h0 : Fintype.card F • x = 0 := by
    have hpow : (Multiplicative.ofAdd x) ^ Fintype.card (Multiplicative F) = 1 := pow_card_eq_one
    have hcard : Fintype.card (Multiplicative F) = Fintype.card F :=
      Fintype.card_congr Multiplicative.toAdd
    rw [hcard, ← ofAdd_nsmul] at hpow
    exact Multiplicative.ofAdd.injective hpow
  have hpow : (ψ x) ^ Fintype.card F = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, h0, AddChar.map_zero_eq_one]
  have hn : ‖ψ x‖ ^ Fintype.card F = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hn

/-- Nonzero polynomials map to nonzero Laurent series at infinity. -/
theorem atInfinity_ne_zero' {A : F[X]} (hA : A ≠ 0) : atInfinity F A ≠ 0 := by
  intro hh
  have h := atInfinity_coeff_neg F A A.natDegree
  rw [hh, coeff_natDegree, HahnSeries.coeff_zero] at h
  exact (leadingCoeff_ne_zero.mpr hA) h.symm

/-- **Partial-Fraction Splitting of `residueCoeff` for Coprime Monic Moduli**:
For monic `M₁, M₂` with Bézout relation `u₁ * M₂ + u₂ * M₁ = 1`,
`residueCoeff F (M₁ * M₂) A = residueCoeff F M₁ (u₁ * A) + residueCoeff F M₂ (u₂ * A)`. -/
theorem residueCoeff_mul_partial_fraction {M₁ M₂ u₁ u₂ : F[X]}
    (h1 : M₁.Monic) (h2 : M₂.Monic) (hbez : u₁ * M₂ + u₂ * M₁ = 1) (A : F[X]) :
    residueCoeff F (M₁ * M₂) A =
      residueCoeff F M₁ (u₁ * A) + residueCoeff F M₂ (u₂ * A) := by
  rw [residueCoeff_eq_laurent_atInfinity F (h1.mul h2),
    residueCoeff_eq_laurent_atInfinity F h1,
    residueCoeff_eq_laurent_atInfinity F h2,
    ← HahnSeries.coeff_add]
  congr 1
  have h1ne : atInfinity F M₁ ≠ 0 := atInfinity_ne_zero' h1.ne_zero
  have h2ne : atInfinity F M₂ ≠ 0 := atInfinity_ne_zero' h2.ne_zero
  have hbezL : atInfinity F u₁ * atInfinity F M₂ + atInfinity F u₂ * atInfinity F M₁ = 1 := by
    rw [← map_mul, ← map_mul, ← map_add, hbez, map_one]
  rw [map_mul, map_mul, map_mul]
  field_simp [h1ne, h2ne]
  linear_combination -atInfinity F A * hbezL

/-- Multiplicative part-fraction splitting of `residueChar` for coprime monic moduli. -/
theorem residueChar_mul_partial_fraction (ψ : AddChar F ℂ) {M₁ M₂ u₁ u₂ : F[X]}
    (h1 : M₁.Monic) (h2 : M₂.Monic) (hbez : u₁ * M₂ + u₂ * M₁ = 1) (A : F[X]) :
    residueChar F ψ (M₁ * M₂) A =
      residueChar F ψ M₁ (u₁ * A) * residueChar F ψ M₂ (u₂ * A) := by
  unfold residueChar
  rw [residueCoeff_mul_partial_fraction h1 h2 hbez A, ψ.map_add_eq_mul]

/-- Explicit modular inverse of `x` modulo `M` in `F[X]`, normalized so that
`M ∣ x * polyModInv M x - 1` whenever `IsCoprime x M`. -/
noncomputable def polyModInv (M x : F[X]) : F[X] :=
  EuclideanDomain.gcdA x M * C (EuclideanDomain.gcd x M).leadingCoeff⁻¹

/-- Adding a multiple of a monic polynomial does not change `modByMonic`. -/
lemma add_mul_modByMonic {Q B k : F[X]} (hQ : Q.Monic) :
    (B + Q * k) %ₘ Q = B %ₘ Q := by
  rw [add_modByMonic, (modByMonic_eq_zero_iff_dvd hQ).mpr (dvd_mul_right Q k), add_zero]

/-- Whenever `IsCoprime x M`, `M ∣ x * polyModInv M x - 1`. -/
theorem dvd_mul_polyModInv_sub_one {M x : F[X]} (hcop : IsCoprime x M) :
    M ∣ x * polyModInv M x - 1 := by
  have hunit : IsUnit (EuclideanDomain.gcd x M) := by
    obtain ⟨a, b, hab⟩ := hcop
    refine isUnit_of_dvd_one ?_
    rw [← hab]
    exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left x M) a)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right x M) b)
  obtain ⟨c, hcU, hc⟩ := Polynomial.isUnit_iff.mp hunit
  have hlc : (EuclideanDomain.gcd x M).leadingCoeff = c := by rw [← hc, leadingCoeff_C]
  have hcne : c ≠ 0 := isUnit_iff_ne_zero.mp hcU
  have hbez := EuclideanDomain.gcd_eq_gcd_ab x M
  refine ⟨-(EuclideanDomain.gcdB x M * C c⁻¹), ?_⟩
  unfold polyModInv
  rw [hlc]
  have hmul : C c * C c⁻¹ = (1 : F[X]) := by rw [← map_mul, mul_inv_cancel₀ hcne, map_one]
  linear_combination C c⁻¹ * hbez.symm + C c⁻¹ * hc.symm + hmul

/-- Two congruent polynomials modulo a monic `M` give the same `residueChar`. -/
theorem residueChar_eq_of_dvd_sub (ψ : AddChar F ℂ) {M A B : F[X]} (hM : M.Monic)
    (hdvd : M ∣ A - B) :
    residueChar F ψ M A = residueChar F ψ M B := by
  unfold residueChar residueCoeff
  obtain ⟨k, hk⟩ := hdvd
  have hAB : A = B + M * k := by linear_combination hk
  rw [hAB, add_mul_modByMonic hM]

/-- If `M ∣ x * y - 1` and `IsCoprime x M`, then `M ∣ y - polyModInv M x`. -/
theorem dvd_sub_polyModInv_of_mul_sub_one {M x y : F[X]} (hcop : IsCoprime x M)
    (hy : M ∣ x * y - 1) :
    M ∣ y - polyModInv M x := by
  have h1 := dvd_mul_polyModInv_sub_one hcop
  have h2 : M ∣ x * (y - polyModInv M x) := by
    have : x * (y - polyModInv M x) = (x * y - 1) - (x * polyModInv M x - 1) := by ring
    rw [this]; exact dvd_sub hy h1
  exact hcop.symm.dvd_of_dvd_mul_left h2

/-- Polynomial Kloosterman sum modulo `M ∈ F[X]`:
`K_M(a, b; ψ) = ∑_{x ∈ (V F (deg M))ˣ} e_M(a * x + b * x⁻¹)`. -/
noncomputable def polyKloostermanSum [Fintype F] (ψ : AddChar F ℂ) (M a b : F[X]) : ℂ :=
  ∑ x ∈ (Finset.univ : Finset (V F M.natDegree)).filter (fun x => IsCoprime x.val M),
    residueChar F ψ M (a * x.val + b * polyModInv M x.val)

/-- `polyKloostermanSum` at `M = 1` equals `1`. -/
theorem polyKloostermanSum_one [Fintype F] (ψ : AddChar F ℂ) (a b : F[X]) :
    polyKloostermanSum ψ (1 : F[X]) a b = 1 := by
  unfold polyKloostermanSum
  have hdeg : (1 : F[X]).natDegree = 0 := natDegree_one
  have hcard : ((Finset.univ : Finset (V F (1 : F[X]).natDegree)).filter
      (fun x => IsCoprime x.val 1)) = {0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _
      apply Subtype.ext
      have hx : x.val.degree < ((0 : ℕ) : WithBot ℕ) := by
        simpa [hdeg] using Polynomial.mem_degreeLT.mp x.2
      by_contra hne
      rw [degree_eq_natDegree hne, Nat.cast_lt] at hx
      omega
    · intro hx; rw [hx]; exact isCoprime_one_right
  rw [hcard, Finset.sum_singleton]
  unfold residueChar residueCoeff
  simp [Polynomial.modByMonic_one]

/-- **Exact CRT Multiplicativity of Polynomial Kloosterman Sums**:
For coprime monic `M₁, M₂` with `u₁ * M₂ + u₂ * M₁ = 1`,
`polyKloostermanSum ψ (M₁ * M₂) a b =
  polyKloostermanSum ψ M₁ (u₁ * a) (u₁ * b) * polyKloostermanSum ψ M₂ (u₂ * a) (u₂ * b)`. -/
theorem polyKloostermanSum_mul_of_coprime [Fintype F] (ψ : AddChar F ℂ) {M₁ M₂ u₁ u₂ : F[X]}
    (h1 : M₁.Monic) (h2 : M₂.Monic) (hbez : u₁ * M₂ + u₂ * M₁ = 1) (a b : F[X]) :
    polyKloostermanSum ψ (M₁ * M₂) a b =
      polyKloostermanSum ψ M₁ (u₁ * a) (u₁ * b) *
      polyKloostermanSum ψ M₂ (u₂ * a) (u₂ * b) := by
  classical
  let U12 := (Finset.univ : Finset (V F (M₁ * M₂).natDegree)).filter
    (fun x => IsCoprime x.val (M₁ * M₂))
  let U1 := (Finset.univ : Finset (V F M₁.natDegree)).filter (fun x => IsCoprime x.val M₁)
  let U2 := (Finset.univ : Finset (V F M₂.natDegree)).filter (fun x => IsCoprime x.val M₂)
  have hmem_mod : ∀ {M : F[X]} (hM : M.Monic) (f : F[X]), f %ₘ M ∈ V F M.natDegree := fun hM f =>
    Polynomial.mem_degreeLT.mpr (by
      have h := degree_modByMonic_lt f hM
      rwa [degree_eq_natDegree hM.ne_zero] at h)
  -- CRT projection `U12 → U1 × U2`.
  let proj : V F (M₁ * M₂).natDegree → V F M₁.natDegree × V F M₂.natDegree := fun x =>
    (⟨x.val %ₘ M₁, hmem_mod h1 x.val⟩, ⟨x.val %ₘ M₂, hmem_mod h2 x.val⟩)
  -- Helper: `IsCoprime (f %ₘ M) M ↔ IsCoprime f M`.
  have hcop_mod : ∀ {M : F[X]} (hM : M.Monic) (f : F[X]), IsCoprime (f %ₘ M) M ↔ IsCoprime f M := by
    intro M _ f
    have hdiv := modByMonic_add_div f M
    constructor
    · rintro ⟨s, t, hst⟩
      refine ⟨s, t - s * (f /ₘ M), ?_⟩
      linear_combination hst - s * hdiv
    · rintro ⟨s, t, hst⟩
      refine ⟨s, t + s * (f /ₘ M), ?_⟩
      linear_combination hst + s * hdiv
  have hcop12 : IsCoprime M₁ M₂ := ⟨u₂, u₁, by linear_combination hbez⟩
  have hterm_eq : ∀ x ∈ U12,
      residueChar F ψ (M₁ * M₂) (a * x.val + b * polyModInv (M₁ * M₂) x.val) =
        residueChar F ψ M₁ (u₁ * a * (proj x).1.val + u₁ * b * polyModInv M₁ (proj x).1.val) *
        residueChar F ψ M₂ (u₂ * a * (proj x).2.val + u₂ * b * polyModInv M₂ (proj x).2.val) := by
    intro x hx
    have hcx : IsCoprime x.val (M₁ * M₂) := (Finset.mem_filter.mp hx).2
    have hcx1 : IsCoprime x.val M₁ := hcx.of_mul_right_left
    have hcx2 : IsCoprime x.val M₂ := hcx.of_mul_right_right
    have hcx1' : IsCoprime (x.val %ₘ M₁) M₁ := (hcop_mod h1 x.val).mpr hcx1
    have hcx2' : IsCoprime (x.val %ₘ M₂) M₂ := (hcop_mod h2 x.val).mpr hcx2
    have hinv12 := dvd_mul_polyModInv_sub_one hcx
    have hinv1 : M₁ ∣ polyModInv (M₁ * M₂) x.val - polyModInv M₁ (x.val %ₘ M₁) := by
      refine dvd_sub_polyModInv_of_mul_sub_one hcx1' ?_
      have hsub : (x.val %ₘ M₁) * polyModInv (M₁ * M₂) x.val - 1 =
          (x.val * polyModInv (M₁ * M₂) x.val - 1) - M₁ * ((x.val /ₘ M₁) * polyModInv (M₁ * M₂) x.val) := by
        linear_combination polyModInv (M₁ * M₂) x.val * modByMonic_add_div x.val M₁
      rw [hsub]
      exact dvd_sub (dvd_trans (dvd_mul_right M₁ M₂) hinv12) (dvd_mul_right M₁ _)
    have hinv2 : M₂ ∣ polyModInv (M₁ * M₂) x.val - polyModInv M₂ (x.val %ₘ M₂) := by
      refine dvd_sub_polyModInv_of_mul_sub_one hcx2' ?_
      have hsub : (x.val %ₘ M₂) * polyModInv (M₁ * M₂) x.val - 1 =
          (x.val * polyModInv (M₁ * M₂) x.val - 1) - M₂ * ((x.val /ₘ M₂) * polyModInv (M₁ * M₂) x.val) := by
        linear_combination polyModInv (M₁ * M₂) x.val * modByMonic_add_div x.val M₂
      rw [hsub]
      exact dvd_sub (dvd_trans (dvd_mul_left M₂ M₁) hinv12) (dvd_mul_right M₂ _)
    have hdx1 : M₁ ∣ x.val - x.val %ₘ M₁ := ⟨x.val /ₘ M₁, by linear_combination (modByMonic_add_div x.val M₁).symm⟩
    have hdx2 : M₂ ∣ x.val - x.val %ₘ M₂ := ⟨x.val /ₘ M₂, by linear_combination (modByMonic_add_div x.val M₂).symm⟩
    rw [residueChar_mul_partial_fraction ψ h1 h2 hbez]
    congr 1
    · refine residueChar_eq_of_dvd_sub ψ h1 ?_
      have hrew : u₁ * (a * x.val + b * polyModInv (M₁ * M₂) x.val) -
          (u₁ * a * (x.val %ₘ M₁) + u₁ * b * polyModInv M₁ (x.val %ₘ M₁)) =
          u₁ * a * (x.val - x.val %ₘ M₁) + u₁ * b * (polyModInv (M₁ * M₂) x.val - polyModInv M₁ (x.val %ₘ M₁)) := by
        ring
      rw [hrew]
      exact dvd_add (dvd_mul_of_dvd_right hdx1 _) (dvd_mul_of_dvd_right hinv1 _)
    · refine residueChar_eq_of_dvd_sub ψ h2 ?_
      have hrew : u₂ * (a * x.val + b * polyModInv (M₁ * M₂) x.val) -
          (u₂ * a * (x.val %ₘ M₂) + u₂ * b * polyModInv M₂ (x.val %ₘ M₂)) =
          u₂ * a * (x.val - x.val %ₘ M₂) + u₂ * b * (polyModInv (M₁ * M₂) x.val - polyModInv M₂ (x.val %ₘ M₂)) := by
        ring
      rw [hrew]
      exact dvd_add (dvd_mul_of_dvd_right hdx2 _) (dvd_mul_of_dvd_right hinv2 _)
  unfold polyKloostermanSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' proj
    (fun p => ⟨(p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) %ₘ (M₁ * M₂), hmem_mod (h1.mul h2) _⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hcx := (Finset.mem_filter.mp hx).2
    exact Finset.mem_product.mpr ⟨
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcop_mod h1 x.val).mpr hcx.of_mul_right_left⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcop_mod h2 x.val).mpr hcx.of_mul_right_right⟩⟩
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hc1 := (Finset.mem_filter.mp hp1).2
    have hc2 := (Finset.mem_filter.mp hp2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcop_mod (h1.mul h2) _).mpr ?_⟩
    refine IsCoprime.mul_right ?_ ?_
    · have hd : p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁ =
          p.1.val + M₁ * (p.2.val * u₂ - p.1.val * u₂) := by linear_combination p.1.val * hbez
      rw [hd]
      obtain ⟨s, t, hst⟩ := hc1
      exact ⟨s, t - s * (p.2.val * u₂ - p.1.val * u₂), by linear_combination hst⟩
    · have hd : p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁ =
          p.2.val + M₂ * (p.1.val * u₁ - p.2.val * u₁) := by linear_combination p.2.val * hbez
      rw [hd]
      obtain ⟨s, t, hst⟩ := hc2
      exact ⟨s, t - s * (p.1.val * u₁ - p.2.val * u₁), by linear_combination hst⟩
  · intro x _
    apply Subtype.ext
    have hd1 : M₁ ∣ (x.val %ₘ M₁) * u₁ * M₂ + (x.val %ₘ M₂) * u₂ * M₁ - x.val := by
      have h1' : M₁ ∣ x.val %ₘ M₁ - x.val := ⟨-(x.val /ₘ M₁), by linear_combination modByMonic_add_div x.val M₁⟩
      have hrew : (x.val %ₘ M₁) * u₁ * M₂ + (x.val %ₘ M₂) * u₂ * M₁ - x.val =
          (x.val %ₘ M₁ - x.val) + M₁ * ((x.val %ₘ M₂) * u₂ - (x.val %ₘ M₁) * u₂) := by
        linear_combination (x.val %ₘ M₁) * hbez
      rw [hrew]; exact dvd_add h1' (dvd_mul_right M₁ _)
    have hd2 : M₂ ∣ (x.val %ₘ M₁) * u₁ * M₂ + (x.val %ₘ M₂) * u₂ * M₁ - x.val := by
      have h2' : M₂ ∣ x.val %ₘ M₂ - x.val := ⟨-(x.val /ₘ M₂), by linear_combination modByMonic_add_div x.val M₂⟩
      have hrew : (x.val %ₘ M₁) * u₁ * M₂ + (x.val %ₘ M₂) * u₂ * M₁ - x.val =
          (x.val %ₘ M₂ - x.val) + M₂ * ((x.val %ₘ M₁) * u₁ - (x.val %ₘ M₂) * u₁) := by
        linear_combination (x.val %ₘ M₂) * hbez
      rw [hrew]; exact dvd_add h2' (dvd_mul_right M₂ _)
    have hd12 : M₁ * M₂ ∣ (x.val %ₘ M₁) * u₁ * M₂ + (x.val %ₘ M₂) * u₂ * M₁ - x.val :=
      hcop12.mul_dvd hd1 hd2
    obtain ⟨k, hk⟩ := hd12
    have hEq : (x.val %ₘ M₁) * u₁ * M₂ + (x.val %ₘ M₂) * u₂ * M₁ = x.val + (M₁ * M₂) * k := by
      linear_combination hk
    dsimp only [proj]
    rw [hEq, add_mul_modByMonic (h1.mul h2)]
    refine (modByMonic_eq_self_iff (h1.mul h2)).mpr ?_
    rw [degree_eq_natDegree (h1.mul h2).ne_zero]
    exact Polynomial.mem_degreeLT.mp x.2
  · intro p _
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · have h1' : M₁ ∣ (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) %ₘ (M₁ * M₂) - p.1.val := by
        have hrem : M₁ * M₂ ∣ (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) %ₘ (M₁ * M₂) -
            (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) :=
          ⟨-((p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) /ₘ (M₁ * M₂)),
            by linear_combination modByMonic_add_div (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) (M₁ * M₂)⟩
        have hmod1 : M₁ ∣ (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) - p.1.val :=
          ⟨p.2.val * u₂ - p.1.val * u₂, by linear_combination p.1.val * hbez⟩
        have hsum : (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) %ₘ (M₁ * M₂) - p.1.val =
            ((p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) %ₘ (M₁ * M₂) - (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁)) +
            ((p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) - p.1.val) := by ring
        rw [hsum]; exact dvd_add (dvd_trans (dvd_mul_right M₁ M₂) hrem) hmod1
      obtain ⟨k, hk⟩ := h1'
      have hEq : (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) %ₘ (M₁ * M₂) = p.1.val + M₁ * k := by
        linear_combination hk
      dsimp only [proj]
      rw [hEq, add_mul_modByMonic h1]
      refine (modByMonic_eq_self_iff h1).mpr ?_
      rw [degree_eq_natDegree h1.ne_zero]
      exact Polynomial.mem_degreeLT.mp p.1.2
    · have h2' : M₂ ∣ (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) %ₘ (M₁ * M₂) - p.2.val := by
        have hrem : M₁ * M₂ ∣ (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) %ₘ (M₁ * M₂) -
            (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) :=
          ⟨-((p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) /ₘ (M₁ * M₂)),
            by linear_combination modByMonic_add_div (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) (M₁ * M₂)⟩
        have hmod2 : M₂ ∣ (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) - p.2.val :=
          ⟨p.1.val * u₁ - p.2.val * u₁, by linear_combination p.2.val * hbez⟩
        have hsum : (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) %ₘ (M₁ * M₂) - p.2.val =
            ((p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) %ₘ (M₁ * M₂) - (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁)) +
            ((p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) - p.2.val) := by ring
        rw [hsum]; exact dvd_add (dvd_trans (dvd_mul_left M₂ M₁) hrem) hmod2
      obtain ⟨k, hk⟩ := h2'
      have hEq : (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) %ₘ (M₁ * M₂) = p.2.val + M₂ * k := by
        linear_combination hk
      dsimp only [proj]
      rw [hEq, add_mul_modByMonic h2]
      refine (modByMonic_eq_self_iff h2).mpr ?_
      rw [degree_eq_natDegree h2.ne_zero]
      exact Polynomial.mem_degreeLT.mp p.2.2
  · intro x hx
    exact hterm_eq x hx

/-- **Unconditional Weil Bound for Polynomial Kloosterman Sums Modulo a Monic Irreducible `P`**:
For every monic irreducible `P ∈ F[X]`, nontrivial `ψ ≠ 1`, and arbitrary `a, b ∈ F[X]`:
`‖polyKloostermanSum ψ P a b‖ ≤ 2 * √(q^(deg P)) * √(q^(deg gcd(P, gcd a b)))`. -/
theorem norm_polyKloostermanSum_irreducible_le [Fintype F] {P : F[X]}
    (hPm : P.Monic) (hPi : Irreducible P) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (a b : F[X]) :
    ‖polyKloostermanSum ψ P a b‖ ≤
      2 * Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) *
        Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd P (EuclideanDomain.gcd a b)).natDegree) := by
  classical
  have hPpos : 0 < P.natDegree := by
    by_contra h0
    have h0' : P.natDegree = 0 := by omega
    exact hPi.not_isUnit (eq_one_of_monic_natDegree_zero hPm h0' ▸ isUnit_one)
  by_cases hdiv : P ∣ a ∧ P ∣ b
  · -- Degenerate case `P ∣ a ∧ P ∣ b`: `deg gcd(P, gcd a b) = deg P`, trivial bound `≤ q^(deg P) ≤ 2 q^(deg P)`.
    have hPdvd : P ∣ EuclideanDomain.gcd P (EuclideanDomain.gcd a b) :=
      EuclideanDomain.dvd_gcd dvd_rfl (EuclideanDomain.dvd_gcd hdiv.1 hdiv.2)
    have hgcd_ne : EuclideanDomain.gcd P (EuclideanDomain.gcd a b) ≠ 0 := fun hz =>
      hPm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left P _))
    have hdeg_ge : P.natDegree ≤ (EuclideanDomain.gcd P (EuclideanDomain.gcd a b)).natDegree :=
      natDegree_le_of_dvd hPdvd hgcd_ne
    have htriv : ‖polyKloostermanSum ψ P a b‖ ≤ (Fintype.card F : ℝ) ^ P.natDegree := by
      unfold polyKloostermanSum
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ x ∈ (Finset.univ : Finset (V F P.natDegree)).filter (fun x => IsCoprime x.val P),
            ‖residueChar F ψ P (a * x.val + b * polyModInv P x.val)‖
          ≤ ∑ _x ∈ (Finset.univ : Finset (V F P.natDegree)).filter (fun x => IsCoprime x.val P), (1 : ℝ) :=
            Finset.sum_le_sum fun x _ => by
              rw [residueChar, norm_addChar_eq_one ψ _]
        _ ≤ (Fintype.card (V F P.natDegree) : ℝ) := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast Finset.card_filter_le _ _
        _ = (Fintype.card F : ℝ) ^ P.natDegree := by rw [card_V, Nat.cast_pow]
    have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
    have hpow_le : (Fintype.card F : ℝ) ^ P.natDegree ≤
        (Fintype.card F : ℝ) ^ (EuclideanDomain.gcd P (EuclideanDomain.gcd a b)).natDegree :=
      pow_le_pow_right₀ hq1 hdeg_ge
    have hsq : Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) *
        Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) = (Fintype.card F : ℝ) ^ P.natDegree :=
      Real.mul_self_sqrt (by positivity)
    have hle_rhs : (Fintype.card F : ℝ) ^ P.natDegree ≤
        2 * Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) *
          Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd P (EuclideanDomain.gcd a b)).natDegree) := by
      have hrt := Real.sqrt_le_sqrt hpow_le
      nlinarith [Real.sqrt_nonneg ((Fintype.card F : ℝ) ^ P.natDegree), hsq]
    exact htriv.trans hle_rhs
  · -- Nondegenerate case `¬ P ∣ a ∨ ¬ P ∣ b`: transfer to `AdjoinRoot P` and apply `residue_kloosterman_weil_bound`!
    have : Fact (Irreducible P) := ⟨hPi⟩
    -- Surjectivity of `V F P.natDegree → AdjoinRoot P` gives `Fintype (AdjoinRoot P)`.
    have hsurj : Function.Surjective (fun x : V F P.natDegree => AdjoinRoot.mk P x.val) := by
      intro y
      obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective y
      have hmem : f %ₘ P ∈ V F P.natDegree := Polynomial.mem_degreeLT.mpr (by
        have h := degree_modByMonic_lt f hPm
        rwa [degree_eq_natDegree hPm.ne_zero] at h)
      refine ⟨⟨f %ₘ P, hmem⟩, ?_⟩
      have hsub : f - f %ₘ P = P * (f /ₘ P) := by linear_combination (modByMonic_add_div f P).symm
      rw [← sub_eq_zero, ← map_sub]
      rw [show f %ₘ P - f = -(P * (f /ₘ P)) by linear_combination -hsub, map_neg, map_mul,
        AdjoinRoot.mk_self, zero_mul, neg_zero]
    let : Fintype (AdjoinRoot P) := Fintype.ofSurjective _ hsurj
    -- Lift `residueCoeff F P : F[X] →+ F` to `resP : AdjoinRoot P →+ F`.
    let resHom : F[X] →+ F :=
      { toFun := residueCoeff F P
        map_zero' := by simp [residueCoeff]
        map_add' := fun x y => by simp [residueCoeff, add_modByMonic] }
    have hker : ∀ x ∈ (Ideal.span ({P} : Set F[X])).toAddSubgroup, resHom x = 0 := by
      intro x hx
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hx
      change residueCoeff F P (P * k) = 0
      unfold residueCoeff
      rw [(modByMonic_eq_zero_iff_dvd hPm).mpr (dvd_mul_right P k), coeff_zero]
    let resP : AdjoinRoot P →+ F := QuotientAddGroup.lift (Ideal.span ({P} : Set F[X])).toAddSubgroup resHom hker
    have hresP_mk : ∀ f : F[X], resP (AdjoinRoot.mk P f) = residueCoeff F P f := fun _ => rfl
    let ψP : AddChar (AdjoinRoot P) ℂ := ψ.compAddMonoidHom resP
    have hψP_ne : ψP ≠ 1 := by
      intro h1
      apply hψ
      ext c
      have hdeg_lt : (monomial (P.natDegree - 1) c).degree < P.degree := by
        rw [degree_eq_natDegree hPm.ne_zero]
        exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast Nat.sub_lt hPpos Nat.zero_lt_one)
      have hrc : residueCoeff F P (monomial (P.natDegree - 1) c) = c := by
        rw [residueCoeff, (modByMonic_eq_self_iff hPm).mpr hdeg_lt, coeff_monomial_same]
      have hval := congrFun (congrArg DFunLike.coe h1) (AdjoinRoot.mk P (monomial (P.natDegree - 1) c))
      simpa [ψP, hresP_mk, hrc] using hval
    have hab : AdjoinRoot.mk P a ≠ 0 ∨ AdjoinRoot.mk P b ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hdiv ⟨Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hboth.1),
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hboth.2)⟩
    -- Identify `polyKloostermanSum ψ P a b = kloostermanSum ψP (mk a) (mk b)`.
    have hEq_kloo : polyKloostermanSum ψ P a b =
        kloostermanSum ψP (AdjoinRoot.mk P a) (AdjoinRoot.mk P b) := by
      unfold polyKloostermanSum kloostermanSum
      let U := (Finset.univ : Finset (V F P.natDegree)).filter (fun x => IsCoprime x.val P)
      have hmk_ne : ∀ x ∈ U, AdjoinRoot.mk P x.val ≠ 0 := by
        intro x hx hz
        have hdvd : P ∣ x.val := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
        have hcop := (Finset.mem_filter.mp hx).2
        have hu : IsUnit P := by
          obtain ⟨s, t, hst⟩ := hcop
          refine isUnit_of_dvd_one ?_
          rw [← hst]
          exact dvd_add (dvd_mul_of_dvd_right hdvd s) (dvd_mul_left P t)
        exact hPi.not_isUnit hu
      let toUnit : V F P.natDegree → (AdjoinRoot P)ˣ := fun x =>
        if hne : AdjoinRoot.mk P x.val ≠ 0 then Units.mk0 (AdjoinRoot.mk P x.val) hne else 1
      let fromUnit : (AdjoinRoot P)ˣ → V F P.natDegree := fun u =>
        Classical.choose (hsurj (u : AdjoinRoot P))
      have hfrom_mk : ∀ u : (AdjoinRoot P)ˣ, AdjoinRoot.mk P (fromUnit u).val = (u : AdjoinRoot P) :=
        fun u => Classical.choose_spec (hsurj (u : AdjoinRoot P))
      refine Finset.sum_nbij' toUnit fromUnit ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hnotdvd : ¬ P ∣ (fromUnit u).val := by
          intro hdvd
          have h0 : AdjoinRoot.mk P (fromUnit u).val = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
          exact u.ne_zero ((hfrom_mk u).symm.trans h0)
        exact (hPi.coprime_iff_not_dvd.mpr hnotdvd).symm
      · intro x hx
        have hne := hmk_ne x hx
        dsimp only [toUnit]
        rw [dite_eq_left hne]
        apply Subtype.ext
        have hmk : AdjoinRoot.mk P (fromUnit (Units.mk0 (AdjoinRoot.mk P x.val) hne)).val =
            AdjoinRoot.mk P x.val := hfrom_mk _
        have hsub0 : AdjoinRoot.mk P ((fromUnit (Units.mk0 (AdjoinRoot.mk P x.val) hne)).val - x.val) = 0 := by
          rw [map_sub, hmk, sub_self]
        have hdvd : P ∣ (fromUnit (Units.mk0 (AdjoinRoot.mk P x.val) hne)).val - x.val :=
          Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hsub0)
        have hdeg_lt : ((fromUnit (Units.mk0 (AdjoinRoot.mk P x.val) hne)).val - x.val).degree < P.degree := by
          rw [degree_eq_natDegree hPm.ne_zero]
          exact (degree_sub_le _ _).trans_lt (max_lt
            (Polynomial.mem_degreeLT.mp (fromUnit _).2) (Polynomial.mem_degreeLT.mp x.2))
        have hdiff0 : (fromUnit (Units.mk0 (AdjoinRoot.mk P x.val) hne)).val - x.val = 0 := by
          by_contra hdiff_ne
          have hle := Polynomial.degree_le_of_dvd hdvd hdiff_ne
          exact not_lt_of_ge hle hdeg_lt
        exact sub_eq_zero.mp hdiff0
      · intro u _
        have hne : AdjoinRoot.mk P (fromUnit u).val ≠ 0 := (hfrom_mk u).symm ▸ u.ne_zero
        dsimp only [toUnit]
        rw [dite_eq_left hne]
        exact Units.ext (hfrom_mk u)
      · intro x hx
        have hne := hmk_ne x hx
        have hcop := (Finset.mem_filter.mp hx).2
        dsimp only [toUnit]
        rw [dite_eq_left hne]
        have hinv_mk : AdjoinRoot.mk P (polyModInv P x.val) = ((Units.mk0 (AdjoinRoot.mk P x.val) hne)⁻¹ : AdjoinRoot P) := by
          have hprod : AdjoinRoot.mk P x.val * AdjoinRoot.mk P (polyModInv P x.val) = 1 := by
            obtain ⟨k, hk⟩ := dvd_mul_polyModInv_sub_one hcop
            have h1 : x.val * polyModInv P x.val = 1 + P * k := by linear_combination hk
            rw [← map_mul, h1, map_add, map_one, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
          have hval : (Units.mk0 (AdjoinRoot.mk P x.val) hne : AdjoinRoot P) = AdjoinRoot.mk P x.val := rfl
          rw [hval]
          exact eq_inv_of_mul_eq_one_right hprod
        have harg : AdjoinRoot.mk P (a * x.val + b * polyModInv P x.val) =
            AdjoinRoot.mk P a * (Units.mk0 (AdjoinRoot.mk P x.val) hne : AdjoinRoot P) +
            AdjoinRoot.mk P b * (((Units.mk0 (AdjoinRoot.mk P x.val) hne)⁻¹ : (AdjoinRoot P)ˣ) : AdjoinRoot P) := by
          rw [map_add, map_mul, map_mul, hinv_mk]; rfl
        rw [← harg]
        change residueChar F ψ P _ = ψ (resP (AdjoinRoot.mk P _))
        rw [hresP_mk]
        rfl
    rw [hEq_kloo]
    have hweil := residue_kloosterman_weil_bound hPm hψP_ne hab
    have hge1 : (1 : ℝ) ≤ Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd P (EuclideanDomain.gcd a b)).natDegree) := by
      have h1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ (EuclideanDomain.gcd P (EuclideanDomain.gcd a b)).natDegree :=
        one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α := F))
      simpa using Real.sqrt_le_sqrt h1
    nlinarith [Real.sqrt_nonneg ((Fintype.card F : ℝ) ^ P.natDegree)]

/-- **Unconditional Squarefree Polynomial Kloosterman Weil Bound over EVERY Finite Field `F`**:
For every monic squarefree `M ∈ F[X]`, nontrivial `ψ ≠ 1`, and arbitrary `a, b ∈ F[X]`:
`‖polyKloostermanSum ψ M a b‖ ≤ 2^{ω(M)} * √(q^(deg M)) * √(q^(deg gcd(M, gcd a b)))`. -/
theorem norm_polyKloostermanSum_squarefree_le [Fintype F] {M : F[X]}
    (hMm : M.Monic) (hMsq : Squarefree M) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (a b : F[X]) :
    ‖polyKloostermanSum ψ M a b‖ ≤
      (2 : ℝ) ^ (AsymmetricRough.factorSet M).card *
        Real.sqrt ((Fintype.card F : ℝ) ^ M.natDegree) *
        Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd M (EuclideanDomain.gcd a b)).natDegree) := by
  -- Induct on `k = (AsymmetricRough.factorSet M).card` for arbitrary `a, b`.
  suffices hgen : ∀ (k : ℕ) (M : F[X]), M.Monic → Squarefree M →
      (AsymmetricRough.factorSet M).card = k → ∀ a b : F[X],
      ‖polyKloostermanSum ψ M a b‖ ≤
        (2 : ℝ) ^ k *
          Real.sqrt ((Fintype.card F : ℝ) ^ M.natDegree) *
          Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd M (EuclideanDomain.gcd a b)).natDegree) by
    exact hgen _ M hMm hMsq rfl a b
  intro k
  induction k with
  | zero =>
    intro M hMm _ hcard a b
    have hM1 : M = 1 := by
      have h0 : AsymmetricRough.factorSet M = ∅ := Finset.card_eq_zero.mp hcard
      have heq := eq_prod_prime_pow_of_subset (S := ∅) (fun _ h => (Finset.notMem_empty _ h).elim)
        hMm (by rw [h0])
      simpa using heq.symm
    subst hM1
    rw [polyKloostermanSum_one, norm_one, pow_zero, one_mul, natDegree_one, pow_zero, Real.sqrt_one, one_mul]
    have hge1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ (EuclideanDomain.gcd (1 : F[X]) (EuclideanDomain.gcd a b)).natDegree :=
      one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α := F))
    have hsqrt1 := Real.sqrt_le_sqrt hge1
    simpa only [Real.sqrt_one] using hsqrt1
  | succ k ih =>
    intro M hMm hMsq hcard a b
    have hne : (AsymmetricRough.factorSet M).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨P, hPmem⟩ := hne
    obtain ⟨hPi, hPm, hPdvd⟩ := (AsymmetricRough.mem_factorSet hMm.ne_zero).mp hPmem
    let M' := M / P
    have hPM' : P * M' = M := EuclideanDomain.mul_div_cancel' hPm.ne_zero hPdvd
    have hM'm : M'.Monic := hPm.of_mul_monic_left (hPM'.symm ▸ hMm)
    have hM'sq : Squarefree M' := (squarefree_mul_iff.mp (hPM' ▸ hMsq)).2.2
    have hcop : IsCoprime P M' := hPi.coprime_iff_not_dvd.mpr fun hPd =>
      hPi.not_isUnit (hMsq P (hPM' ▸ mul_dvd_mul_left P hPd))
    have hcard' : (AsymmetricRough.factorSet M').card = k := by
      have hfs : AsymmetricRough.factorSet M = insert P (AsymmetricRough.factorSet M') := by
        ext p
        rw [AsymmetricRough.mem_factorSet hMm.ne_zero, Finset.mem_insert,
          AsymmetricRough.mem_factorSet hM'm.ne_zero]
        constructor
        · rintro ⟨hpi, hpm, hpd⟩
          rw [← hPM'] at hpd
          rcases hpi.prime.dvd_or_dvd hpd with hd1 | hd2
          · left; exact Polynomial.eq_of_monic_of_associated hpm hPm (hpi.associated_of_dvd hPi hd1)
          · right; exact ⟨hpi, hpm, hd2⟩
        · rintro (rfl | ⟨hpi, hpm, hpd⟩)
          · exact ⟨hPi, hPm, hPdvd⟩
          · exact ⟨hpi, hpm, hpd.trans ⟨P, by rw [mul_comm, hPM']⟩⟩
      have hnotmem : P ∉ AsymmetricRough.factorSet M' := by
        intro hm
        have hP2 : P * P ∣ M := by
          rw [← hPM']
          exact mul_dvd_mul_left P ((AsymmetricRough.mem_factorSet hM'm.ne_zero).mp hm).2.2
        exact hPi.not_isUnit (hMsq P hP2)
      rw [hfs, Finset.card_insert_of_notMem hnotmem] at hcard
      omega
    obtain ⟨u₂, u₁, hbez0⟩ := hcop
    have hbez : u₁ * M' + u₂ * P = 1 := by linear_combination hbez0
    have hsplit := polyKloostermanSum_mul_of_coprime ψ hPm hM'm hbez a b
    rw [hPM'] at hsplit
    have h1 := norm_polyKloostermanSum_irreducible_le hPm hPi hψ (u₁ * a) (u₁ * b)
    have h2 := ih M' hM'm hM'sq hcard' (u₂ * a) (u₂ * b)
    -- Degree identities: `deg M = deg P + deg M'` and `deg gcd(M, gcd a b) = deg gcd(P, gcd(u₁a, u₁b)) + deg gcd(M', gcd(u₂a, u₂b))`.
    have hdegM : M.natDegree = P.natDegree + M'.natDegree := by
      rw [← hPM', hPm.natDegree_mul hM'm]
    have hgcd_deg :
        (EuclideanDomain.gcd P (EuclideanDomain.gcd (u₁ * a) (u₁ * b))).natDegree +
        (EuclideanDomain.gcd M' (EuclideanDomain.gcd (u₂ * a) (u₂ * b))).natDegree =
          (EuclideanDomain.gcd M (EuclideanDomain.gcd a b)).natDegree := by
      let G := EuclideanDomain.gcd a b
      have hu1P : IsCoprime u₁ P := ⟨M', u₂, by linear_combination hbez⟩
      have hu2M' : IsCoprime u₂ M' := ⟨P, u₁, by linear_combination hbez⟩
      have hcop_dvd_left : ∀ {x y z : F[X]}, z ∣ x → IsCoprime x y → IsCoprime z y :=
        fun ⟨k, hk⟩ ⟨s, t, hst⟩ => ⟨s * k, t, by linear_combination hst - s * hk⟩
      have hcop_dvd_right : ∀ {x y z : F[X]}, z ∣ y → IsCoprime x y → IsCoprime x z :=
        fun hdz hxy => (hcop_dvd_left hdz hxy.symm).symm
      -- Show `gcd(P, gcd(u₁ a, u₁ b))` is associated to `gcd(P, G)`.
      have hassoc1 : Associated (EuclideanDomain.gcd P (EuclideanDomain.gcd (u₁ * a) (u₁ * b)))
          (EuclideanDomain.gcd P G) := by
        refine associated_of_dvd_dvd ?_ ?_
        · refine EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _) ?_
          refine EuclideanDomain.dvd_gcd ?_ ?_
          · have hda : EuclideanDomain.gcd P (EuclideanDomain.gcd (u₁ * a) (u₁ * b)) ∣ u₁ * a :=
              (EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_left _ _)
            exact (hcop_dvd_right (EuclideanDomain.gcd_dvd_left _ _) hu1P).symm.dvd_of_dvd_mul_left hda
          · have hdb : EuclideanDomain.gcd P (EuclideanDomain.gcd (u₁ * a) (u₁ * b)) ∣ u₁ * b :=
              (EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_right _ _)
            exact (hcop_dvd_right (EuclideanDomain.gcd_dvd_left _ _) hu1P).symm.dvd_of_dvd_mul_left hdb
        · refine EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _) ?_
          refine EuclideanDomain.dvd_gcd
            (dvd_mul_of_dvd_right ((EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_left _ _)) u₁)
            (dvd_mul_of_dvd_right ((EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_right _ _)) u₁)
      have hassoc2 : Associated (EuclideanDomain.gcd M' (EuclideanDomain.gcd (u₂ * a) (u₂ * b)))
          (EuclideanDomain.gcd M' G) := by
        refine associated_of_dvd_dvd ?_ ?_
        · refine EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _) ?_
          refine EuclideanDomain.dvd_gcd ?_ ?_
          · have hda : EuclideanDomain.gcd M' (EuclideanDomain.gcd (u₂ * a) (u₂ * b)) ∣ u₂ * a :=
              (EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_left _ _)
            exact (hcop_dvd_right (EuclideanDomain.gcd_dvd_left _ _) hu2M').symm.dvd_of_dvd_mul_left hda
          · have hdb : EuclideanDomain.gcd M' (EuclideanDomain.gcd (u₂ * a) (u₂ * b)) ∣ u₂ * b :=
              (EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_right _ _)
            exact (hcop_dvd_right (EuclideanDomain.gcd_dvd_left _ _) hu2M').symm.dvd_of_dvd_mul_left hdb
        · refine EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _) ?_
          refine EuclideanDomain.dvd_gcd
            (dvd_mul_of_dvd_right ((EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_left _ _)) u₂)
            (dvd_mul_of_dvd_right ((EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_right _ _)) u₂)
      have hassoc_prod : Associated (EuclideanDomain.gcd P G * EuclideanDomain.gcd M' G)
          (EuclideanDomain.gcd M G) := by
        have hcop_g : IsCoprime (EuclideanDomain.gcd P G) (EuclideanDomain.gcd M' G) :=
          hcop_dvd_right (EuclideanDomain.gcd_dvd_left _ _)
            (hcop_dvd_left (EuclideanDomain.gcd_dvd_left _ _) ⟨u₂, u₁, hbez0⟩)
        refine associated_of_dvd_dvd ?_ ?_
        · refine EuclideanDomain.dvd_gcd ?_ (hcop_g.mul_dvd (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _))
          rw [← hPM']
          exact mul_dvd_mul (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _)
        · have hGM : EuclideanDomain.gcd M G ∣ P * M' := hPM'.symm ▸ EuclideanDomain.gcd_dvd_left _ _
          have hd1 : EuclideanDomain.gcd M G ∣ EuclideanDomain.gcd P G * M' := by
            have h1' : EuclideanDomain.gcd P G = P * EuclideanDomain.gcdA P G + G * EuclideanDomain.gcdB P G :=
              EuclideanDomain.gcd_eq_gcd_ab P G
            rw [h1', add_mul]
            refine dvd_add ?_ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right M G) _) _)
            rw [show P * EuclideanDomain.gcdA P G * M' = (P * M') * EuclideanDomain.gcdA P G by ring]
            exact dvd_mul_of_dvd_left hGM _
          have hGM' : EuclideanDomain.gcd M G ∣ EuclideanDomain.gcd P G * EuclideanDomain.gcd M' G := by
            have h2' : EuclideanDomain.gcd M' G = M' * EuclideanDomain.gcdA M' G + G * EuclideanDomain.gcdB M' G :=
              EuclideanDomain.gcd_eq_gcd_ab M' G
            rw [h2', mul_add]
            refine dvd_add (by rw [← mul_assoc]; exact dvd_mul_of_dvd_left hd1 _) ?_
            exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right M G) _) _
          exact hGM'
      have hne_gP : EuclideanDomain.gcd P G ≠ 0 := fun hz =>
        hPm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left P G))
      have hne_gM' : EuclideanDomain.gcd M' G ≠ 0 := fun hz =>
        hM'm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left M' G))
      have hd_assoc : ∀ {x y : F[X]}, Associated x y → x.natDegree = y.natDegree := by
        intro x y ⟨u, hu⟩
        obtain ⟨c, hcU, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
        rw [← hu, ← hc, natDegree_mul_C (isUnit_iff_ne_zero.mp hcU)]
      rw [hd_assoc hassoc1, hd_assoc hassoc2, ← natDegree_mul hne_gP hne_gM', hd_assoc hassoc_prod]
    rw [hsplit, norm_mul]
    calc
      ‖polyKloostermanSum ψ P (u₁ * a) (u₁ * b)‖ * ‖polyKloostermanSum ψ M' (u₂ * a) (u₂ * b)‖
        ≤ (2 * Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) *
              Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd P (EuclideanDomain.gcd (u₁ * a) (u₁ * b))).natDegree)) *
            ((2 : ℝ) ^ k * Real.sqrt ((Fintype.card F : ℝ) ^ M'.natDegree) *
              Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd M' (EuclideanDomain.gcd (u₂ * a) (u₂ * b))).natDegree)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (k + 1) *
            (Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) * Real.sqrt ((Fintype.card F : ℝ) ^ M'.natDegree)) *
            (Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd P (EuclideanDomain.gcd (u₁ * a) (u₁ * b))).natDegree) *
              Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd M' (EuclideanDomain.gcd (u₂ * a) (u₂ * b))).natDegree)) := by
          rw [pow_succ]; ring
      _ = (2 : ℝ) ^ (k + 1) * Real.sqrt ((Fintype.card F : ℝ) ^ M.natDegree) *
            Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd M (EuclideanDomain.gcd a b)).natDegree) := by
          rw [← Real.sqrt_mul (by positivity), ← pow_add, ← hdegM,
            ← Real.sqrt_mul (by positivity), ← pow_add, hgcd_deg]

/-- **Unconditional Type-I Monic Kloosterman Completion Bound over EVERY Finite Field `F`**:
For every monic squarefree `Q ∈ M F R₀`, nontrivial `ψ ≠ 1`, `k < R₀`, and ANY frequency `w ∈ F[X]`:
`‖∑_{B ∈ M F k, (B, Q)=1} e_Q(w * B⁻¹)‖ ≤ 2^{ω(Q)} * √(q^{R₀}) * √(q^{deg gcd(Q, w)})`. -/
theorem norm_sum_M_modInv_le_kloosterman [Fintype F] {R₀ k : ℕ} (hk : k < R₀)
    {Q : F[X]} (hQ : Q ∈ M F R₀) (hQsq : Squarefree Q)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (w : F[X]) :
    ‖∑ B ∈ (Finset.univ : Finset (M F k)).filter (fun B => IsCoprime B.val Q),
        residueChar F ψ Q (w * polyModInv Q B.val)‖ ≤
      (2 : ℝ) ^ (AsymmetricRough.factorSet Q).card *
        Real.sqrt ((Fintype.card F : ℝ) ^ R₀) *
        Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q w).natDegree) := by
  classical
  let U := (Finset.univ : Finset (V F Q.natDegree)).filter (fun x => IsCoprime x.val Q)
  have hQR : Q.natDegree = R₀ := hQ.2
  -- Step 1: Identify the sum over `M F k` with a filtered sum over `U ⊆ V F (deg Q)`.
  have hstep1 :
      (∑ B ∈ (Finset.univ : Finset (M F k)).filter (fun B => IsCoprime B.val Q),
          residueChar F ψ Q (w * polyModInv Q B.val)) =
        ∑ x ∈ U, (if x.val %ₘ Q ∈ M F k then (1 : ℂ) else 0) *
          residueChar F ψ Q (w * polyModInv Q x.val) := by
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij'
      (fun B : M F k => ⟨B.val, Polynomial.mem_degreeLT.mpr (by
        rw [degree_eq_natDegree B.2.1.ne_zero, B.2.2, hQR]; exact_mod_cast hk)⟩)
      (fun x : V F Q.natDegree => if hm : x.val ∈ M F k then ⟨x.val, hm⟩ else ⟨X ^ k, monic_X_pow k, natDegree_X_pow k⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro B hB
      have hmod : B.val %ₘ Q = B.val := (modByMonic_eq_self_iff hQ.1).mpr (by
        rw [degree_eq_natDegree B.2.1.ne_zero, degree_eq_natDegree hQ.1.ne_zero, B.2.2, hQR]
        exact_mod_cast hk)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hB).2⟩,
        hmod.symm ▸ B.2⟩
    · intro x hx
      have hmod : x.val %ₘ Q = x.val := (modByMonic_eq_self_iff hQ.1).mpr (by
        rw [degree_eq_natDegree hQ.1.ne_zero]; exact Polynomial.mem_degreeLT.mp x.2)
      have hmemM : x.val ∈ M F k := hmod ▸ (Finset.mem_filter.mp hx).2
      have hcop := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      simp only [dite_eq_left hmemM, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hcop
    · intro B _
      simp only [dite_eq_left B.2]
    · intro x hx
      have hmod : x.val %ₘ Q = x.val := (modByMonic_eq_self_iff hQ.1).mpr (by
        rw [degree_eq_natDegree hQ.1.ne_zero]; exact Polynomial.mem_degreeLT.mp x.2)
      have hmemM : x.val ∈ M F k := hmod ▸ (Finset.mem_filter.mp hx).2
      simp only [dite_eq_left hmemM]
    · intro _ _; rfl
  -- Step 2: Expand `if x %ₘ Q ∈ M F k` via `monic_box_orthogonality_of_nontrivial_char` and swap sums!
  have hstep2 :
      (∑ x ∈ U, (if x.val %ₘ Q ∈ M F k then (1 : ℂ) else 0) *
          residueChar F ψ Q (w * polyModInv Q x.val)) =
        ((Fintype.card F : ℂ) ^ (R₀ - k))⁻¹ *
          ∑ ℓ : V F (R₀ - k), ψ (-(ℓ.val.coeff (R₀ - k - 1))) * polyKloostermanSum ψ Q ℓ.val w := by
    have hexp : ∀ x ∈ U,
        (if x.val %ₘ Q ∈ M F k then (1 : ℂ) else 0) * residueChar F ψ Q (w * polyModInv Q x.val) =
          ((Fintype.card F : ℂ) ^ (R₀ - k))⁻¹ *
            ∑ ℓ : V F (R₀ - k), ψ (-(ℓ.val.coeff (R₀ - k - 1))) *
              residueChar F ψ Q (ℓ.val * x.val + w * polyModInv Q x.val) := by
      intro x _
      rw [monic_box_orthogonality_of_nontrivial_char F ψ hψ hQ hk, mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [mul_assoc]
      congr 1
      unfold residueChar residueCoeff
      rw [add_modByMonic, coeff_add, ψ.map_add_eq_mul]
    rw [Finset.sum_congr rfl hexp, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← Finset.mul_sum]
    rfl
  rw [hstep1, hstep2, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (R₀ - k) := by positivity
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hsum_le :
      ‖∑ ℓ : V F (R₀ - k), ψ (-(ℓ.val.coeff (R₀ - k - 1))) * polyKloostermanSum ψ Q ℓ.val w‖ ≤
        (Fintype.card F : ℝ) ^ (R₀ - k) *
          ((2 : ℝ) ^ (AsymmetricRough.factorSet Q).card *
            Real.sqrt ((Fintype.card F : ℝ) ^ R₀) *
            Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q w).natDegree)) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ ℓ : V F (R₀ - k), ‖ψ (-(ℓ.val.coeff (R₀ - k - 1))) * polyKloostermanSum ψ Q ℓ.val w‖
        ≤ ∑ _ℓ : V F (R₀ - k),
            ((2 : ℝ) ^ (AsymmetricRough.factorSet Q).card *
              Real.sqrt ((Fintype.card F : ℝ) ^ R₀) *
              Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q w).natDegree)) := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          rw [norm_mul, norm_addChar_eq_one ψ _, one_mul]
          have hkl := norm_polyKloostermanSum_squarefree_le hQ.1 hQsq hψ ℓ.val w
          rw [hQR] at hkl
          refine hkl.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (pow_le_pow_right₀ hq1 ?_)) (by positivity))
          have hne_gcd : EuclideanDomain.gcd Q w ≠ 0 := fun hz =>
            hQ.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left Q w))
          exact natDegree_le_of_dvd
            (EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _)
              ((EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_right _ _))) hne_gcd
      _ = (Fintype.card F : ℝ) ^ (R₀ - k) * _ := by
          simp [card_V]
  calc
    ((Fintype.card F : ℝ) ^ (R₀ - k))⁻¹ *
        ‖∑ ℓ : V F (R₀ - k), ψ (-(ℓ.val.coeff (R₀ - k - 1))) * polyKloostermanSum ψ Q ℓ.val w‖
      ≤ ((Fintype.card F : ℝ) ^ (R₀ - k))⁻¹ *
          ((Fintype.card F : ℝ) ^ (R₀ - k) *
            ((2 : ℝ) ^ (AsymmetricRough.factorSet Q).card *
              Real.sqrt ((Fintype.card F : ℝ) ^ R₀) *
              Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q w).natDegree))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (2 : ℝ) ^ (AsymmetricRough.factorSet Q).card *
          Real.sqrt ((Fintype.card F : ℝ) ^ R₀) *
          Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q w).natDegree) := by
        rw [← mul_assoc, inv_mul_cancel₀ hqpos.ne', one_mul]

end PolynomialKloostermanWeil
/-- **Unconditional Zero-Frequency (`t = 0`) Möbius Coprime Sum Bound over EVERY Finite Field `F`**:
Combines `Char3ReflectionEngine.sum_M_moebius_coprime_eq_smooth_sub` with `norm_radicalSmoothWeight_le`:
for every `ε > 0`, there exists `C > 0` such that for EVERY monic `N₀` and EVERY `c' : ℕ`,
`‖∑_{C ∈ M F c', (C, N₀)=1} μ(C)‖ ≤ C * q ^ (ε * (c' + deg N₀))`. -/
theorem zero_frequency_moebius_sum_bound [Fintype F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N₀ : F[X]}, N₀.Monic → ∀ c' : ℕ,
      ‖∑ C ∈ (Finset.univ : Finset (M F c')).filter (fun C => IsCoprime C.val N₀),
          (moebius F C.val : ℂ)‖ ≤
        C * (Fintype.card F : ℝ) ^ (ε * ((c' + N₀.natDegree : ℕ) : ℝ)) := by
  obtain ⟨C₀, hC₀, hrad⟩ := norm_radicalSmoothWeight_le (F := F) hε
  refine ⟨C₀, hC₀, fun {N₀} hN₀ c' => ?_⟩
  rw [sum_M_moebius_coprime_eq_smooth_sub hN₀.ne_zero c']
  exact hrad N₀ hN₀.ne_zero c'

/-! ### Section 5: Unconditional Type-I / Weak Type-II Reflection Bounds and Exact `concrete_prop26_reflection` Closure Assembly -/

section Prop26ClosureAssembly

variable {F : Type*} [Field F]

/-- Elementary divisor-gcd moment over nonzero shifts `t ∈ V F H \ {0}`:
`∑_{0 ≠ t ∈ V F H} √(q^(deg gcd(Q, t))) ≤ τ(Q) * q^H` for every monic `Q` and `0 < H`. -/
theorem sum_V_ne_zero_sqrt_gcd_le [Fintype F] {Q : F[X]} (hQm : Q.Monic) (H : ℕ) :
    (∑ t ∈ (Finset.univ : Finset (V F H)).filter (fun t => t.val ≠ 0),
        Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q t.val).natDegree)) ≤
      ((monicDivisors Q).card : ℝ) * (Fintype.card F : ℝ) ^ H := by
  classical
  let Tnz := (Finset.univ : Finset (V F H)).filter (fun t => t.val ≠ 0)
  let Fiber (g : F[X]) := Tnz.filter (fun t => normalize (EuclideanDomain.gcd Q t.val) = g)
  have hpart :
      (∑ t ∈ Tnz, Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q t.val).natDegree)) =
        ∑ g ∈ monicDivisors Q,
          ∑ t ∈ Fiber g, Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q t.val).natDegree) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext t
      simp only [Finset.mem_biUnion, Fiber, Finset.mem_filter]
      constructor
      · intro ht
        have hgcd_ne : EuclideanDomain.gcd Q t.val ≠ 0 := fun hz =>
          hQm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left Q t.val))
        let g := normalize (EuclideanDomain.gcd Q t.val)
        have hgm : g.Monic := Polynomial.monic_normalize hgcd_ne
        have hgdvd : g ∣ Q := (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
        exact ⟨g, (mem_monicDivisors_iff hQm.ne_zero).mpr ⟨hgm, hgdvd⟩, ht, rfl⟩
      · rintro ⟨_, _, ht, _⟩; exact ht
    · intro g₁ _ g₂ _ hne
      change Disjoint (Fiber g₁) (Fiber g₂)
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      exact hne ((Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2)
  rw [hpart]
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hFiber_le : ∀ g ∈ monicDivisors Q,
      (∑ t ∈ Fiber g, Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q t.val).natDegree)) ≤
        (Fintype.card F : ℝ) ^ H := by
    intro g hg
    obtain ⟨hgm, _⟩ := (mem_monicDivisors_iff hQm.ne_zero).mp hg
    by_cases hleH : g.natDegree ≤ H
    · have hcard : (Fiber g).card ≤ (Fintype.card F) ^ (H - g.natDegree) := by
        have hsub : Fiber g ⊆ (Finset.univ : Finset (V F H)).filter (fun t => g ∣ t.val - 0) := by
          intro t ht
          have hgeq := (Finset.mem_filter.mp ht).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [sub_zero, ← hgeq]
          exact (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
        exact (Finset.card_le_card hsub).trans (card_V_dvd_sub_le hgm.ne_zero 0 H)
      have hterm : ∀ t ∈ Fiber g,
          Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q t.val).natDegree) =
            Real.sqrt ((Fintype.card F : ℝ) ^ g.natDegree) := by
        intro t ht
        have hgeq := (Finset.mem_filter.mp ht).2
        have hgcd_ne : EuclideanDomain.gcd Q t.val ≠ 0 := fun hz =>
          hQm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left Q t.val))
        have hdeg := (normalizedFactors_and_natDegree_normalize hgcd_ne).2
        rw [hgeq] at hdeg
        rw [hdeg]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hsqrt_le : Real.sqrt ((Fintype.card F : ℝ) ^ g.natDegree) ≤ (Fintype.card F : ℝ) ^ g.natDegree := by
        have h1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ g.natDegree := one_le_pow₀ hq1
        have hsq : Real.sqrt ((Fintype.card F : ℝ) ^ g.natDegree) ^ 2 = (Fintype.card F : ℝ) ^ g.natDegree :=
          Real.sq_sqrt (by positivity)
        nlinarith [Real.sqrt_nonneg ((Fintype.card F : ℝ) ^ g.natDegree)]
      calc
        ((Fiber g).card : ℝ) * Real.sqrt ((Fintype.card F : ℝ) ^ g.natDegree)
          ≤ ((Fintype.card F : ℝ) ^ (H - g.natDegree)) * ((Fintype.card F : ℝ) ^ g.natDegree) :=
            mul_le_mul (by exact_mod_cast hcard) hsqrt_le (Real.sqrt_nonneg _) (by positivity)
        _ = (Fintype.card F : ℝ) ^ H := by rw [← pow_add, Nat.sub_add_cancel hleH]
    · -- No nonzero `t ∈ V F H` can be divisible by `g` if `deg g > H` (actually `deg g ≥ H`).
      have hempty : Fiber g = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        have htne : t.val ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
        have hgeq := (Finset.mem_filter.mp ht).2
        have hdvd : g ∣ t.val :=
          hgeq ▸ (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
        have hdeg_le := natDegree_le_of_dvd hdvd htne
        have ht_lt : t.val.natDegree < H := by
          have h := Polynomial.mem_degreeLT.mp t.2
          rwa [degree_eq_natDegree htne, Nat.cast_lt] at h
        omega
      rw [hempty, Finset.sum_empty]
      positivity
  calc
    ∑ g ∈ monicDivisors Q,
        ∑ t ∈ Fiber g, Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q t.val).natDegree)
      ≤ ∑ _g ∈ monicDivisors Q, (Fintype.card F : ℝ) ^ H := Finset.sum_le_sum hFiber_le
    _ = ((monicDivisors Q).card : ℝ) * (Fintype.card F : ℝ) ^ H := by simp

/-- **Unconditional Proposition 2.6 Type-I Kloosterman Saving over EVERY Finite Field `F`**:
For every monic squarefree `Q ∈ M F R₀`, nontrivial `ψ ≠ 1`, `H : ℕ`, `k < R₀`, and ANY `w₀`
coprime to `Q`, the complete nonzero-frequency Type-I Kloosterman sum over `(t, B)` satisfies
`‖∑_{0 ≠ t ∈ V F H} ψ(-[T^{H-1}]t) * ∑_{B ∈ M F k, (B, Q)=1} e_Q(w₀ * t * B⁻¹)‖ ≤ 2^{ω(Q)} * τ(Q) * q^H * √(q^{R₀})`. -/
theorem heath_brown_typeI_kloosterman_saving [Fintype F] {R₀ k : ℕ} (hk : k < R₀)
    {Q : F[X]} (hQ : Q ∈ M F R₀) (hQsq : Squarefree Q)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {w₀ : F[X]} (hw₀ : IsCoprime w₀ Q) (H : ℕ) :
    ‖∑ t ∈ (Finset.univ : Finset (V F H)).filter (fun t => t.val ≠ 0),
        ψ (-(t.val.coeff (H - 1))) *
          ∑ B ∈ (Finset.univ : Finset (M F k)).filter (fun B => IsCoprime B.val Q),
            residueChar F ψ Q ((w₀ * t.val) * polyModInv Q B.val)‖ ≤
      (2 : ℝ) ^ (AsymmetricRough.factorSet Q).card * ((monicDivisors Q).card : ℝ) *
        (Fintype.card F : ℝ) ^ H * Real.sqrt ((Fintype.card F : ℝ) ^ R₀) := by
  have hgcd_eq : ∀ t : F[X], (EuclideanDomain.gcd Q (w₀ * t)).natDegree = (EuclideanDomain.gcd Q t).natDegree := by
    intro t
    have hassoc : Associated (EuclideanDomain.gcd Q (w₀ * t)) (EuclideanDomain.gcd Q t) := by
      refine associated_of_dvd_dvd ?_ ?_
      · refine EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _) ?_
        have hcop_d : IsCoprime (EuclideanDomain.gcd Q (w₀ * t)) w₀ := by
          obtain ⟨s, r, hsr⟩ := hw₀
          obtain ⟨m, hm⟩ := EuclideanDomain.gcd_dvd_left Q (w₀ * t)
          exact ⟨r * m, s, by linear_combination hsr - r * hm⟩
        exact hcop_d.dvd_of_dvd_mul_left (EuclideanDomain.gcd_dvd_right _ _)
      · exact EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _)
          (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) w₀)
    obtain ⟨u, hu⟩ := hassoc
    obtain ⟨c, hcU, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
    rw [← hu, ← hc, natDegree_mul_C (isUnit_iff_ne_zero.mp hcU)]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ t ∈ (Finset.univ : Finset (V F H)).filter (fun t => t.val ≠ 0),
        ‖ψ (-(t.val.coeff (H - 1))) *
          ∑ B ∈ (Finset.univ : Finset (M F k)).filter (fun B => IsCoprime B.val Q),
            residueChar F ψ Q ((w₀ * t.val) * polyModInv Q B.val)‖
      ≤ ∑ t ∈ (Finset.univ : Finset (V F H)).filter (fun t => t.val ≠ 0),
          ((2 : ℝ) ^ (AsymmetricRough.factorSet Q).card * Real.sqrt ((Fintype.card F : ℝ) ^ R₀)) *
            Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q t.val).natDegree) := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [norm_mul, norm_addChar_eq_one ψ _, one_mul, ← hgcd_eq t.val]
        exact norm_sum_M_modInv_le_kloosterman hk hQ hQsq hψ (w₀ * t.val)
    _ = ((2 : ℝ) ^ (AsymmetricRough.factorSet Q).card * Real.sqrt ((Fintype.card F : ℝ) ^ R₀)) *
          ∑ t ∈ (Finset.univ : Finset (V F H)).filter (fun t => t.val ≠ 0),
            Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q t.val).natDegree) := by
        rw [← Finset.mul_sum]
    _ ≤ ((2 : ℝ) ^ (AsymmetricRough.factorSet Q).card * Real.sqrt ((Fintype.card F : ℝ) ^ R₀)) *
          (((monicDivisors Q).card : ℝ) * (Fintype.card F : ℝ) ^ H) :=
        mul_le_mul_of_nonneg_left (sum_V_ne_zero_sqrt_gcd_le hQ.1 H) (by positivity)
    _ = (2 : ℝ) ^ (AsymmetricRough.factorSet Q).card * ((monicDivisors Q).card : ℝ) *
          (Fintype.card F : ℝ) ^ H * Real.sqrt ((Fintype.card F : ℝ) ^ R₀) := by ring

/-- **Unconditional Proposition 2.6 Weak Type-II Bilinear Dispersion Bound (`A_* < 0`)**:
Combines `Char3ReflectionEngine.bilinear_apCentered_L2_Linf_dispersion` with our unconditional
Lemma 2.5(1) bound `reflectionKernelAtZero_weak_bound` over EVERY finite field `F`. -/
theorem heath_brown_typeII_weak_dispersion_saving [Fintype F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a R₀ H : ℕ}, 0 < H → H ≤ a → H ≤ R₀ →
      ∀ (ψ : AddChar F ℂ), ψ ≠ 1 →
      ∀ (α : M F a → ℂ) (β : M F R₀ → V F R₀ → ℂ) {B_α Bmax : ℝ},
      0 ≤ B_α → 0 ≤ Bmax → (∀ A, ‖α A‖ ≤ B_α) → (∀ Q w, ‖β Q w‖ ≤ Bmax) →
      ‖∑ Q : M F R₀, ∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
          β Q w * apCentered H Q w.val α‖ ^ 4 ≤
        Bmax ^ 4 * B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (4 * a + 7 * R₀) *
          (1 + (Fintype.card F : ℝ) ^ ((R₀ : ℤ) - 2 * ((a + H : ℕ) : ℤ))) := by
  obtain ⟨C, hC, hK⟩ := reflectionKernelAtZero_weak_bound (F := F) hε
  refine ⟨C, hC, fun {a R₀ H} hH hHa hHR ψ hψ α β {B_α Bmax} hBα hBmax hα hβ => ?_⟩
  have hdisp := bilinear_apCentered_L2_Linf_dispersion ψ hψ α β hBmax hβ hHa hHR hH
  have hK0 := hK (R₀ := R₀) hH hHa ψ hψ α hBα hα
  calc
    ‖∑ Q : M F R₀, ∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
        β Q w * apCentered H Q w.val α‖ ^ 4
      ≤ Bmax ^ 4 * (Fintype.card F : ℝ) ^ (4 * a + 7 * R₀) *
          reflectionKernelAtZero (R₀ := R₀) H ψ α := hdisp
    _ ≤ Bmax ^ 4 * (Fintype.card F : ℝ) ^ (4 * a + 7 * R₀) *
          (B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
            (1 + (Fintype.card F : ℝ) ^ ((R₀ : ℤ) - 2 * ((a + H : ℕ) : ℤ)))) :=
        mul_le_mul_of_nonneg_left hK0 (by positivity)
    _ = Bmax ^ 4 * B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (4 * a + 7 * R₀) *
          (1 + (Fintype.card F : ℝ) ^ ((R₀ : ℤ) - 2 * ((a + H : ℕ) : ℤ))) := by ring

/-- **Unconditional Tail Bound of Lemma 2.5(2) (`∑_{r ∈ I_τ} 𝒦(r, τ) ≪ q^{-τ + ε(a+H)}`)**:
Directly discharges the entire tail sum in `reflectionKernel_le_telescoped_diffs` using our
unconditional Lemma 2.5(1) bound `lemma25_weak_reflection_bound` whenever `τ ≤ 2 * H` and
`B + τ ≤ 2 * (a + H)`. -/
theorem lemma25_strong_tail_bound [Fintype F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a H B τ : ℕ}, 0 < H → H ≤ a → τ ≤ 2 * H → B + τ ≤ 2 * (a + H) →
      ∀ (ψ : AddChar F ℂ), ψ ≠ 1 → ∀ (α : M F a → ℂ) {B_α : ℝ}, 0 ≤ B_α →
      (∀ A : M F a, ‖α A‖ ≤ B_α) →
      (∑ r ∈ Finset.Icc (3 * a + H - B - τ) B, reflectionKernel (R₀ := r) H τ ψ α) ≤
        B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (-(τ : ℤ)) := by
  let q : ℝ := Fintype.card F
  have hq1 : 1 < q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : 0 < q := by linarith
  let ε₁ : ℝ := ε / 2
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨C₀, hC₀, hweak⟩ := lemma25_weak_reflection_bound (F := F) hε₁
  -- Elementary linear-vs-exponential bound: `2 * (x + 1) ≤ C_lin * q^(ε₁ * x)`.
  have hlog : 0 < ε₁ * Real.log q := mul_pos hε₁ (Real.log_pos hq1)
  let Clin : ℝ := max 1 (1 / (ε₁ * Real.log q))
  have hlin : ∀ m : ℕ, (m : ℝ) + 1 ≤ Clin * q ^ (ε₁ * (m : ℝ)) := by
    intro m
    have hexp : ε₁ * (m : ℝ) * Real.log q + 1 ≤ Real.exp (ε₁ * (m : ℝ) * Real.log q) := by
      linarith [Real.add_one_le_exp (ε₁ * (m : ℝ) * Real.log q)]
    have hrp : q ^ (ε₁ * (m : ℝ)) = Real.exp (ε₁ * (m : ℝ) * Real.log q) := by
      rw [Real.rpow_def_of_pos hq0]; ring_nf
    rw [hrp]
    have h1 : 1 ≤ Clin := le_max_left _ _
    have h2 : 1 / (ε₁ * Real.log q) ≤ Clin := le_max_right _ _
    have h3 : (m : ℝ) ≤ Clin * (ε₁ * (m : ℝ) * Real.log q) := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hm0 hlog.le)
      have hlogne : Real.log q ≠ 0 := (Real.log_pos hq1).ne'
      have hsimp : 1 / (ε₁ * Real.log q) * ((m : ℝ) * (ε₁ * Real.log q)) = (m : ℝ) := by
        field_simp [hε₁.ne', hlogne]
      linarith [show Clin * ((m : ℝ) * (ε₁ * Real.log q)) = Clin * (ε₁ * (m : ℝ) * Real.log q) by ring]
    nlinarith [Real.exp_pos (ε₁ * (m : ℝ) * Real.log q)]
  refine ⟨4 * Clin * C₀, by positivity, fun {a H B τ} hH hHa hτ2H hBτ ψ hψ α {B_α} hBα hα => ?_⟩
  have hpt : ∀ r ∈ Finset.Icc (3 * a + H - B - τ) B,
      reflectionKernel (R₀ := r) H τ ψ α ≤
        2 * B_α ^ 4 * C₀ * q ^ (ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (-(τ : ℤ)) := by
    intro r hr
    have hrB : r ≤ B := (Finset.mem_Icc.mp hr).2
    have hwr := hweak (R₀ := r) hH hHa hτ2H ψ hψ α hBα hα
    have hzr : q ^ ((r : ℤ) - 2 * ((a + H : ℕ) : ℤ)) ≤ q ^ (-(τ : ℤ)) := by
      refine zpow_le_zpow_right₀ hq1.le ?_
      omega
    calc
      reflectionKernel (R₀ := r) H τ ψ α
        ≤ B_α ^ 4 * C₀ * q ^ (ε₁ * ((a + H : ℕ) : ℝ)) * (q ^ (-(τ : ℤ)) + q ^ ((r : ℤ) - 2 * ((a + H : ℕ) : ℤ))) :=
          hwr
      _ ≤ B_α ^ 4 * C₀ * q ^ (ε₁ * ((a + H : ℕ) : ℝ)) * (q ^ (-(τ : ℤ)) + q ^ (-(τ : ℤ))) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hzr) (by positivity)
      _ = 2 * B_α ^ 4 * C₀ * q ^ (ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (-(τ : ℤ)) := by ring
  have hcard : ((Finset.Icc (3 * a + H - B - τ) B).card : ℝ) ≤ 2 * Clin * q ^ (ε₁ * ((a + H : ℕ) : ℝ)) := by
    have hnat : (Finset.Icc (3 * a + H - B - τ) B).card ≤ 2 * (a + H) + 1 := by
      rw [Nat.card_Icc]; omega
    have h1 : ((Finset.Icc (3 * a + H - B - τ) B).card : ℝ) ≤ 2 * (((a + H : ℕ) : ℝ) + 1) := by
      have : ((Finset.Icc (3 * a + H - B - τ) B).card : ℝ) ≤ (2 * (a + H) + 1 : ℕ) := by exact_mod_cast hnat
      push_cast at this ⊢; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (hlin (a + H)) (by norm_num) |>.trans_eq (by ring))
  calc
    ∑ r ∈ Finset.Icc (3 * a + H - B - τ) B, reflectionKernel (R₀ := r) H τ ψ α
      ≤ ∑ _r ∈ Finset.Icc (3 * a + H - B - τ) B,
          2 * B_α ^ 4 * C₀ * q ^ (ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (-(τ : ℤ)) :=
        Finset.sum_le_sum hpt
    _ = ((Finset.Icc (3 * a + H - B - τ) B).card : ℝ) *
          (2 * B_α ^ 4 * C₀ * q ^ (ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (-(τ : ℤ))) := by simp
    _ ≤ (2 * Clin * q ^ (ε₁ * ((a + H : ℕ) : ℝ))) *
          (2 * B_α ^ 4 * C₀ * q ^ (ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (-(τ : ℤ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = B_α ^ 4 * (4 * Clin * C₀) * (q ^ (ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (ε₁ * ((a + H : ℕ) : ℝ))) *
          q ^ (-(τ : ℤ)) := by ring
    _ = B_α ^ 4 * (4 * Clin * C₀) * q ^ (ε * ((a + H : ℕ) : ℝ)) * q ^ (-(τ : ℤ)) := by
        rw [← Real.rpow_add hq0,
          show ε₁ * ((a + H : ℕ) : ℝ) + ε₁ * ((a + H : ℕ) : ℝ) = ε * ((a + H : ℕ) : ℝ) by
            dsimp only [ε₁]; ring]

/-- **Minimal Atomic Bridge #1 (`StrongReflectionDiffBound F`) — Lemma 2.5(2) Circle-Randomization Step**:
Given our already-proved telescoping identity `reflectionKernel_le_telescoped_diffs` and unconditional
tail bound `lemma25_strong_tail_bound`, this structure isolates ONLY the exact telescoping difference
sum `∑_{j=0}^{τ-1} ∑_{r ∈ I_j} (𝒦(r, j) - 𝒦(r, j + 1))` (Cauchy-integral extraction of `B_i(D)` +
independent circle variables `r_0 e^{i θ_π}` + 4-row `L²/L∞` separation in `main.tex` lines 600–609). -/
structure StrongReflectionDiffBound (F : Type*) [Field F] [Fintype F] : Prop where
  telescoped_diff_bound :
    ∀ {ε : ℝ}, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ {a R₀ H B τ : ℕ}, 0 < H → H ≤ a → 0 < τ → τ ≤ min a (2 * H) →
        B = max R₀ (max (3 * a + H - R₀) (2 * a)) →
        B + τ ≤ 2 * (a + H) →
        ∀ (ψ : AddChar F ℂ), ψ ≠ 1 → ∀ (α : M F a → ℂ) {B_α : ℝ}, 0 ≤ B_α →
        (∀ A : M F a, ‖α A‖ ≤ B_α) →
        (∑ j ∈ Finset.range τ, ∑ r ∈ Finset.Icc (3 * a + H - B - j) B,
            (reflectionKernel (R₀ := r) H j ψ α - reflectionKernel (R₀ := r) H (j + 1) ψ α)) ≤
          B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
            (Fintype.card F : ℝ) ^ (-(τ : ℤ))

/-- **Complete Lemma 2.5(2) Strong Fourth-Moment Reflection Bound** assembled from
`reflectionKernel_le_telescoped_diffs`, unconditional `lemma25_strong_tail_bound`, and
`StrongReflectionDiffBound F`. -/
theorem lemma25_strong_reflection_bound_of_diff_bound [Fintype F]
    (hDiff : StrongReflectionDiffBound F) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a R₀ H τ : ℕ}, 0 < H → H ≤ a → 0 < τ → τ ≤ min a (2 * H) →
      max R₀ (max (3 * a + H - R₀) (2 * a)) + τ ≤ 2 * (a + H) →
      ∀ (ψ : AddChar F ℂ), ψ ≠ 1 → ∀ (α : M F a → ℂ) {B_α : ℝ}, 0 ≤ B_α →
      (∀ A : M F a, ‖α A‖ ≤ B_α) →
      reflectionKernelAtZero (R₀ := R₀) H ψ α ≤
        B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (-(τ : ℤ)) := by
  obtain ⟨C₁, hC₁, hD⟩ := hDiff.telescoped_diff_bound hε
  obtain ⟨C₂, hC₂, hT⟩ := lemma25_strong_tail_bound (F := F) hε
  refine ⟨C₁ + C₂, by positivity, fun {a R₀ H τ} hH hHa hτ0 hτmin hBτ ψ hψ α {B_α} hBα hα => ?_⟩
  let B := max R₀ (max (3 * a + H - R₀) (2 * a))
  have hRB : R₀ ≤ B := le_max_left _ _
  have hLR : 3 * a + H - B ≤ R₀ := by
    have h1 : 3 * a + H - R₀ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have htele :
      reflectionKernel (R₀ := R₀) H 0 ψ α ≤
        (∑ j ∈ Finset.range τ, ∑ r ∈ Finset.Icc (3 * a + H - B - j) B,
          (reflectionKernel (R₀ := r) H j ψ α - reflectionKernel (R₀ := r) H (j + 1) ψ α)) +
        ∑ r ∈ Finset.Icc (3 * a + H - B - τ) B, reflectionKernel (R₀ := r) H τ ψ α := by
    have hstep : ∀ k : ℕ,
        (∑ r ∈ Finset.Icc (3 * a + H - B - 0) B, reflectionKernel (R₀ := r) H 0 ψ α) ≤
          (∑ j ∈ Finset.range k, ∑ r ∈ Finset.Icc (3 * a + H - B - j) B,
            (reflectionKernel (R₀ := r) H j ψ α - reflectionKernel (R₀ := r) H (j + 1) ψ α)) +
          ∑ r ∈ Finset.Icc (3 * a + H - B - k) B, reflectionKernel (R₀ := r) H k ψ α := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hsub : Finset.Icc (3 * a + H - B - k) B ⊆ Finset.Icc (3 * a + H - B - (k + 1)) B :=
          Finset.Icc_subset_Icc (by omega) le_rfl
        have hgrow :
            (∑ r ∈ Finset.Icc (3 * a + H - B - k) B, reflectionKernel (R₀ := r) H (k + 1) ψ α) ≤
              ∑ r ∈ Finset.Icc (3 * a + H - B - (k + 1)) B, reflectionKernel (R₀ := r) H (k + 1) ψ α :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => reflectionKernel_nonneg H (k + 1) ψ α
        have hcancel :
            (∑ r ∈ Finset.Icc (3 * a + H - B - k) B,
                (reflectionKernel (R₀ := r) H k ψ α - reflectionKernel (R₀ := r) H (k + 1) ψ α)) =
              (∑ r ∈ Finset.Icc (3 * a + H - B - k) B, reflectionKernel (R₀ := r) H k ψ α) -
              (∑ r ∈ Finset.Icc (3 * a + H - B - k) B, reflectionKernel (R₀ := r) H (k + 1) ψ α) :=
          Finset.sum_sub_distrib _ _
        linarith
    have h0 : reflectionKernel (R₀ := R₀) H 0 ψ α ≤
        ∑ r ∈ Finset.Icc (3 * a + H - B - 0) B, reflectionKernel (R₀ := r) H 0 ψ α :=
      Finset.single_le_sum (f := fun r => reflectionKernel (R₀ := r) H 0 ψ α)
        (fun _ _ => reflectionKernel_nonneg H 0 ψ α) (Finset.mem_Icc.mpr ⟨by omega, hRB⟩)
    exact h0.trans (hstep τ)
  have hdiff := hD hH hHa hτ0 hτmin rfl hBτ ψ hψ α hBα hα
  have htail := hT (B := B) hH hHa (hτmin.trans (min_le_right _ _)) hBτ ψ hψ α hBα hα
  rw [← reflectionKernel_zero_eq]
  calc
    reflectionKernel (R₀ := R₀) H 0 ψ α
      ≤ (∑ j ∈ Finset.range τ, ∑ r ∈ Finset.Icc (3 * a + H - B - j) B,
            (reflectionKernel (R₀ := r) H j ψ α - reflectionKernel (R₀ := r) H (j + 1) ψ α)) +
          ∑ r ∈ Finset.Icc (3 * a + H - B - τ) B, reflectionKernel (R₀ := r) H τ ψ α := htele
    _ ≤ B_α ^ 4 * C₁ * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) * (Fintype.card F : ℝ) ^ (-(τ : ℤ)) +
          B_α ^ 4 * C₂ * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) * (Fintype.card F : ℝ) ^ (-(τ : ℤ)) := add_le_add hdiff htail
    _ = B_α ^ 4 * (C₁ + C₂) * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (-(τ : ℤ)) := by ring

/-- **Strong Type-II Bilinear Dispersion Bound (`A_* ≥ 0`)** assembled from
`Char3ReflectionEngine.bilinear_apCentered_L2_Linf_dispersion` and
`lemma25_strong_reflection_bound_of_diff_bound`. -/
theorem heath_brown_typeII_strong_dispersion_saving [Fintype F]
    (hDiff : StrongReflectionDiffBound F) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a R₀ H τ : ℕ}, 0 < H → H ≤ a → H ≤ R₀ → 0 < τ → τ ≤ min a (2 * H) →
      max R₀ (max (3 * a + H - R₀) (2 * a)) + τ ≤ 2 * (a + H) →
      ∀ (ψ : AddChar F ℂ), ψ ≠ 1 →
      ∀ (α : M F a → ℂ) (β : M F R₀ → V F R₀ → ℂ) {B_α Bmax : ℝ},
      0 ≤ B_α → 0 ≤ Bmax → (∀ A, ‖α A‖ ≤ B_α) → (∀ Q w, ‖β Q w‖ ≤ Bmax) →
      ‖∑ Q : M F R₀, ∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
          β Q w * apCentered H Q w.val α‖ ^ 4 ≤
        Bmax ^ 4 * B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (4 * a + 7 * R₀) *
          (Fintype.card F : ℝ) ^ (-(τ : ℤ)) := by
  obtain ⟨C, hC, hK⟩ := lemma25_strong_reflection_bound_of_diff_bound hDiff hε
  refine ⟨C, hC, fun {a R₀ H τ} hH hHa hHR hτ0 hτmin hBτ ψ hψ α β {B_α Bmax} hBα hBmax hα hβ => ?_⟩
  have hdisp := bilinear_apCentered_L2_Linf_dispersion ψ hψ α β hBmax hβ hHa hHR hH
  have hK0 := hK hH hHa hτ0 hτmin hBτ ψ hψ α hBα hα
  calc
    ‖∑ Q : M F R₀, ∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
        β Q w * apCentered H Q w.val α‖ ^ 4
      ≤ Bmax ^ 4 * (Fintype.card F : ℝ) ^ (4 * a + 7 * R₀) *
          reflectionKernelAtZero (R₀ := R₀) H ψ α := hdisp
    _ ≤ Bmax ^ 4 * (Fintype.card F : ℝ) ^ (4 * a + 7 * R₀) *
          (B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
            (Fintype.card F : ℝ) ^ (-(τ : ℤ))) :=
        mul_le_mul_of_nonneg_left hK0 (by positivity)
    _ = Bmax ^ 4 * B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (4 * a + 7 * R₀) *
          (Fintype.card F : ℝ) ^ (-(τ : ℤ)) := by ring

end Prop26ClosureAssembly
end
end OddTwin.Char3Prop26Closure


end
