import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Basic
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.ExactIdentities
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Helpers
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Engine
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure01
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure02
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure03
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure04
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Final01
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Final02

/-
Copyright (c) 2026 Changlong Du. All rights reserved.
Released under the MIT License (adapted from 429349613/fq-char3-two-point-chowla,
commit d994ebab3f4e2baceafb299592dad49486b52fb1).
-/

open scoped BigOperators Classical Polynomial ComplexConjugate
open Polynomial Finset Filter UniqueFactorizationMonoid
open OddTwin OddTwin.ExactIdentities OddTwin.Char3SingleRowAndReflection OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure
open Cslib.NumberTheory

set_option maxHeartbeats 4000000 in
section
namespace OddTwin.Char3Prop26Final
noncomputable section
variable {F : Type*} [Field F]

/-! ### Section 1.5: Unconditional `StrongReflectionDiffBound F` (Lemma 2.5(2)) -/

section StrongDiffUnconditional

variable {F : Type*} [Field F]

/-- Elementary `lcm` of two polynomials, normalized to be monic when both are nonzero.
Defined directly via `EuclideanDomain.gcd` to avoid `GCDMonoid.lcm` instance diamonds. -/
noncomputable def lcm2 (a b : F[X]) : F[X] :=
  normalize (a * b / EuclideanDomain.gcd a b)

theorem lcm2_monic {a b : F[X]} (ha : a ≠ 0) (hb : b ≠ 0) : (lcm2 a b).Monic := by
  unfold lcm2
  have hgne : EuclideanDomain.gcd a b ≠ 0 :=
    fun hz => ha (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left a b))
  have hmul := EuclideanDomain.mul_div_cancel' hgne (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left a b) b)
  refine Polynomial.monic_normalize fun hz => ?_
  rw [hz, mul_zero] at hmul
  exact mul_ne_zero ha hb hmul.symm

theorem dvd_lcm2_left {a b : F[X]} (ha : a ≠ 0) : a ∣ lcm2 a b := by
  unfold lcm2
  refine (normalize_associated _).dvd_iff_dvd_right.mpr ?_
  set g := EuclideanDomain.gcd a b
  have hgne : g ≠ 0 := fun hz => ha (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left a b))
  have hgb := EuclideanDomain.mul_div_cancel' hgne (EuclideanDomain.gcd_dvd_right a b)
  have hmul := EuclideanDomain.mul_div_cancel' hgne (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left a b) b)
  refine ⟨b / g, mul_left_cancel₀ hgne ?_⟩
  calc g * (a * b / g) = a * b := hmul
    _ = a * (g * (b / g)) := by rw [hgb]
    _ = g * (a * (b / g)) := by ring

theorem dvd_lcm2_right {a b : F[X]} (hb : b ≠ 0) : b ∣ lcm2 a b := by
  unfold lcm2
  refine (normalize_associated _).dvd_iff_dvd_right.mpr ?_
  set g := EuclideanDomain.gcd a b
  have hgne : g ≠ 0 := fun hz => hb (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_right a b))
  have hga := EuclideanDomain.mul_div_cancel' hgne (EuclideanDomain.gcd_dvd_left a b)
  have hmul := EuclideanDomain.mul_div_cancel' hgne (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left a b) b)
  refine ⟨a / g, mul_left_cancel₀ hgne ?_⟩
  calc g * (a * b / g) = a * b := hmul
    _ = (g * (a / g)) * b := by rw [hga]
    _ = g * (b * (a / g)) := by ring

theorem lcm2_dvd_of_dvd {a b D : F[X]} (ha : a ≠ 0) (_hb : b ≠ 0) (hda : a ∣ D) (hdb : b ∣ D) :
    lcm2 a b ∣ D := by
  unfold lcm2
  refine (normalize_associated _).dvd_iff_dvd_left.mpr ?_
  set g := EuclideanDomain.gcd a b
  have hgne : g ≠ 0 := fun hz => ha (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left a b))
  have hga := EuclideanDomain.mul_div_cancel' hgne (EuclideanDomain.gcd_dvd_left a b)
  have hgb := EuclideanDomain.mul_div_cancel' hgne (EuclideanDomain.gcd_dvd_right a b)
  have hmul := EuclideanDomain.mul_div_cancel' hgne (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left a b) b)
  have hcop : IsCoprime (a / g) (b / g) := by
    by_contra hnot
    have hqne : a / g ≠ 0 := fun hz => ha (by rw [hz, mul_zero] at hga; exact hga.symm)
    obtain ⟨p, hpi, hpa, hpb⟩ := exists_irred_dvd_of_not_coprime hnot hqne
    have hpg : g * p ∣ g := EuclideanDomain.dvd_gcd
      (hga ▸ mul_dvd_mul_left g hpa) (hgb ▸ mul_dvd_mul_left g hpb)
    obtain ⟨r, hr⟩ := hpg
    exact hpi.not_isUnit (isUnit_of_dvd_one ⟨r, (mul_left_cancel₀ hgne (by linear_combination -hr)).symm⟩)
  obtain ⟨k, hk⟩ := hda
  have hgd_mul : g * ((a / g) * k) = D := by rw [← mul_assoc, hga, hk]
  have hbg_dvd : b / g ∣ (a / g) * k := by
    obtain ⟨m, hm⟩ := hdb
    exact ⟨m, mul_left_cancel₀ hgne (by calc g * (a / g * k) = D := hgd_mul
      _ = b * m := hm
      _ = (g * (b / g)) * m := by rw [hgb]
      _ = g * (b / g * m) := by ring)⟩
  obtain ⟨c, hc⟩ := hcop.symm.dvd_of_dvd_mul_left hbg_dvd
  have hprod : a * b / g = a * (b / g) := mul_left_cancel₀ hgne (by
    calc g * (a * b / g) = a * b := hmul
      _ = a * (g * (b / g)) := by rw [hgb]
      _ = g * (a * (b / g)) := by ring)
  rw [hprod]
  exact ⟨c, by rw [hk, hc]; ring⟩

theorem natDegree_lcm2_add_gcd {a b : F[X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    (lcm2 a b).natDegree + (normalize (EuclideanDomain.gcd a b)).natDegree = a.natDegree + b.natDegree := by
  unfold lcm2
  set g := EuclideanDomain.gcd a b
  have hgne : g ≠ 0 := fun hz => ha (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left a b))
  have hmul := EuclideanDomain.mul_div_cancel' hgne (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left a b) b)
  have hqne : a * b / g ≠ 0 := fun hz => by rw [hz, mul_zero] at hmul; exact mul_ne_zero ha hb hmul.symm
  rw [(nf_and_deg_normalize hqne).2, (nf_and_deg_normalize hgne).2]
  have hdeg := congrArg natDegree hmul
  rw [natDegree_mul hgne hqne, natDegree_mul ha hb] at hdeg
  omega

/-- Elementary `lcm` of four polynomials, normalized to be monic. -/
noncomputable def lcm4 (A₁ A₂ A₃ A₄ : F[X]) : F[X] :=
  lcm2 (lcm2 A₁ A₂) (lcm2 A₃ A₄)

theorem lcm4_monic {A₁ A₂ A₃ A₄ : F[X]} (h₁ : A₁ ≠ 0) (h₂ : A₂ ≠ 0) (h₃ : A₃ ≠ 0) (h₄ : A₄ ≠ 0) :
    (lcm4 A₁ A₂ A₃ A₄).Monic :=
  lcm2_monic (lcm2_monic h₁ h₂).ne_zero (lcm2_monic h₃ h₄).ne_zero

theorem dvd_lcm4_all {A₁ A₂ A₃ A₄ : F[X]} (h₁ : A₁ ≠ 0) (h₂ : A₂ ≠ 0) (h₃ : A₃ ≠ 0) (h₄ : A₄ ≠ 0) :
    A₁ ∣ lcm4 A₁ A₂ A₃ A₄ ∧ A₂ ∣ lcm4 A₁ A₂ A₃ A₄ ∧
    A₃ ∣ lcm4 A₁ A₂ A₃ A₄ ∧ A₄ ∣ lcm4 A₁ A₂ A₃ A₄ :=
  ⟨(dvd_lcm2_left h₁).trans (dvd_lcm2_left (lcm2_monic h₁ h₂).ne_zero),
   (dvd_lcm2_right h₂).trans (dvd_lcm2_left (lcm2_monic h₁ h₂).ne_zero),
   (dvd_lcm2_left h₃).trans (dvd_lcm2_right (lcm2_monic h₃ h₄).ne_zero),
   (dvd_lcm2_right h₄).trans (dvd_lcm2_right (lcm2_monic h₃ h₄).ne_zero)⟩

theorem lcm4_dvd_of_dvd_all {A₁ A₂ A₃ A₄ D : F[X]}
    (h₁₀ : A₁ ≠ 0) (h₂₀ : A₂ ≠ 0) (h₃₀ : A₃ ≠ 0) (h₄₀ : A₄ ≠ 0)
    (h₁ : A₁ ∣ D) (h₂ : A₂ ∣ D) (h₃ : A₃ ∣ D) (h₄ : A₄ ∣ D) :
    lcm4 A₁ A₂ A₃ A₄ ∣ D :=
  lcm2_dvd_of_dvd (lcm2_monic h₁₀ h₂₀).ne_zero (lcm2_monic h₃₀ h₄₀).ne_zero
    (lcm2_dvd_of_dvd h₁₀ h₂₀ h₁ h₂) (lcm2_dvd_of_dvd h₃₀ h₄₀ h₃ h₄)

theorem isCoprime_lcm4_iff {Q A₁ A₂ A₃ A₄ : F[X]}
    (h₁₀ : A₁ ≠ 0) (h₂₀ : A₂ ≠ 0) (h₃₀ : A₃ ≠ 0) (h₄₀ : A₄ ≠ 0) :
    IsCoprime Q (lcm4 A₁ A₂ A₃ A₄) ↔ IsCoprime Q (A₁ * A₂ * A₃ * A₄) := by
  constructor
  · intro h
    obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all h₁₀ h₂₀ h₃₀ h₄₀
    have hc : ∀ {A : F[X]}, A ∣ lcm4 A₁ A₂ A₃ A₄ → IsCoprime Q A := fun hd => by
      obtain ⟨s, t, hst⟩ := h; obtain ⟨c, hc⟩ := hd
      exact ⟨s, t * c, by rw [hc] at hst; linear_combination hst⟩
    exact (((hc d1).mul_right (hc d2)).mul_right (hc d3)).mul_right (hc d4)
  · intro h
    by_cases hQ0 : Q = 0
    · subst hQ0
      have hu : IsUnit (A₁ * A₂ * A₃ * A₄) := by simpa [isCoprime_zero_left] using h
      have hu1 := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu))
      have hu2 := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu))
      have hu3 := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)
      have hu4 := isUnit_of_mul_isUnit_right hu
      exact isCoprime_zero_left.mpr (isUnit_of_dvd_one (lcm4_dvd_of_dvd_all h₁₀ h₂₀ h₃₀ h₄₀
        hu1.dvd hu2.dvd hu3.dvd hu4.dvd))
    · by_contra hnot
      obtain ⟨p, hpi, hpQ, hpD⟩ := exists_irred_dvd_of_not_coprime hnot hQ0
      have hpm : p ∣ A₁ * A₂ * A₃ * A₄ :=
        hpD.trans (lcm4_dvd_of_dvd_all h₁₀ h₂₀ h₃₀ h₄₀
          ⟨A₂ * A₃ * A₄, by ring⟩ ⟨A₁ * A₃ * A₄, by ring⟩
          ⟨A₁ * A₂ * A₄, by ring⟩ ⟨A₁ * A₂ * A₃, by ring⟩)
      obtain ⟨s, t, hst⟩ := h
      exact hpi.not_isUnit (isUnit_of_dvd_one (by
        rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hpQ s) (dvd_mul_of_dvd_right hpm t)))

theorem lcm4_dvd_prod4 {A₁ A₂ A₃ A₄ : F[X]}
    (h₁₀ : A₁ ≠ 0) (h₂₀ : A₂ ≠ 0) (h₃₀ : A₃ ≠ 0) (h₄₀ : A₄ ≠ 0) :
    lcm4 A₁ A₂ A₃ A₄ ∣ A₁ * A₂ * A₃ * A₄ :=
  lcm4_dvd_of_dvd_all h₁₀ h₂₀ h₃₀ h₄₀
    ⟨A₂ * A₃ * A₄, by ring⟩ ⟨A₁ * A₃ * A₄, by ring⟩
    ⟨A₁ * A₂ * A₄, by ring⟩ ⟨A₁ * A₂ * A₃, by ring⟩

/-- Linear-vs-exponential helper: `∀ m, m + 1 ≤ C * q^(ε * m)`. -/
theorem nat_add_one_le_mul_rpow [Fintype F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, (m : ℝ) + 1 ≤ C * (Fintype.card F : ℝ) ^ (ε * (m : ℝ)) := by
  let q : ℝ := Fintype.card F
  have hq1 : 1 < q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : 0 < q := by linarith
  have hlog : 0 < ε * Real.log q := mul_pos hε (Real.log_pos hq1)
  refine ⟨max 1 (1 / (ε * Real.log q)), le_max_left _ _, fun m => ?_⟩
  have hexp : ε * (m : ℝ) * Real.log q + 1 ≤ Real.exp (ε * (m : ℝ) * Real.log q) := by
    linarith [Real.add_one_le_exp (ε * (m : ℝ) * Real.log q)]
  have hrp : q ^ (ε * (m : ℝ)) = Real.exp (ε * (m : ℝ) * Real.log q) := by
    rw [Real.rpow_def_of_pos hq0]; ring_nf
  rw [hrp]
  have h1 : 1 ≤ max 1 (1 / (ε * Real.log q)) := le_max_left _ _
  have h2 : 1 / (ε * Real.log q) ≤ max 1 (1 / (ε * Real.log q)) := le_max_right _ _
  have h3 : (m : ℝ) ≤ max 1 (1 / (ε * Real.log q)) * (ε * (m : ℝ) * Real.log q) := by
    have := mul_le_mul_of_nonneg_right h2 (mul_nonneg (Nat.cast_nonneg m) hlog.le)
    have hlogne : Real.log q ≠ 0 := (Real.log_pos hq1).ne'
    have hsimp : 1 / (ε * Real.log q) * ((m : ℝ) * (ε * Real.log q)) = (m : ℝ) := by
      field_simp [hε.ne', hlogne]
    linarith [show max 1 (1 / (ε * Real.log q)) * ((m : ℝ) * (ε * Real.log q)) =
      max 1 (1 / (ε * Real.log q)) * (ε * (m : ℝ) * Real.log q) by ring]
  nlinarith [Real.exp_pos (ε * (m : ℝ) * Real.log q)]

/-- Number of 4-tuples `(A₁, A₂, A₃, A₄) ∈ M(a₁) × M(a₂) × M(a₃) × M(a₄)` with
`deg (lcm4 A₁ A₂ A₃ A₄) = d` is at most `Cdiv⁴ * q^(d + 4 ε₁ d)`. -/
theorem card_A4_with_lcm_deg_eq [Fintype F] {a₁ a₂ a₃ a₄ d : ℕ}
    {Cdiv ε₁ : ℝ} (_hCdiv : 0 ≤ Cdiv) (_hε₁ : 0 ≤ ε₁)
    (hdiv : ∀ f : F[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (f.natDegree : ℝ))) :
    (((Finset.univ : Finset (M F a₁ × M F a₂ × M F a₃ × M F a₄)).filter
        (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = d)).card : ℝ) ≤
      Cdiv ^ 4 * (Fintype.card F : ℝ) ^ (4 * ε₁ * (d : ℝ)) * (Fintype.card F : ℝ) ^ d := by
  let S := (Finset.univ : Finset (M F a₁ × M F a₂ × M F a₃ × M F a₄)).filter
    (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = d)
  let Fiber (D : M F d) := S.filter fun A => lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val = D.val
  have hpart : S.card ≤ ∑ D : M F d, (Fiber D).card := by
    rw [← Finset.card_biUnion (fun D₁ _ D₂ _ hne => Finset.disjoint_left.mpr fun A h1 h2 =>
      hne (Subtype.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)))]
    refine Finset.card_le_card fun A hA => ?_
    have hDm : (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).Monic :=
      lcm4_monic A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
    exact Finset.mem_biUnion.mpr ⟨⟨_, hDm, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hA, rfl⟩⟩
  have hfib : ∀ D : M F d, (Fiber D).card ≤ (monicDivisors D.val).card ^ 4 := fun D => by
    let φ (A : M F a₁ × M F a₂ × M F a₃ × M F a₄) : F[X] × F[X] × F[X] × F[X] :=
      (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val)
    have hsub : (Fiber D).image φ ⊆
        monicDivisors D.val ×ˢ (monicDivisors D.val ×ˢ (monicDivisors D.val ×ˢ monicDivisors D.val)) := by
      intro x hx
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx
      have hEq : lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val = D.val := (Finset.mem_filter.mp hA).2
      obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
      rw [hEq] at d1 d2 d3 d4
      refine Finset.mem_product.mpr ⟨(mem_monicDivisors_iff D.2.1.ne_zero).mpr ⟨A.1.2.1, d1⟩,
        Finset.mem_product.mpr ⟨(mem_monicDivisors_iff D.2.1.ne_zero).mpr ⟨A.2.1.2.1, d2⟩,
          Finset.mem_product.mpr ⟨(mem_monicDivisors_iff D.2.1.ne_zero).mpr ⟨A.2.2.1.2.1, d3⟩,
            (mem_monicDivisors_iff D.2.1.ne_zero).mpr ⟨A.2.2.2.2.1, d4⟩⟩⟩⟩
    have hinj : Function.Injective φ := fun A₁ A₂ hEq =>
      Prod.ext (Subtype.ext (congrArg Prod.fst hEq))
        (Prod.ext (Subtype.ext (congrArg (fun t => t.2.1) hEq))
          (Prod.ext (Subtype.ext (congrArg (fun t => t.2.2.1) hEq))
            (Subtype.ext (congrArg (fun t => t.2.2.2) hEq))))
    calc (Fiber D).card = ((Fiber D).image φ).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (monicDivisors D.val ×ˢ (monicDivisors D.val ×ˢ (monicDivisors D.val ×ˢ monicDivisors D.val))).card :=
          Finset.card_le_card hsub
      _ = (monicDivisors D.val).card ^ 4 := by simp [Finset.card_product]; ring
  calc (S.card : ℝ)
      ≤ ∑ D : M F d, ((Fiber D).card : ℝ) := by exact_mod_cast hpart
    _ ≤ ∑ D : M F d, ((monicDivisors D.val).card : ℝ) ^ 4 :=
        Finset.sum_le_sum fun D _ => by exact_mod_cast hfib D
    _ ≤ ∑ _D : M F d, (Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (d : ℝ))) ^ 4 :=
        Finset.sum_le_sum fun D _ => by
          have hd := hdiv D.val D.2.1.ne_zero
          rw [D.2.2] at hd
          exact pow_le_pow_left₀ (by positivity) hd 4
    _ = (Fintype.card F : ℝ) ^ d * (Cdiv ^ 4 * ((Fintype.card F : ℝ) ^ (ε₁ * (d : ℝ))) ^ 4) := by
        rw [Finset.sum_const, Finset.card_univ, card_M, nsmul_eq_mul, Nat.cast_pow, mul_pow]
    _ = Cdiv ^ 4 * (Fintype.card F : ℝ) ^ (4 * ε₁ * (d : ℝ)) * (Fintype.card F : ℝ) ^ d := by
        have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
        rw [← Real.rpow_natCast ((Fintype.card F : ℝ) ^ _) 4, ← Real.rpow_mul hq0.le]
        rw [show ε₁ * (d : ℝ) * (4 : ℕ) = 4 * ε₁ * (d : ℝ) by push_cast; ring]; ring

/-- Single-step `lcm` extension bound used for `θ = 0` in `Q ∣ D'`:
given monic `Lprev, G`, `Lnext = lcm2 Lprev G`, `u` coprime to `G`, and `h : ℕ`,
each fixed residue `w₀ ∈ V F (deg Lprev)` extends to at most `q ^ ((deg Lnext - deg Lprev) - h)`
residues `w ∈ V F (deg Lnext)` satisfying `w %ₘ Lprev = w₀` and `(u * w) %ₘ G ∈ V F (deg G - h)`. -/
theorem card_lcm_step_ext_le [Fintype F] {Lprev G u : F[X]}
    (hLm : Lprev.Monic) (hGm : G.Monic) (hcop : IsCoprime u G) (h : ℕ) (w₀ : F[X]) :
    let Lnext := lcm2 Lprev G
    ((Finset.univ : Finset (V F Lnext.natDegree)).filter fun w =>
        w.val %ₘ Lprev = w₀ ∧ (u * w.val) %ₘ G ∈ V F (G.natDegree - h)).card ≤
      (Fintype.card F) ^ ((Lnext.natDegree - Lprev.natDegree) - h) := by
  dsimp only
  set Lnext := lcm2 Lprev G
  have hLnm : Lnext.Monic := lcm2_monic hLm.ne_zero hGm.ne_zero
  have hLp_dvd : Lprev ∣ Lnext := dvd_lcm2_left hLm.ne_zero
  have hG_dvd : G ∣ Lnext := dvd_lcm2_right hGm.ne_zero
  set g0 := EuclideanDomain.gcd Lprev G
  let d' := normalize g0
  have hd'ne : g0 ≠ 0 :=
    fun hz => hLm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
  have hd'm : d'.Monic := Polynomial.monic_normalize hd'ne
  have hd'Lp : d' ∣ Lprev := (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
  have hd'G : d' ∣ G := (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
  have hdeg_lcm : Lnext.natDegree + d'.natDegree = Lprev.natDegree + G.natDegree :=
    natDegree_lcm2_add_gcd hLm.ne_zero hGm.ne_zero
  -- Inject `w ↦ (u * w) %ₘ G` into `{r ∈ V F (deg G - h) : d' ∣ r - u * w₀}`.
  let S := (Finset.univ : Finset (V F Lnext.natDegree)).filter fun w =>
    w.val %ₘ Lprev = w₀ ∧ (u * w.val) %ₘ G ∈ V F (G.natDegree - h)
  let T := (Finset.univ : Finset (V F (G.natDegree - h))).filter fun r => d' ∣ r.val - u * w₀
  have hcard_le : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn
      (fun w => if hm : (u * w.val) %ₘ G ∈ V F (G.natDegree - h) then ⟨(u * w.val) %ₘ G, hm⟩ else 0)
      (fun w hw => by
        obtain ⟨hwL, hwG⟩ := (Finset.mem_filter.mp hw).2
        simp only [dite_eq_left hwG]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h1 : G ∣ (u * w.val) %ₘ G - u * w.val := dvd_modByMonic_sub (u * w.val) G
        have h2 : Lprev ∣ w.val - w₀ := by
          have d := dvd_neg.mpr (dvd_modByMonic_sub w.val Lprev)
          rw [hwL] at d; simpa using d
        have h3 : d' ∣ u * (w.val - w₀) := dvd_mul_of_dvd_right (hd'Lp.trans h2) u
        convert dvd_add (hd'G.trans h1) h3 using 1; ring)
      (fun w₁ hw₁ w₂ hw₂ hEq => by
        obtain ⟨h1L, h1G⟩ := (Finset.mem_filter.mp hw₁).2
        obtain ⟨h2L, h2G⟩ := (Finset.mem_filter.mp hw₂).2
        simp only [dite_eq_left h1G, dite_eq_left h2G] at hEq
        have hrEq : (u * w₁.val) %ₘ G = (u * w₂.val) %ₘ G := congrArg Subtype.val hEq
        have hGd : G ∣ u * (w₁.val - w₂.val) := by
          have d1 := dvd_modByMonic_sub (u * w₁.val) G
          have d2 := dvd_modByMonic_sub (u * w₂.val) G
          rw [hrEq] at d1
          convert dvd_sub d2 d1 using 1; ring
        have hGw : G ∣ w₁.val - w₂.val := hcop.symm.dvd_of_dvd_mul_left hGd
        have hLw : Lprev ∣ w₁.val - w₂.val := by
          have d1 := dvd_modByMonic_sub w₁.val Lprev
          have d2 := dvd_modByMonic_sub w₂.val Lprev
          rw [h1L] at d1; rw [h2L] at d2
          convert dvd_sub d2 d1 using 1; ring
        have hLnw : Lnext ∣ w₁.val - w₂.val := lcm2_dvd_of_dvd hLm.ne_zero hGm.ne_zero hLw hGw
        have hdiff_V : w₁.val - w₂.val ∈ V F Lnext.natDegree := (V F Lnext.natDegree).sub_mem w₁.2 w₂.2
        have hzero : w₁.val - w₂.val = 0 := by
          by_contra hne
          have h1 := natDegree_le_of_dvd hLnw hne
          have h2 := Polynomial.mem_degreeLT.mp hdiff_V
          rw [degree_eq_natDegree hne, Nat.cast_lt] at h2; omega
        exact Subtype.ext (sub_eq_zero.mp hzero))
  have hT := card_V_dvd_sub_le hd'm.ne_zero (u * w₀) (G.natDegree - h)
  exact (hcard_le.trans hT).trans_eq (by congr 1; omega)

/-- **Exact `θ = 0` Dual-Character Counting Bound for `Q ∣ D'` (`main.tex` line 604)**:
Given `A'₁..A'₄` with `A'_ν ∈ M(a - u_ν)`, `D' = lcm4 A'₁..A'₄`, `G ∈ M_k` with `G ∣ D'`,
`h_ν = H - u_ν`, `G_ν = normalize (G / gcd G (D'/A'_ν))`, and `u_ν` coprime to `G_ν`,
the count of `w ∈ V F k` satisfying `(w * u_ν) %ₘ G_ν ∈ V(deg G_ν - h_ν)` for all 4 rows
is at most `q ^ max (a - H) (k - 2 * H + u₁ + u₂ + u₃ + u₄)`. -/
theorem card_four_row_w_zero_le [Fintype F] {a H u₁ u₂ u₃ u₄ k : ℕ}
    (hHa : H ≤ a) (hu1 : u₁ ≤ H) (hu2 : u₂ ≤ H) (hu3 : u₃ ≤ H) (hu4 : u₄ ≤ H)
    {G G₁ G₂ G₃ G₄ v₁ v₂ v₃ v₄ : F[X]}
    (_hGm : G.Monic) (hGk : G.natDegree = k)
    (hG1m : G₁.Monic) (hG2m : G₂.Monic) (hG3m : G₃.Monic) (hG4m : G₄.Monic)
    (hG1a : G₁.natDegree ≤ a - u₁) (hG2a : G₂.natDegree ≤ a - u₂)
    (hG3a : G₃.natDegree ≤ a - u₃) (hG4a : G₄.natDegree ≤ a - u₄)
    (hlcm : lcm4 G₁ G₂ G₃ G₄ = G)
    (hc1 : IsCoprime v₁ G₁) (hc2 : IsCoprime v₂ G₂) (hc3 : IsCoprime v₃ G₃) (hc4 : IsCoprime v₄ G₄) :
    ((Finset.univ : Finset (V F k)).filter fun w =>
        (v₁ * w.val) %ₘ G₁ ∈ V F (G₁.natDegree - (H - u₁)) ∧
        (v₂ * w.val) %ₘ G₂ ∈ V F (G₂.natDegree - (H - u₂)) ∧
        (v₃ * w.val) %ₘ G₃ ∈ V F (G₃.natDegree - (H - u₃)) ∧
        (v₄ * w.val) %ₘ G₄ ∈ V F (G₄.natDegree - (H - u₄))).card ≤
      (Fintype.card F) ^ (max (a - H) (k + (u₁ + u₂ + u₃ + u₄) - 2 * H)) := by
  let L0 : F[X] := 1
  let L1 : F[X] := lcm2 L0 G₁
  let L2 : F[X] := lcm2 L1 G₂
  let L3 : F[X] := lcm2 L2 G₃
  let L4 : F[X] := lcm2 L3 G₄
  have hL1m : L1.Monic := lcm2_monic one_ne_zero hG1m.ne_zero
  have hL2m : L2.Monic := lcm2_monic hL1m.ne_zero hG2m.ne_zero
  have hL3m : L3.Monic := lcm2_monic hL2m.ne_zero hG3m.ne_zero
  have hL4m : L4.Monic := lcm2_monic hL3m.ne_zero hG4m.ne_zero
  have hL4_eq : L4 = G := by
    rw [← hlcm]
    refine eq_of_monic_of_associated hL4m (lcm4_monic hG1m.ne_zero hG2m.ne_zero hG3m.ne_zero hG4m.ne_zero) ?_
    have dL1 : G₁ ∣ L1 := dvd_lcm2_right hG1m.ne_zero
    have dL2 : G₁ ∣ L2 ∧ G₂ ∣ L2 :=
      ⟨dL1.trans (dvd_lcm2_left hL1m.ne_zero), dvd_lcm2_right hG2m.ne_zero⟩
    have dL3 : G₁ ∣ L3 ∧ G₂ ∣ L3 ∧ G₃ ∣ L3 :=
      ⟨dL2.1.trans (dvd_lcm2_left hL2m.ne_zero),
       dL2.2.trans (dvd_lcm2_left hL2m.ne_zero), dvd_lcm2_right hG3m.ne_zero⟩
    have dL4 : G₁ ∣ L4 ∧ G₂ ∣ L4 ∧ G₃ ∣ L4 ∧ G₄ ∣ L4 :=
      ⟨dL3.1.trans (dvd_lcm2_left hL3m.ne_zero),
       dL3.2.1.trans (dvd_lcm2_left hL3m.ne_zero),
       dL3.2.2.trans (dvd_lcm2_left hL3m.ne_zero), dvd_lcm2_right hG4m.ne_zero⟩
    obtain ⟨g1, g2, g3, g4⟩ := dvd_lcm4_all hG1m.ne_zero hG2m.ne_zero hG3m.ne_zero hG4m.ne_zero
    have b1 : L1 ∣ lcm4 G₁ G₂ G₃ G₄ := lcm2_dvd_of_dvd one_ne_zero hG1m.ne_zero (one_dvd _) g1
    have b2 : L2 ∣ lcm4 G₁ G₂ G₃ G₄ := lcm2_dvd_of_dvd hL1m.ne_zero hG2m.ne_zero b1 g2
    have b3 : L3 ∣ lcm4 G₁ G₂ G₃ G₄ := lcm2_dvd_of_dvd hL2m.ne_zero hG3m.ne_zero b2 g3
    have b4 : L4 ∣ lcm4 G₁ G₂ G₃ G₄ := lcm2_dvd_of_dvd hL3m.ne_zero hG4m.ne_zero b3 g4
    exact associated_of_dvd_dvd b4
      (lcm4_dvd_of_dvd_all hG1m.ne_zero hG2m.ne_zero hG3m.ne_zero hG4m.ne_zero dL4.1 dL4.2.1 dL4.2.2.1 dL4.2.2.2)
  have hL4d : L4.natDegree = k := by rw [hL4_eq, hGk]
  -- Define nested filtered sets `S₀, S₁, S₂, S₃, S₄`.
  let S0 : Finset (V F L0.natDegree) := Finset.univ
  let S1 : Finset (V F L1.natDegree) := Finset.univ.filter fun w => (v₁ * w.val) %ₘ G₁ ∈ V F (G₁.natDegree - (H - u₁))
  let S2 : Finset (V F L2.natDegree) := Finset.univ.filter fun w =>
    (v₁ * w.val) %ₘ G₁ ∈ V F (G₁.natDegree - (H - u₁)) ∧
    (v₂ * w.val) %ₘ G₂ ∈ V F (G₂.natDegree - (H - u₂))
  let S3 : Finset (V F L3.natDegree) := Finset.univ.filter fun w =>
    (v₁ * w.val) %ₘ G₁ ∈ V F (G₁.natDegree - (H - u₁)) ∧
    (v₂ * w.val) %ₘ G₂ ∈ V F (G₂.natDegree - (H - u₂)) ∧
    (v₃ * w.val) %ₘ G₃ ∈ V F (G₃.natDegree - (H - u₃))
  let S4 : Finset (V F L4.natDegree) := Finset.univ.filter fun w =>
    (v₁ * w.val) %ₘ G₁ ∈ V F (G₁.natDegree - (H - u₁)) ∧
    (v₂ * w.val) %ₘ G₂ ∈ V F (G₂.natDegree - (H - u₂)) ∧
    (v₃ * w.val) %ₘ G₃ ∈ V F (G₃.natDegree - (H - u₃)) ∧
    (v₄ * w.val) %ₘ G₄ ∈ V F (G₄.natDegree - (H - u₄))
  have hstep : ∀ {Lp Gi ui : F[X]} {hi : ℕ} (hLpm : Lp.Monic) (hGim : Gi.Monic) (hco : IsCoprime ui Gi)
      (P : F[X] → Prop) [DecidablePred P] (hPmod : ∀ w : F[X], P w → P (w %ₘ Lp)),
      let Ln := lcm2 Lp Gi
      ((Finset.univ : Finset (V F Ln.natDegree)).filter fun w => P w.val ∧ (ui * w.val) %ₘ Gi ∈ V F (Gi.natDegree - hi)).card ≤
        ((Finset.univ : Finset (V F Lp.natDegree)).filter fun w => P w.val).card *
          (Fintype.card F) ^ ((Ln.natDegree - Lp.natDegree) - hi) := by
    intro Lp Gi ui hi hLpm hGim hco P _ hPmod Ln
    let SP := (Finset.univ : Finset (V F Lp.natDegree)).filter fun w => P w.val
    let SN := (Finset.univ : Finset (V F Ln.natDegree)).filter fun w => P w.val ∧ (ui * w.val) %ₘ Gi ∈ V F (Gi.natDegree - hi)
    have hsub : SN.card ≤ ∑ w₀ ∈ SP,
        ((Finset.univ : Finset (V F Ln.natDegree)).filter fun w => w.val %ₘ Lp = w₀.val ∧ (ui * w.val) %ₘ Gi ∈ V F (Gi.natDegree - hi)).card := by
      rw [← Finset.card_biUnion (fun a _ b _ hne => Finset.disjoint_left.mpr fun w h1 h2 =>
        hne (Subtype.ext ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)))]
      refine Finset.card_le_card fun w hw => ?_
      obtain ⟨hwP, hwG⟩ := (Finset.mem_filter.mp hw).2
      have hmem : w.val %ₘ Lp ∈ V F Lp.natDegree := Polynomial.mem_degreeLT.mpr (by
        rw [← degree_eq_natDegree hLpm.ne_zero]; exact degree_modByMonic_lt w.val hLpm)
      exact Finset.mem_biUnion.mpr ⟨⟨w.val %ₘ Lp, hmem⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPmod w.val hwP⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hwG⟩⟩
    calc SN.card ≤ ∑ w₀ ∈ SP, _ := hsub
      _ ≤ ∑ _w₀ ∈ SP, (Fintype.card F) ^ ((Ln.natDegree - Lp.natDegree) - hi) :=
          Finset.sum_le_sum fun w₀ _ => card_lcm_step_ext_le hLpm hGim hco hi w₀.val
      _ = SP.card * (Fintype.card F) ^ ((Ln.natDegree - Lp.natDegree) - hi) := by simp
  have hmod_inv : ∀ {Lp Ln Gi ui : F[X]} {hi : ℕ} (_hLpm : Lp.Monic) (hGim : Gi.Monic),
      Gi ∣ Lp → ∀ w : F[X], (ui * w) %ₘ Gi ∈ V F (Gi.natDegree - hi) →
        (ui * (w %ₘ Lp)) %ₘ Gi ∈ V F (Gi.natDegree - hi) := by
    intro Lp Ln Gi ui hi _ hGim hGLp w hw
    have hEq : (ui * (w %ₘ Lp)) %ₘ Gi = (ui * w) %ₘ Gi :=
      modByMonic_eq_of_dvd_sub hGim (by
        have h := dvd_mul_of_dvd_right (hGLp.trans (dvd_modByMonic_sub w Lp)) ui
        convert h using 1; ring)
    rwa [hEq]
  have h1 := hstep (Lp := L0) (Gi := G₁) (ui := v₁) (hi := H - u₁) monic_one hG1m hc1 (fun _ => True) (fun _ _ => trivial)
  have h2 := hstep (Lp := L1) (Gi := G₂) (ui := v₂) (hi := H - u₂) hL1m hG2m hc2
    (fun w => (v₁ * w) %ₘ G₁ ∈ V F (G₁.natDegree - (H - u₁)))
    (hmod_inv (Ln := L1) hL1m hG1m (dvd_lcm2_right hG1m.ne_zero))
  have d1L2 : G₁ ∣ L2 := (dvd_lcm2_right hG1m.ne_zero).trans (dvd_lcm2_left hL1m.ne_zero)
  have d2L2 : G₂ ∣ L2 := dvd_lcm2_right hG2m.ne_zero
  have h3 := hstep (Lp := L2) (Gi := G₃) (ui := v₃) (hi := H - u₃) hL2m hG3m hc3
    (fun w => (v₁ * w) %ₘ G₁ ∈ V F (G₁.natDegree - (H - u₁)) ∧ (v₂ * w) %ₘ G₂ ∈ V F (G₂.natDegree - (H - u₂)))
    (fun w hw => ⟨hmod_inv (Ln := L2) hL2m hG1m d1L2 w hw.1, hmod_inv (Ln := L2) hL2m hG2m d2L2 w hw.2⟩)
  have d1L3 : G₁ ∣ L3 := d1L2.trans (dvd_lcm2_left hL2m.ne_zero)
  have d2L3 : G₂ ∣ L3 := d2L2.trans (dvd_lcm2_left hL2m.ne_zero)
  have d3L3 : G₃ ∣ L3 := dvd_lcm2_right hG3m.ne_zero
  have h4 := hstep (Lp := L3) (Gi := G₄) (ui := v₄) (hi := H - u₄) hL3m hG4m hc4
    (fun w => (v₁ * w) %ₘ G₁ ∈ V F (G₁.natDegree - (H - u₁)) ∧
              (v₂ * w) %ₘ G₂ ∈ V F (G₂.natDegree - (H - u₂)) ∧
              (v₃ * w) %ₘ G₃ ∈ V F (G₃.natDegree - (H - u₃)))
    (fun w hw => ⟨hmod_inv (Ln := L3) hL3m hG1m d1L3 w hw.1,
                  hmod_inv (Ln := L3) hL3m hG2m d2L3 w hw.2.1,
                  hmod_inv (Ln := L3) hL3m hG3m d3L3 w hw.2.2⟩)
  have hS0 : ((Finset.univ : Finset (V F L0.natDegree)).filter fun _ => True).card = 1 := by
    simp [L0, card_V]
  have hchain : S4.card ≤ (Fintype.card F) ^
      (((L1.natDegree - L0.natDegree) - (H - u₁)) +
       ((L2.natDegree - L1.natDegree) - (H - u₂)) +
       ((L3.natDegree - L2.natDegree) - (H - u₃)) +
       ((L4.natDegree - L3.natDegree) - (H - u₄))) := by
    have h4' : S4.card ≤ S3.card * (Fintype.card F) ^ ((L4.natDegree - L3.natDegree) - (H - u₄)) := by
      have hL : S4 = (Finset.univ : Finset (V F L4.natDegree)).filter fun w =>
          ((v₁ * w.val) %ₘ G₁ ∈ V F (G₁.natDegree - (H - u₁)) ∧
           (v₂ * w.val) %ₘ G₂ ∈ V F (G₂.natDegree - (H - u₂)) ∧
           (v₃ * w.val) %ₘ G₃ ∈ V F (G₃.natDegree - (H - u₃))) ∧
          (v₄ * w.val) %ₘ G₄ ∈ V F (G₄.natDegree - (H - u₄)) := by
        ext w; simp only [S4, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
      rw [hL]; exact h4
    have h3' : S3.card ≤ S2.card * (Fintype.card F) ^ ((L3.natDegree - L2.natDegree) - (H - u₃)) := by
      have hL : S3 = (Finset.univ : Finset (V F L3.natDegree)).filter fun w =>
          ((v₁ * w.val) %ₘ G₁ ∈ V F (G₁.natDegree - (H - u₁)) ∧
           (v₂ * w.val) %ₘ G₂ ∈ V F (G₂.natDegree - (H - u₂))) ∧
          (v₃ * w.val) %ₘ G₃ ∈ V F (G₃.natDegree - (H - u₃)) := by
        ext w; simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
      rw [hL]; exact h3
    have h2' : S2.card ≤ S1.card * (Fintype.card F) ^ ((L2.natDegree - L1.natDegree) - (H - u₂)) := h2
    have h1' : S1.card ≤ 1 * (Fintype.card F) ^ ((L1.natDegree - L0.natDegree) - (H - u₁)) := by
      have h := h1; simp only [hS0, true_and] at h; exact h
    calc S4.card ≤ S3.card * _ := h4'
      _ ≤ (S2.card * _) * _ := Nat.mul_le_mul_right _ h3'
      _ ≤ ((S1.card * _) * _) * _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2')
      _ ≤ (((1 * _) * _) * _) * _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1'))
      _ = _ := by rw [one_mul, ← pow_add, ← pow_add, ← pow_add]
  have hS4_eq : ((Finset.univ : Finset (V F k)).filter fun w =>
        (v₁ * w.val) %ₘ G₁ ∈ V F (G₁.natDegree - (H - u₁)) ∧
        (v₂ * w.val) %ₘ G₂ ∈ V F (G₂.natDegree - (H - u₂)) ∧
        (v₃ * w.val) %ₘ G₃ ∈ V F (G₃.natDegree - (H - u₃)) ∧
        (v₄ * w.val) %ₘ G₄ ∈ V F (G₄.natDegree - (H - u₄))).card = S4.card := by
    have : k = L4.natDegree := hL4d.symm
    subst this; rfl
  -- Exponent inequality: `∑ (b_ν - h_ν)_+ ≤ max (a - H) (k + u_* - 2H)`.
  have hmono : ∀ {A B : F[X]}, A.Monic → B.Monic → A ∣ B → A.natDegree ≤ B.natDegree :=
    fun _ hB hd => natDegree_le_of_dvd hd hB.ne_zero
  have hd01 : L0.natDegree ≤ L1.natDegree := hmono monic_one hL1m (dvd_lcm2_left one_ne_zero)
  have hd12 : L1.natDegree ≤ L2.natDegree := hmono hL1m hL2m (dvd_lcm2_left hL1m.ne_zero)
  have hd23 : L2.natDegree ≤ L3.natDegree := hmono hL2m hL3m (dvd_lcm2_left hL2m.ne_zero)
  have hd34 : L3.natDegree ≤ L4.natDegree := hmono hL3m hL4m (dvd_lcm2_left hL3m.ne_zero)
  have hdiff_le : ∀ {Lp Gi : F[X]}, Lp.Monic → Gi.Monic →
      (lcm2 Lp Gi).natDegree - Lp.natDegree ≤ Gi.natDegree := fun {Lp Gi} hLpm hGim => by
    have h1 : (lcm2 Lp Gi).natDegree ≤ (Lp * Gi).natDegree :=
      natDegree_le_of_dvd (lcm2_dvd_of_dvd hLpm.ne_zero hGim.ne_zero (dvd_mul_right Lp Gi) (dvd_mul_left Gi Lp))
        (mul_ne_zero hLpm.ne_zero hGim.ne_zero)
    rw [hLpm.natDegree_mul hGim] at h1; omega
  have hb1 : L1.natDegree - L0.natDegree ≤ a - u₁ := (hdiff_le monic_one hG1m).trans hG1a
  have hb2 : L2.natDegree - L1.natDegree ≤ a - u₂ := (hdiff_le hL1m hG2m).trans hG2a
  have hb3 : L3.natDegree - L2.natDegree ≤ a - u₃ := (hdiff_le hL2m hG3m).trans hG3a
  have hb4 : L4.natDegree - L3.natDegree ≤ a - u₄ := (hdiff_le hL3m hG4m).trans hG4a
  have hL0d : L0.natDegree = 0 := natDegree_one
  have hexp :
      ((L1.natDegree - L0.natDegree) - (H - u₁)) +
      ((L2.natDegree - L1.natDegree) - (H - u₂)) +
      ((L3.natDegree - L2.natDegree) - (H - u₃)) +
      ((L4.natDegree - L3.natDegree) - (H - u₄)) ≤
      max (a - H) (k + (u₁ + u₂ + u₃ + u₄) - 2 * H) := by
    omega
  rw [hS4_eq]
  exact hchain.trans (Nat.pow_le_pow_right (Fintype.card_pos (α := F)) hexp)

/-- **Exact One-Row `θ ≠ 0` Dual-Character Counting Bound (`Q ∣ D'`)**:
For fixed monic `G_ν` (`deg G_ν ≤ a_ν`), `θ ∈ V F j \ {0}` (`j ≤ 2 * H`), `H ≤ a`, `a_ν - h_ν = a - H`:
`#{(E, η) ∈ M(a_ν - deg G_ν) × V(deg G_ν) : (η * E + X^(a-H) * θ) %ₘ (G_ν * E) ∈ V(a - H)} ≤ Cdiv * q^(a - H + ε₁ * (a + H))`. -/
theorem card_one_row_theta_ne_zero_le [Fintype F] {a H aν hν j gν : ℕ}
    (hHa : H ≤ a) (hj : j ≤ 2 * H) (hgν : gν ≤ aν) (_hdif : aν - hν = a - H) (_hhν : hν ≤ aν)
    {Gν θ : F[X]} (_hGm : Gν.Monic) (hGd : Gν.natDegree = gν)
    (hθV : θ ∈ V F j) (hθne : θ ≠ 0)
    {Cdiv ε₁ : ℝ} (hCdiv : 1 ≤ Cdiv) (hε₁ : 0 ≤ ε₁)
    (hdiv : ∀ f : F[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (f.natDegree : ℝ))) :
    (((Finset.univ : Finset (M F (aν - gν) × V F gν)).filter fun p =>
        (p.2.val * p.1.val + X ^ (a - H) * θ) %ₘ (Gν * p.1.val) ∈ V F (a - H)).card : ℝ) ≤
      Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * ((a + H : ℕ) : ℝ)) * (Fintype.card F : ℝ) ^ (a - H) := by
  let q : ℝ := Fintype.card F
  have hq1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  let S := (Finset.univ : Finset (M F (aν - gν) × V F gν)).filter fun p =>
    (p.2.val * p.1.val + X ^ (a - H) * θ) %ₘ (Gν * p.1.val) ∈ V F (a - H)
  -- For every `p = (E, η) ∈ S`, let `rem := (η * E + X^(a-H) * θ) %ₘ (Gν * E) ∈ V(a - H)`.
  -- Then `E ∣ X^(a-H) * θ - rem`, and `rem` uniquely determines `η ∈ V(gν)`!
  have hrem_props : ∀ p ∈ S,
      let rem := (p.2.val * p.1.val + X ^ (a - H) * θ) %ₘ (Gν * p.1.val)
      rem ∈ V F (a - H) ∧ p.1.val ∣ X ^ (a - H) * θ - rem ∧
      X ^ (a - H) * θ - rem ≠ 0 ∧ (X ^ (a - H) * θ - rem).natDegree < a + H := by
    intro p hp
    let rem := (p.2.val * p.1.val + X ^ (a - H) * θ) %ₘ (Gν * p.1.val)
    have hremV : rem ∈ V F (a - H) := (Finset.mem_filter.mp hp).2
    have hdvd : p.1.val ∣ X ^ (a - H) * θ - rem := by
      have h1 : Gν * p.1.val ∣ rem - (p.2.val * p.1.val + X ^ (a - H) * θ) :=
        dvd_modByMonic_sub _ (Gν * p.1.val)
      have h2 : p.1.val ∣ rem - (p.2.val * p.1.val + X ^ (a - H) * θ) :=
        (dvd_mul_left p.1.val Gν).trans h1
      have h3 : p.1.val ∣ p.2.val * p.1.val := dvd_mul_left p.1.val p.2.val
      convert dvd_neg.mpr (dvd_add h2 h3) using 1; ring
    have hθ_ne_prod : X ^ (a - H) * θ ≠ 0 := mul_ne_zero (monic_X_pow _).ne_zero hθne
    have hθ_deg : a - H ≤ (X ^ (a - H) * θ).natDegree := by
      rw [natDegree_mul (monic_X_pow _).ne_zero hθne, natDegree_X_pow]; omega
    have hθ_lt : (X ^ (a - H) * θ).natDegree < a + H := by
      have hlt : θ.natDegree < j := by
        have := Polynomial.mem_degreeLT.mp hθV; rwa [degree_eq_natDegree hθne, Nat.cast_lt] at this
      rw [natDegree_mul (monic_X_pow _).ne_zero hθne, natDegree_X_pow]; omega
    have hne : X ^ (a - H) * θ - rem ≠ 0 := by
      intro hz
      have hEq : rem = X ^ (a - H) * θ := (sub_eq_zero.mp hz).symm
      rw [hEq] at hremV
      have := Polynomial.mem_degreeLT.mp hremV
      rw [degree_eq_natDegree hθ_ne_prod, Nat.cast_lt] at this; omega
    have hdeg_lt : (X ^ (a - H) * θ - rem).natDegree < a + H := by
      refine (natDegree_sub_le _ _).trans_lt (max_lt hθ_lt ?_)
      by_cases hr0 : rem = 0
      · rw [hr0, natDegree_zero]; omega
      · have := Polynomial.mem_degreeLT.mp hremV
        rw [degree_eq_natDegree hr0, Nat.cast_lt] at this; omega
    exact ⟨hremV, hdvd, hne, hdeg_lt⟩
  have hη_uniq : ∀ (E : M F (aν - gν)) (p₁ p₂ : V F gν),
      (p₁.val * E.val + X ^ (a - H) * θ) %ₘ (Gν * E.val) =
      (p₂.val * E.val + X ^ (a - H) * θ) %ₘ (Gν * E.val) → p₁ = p₂ := by
    intro E p₁ p₂ hEq
    have h1 := dvd_modByMonic_sub (p₁.val * E.val + X ^ (a - H) * θ) (Gν * E.val)
    have h2 := dvd_modByMonic_sub (p₂.val * E.val + X ^ (a - H) * θ) (Gν * E.val)
    rw [hEq] at h1
    have hdiff : Gν * E.val ∣ (p₁.val - p₂.val) * E.val := by
      convert dvd_sub h2 h1 using 1; ring
    have hG_dvd : Gν ∣ p₁.val - p₂.val := by
      obtain ⟨t, ht⟩ := hdiff
      exact ⟨t, mul_right_cancel₀ E.2.1.ne_zero (by linear_combination ht)⟩
    have hmem : p₁.val - p₂.val ∈ V F gν := (V F gν).sub_mem p₁.2 p₂.2
    have hzero : p₁.val - p₂.val = 0 := by
      by_contra hne
      have hle := natDegree_le_of_dvd hG_dvd hne
      have hlt := Polynomial.mem_degreeLT.mp hmem
      rw [degree_eq_natDegree hne, Nat.cast_lt] at hlt; rw [hGd] at hle; omega
    exact Subtype.ext (sub_eq_zero.mp hzero)
  by_cases hcase : a - H ≤ aν - gν
  · -- Case `deg E ≥ a - H`: map `p ↦ (rem, E)` with `E ∣ X^(a-H) θ - rem` (`≤ τ(...)` choices per `rem`).
    have hcard : S.card ≤ ∑ rem : V F (a - H), (monicDivisors (X ^ (a - H) * θ - rem.val)).card := by
      let φ (p : M F (aν - gν) × V F gν) : V F (a - H) × F[X] :=
        let rem := (p.2.val * p.1.val + X ^ (a - H) * θ) %ₘ (Gν * p.1.val)
        if hr : rem ∈ V F (a - H) then (⟨rem, hr⟩, p.1.val) else (0, p.1.val)
      let Target := (Finset.univ : Finset (V F (a - H))).biUnion fun rem =>
        (monicDivisors (X ^ (a - H) * θ - rem.val)).image fun E => (rem, E)
      have hT : Target.card ≤ ∑ rem : V F (a - H), (monicDivisors (X ^ (a - H) * θ - rem.val)).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
      refine (Finset.card_le_card_of_injOn φ ?_ ?_).trans hT
      · intro p hp
        obtain ⟨hrV, hdvd, hne, _⟩ := hrem_props p hp
        dsimp only [φ]; rw [dite_eq_left hrV]
        exact Finset.mem_biUnion.mpr ⟨⟨_, hrV⟩, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨p.1.val, (mem_monicDivisors_iff hne).mpr ⟨p.1.2.1, hdvd⟩, rfl⟩⟩
      · intro p₁ h1 p₂ h2 hEq
        obtain ⟨hr1, _, _, _⟩ := hrem_props p₁ h1
        obtain ⟨hr2, _, _, _⟩ := hrem_props p₂ h2
        dsimp only [φ] at hEq; rw [dite_eq_left hr1, dite_eq_left hr2] at hEq
        have hEEq : p₁.1 = p₂.1 := Subtype.ext (congrArg Prod.snd hEq)
        have hremEq : (p₁.2.val * p₁.1.val + X ^ (a - H) * θ) %ₘ (Gν * p₁.1.val) =
            (p₂.2.val * p₂.1.val + X ^ (a - H) * θ) %ₘ (Gν * p₂.1.val) :=
          congrArg (fun t => t.1.val) hEq
        rw [← hEEq] at hremEq
        exact Prod.ext hEEq (hη_uniq p₁.1 p₁.2 p₂.2 hremEq)
    calc (S.card : ℝ)
        ≤ ∑ rem : V F (a - H), ((monicDivisors (X ^ (a - H) * θ - rem.val)).card : ℝ) := by
          exact_mod_cast hcard
      _ ≤ ∑ _rem : V F (a - H), Cdiv * q ^ (ε₁ * ((a + H : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun rem _ => by
            by_cases hz : X ^ (a - H) * θ - rem.val = 0
            · rw [hz, show (monicDivisors (0 : F[X])).card = 0 by simp [monicDivisors], Nat.cast_zero]
              positivity
            · refine (hdiv _ hz).trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hq1 (mul_le_mul_of_nonneg_left ?_ hε₁)) (by linarith))
              have hlt : θ.natDegree < j := by
                have := Polynomial.mem_degreeLT.mp hθV; rwa [degree_eq_natDegree hθne, Nat.cast_lt] at this
              have hdeg : (X ^ (a - H) * θ - rem.val).natDegree ≤ a + H := by
                refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
                · rw [natDegree_mul (monic_X_pow _).ne_zero hθne, natDegree_X_pow]; omega
                · by_cases hr0 : rem.val = 0
                  · rw [hr0, natDegree_zero]; omega
                  · have := Polynomial.mem_degreeLT.mp rem.2
                    rw [degree_eq_natDegree hr0, Nat.cast_lt] at this; omega
              exact_mod_cast hdeg
      _ = q ^ (a - H) * (Cdiv * q ^ (ε₁ * ((a + H : ℕ) : ℝ))) := by simp [card_V, q]
      _ = Cdiv * q ^ (ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (a - H) := by ring
  · -- Case `deg E < a - H`: for each `E`, `rem` has `≤ q^(a - H - (aν - gν))` choices (`card_V_dvd_sub_le`).
    have hcard : S.card ≤ ∑ E : M F (aν - gν),
        ((Finset.univ : Finset (V F (a - H))).filter fun rem => E.val ∣ rem.val - X ^ (a - H) * θ).card := by
      have hpart : S.card ≤ ∑ E : M F (aν - gν), (S.filter fun p => p.1 = E).card := by
        rw [← Finset.card_biUnion (fun E₁ _ E₂ _ hne => Finset.disjoint_left.mpr fun p h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
        exact Finset.card_le_card fun p hp => Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      refine hpart.trans (Finset.sum_le_sum fun E _ => ?_)
      refine Finset.card_le_card_of_injOn
        (fun p => if hr : (p.2.val * p.1.val + X ^ (a - H) * θ) %ₘ (Gν * p.1.val) ∈ V F (a - H)
          then ⟨_, hr⟩ else 0)
        (fun p hp => by
          obtain ⟨hpS, hPE⟩ := Finset.mem_filter.mp hp
          obtain ⟨hrV, hdvd, _, _⟩ := hrem_props p hpS
          simp only [dite_eq_left hrV]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← hPE]; simpa using dvd_neg.mpr hdvd)
        (fun p₁ h1 p₂ h2 hEq => by
          obtain ⟨h1S, h1E⟩ := Finset.mem_filter.mp h1
          obtain ⟨h2S, h2E⟩ := Finset.mem_filter.mp h2
          obtain ⟨hr1, _, _, _⟩ := hrem_props p₁ h1S
          obtain ⟨hr2, _, _, _⟩ := hrem_props p₂ h2S
          simp only [dite_eq_left hr1, dite_eq_left hr2] at hEq
          have hEEq : p₁.1 = p₂.1 := h1E.trans h2E.symm
          have hremEq : (p₁.2.val * p₁.1.val + X ^ (a - H) * θ) %ₘ (Gν * p₁.1.val) =
              (p₂.2.val * p₂.1.val + X ^ (a - H) * θ) %ₘ (Gν * p₂.1.val) := congrArg Subtype.val hEq
          rw [← hEEq] at hremEq
          exact Prod.ext hEEq (hη_uniq p₁.1 p₁.2 p₂.2 hremEq))
    have hnat : S.card ≤ (Fintype.card F) ^ (a - H) := by
      calc S.card ≤ ∑ E : M F (aν - gν), _ := hcard
        _ ≤ ∑ _E : M F (aν - gν), (Fintype.card F) ^ (a - H - (aν - gν)) :=
            Finset.sum_le_sum fun E _ =>
              (card_V_dvd_sub_le E.2.1.ne_zero (X ^ (a - H) * θ) (a - H)).trans_eq (by rw [E.2.2])
        _ = (Fintype.card F) ^ (a - H) := by
            simp only [Finset.sum_const, Finset.card_univ, card_M, smul_eq_mul, ← pow_add]
            congr 1; omega
    calc (S.card : ℝ) ≤ q ^ (a - H) := by dsimp only [q]; exact_mod_cast hnat
      _ = 1 * q ^ (a - H) := by ring
      _ ≤ (Cdiv * q ^ (ε₁ * ((a + H : ℕ) : ℝ))) * q ^ (a - H) :=
          mul_le_mul_of_nonneg_right
            (by calc (1 : ℝ) = 1 * 1 := by ring
                  _ ≤ Cdiv * q ^ (ε₁ * ((a + H : ℕ) : ℝ)) :=
                    mul_le_mul hCdiv (Real.one_le_rpow hq1 (by positivity)) (by norm_num) (by linarith))
            (by positivity)

/-- **Exact `r`-box Character Orthogonality**:
For monic `A` of degree `aν`, `hν ≤ aν`, and `Z : F[X]`,
`∑_{r ∈ V F hν} residueChar F ψ A (Z * r) = q^hν` if `Z %ₘ A ∈ V F (aν - hν)`, else `0`. -/
theorem sum_V_residueChar_mul_eq_ite [Fintype F] {aν hν : ℕ} (hhν : hν ≤ aν)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {A : F[X]} (hAm : A.Monic) (hAd : A.natDegree = aν) (Z : F[X]) :
    (∑ r : V F hν, residueChar F ψ A (Z * r.val)) =
      if Z %ₘ A ∈ V F (aν - hν) then (Fintype.card F : ℂ) ^ hν else 0 := by
  let χ : AddChar (V F hν) ℂ :=
    ψ.compAddMonoidHom
      { toFun := fun r => residueCoeff F A (Z * r.val)
        map_zero' := by simp [residueCoeff_zero]
        map_add' := fun r₁ r₂ => by
          change residueCoeff F A (Z * (r₁.val + r₂.val)) = _
          rw [mul_add, residueCoeff_add] }
  have hiff : χ = 0 ↔ Z %ₘ A ∈ V F (aν - hν) := by
    rw [← AddChar.one_eq_zero, AddChar.eq_one_iff]
    constructor
    · intro hall
      have hzero : ∀ k < hν, residueCoeff F A ((Z %ₘ A) * X ^ k) = 0 := fun k hk => by
        by_contra hnz
        obtain ⟨α, hα⟩ := AddChar.ne_one_iff.mp hψ
        let t : F := α / residueCoeff F A ((Z %ₘ A) * X ^ k)
        have hmemV : C t * X ^ k ∈ V F hν := by
          simpa only [Algebra.smul_def, Polynomial.algebraMap_eq] using
            (V F hν).smul_mem t (Polynomial.mem_degreeLT.mpr (by rw [degree_X_pow]; exact_mod_cast hk))
        have h1 : residueCoeff F A (Z * (C t * X ^ k)) = residueCoeff F A (C t * ((Z %ₘ A) * X ^ k)) := by
          refine residueCoeff_eq_of_dvd_sub hAm ?_
          rw [show Z * (C t * X ^ k) - C t * ((Z %ₘ A) * X ^ k) = C t * X ^ k * (Z - Z %ₘ A) by ring]
          exact dvd_mul_of_dvd_right (by simpa using dvd_neg.mpr (dvd_modByMonic_sub Z A)) _
        have hrc_C : residueCoeff F A (C t * ((Z %ₘ A) * X ^ k)) = t * residueCoeff F A ((Z %ₘ A) * X ^ k) := by
          unfold residueCoeff
          have hdiv := (modByMonic_add_div ((Z %ₘ A) * X ^ k) A).symm
          have hlt : (C t * (((Z %ₘ A) * X ^ k) %ₘ A)).degree < A.degree := by
            by_cases ht : t = 0
            · rw [ht, map_zero, zero_mul, degree_zero, degree_eq_natDegree hAm.ne_zero]; exact WithBot.bot_lt_coe _
            · rw [degree_mul, degree_C ht, zero_add]; exact degree_modByMonic_lt _ hAm
          have hmod : (C t * ((Z %ₘ A) * X ^ k)) %ₘ A = C t * (((Z %ₘ A) * X ^ k) %ₘ A) := by
            rw [show C t * ((Z %ₘ A) * X ^ k) = A * (C t * (((Z %ₘ A) * X ^ k) /ₘ A)) +
                C t * (((Z %ₘ A) * X ^ k) %ₘ A) by
                  calc C t * ((Z %ₘ A) * X ^ k)
                      = C t * (((Z %ₘ A) * X ^ k) %ₘ A + A * (((Z %ₘ A) * X ^ k) /ₘ A)) := by rw [← hdiv]
                    _ = _ := by ring, add_modByMonic, (modByMonic_eq_zero_iff_dvd hAm).mpr (dvd_mul_right _ _),
              zero_add, (modByMonic_eq_self_iff hAm).mpr hlt]
          rw [hmod, coeff_C_mul]
        have heval : χ ⟨C t * X ^ k, hmemV⟩ = ψ α := by
          change ψ (residueCoeff F A (Z * (C t * X ^ k))) = ψ α
          rw [h1, hrc_C]; congr 1; dsimp only [t]; field_simp [hnz]
        exact hα (heval.symm.trans (hall _))
      have hV0 : Z %ₘ A ∈ V F A.natDegree := Polynomial.mem_degreeLT.mpr (by
        rw [← degree_eq_natDegree hAm.ne_zero]; exact degree_modByMonic_lt Z hAm)
      have := mem_V_sub_of_residueCoeff_X_pow_eq_zero hAm hV0 (by omega) hzero
      rwa [hAd] at this
    · intro hmem r
      change ψ (residueCoeff F A (Z * r.val)) = 1
      have hEq : residueCoeff F A (Z * r.val) = residueCoeff F A ((Z %ₘ A) * r.val) :=
        residueCoeff_eq_of_dvd_sub hAm (by
          rw [← sub_mul]; exact dvd_mul_of_dvd_left (by simpa using dvd_neg.mpr (dvd_modByMonic_sub Z A)) _)
      rw [hEq]
      have hlt : ((Z %ₘ A) * r.val).degree < ((A.natDegree - 1 : ℕ) : WithBot ℕ) := by
        by_cases hz1 : Z %ₘ A = 0
        · simp [hz1]
        · by_cases hz2 : r.val = 0
          · simp [hz2]
          · have d1 : (Z %ₘ A).natDegree < aν - hν := by
              have := Polynomial.mem_degreeLT.mp hmem; rwa [degree_eq_natDegree hz1, Nat.cast_lt] at this
            have d2 : r.val.natDegree < hν := by
              have := Polynomial.mem_degreeLT.mp r.2; rwa [degree_eq_natDegree hz2, Nat.cast_lt] at this
            rw [degree_eq_natDegree (mul_ne_zero hz1 hz2), natDegree_mul hz1 hz2, Nat.cast_lt]; omega
      have hltA : ((Z %ₘ A) * r.val).degree < A.degree := by
        rw [degree_eq_natDegree hAm.ne_zero]
        exact hlt.trans_le (by exact_mod_cast Nat.sub_le A.natDegree 1)
      unfold residueCoeff
      rw [(modByMonic_eq_self_iff hAm).mpr hltA, coeff_eq_zero_of_degree_lt hlt, ψ.map_zero_eq_one]
  change (∑ r : V F hν, χ r) = _
  rw [AddChar.sum_eq_ite]
  by_cases hm : Z %ₘ A ∈ V F (aν - hν)
  · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm, card_V, Nat.cast_pow]
  · rw [ite_eq_right (mt hiff.mp hm), ite_eq_right hm]

/-- Exact 4-tuple reduced numerator `∑_ν ε_ν r_ν (D / A_ν)` with `D = lcm4 A₁ A₂ A₃ A₄`. -/
noncomputable def reducedNum (A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ : F[X]) : F[X] :=
  let D := lcm4 A₁ A₂ A₃ A₄
  r₁ * (D / A₁) + r₂ * (D / A₂) - r₃ * (D / A₃) - r₄ * (D / A₄)

noncomputable def qGpart (D' Aν G : F[X]) : F[X] :=
  G / normalize (EuclideanDomain.gcd G (D' / Aν))

noncomputable def qVpart (D' Aν G : F[X]) : F[X] :=
  (D' / Aν) / normalize (EuclideanDomain.gcd G (D' / Aν))

noncomputable def qEpart (Aν Gν : F[X]) : F[X] := Aν / Gν

theorem qdvd_part_one [Fintype F] {a H : ℕ} {ψ : AddChar F ℂ}
    {D' Aν G : F[X]} {aν : ℕ} (hDm : D'.Monic) (hAm : Aν.Monic) (hGm : G.Monic)
    (hAd : Aν.natDegree = aν) (hAD : Aν ∣ D') (hGD : G ∣ D') :
    let Gν := qGpart D' Aν G
    let vν := qVpart D' Aν G
    let Eν := qEpart Aν Gν
    Gν.Monic ∧ Gν ∣ Aν ∧ Gν ∣ G ∧ IsCoprime vν Gν ∧
    Eν ∈ M F (aν - Gν.natDegree) ∧ Gν * Eν = Aν ∧
    (∀ (r w θ : F[X]),
      residueChar F ψ G (w * (r * (D' / Aν))) *
        residueChar F ψ D' (X ^ (a - H) * θ * (r * (D' / Aν))) =
      residueChar F ψ Aν (((vν * w) * Eν + X ^ (a - H) * θ) * r)) := by
  dsimp only
  let g0 := normalize (EuclideanDomain.gcd G (D' / Aν))
  have hg0raw : EuclideanDomain.gcd G (D' / Aν) ≠ 0 :=
    fun hz => hGm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
  have hg0m : g0.Monic := Polynomial.monic_normalize hg0raw
  have hg0G : g0 ∣ G := (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
  have hg0DA : g0 ∣ D' / Aν := (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
  have hDA_mul : Aν * (D' / Aν) = D' := EuclideanDomain.mul_div_cancel' hAm.ne_zero hAD
  have hDAm : (D' / Aν).Monic := hAm.of_mul_monic_left (hDA_mul.symm ▸ hDm)
  have hG_mul : g0 * qGpart D' Aν G = G := EuclideanDomain.mul_div_cancel' hg0m.ne_zero hg0G
  have hDA_g : g0 * qVpart D' Aν G = D' / Aν := EuclideanDomain.mul_div_cancel' hg0m.ne_zero hg0DA
  have hGνm : (qGpart D' Aν G).Monic := hg0m.of_mul_monic_left (hG_mul.symm ▸ hGm)
  have hvm : (qVpart D' Aν G).Monic := hg0m.of_mul_monic_left (hDA_g.symm ▸ hDAm)
  have hGνG : qGpart D' Aν G ∣ G := ⟨g0, by rw [mul_comm]; exact hG_mul.symm⟩
  have hcop : IsCoprime (qVpart D' Aν G) (qGpart D' Aν G) := by
    by_contra hnot
    obtain ⟨p, hpi, hp1, hp2⟩ := exists_irred_dvd_of_not_coprime hnot hvm.ne_zero
    have hpg : g0 * p ∣ EuclideanDomain.gcd G (D' / Aν) := EuclideanDomain.dvd_gcd
      (hG_mul ▸ mul_dvd_mul_left g0 hp2) (hDA_g ▸ mul_dvd_mul_left g0 hp1)
    have hpg' : g0 * p ∣ g0 := hpg.trans (normalize_associated _).symm.dvd
    obtain ⟨t, ht⟩ := hpg'
    exact hpi.not_isUnit (isUnit_of_dvd_one ⟨t, (mul_left_cancel₀ hg0m.ne_zero (by linear_combination -ht)).symm⟩)
  have hGνA : qGpart D' Aν G ∣ Aν := by
    have hmul : qGpart D' Aν G ∣ Aν * qVpart D' Aν G := by
      obtain ⟨t, ht⟩ := hGD
      refine ⟨t, mul_left_cancel₀ hg0m.ne_zero ?_⟩
      calc g0 * (Aν * qVpart D' Aν G) = Aν * (g0 * qVpart D' Aν G) := by ring
        _ = Aν * (D' / Aν) := by rw [hDA_g]
        _ = D' := hDA_mul
        _ = G * t := ht
        _ = g0 * (qGpart D' Aν G * t) := by rw [← mul_assoc, hG_mul]
    exact hcop.symm.dvd_of_dvd_mul_right hmul
  have hEmul : qGpart D' Aν G * qEpart Aν (qGpart D' Aν G) = Aν :=
    EuclideanDomain.mul_div_cancel' hGνm.ne_zero hGνA
  have hEm : (qEpart Aν (qGpart D' Aν G)).Monic := hGνm.of_mul_monic_left (hEmul.symm ▸ hAm)
  have hEd : (qEpart Aν (qGpart D' Aν G)).natDegree = aν - (qGpart D' Aν G).natDegree := by
    have := congrArg natDegree hEmul
    rw [hGνm.natDegree_mul hEm, hAd] at this; omega
  have hrc_zero_of_deg0 : ∀ (M N : F[X]), M.Monic → M.natDegree = 0 → residueCoeff F M N = 0 := by
    intro M N hM h0; rw [eq_one_of_monic_natDegree_zero hM h0]
    unfold residueCoeff; rw [modByMonic_one, coeff_zero]
  have hchar : ∀ (r w θ : F[X]),
      residueChar F ψ G (w * (r * (D' / Aν))) *
        residueChar F ψ D' (X ^ (a - H) * θ * (r * (D' / Aν))) =
      residueChar F ψ Aν (((qVpart D' Aν G * w) * qEpart Aν (qGpart D' Aν G) + X ^ (a - H) * θ) * r) := by
    intro r w θ
    have h1 : residueChar F ψ G (w * (r * (D' / Aν))) =
        residueChar F ψ (qGpart D' Aν G) (qVpart D' Aν G * w * r) := by
      unfold residueChar; congr 1
      by_cases hGpos : 0 < (qGpart D' Aν G).natDegree
      · have hEqN : w * (r * (D' / Aν)) = g0 * (qVpart D' Aν G * w * r) := by
          calc w * (r * (D' / Aν)) = w * (r * (g0 * qVpart D' Aν G)) := by rw [hDA_g]
            _ = g0 * (qVpart D' Aν G * w * r) := by ring
        have hmul_rc := residueCoeff_mul_left hg0m hGνm hGpos (qVpart D' Aν G * w * r)
        rwa [hG_mul, ← hEqN] at hmul_rc
      · have h0 : (qGpart D' Aν G).natDegree = 0 := by omega
        rw [hrc_zero_of_deg0 _ _ hGνm h0]
        unfold residueCoeff
        rw [(modByMonic_eq_zero_iff_dvd hGm).mpr (by
          have h1eq : qGpart D' Aν G = 1 := eq_one_of_monic_natDegree_zero hGνm h0
          have hGg0 : G = g0 := by rw [← hG_mul, h1eq, mul_one]
          rw [hGg0, ← hDA_g]; exact ⟨w * r * qVpart D' Aν G, by ring⟩), coeff_zero]
    have h2 : residueChar F ψ (qGpart D' Aν G) (qVpart D' Aν G * w * r) =
        residueChar F ψ Aν ((qVpart D' Aν G * w) * qEpart Aν (qGpart D' Aν G) * r) := by
      unfold residueChar; congr 1
      by_cases hGpos : 0 < (qGpart D' Aν G).natDegree
      · have hEqN : (qVpart D' Aν G * w) * qEpart Aν (qGpart D' Aν G) * r =
            qEpart Aν (qGpart D' Aν G) * (qVpart D' Aν G * w * r) := by ring
        have hmul_rc := (residueCoeff_mul_left hEm hGνm hGpos (qVpart D' Aν G * w * r)).symm
        rwa [mul_comm (qEpart Aν (qGpart D' Aν G)), hEmul, ← hEqN] at hmul_rc
      · have h0 : (qGpart D' Aν G).natDegree = 0 := by omega
        rw [hrc_zero_of_deg0 _ _ hGνm h0]
        unfold residueCoeff
        rw [(modByMonic_eq_zero_iff_dvd hAm).mpr (by
          have h1eq : qGpart D' Aν G = 1 := eq_one_of_monic_natDegree_zero hGνm h0
          have hAE : qEpart Aν (qGpart D' Aν G) = Aν := by
            calc qEpart Aν (qGpart D' Aν G) = 1 * qEpart Aν (qGpart D' Aν G) := (one_mul _).symm
              _ = qGpart D' Aν G * qEpart Aν (qGpart D' Aν G) := by rw [h1eq]
              _ = Aν := hEmul
          rw [hAE]; exact ⟨qVpart D' Aν G * w * r, by ring⟩), coeff_zero]
    have h3 : residueChar F ψ D' (X ^ (a - H) * θ * (r * (D' / Aν))) =
        residueChar F ψ Aν (X ^ (a - H) * θ * r) := by
      unfold residueChar; congr 1
      by_cases hApos : 0 < Aν.natDegree
      · have hEqN : X ^ (a - H) * θ * (r * (D' / Aν)) = (D' / Aν) * (X ^ (a - H) * θ * r) := by ring
        have hmul_rc := residueCoeff_mul_left hDAm hAm hApos (X ^ (a - H) * θ * r)
        rwa [mul_comm (D' / Aν) Aν, hDA_mul, ← hEqN] at hmul_rc
      · have h0 : Aν.natDegree = 0 := by omega
        rw [hrc_zero_of_deg0 _ _ hAm h0]
        unfold residueCoeff
        rw [(modByMonic_eq_zero_iff_dvd hDm).mpr (by
          have h1eq : Aν = 1 := eq_one_of_monic_natDegree_zero hAm h0
          have hDAeq : D' = D' / Aν := by
            calc D' = Aν * (D' / Aν) := hDA_mul.symm
              _ = 1 * (D' / Aν) := by rw [h1eq]
              _ = D' / Aν := one_mul _
          calc D' ∣ D' / Aν * (X ^ (a - H) * θ * r) := by rw [← hDAeq]; exact dvd_mul_right _ _
            _ = X ^ (a - H) * θ * (r * (D' / Aν)) := by ring), coeff_zero]
    rw [h1, h2, h3, ← residueChar_add]; congr 1; ring
  exact ⟨hGνm, hGνA, hGνG, hcop, ⟨hEm, hEd⟩, hEmul, hchar⟩

theorem qdvd_lcm4_G_eq [Fintype F] {A₁ A₂ A₃ A₄ G : F[X]}
    (hm1 : A₁.Monic) (hm2 : A₂.Monic) (hm3 : A₃.Monic) (hm4 : A₄.Monic) (hGm : G.Monic)
    (hGD : G ∣ lcm4 A₁ A₂ A₃ A₄) :
    let D' := lcm4 A₁ A₂ A₃ A₄
    lcm4 (qGpart D' A₁ G) (qGpart D' A₂ G) (qGpart D' A₃ G) (qGpart D' A₄ G) = G := by
  classical
  dsimp only
  set D' := lcm4 A₁ A₂ A₃ A₄
  have hDm : D'.Monic := lcm4_monic hm1.ne_zero hm2.ne_zero hm3.ne_zero hm4.ne_zero
  obtain ⟨d1D, d2D, d3D, d4D⟩ := dvd_lcm4_all hm1.ne_zero hm2.ne_zero hm3.ne_zero hm4.ne_zero
  have hGν_prop : ∀ {A : F[X]}, A.Monic → A ∣ D' → (qGpart D' A G).Monic ∧ qGpart D' A G ∣ G :=
    fun {A} hAm hAD => by
      let g0 := normalize (EuclideanDomain.gcd G (D' / A))
      have hg0raw : EuclideanDomain.gcd G (D' / A) ≠ 0 :=
        fun hz => hGm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
      have hg0m : g0.Monic := Polynomial.monic_normalize hg0raw
      have hg0G : g0 ∣ G := (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
      have hG_mul : g0 * qGpart D' A G = G := EuclideanDomain.mul_div_cancel' hg0m.ne_zero hg0G
      exact ⟨hg0m.of_mul_monic_left (hG_mul.symm ▸ hGm), ⟨g0, by rw [mul_comm]; exact hG_mul.symm⟩⟩
  have hp1 := hGν_prop hm1 d1D
  have hp2 := hGν_prop hm2 d2D
  have hp3 := hGν_prop hm3 d3D
  have hp4 := hGν_prop hm4 d4D
  set L := lcm4 (qGpart D' A₁ G) (qGpart D' A₂ G) (qGpart D' A₃ G) (qGpart D' A₄ G)
  have hLm : L.Monic := lcm4_monic hp1.1.ne_zero hp2.1.ne_zero hp3.1.ne_zero hp4.1.ne_zero
  have hLG : L ∣ G := lcm4_dvd_of_dvd_all hp1.1.ne_zero hp2.1.ne_zero hp3.1.ne_zero hp4.1.ne_zero
    hp1.2 hp2.2 hp3.2 hp4.2
  refine eq_of_monic_of_associated hLm hGm (associated_of_dvd_dvd hLG ?_)
  rw [dvd_iff_normalizedFactors_le_normalizedFactors hGm.ne_zero hLm.ne_zero, Multiset.le_iff_count]
  intro p
  by_cases hp : p ∈ normalizedFactors G
  · have hD_le := Multiset.le_iff_count.mp
      ((dvd_iff_normalizedFactors_le_normalizedFactors hGm.ne_zero hDm.ne_zero).mp hGD) p
    let maxExp (i : F[X]) : ℕ :=
      max (max ((normalizedFactors A₁).count i) ((normalizedFactors A₂).count i))
          (max ((normalizedFactors A₃).count i) ((normalizedFactors A₄).count i))
    have hD_dvd_max : D' ∣ ∏ i ∈ AsymmetricRough.factorSet D', i ^ maxExp i := by
      have hA_le : ∀ {A : F[X]}, A.Monic → A ∣ D' →
          (∀ i, (normalizedFactors A).count i ≤ maxExp i) →
          A ∣ ∏ i ∈ AsymmetricRough.factorSet D', i ^ maxExp i := fun {A} hAm hAD hle => by
        have hsub : AsymmetricRough.factorSet A ⊆ AsymmetricRough.factorSet D' := fun i hi => by
          obtain ⟨hi1, hi2, hi3⟩ := (AsymmetricRough.mem_factorSet hAm.ne_zero).mp hi
          exact (AsymmetricRough.mem_factorSet hDm.ne_zero).mpr ⟨hi1, hi2, hi3.trans hAD⟩
        have hAeq := eq_prod_prime_pow_of_subset (fun i hi => by
          obtain ⟨hi1, hi2, _⟩ := (AsymmetricRough.mem_factorSet hDm.ne_zero).mp hi; exact ⟨hi2, hi1⟩) hAm hsub
        rw [← hAeq]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow i (hle i)
      exact lcm4_dvd_of_dvd_all hm1.ne_zero hm2.ne_zero hm3.ne_zero hm4.ne_zero
        (hA_le hm1 d1D fun i => (le_max_left _ _).trans (le_max_left _ _))
        (hA_le hm2 d2D fun i => (le_max_right _ _).trans (le_max_left _ _))
        (hA_le hm3 d3D fun i => (le_max_left _ _).trans (le_max_right _ _))
        (hA_le hm4 d4D fun i => (le_max_right _ _).trans (le_max_right _ _))
    have hcD := Multiset.le_iff_count.mp
      ((dvd_iff_normalizedFactors_le_normalizedFactors hDm.ne_zero
        (monic_prod_of_monic _ _ fun i hi => ((AsymmetricRough.mem_factorSet hDm.ne_zero).mp hi).2.1.pow _).ne_zero).mp hD_dvd_max) p
    have hp_in_D : p ∈ AsymmetricRough.factorSet D' :=
      Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (lt_of_lt_of_le (Multiset.count_pos.mpr hp) hD_le))
    have hfp : ∀ S : Finset F[X], (∀ i ∈ S, Irreducible i ∧ i.Monic) →
        (normalizedFactors (∏ i ∈ S, i ^ maxExp i)).count p = if p ∈ S then maxExp p else 0 := by
      intro S hS
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        have hm_s : (∏ i ∈ s, i ^ maxExp i).Monic :=
          monic_prod_of_monic _ _ fun i hi => (hS i (Finset.mem_cons_of_mem hi)).2.pow _
        rw [Finset.prod_cons, normalizedFactors_mul (pow_ne_zero _ (hS a (Finset.mem_cons_self _ _)).2.ne_zero) hm_s.ne_zero,
          Multiset.count_add, ih (fun i hi => hS i (Finset.mem_cons_of_mem hi))]
        have hpa : (normalizedFactors (a ^ maxExp a)).count p = if p = a then maxExp a else 0 := by
          rw [normalizedFactors_pow, normalizedFactors_irreducible (hS a (Finset.mem_cons_self _ _)).1,
            (hS a (Finset.mem_cons_self _ _)).2.normalize_eq_self,
            Multiset.count_nsmul, Multiset.count_singleton]
          split_ifs <;> simp
        rw [hpa]
        by_cases hEq : p = a
        · subst hEq; simp [ha]
        · simp [hEq]
    rw [hfp _ (fun i hi => let h := (AsymmetricRough.mem_factorSet hDm.ne_zero).mp hi; ⟨h.1, h.2.1⟩)] at hcD
    simp only [hp_in_D, ↓reduceIte] at hcD
    have hge_of_eq : ∀ {A : F[X]}, A.Monic → A ∣ D' → qGpart D' A G ∣ L →
        (normalizedFactors D').count p ≤ (normalizedFactors A).count p →
        (normalizedFactors G).count p ≤ (normalizedFactors L).count p := fun {A} hAm hAD hGνL hle => by
      have hmulDA := EuclideanDomain.mul_div_cancel' hAm.ne_zero hAD
      have hDAm : (D' / A).Monic := hAm.of_mul_monic_left (hmulDA.symm ▸ hDm)
      have hcntDA : (normalizedFactors (D' / A)).count p = 0 := by
        have h := congrArg (fun m => (normalizedFactors m).count p) hmulDA
        rw [normalizedFactors_mul hAm.ne_zero hDAm.ne_zero, Multiset.count_add] at h; omega
      let g0 := normalize (EuclideanDomain.gcd G (D' / A))
      have hg0raw : EuclideanDomain.gcd G (D' / A) ≠ 0 :=
        fun hz => hGm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
      have hg0m : g0.Monic := Polynomial.monic_normalize hg0raw
      have hg0G : g0 ∣ G := (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
      have hg0DA : g0 ∣ D' / A := (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
      have hcnt_g0 : (normalizedFactors g0).count p = 0 :=
        Nat.eq_zero_of_le_zero ((Multiset.le_iff_count.mp
          ((dvd_iff_normalizedFactors_le_normalizedFactors hg0m.ne_zero hDAm.ne_zero).mp hg0DA) p).trans hcntDA.le)
      have hmulG : g0 * qGpart D' A G = G := EuclideanDomain.mul_div_cancel' hg0m.ne_zero hg0G
      have hGνm : (qGpart D' A G).Monic := hg0m.of_mul_monic_left (hmulG.symm ▸ hGm)
      have hcnt_Gν : (normalizedFactors (qGpart D' A G)).count p = (normalizedFactors G).count p := by
        have h := congrArg (fun m => (normalizedFactors m).count p) hmulG
        rw [normalizedFactors_mul hg0m.ne_zero hGνm.ne_zero, Multiset.count_add, hcnt_g0, zero_add] at h
        exact h
      have hleL := Multiset.le_iff_count.mp
        ((dvd_iff_normalizedFactors_le_normalizedFactors hGνm.ne_zero hLm.ne_zero).mp hGνL) p
      omega
    obtain ⟨l1, l2, l3, l4⟩ := dvd_lcm4_all hp1.1.ne_zero hp2.1.ne_zero hp3.1.ne_zero hp4.1.ne_zero
    rcases le_max_iff.mp hcD with h12 | h34
    · rcases le_max_iff.mp h12 with h1' | h2'
      · exact hge_of_eq hm1 d1D l1 h1'
      · exact hge_of_eq hm2 d2D l2 h2'
    · rcases le_max_iff.mp h34 with h3' | h4'
      · exact hge_of_eq hm3 d3D l3 h3'
      · exact hge_of_eq hm4 d4D l4 h4'
  · rw [Multiset.count_eq_zero.mpr hp]; exact Nat.zero_le _

theorem qdvd_θ0_iff {Aν Gν vν Eν : F[X]} {a H aν hν : ℕ} (hGm : Gν.Monic) (hGE : Gν * Eν = Aν)
    (hAm : Aν.Monic) (hAd : Aν.natDegree = aν) (hHa : H ≤ a) (hhν : hν ≤ aν) (hdif : aν - hν = a - H)
    (w : F[X]) :
    ((vν * w) * Eν + X ^ (a - H) * 0) %ₘ Aν ∈ V F (a - H) ↔
    (vν * w) %ₘ Gν ∈ V F (Gν.natDegree - hν) := by
  rw [mul_zero, add_zero, ← hGE]
  have hEm : Eν.Monic := hGm.of_mul_monic_left (hGE.symm ▸ hAm)
  have hmod : ((vν * w) * Eν) %ₘ (Gν * Eν) = ((vν * w) %ₘ Gν) * Eν := by
    have hdiv := (modByMonic_add_div (vν * w) Gν).symm
    have htot : (vν * w) * Eν = (Gν * Eν) * ((vν * w) /ₘ Gν) + ((vν * w) %ₘ Gν) * Eν := by
      calc (vν * w) * Eν = ((vν * w) %ₘ Gν + Gν * ((vν * w) /ₘ Gν)) * Eν := by rw [← hdiv]
        _ = _ := by ring
    have hlt : (((vν * w) %ₘ Gν) * Eν).degree < (Gν * Eν).degree := by
      by_cases hr0 : (vν * w) %ₘ Gν = 0
      · rw [hr0, zero_mul, degree_zero, degree_eq_natDegree (mul_ne_zero hGm.ne_zero hEm.ne_zero)]
        exact WithBot.bot_lt_coe _
      · have hrlt : ((vν * w) %ₘ Gν).natDegree < Gν.natDegree := by
          have := degree_modByMonic_lt (vν * w) hGm
          rwa [degree_eq_natDegree hGm.ne_zero, degree_eq_natDegree hr0, Nat.cast_lt] at this
        rw [degree_eq_natDegree (mul_ne_zero hr0 hEm.ne_zero),
          degree_eq_natDegree (mul_ne_zero hGm.ne_zero hEm.ne_zero),
          natDegree_mul hr0 hEm.ne_zero, natDegree_mul hGm.ne_zero hEm.ne_zero, Nat.cast_lt]; omega
    rw [htot, add_modByMonic, (modByMonic_eq_zero_iff_dvd (hGm.mul hEm)).mpr (dvd_mul_right _ _),
      zero_add, (modByMonic_eq_self_iff (hGm.mul hEm)).mpr hlt]
  rw [hmod]
  have hdeg_add : Gν.natDegree + Eν.natDegree = aν := by rw [← hGm.natDegree_mul hEm, hGE, hAd]
  by_cases hr0 : (vν * w) %ₘ Gν = 0
  · simp [hr0]
  · rw [Polynomial.mem_degreeLT, Polynomial.mem_degreeLT,
      degree_eq_natDegree (mul_ne_zero hr0 hEm.ne_zero),
      natDegree_mul hr0 hEm.ne_zero, degree_eq_natDegree hr0, Nat.cast_lt, Nat.cast_lt]
    omega

theorem qdvd_dual_bound [Fintype F] {a H g u₁ u₂ u₃ u₄ j k : ℕ}
    (hHa : H ≤ a) (hu1 : u₁ ≤ H) (hu2 : u₂ ≤ H) (hu3 : u₃ ≤ H) (hu4 : u₄ ≤ H)
    (hdD_pos : a - H + j < 4 * a - g - (u₁ + u₂ + u₃ + u₄))
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (A : M F (a - u₁) × M F (a - u₂) × M F (a - u₃) × M F (a - u₄))
    (hDd : (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = 4 * a - g - (u₁ + u₂ + u₃ + u₄))
    (G : M F k) (hGD : G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) :
    let uStar := u₁ + u₂ + u₃ + u₄
    let dD := 4 * a - g - uStar
    let D' := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
    let q : ℝ := Fintype.card F
    (((Finset.univ : Finset (V F (H - u₁) × V F (H - u₂) × V F (H - u₃) × V F (H - u₄))).filter
        (fun r => G.val ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
            r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∧
          reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
            r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F (dD + H - a - j))).card : ℝ) ≤
      q ^ (4 * H - uStar) / q ^ (k + j) *
        ((∑ w : V F k, if
            (qVpart D' A.1.val G.val * w.val) %ₘ (qGpart D' A.1.val G.val) ∈ V F ((qGpart D' A.1.val G.val).natDegree - (H - u₁)) ∧
            (qVpart D' A.2.1.val G.val * w.val) %ₘ (qGpart D' A.2.1.val G.val) ∈ V F ((qGpart D' A.2.1.val G.val).natDegree - (H - u₂)) ∧
            (qVpart D' A.2.2.1.val G.val * w.val) %ₘ (qGpart D' A.2.2.1.val G.val) ∈ V F ((qGpart D' A.2.2.1.val G.val).natDegree - (H - u₃)) ∧
            (qVpart D' A.2.2.2.val G.val * w.val) %ₘ (qGpart D' A.2.2.2.val G.val) ∈ V F ((qGpart D' A.2.2.2.val G.val).natDegree - (H - u₄))
          then (1 : ℝ) else 0) +
         (∑ θ ∈ (Finset.univ : Finset (V F j)).filter (fun θ => θ.val ≠ 0),
          ∑ w : V F k, if
            ((qVpart D' A.1.val G.val * w.val) * qEpart A.1.val (qGpart D' A.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.1.val ∈ V F (a - H) ∧
            ((qVpart D' A.2.1.val G.val * w.val) * qEpart A.2.1.val (qGpart D' A.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.1.val ∈ V F (a - H) ∧
            ((qVpart D' A.2.2.1.val G.val * w.val) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.1.val ∈ V F (a - H) ∧
            ((qVpart D' A.2.2.2.val G.val * w.val) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.2.val ∈ V F (a - H)
          then (1 : ℝ) else 0)) := by
  classical
  dsimp only
  set uStar := u₁ + u₂ + u₃ + u₄
  set dD := 4 * a - g - uStar
  set D' := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
  let q : ℝ := Fintype.card F
  have hq0 : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hDm : D'.Monic := lcm4_monic A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
  obtain ⟨d1D, d2D, d3D, d4D⟩ := dvd_lcm4_all A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
  have hp1 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm A.1.2.1 G.2.1 A.1.2.2 d1D hGD
  have hp2 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm A.2.1.2.1 G.2.1 A.2.1.2.2 d2D hGD
  have hp3 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm A.2.2.1.2.1 G.2.1 A.2.2.1.2.2 d3D hGD
  have hp4 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm A.2.2.2.2.1 G.2.1 A.2.2.2.2.2 d4D hGD
  let h1 := H - u₁; let h2 := H - u₂; let h3 := H - u₃; let h4 := H - u₄
  let a1 := a - u₁; let a2 := a - u₂; let a3 := a - u₃; let a4 := a - u₄
  let Rset := (Finset.univ : Finset (V F h1 × V F h2 × V F h3 × V F h4)).filter
    (fun r => G.val ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
        r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∧
      reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
        r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F (dD + H - a - j))
  have hX_mem : ∀ r : V F h1 × V F h2 × V F h3 × V F h4,
      reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
        r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F (dD + H - a) := fun r => by
    have hterm : ∀ {Aν rν : F[X]} {aν hν : ℕ}, Aν.Monic → Aν.natDegree = aν → Aν ∣ D' →
        hν ≤ aν → aν - hν = a - H → rν ∈ V F hν → rν * (D' / Aν) ∈ V F (dD + H - a) := by
      intro Aν rν aν hν hAm hAd hAD hhle hdif hr
      by_cases hr0 : rν = 0
      · simp [hr0]
      · have hmul := EuclideanDomain.mul_div_cancel' hAm.ne_zero hAD
        have hDAm : (D' / Aν).Monic := hAm.of_mul_monic_left (hmul.symm ▸ hDm)
        have hDAd : (D' / Aν).natDegree = dD - aν := by
          have := congrArg natDegree hmul; rw [hAm.natDegree_mul hDAm, hAd, hDd] at this; omega
        have hA_le : aν ≤ dD := by
          have := natDegree_le_of_dvd hAD hDm.ne_zero; rwa [hAd, hDd] at this
        have hrlt : rν.natDegree < hν := by
          have := Polynomial.mem_degreeLT.mp hr; rwa [degree_eq_natDegree hr0, Nat.cast_lt] at this
        rw [Polynomial.mem_degreeLT, degree_eq_natDegree (mul_ne_zero hr0 hDAm.ne_zero),
          natDegree_mul hr0 hDAm.ne_zero, hDAd, Nat.cast_lt]; omega
    unfold reducedNum
    exact (V F _).sub_mem ((V F _).sub_mem ((V F _).add_mem
      (hterm A.1.2.1 A.1.2.2 d1D (by omega) (by omega) r.1.2)
      (hterm A.2.1.2.1 A.2.1.2.2 d2D (by omega) (by omega) r.2.1.2))
      (hterm A.2.2.1.2.1 A.2.2.1.2.2 d3D (by omega) (by omega) r.2.2.1.2))
      (hterm A.2.2.2.2.1 A.2.2.2.2.2 d4D (by omega) (by omega) r.2.2.2.2)
  have hθ_orth : ∀ (X₁ : F[X]), X₁ ∈ V F (dD + H - a) →
      (∑ θ : V F j, residueChar F ψ D' (X ^ (a - H) * θ.val * X₁)) =
        if X₁ ∈ V F (dD + H - a - j) then (Fintype.card F : ℂ) ^ j else 0 := fun X₁ hX₁ => by
    let χ : AddChar (V F j) ℂ :=
      ψ.compAddMonoidHom
        { toFun := fun θ => residueCoeff F D' (X ^ (a - H) * θ.val * X₁)
          map_zero' := by simp [residueCoeff_zero]
          map_add' := fun θ₁ θ₂ => by
            change residueCoeff F D' (X ^ (a - H) * (θ₁.val + θ₂.val) * X₁) = _
            rw [mul_add, add_mul, residueCoeff_add] }
    have hiff : χ = 0 ↔ X₁ ∈ V F (dD + H - a - j) := by
      rw [← AddChar.one_eq_zero, AddChar.eq_one_iff]
      constructor
      · intro hall
        by_contra hnot
        have hX0 : X₁ ≠ 0 := fun hz => hnot (hz ▸ (V F _).zero_mem)
        have hXlt : X₁.natDegree < dD + H - a := by
          have := Polynomial.mem_degreeLT.mp hX₁; rwa [degree_eq_natDegree hX0, Nat.cast_lt] at this
        have hXge : dD + H - a - j ≤ X₁.natDegree := by
          by_contra hlt; push Not at hlt
          exact hnot (Polynomial.mem_degreeLT.mpr (by rw [degree_eq_natDegree hX0, Nat.cast_lt]; exact hlt))
        let tdeg : ℕ := dD - 1 - (a - H) - X₁.natDegree
        have htdeg_lt : tdeg < j := by omega
        obtain ⟨α, hα⟩ := AddChar.ne_one_iff.mp hψ
        let c0 : F := α / X₁.leadingCoeff
        have hmem : C c0 * X ^ tdeg ∈ V F j := by
          simpa only [Algebra.smul_def, Polynomial.algebraMap_eq] using
            (V F j).smul_mem c0 (Polynomial.mem_degreeLT.mpr (by rw [degree_X_pow]; exact_mod_cast htdeg_lt))
        have hdeg_prod : (X ^ (a - H) * (C c0 * X ^ tdeg) * X₁).degree < D'.degree := by
          by_cases hc0 : c0 = 0
          · rw [hc0, map_zero, zero_mul, mul_zero, zero_mul, degree_zero, degree_eq_natDegree hDm.ne_zero]
            exact WithBot.bot_lt_coe _
          · have hne1 : X ^ (a - H) * (C c0 * X ^ tdeg) * X₁ ≠ 0 :=
              mul_ne_zero (mul_ne_zero (monic_X_pow _).ne_zero (mul_ne_zero (C_ne_zero.mpr hc0) (monic_X_pow _).ne_zero)) hX0
            rw [degree_eq_natDegree hne1, natDegree_mul (mul_ne_zero (monic_X_pow _).ne_zero (mul_ne_zero (C_ne_zero.mpr hc0) (monic_X_pow _).ne_zero)) hX0,
              natDegree_mul (monic_X_pow _).ne_zero (mul_ne_zero (C_ne_zero.mpr hc0) (monic_X_pow _).ne_zero),
              natDegree_mul (C_ne_zero.mpr hc0) (monic_X_pow _).ne_zero, natDegree_X_pow, natDegree_C,
              natDegree_X_pow, degree_eq_natDegree hDm.ne_zero, hDd, Nat.cast_lt]; omega
        have hrc : residueCoeff F D' (X ^ (a - H) * (C c0 * X ^ tdeg) * X₁) = α := by
          unfold residueCoeff
          rw [(modByMonic_eq_self_iff hDm).mpr hdeg_prod, hDd,
            show X ^ (a - H) * (C c0 * X ^ tdeg) * X₁ = (C c0 * X₁) * X ^ ((a - H) + tdeg) by ring,
            show dD - 1 = X₁.natDegree + ((a - H) + tdeg) by omega,
            coeff_mul_X_pow, coeff_C_mul, coeff_natDegree]
          dsimp only [c0]; field_simp [leadingCoeff_ne_zero.mpr hX0]
        exact hα ((congrArg ψ hrc).symm.trans (hall ⟨C c0 * X ^ tdeg, hmem⟩))
      · intro hmem θ
        change ψ (residueCoeff F D' (X ^ (a - H) * θ.val * X₁)) = 1
        have hlt : (X ^ (a - H) * θ.val * X₁).degree < ((D'.natDegree - 1 : ℕ) : WithBot ℕ) := by
          by_cases hθ0 : θ.val = 0
          · simp [hθ0]
          · by_cases hX0 : X₁ = 0
            · simp [hX0]
            · have dθ : θ.val.natDegree < j := by
                have := Polynomial.mem_degreeLT.mp θ.2; rwa [degree_eq_natDegree hθ0, Nat.cast_lt] at this
              have dX : X₁.natDegree < dD + H - a - j := by
                have := Polynomial.mem_degreeLT.mp hmem; rwa [degree_eq_natDegree hX0, Nat.cast_lt] at this
              rw [degree_eq_natDegree (mul_ne_zero (mul_ne_zero (monic_X_pow _).ne_zero hθ0) hX0),
                natDegree_mul (mul_ne_zero (monic_X_pow _).ne_zero hθ0) hX0,
                natDegree_mul (monic_X_pow _).ne_zero hθ0, natDegree_X_pow, hDd, Nat.cast_lt]; omega
        have hltD : (X ^ (a - H) * θ.val * X₁).degree < D'.degree := by
          rw [degree_eq_natDegree hDm.ne_zero]; exact hlt.trans_le (by exact_mod_cast Nat.sub_le _ 1)
        unfold residueCoeff
        rw [(modByMonic_eq_self_iff hDm).mpr hltD, coeff_eq_zero_of_degree_lt hlt, ψ.map_zero_eq_one]
    change (∑ θ : V F j, χ θ) = _
    rw [AddChar.sum_eq_ite]
    by_cases hm : X₁ ∈ V F (dD + H - a - j)
    · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm, card_V, Nat.cast_pow]
    · rw [ite_eq_right (mt hiff.mp hm), ite_eq_right hm]
  have hEq_C : ((Fintype.card F : ℂ) ^ (k + j)) * (Rset.card : ℂ) =
      ∑ θ : V F j, ∑ w : V F k,
        (∑ r1 : V F h1, residueChar F ψ A.1.val (((qVpart D' A.1.val G.val * w.val) * qEpart A.1.val (qGpart D' A.1.val G.val) + X ^ (a - H) * θ.val) * r1.val)) *
        (∑ r2 : V F h2, residueChar F ψ A.2.1.val (((qVpart D' A.2.1.val G.val * w.val) * qEpart A.2.1.val (qGpart D' A.2.1.val G.val) + X ^ (a - H) * θ.val) * r2.val)) *
        (∑ r3 : V F h3, residueChar F ψ A.2.2.1.val (((qVpart D' A.2.2.1.val G.val * (-w.val)) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * (-θ.val)) * r3.val)) *
        (∑ r4 : V F h4, residueChar F ψ A.2.2.2.val (((qVpart D' A.2.2.2.val G.val * (-w.val)) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * (-θ.val)) * r4.val)) := by
    have hLHS : ((Fintype.card F : ℂ) ^ (k + j)) * (Rset.card : ℂ) =
        ∑ r : V F h1 × V F h2 × V F h3 × V F h4,
          (∑ w : V F k, residueChar F ψ G.val (w.val * reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
              r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val)) *
          (∑ θ : V F j, residueChar F ψ D' (X ^ (a - H) * θ.val *
            reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
              r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val)) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [sum_V_residueChar_eq_ite ψ hψ G.2 _, hθ_orth _ (hX_mem r)]
      by_cases hc1 : G.val ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
          r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val <;>
      by_cases hc2 : reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
          r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F (dD + H - a - j) <;>
      simp [hc1, hc2, pow_add]
    rw [hLHS]
    have hfact : ∀ r : V F h1 × V F h2 × V F h3 × V F h4,
        (∑ w : V F k, residueChar F ψ G.val (w.val * reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
            r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val)) *
        (∑ θ : V F j, residueChar F ψ D' (X ^ (a - H) * θ.val *
          reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
            r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val)) =
        ∑ θ : V F j, ∑ w : V F k,
          residueChar F ψ A.1.val (((qVpart D' A.1.val G.val * w.val) * qEpart A.1.val (qGpart D' A.1.val G.val) + X ^ (a - H) * θ.val) * r.1.val) *
          residueChar F ψ A.2.1.val (((qVpart D' A.2.1.val G.val * w.val) * qEpart A.2.1.val (qGpart D' A.2.1.val G.val) + X ^ (a - H) * θ.val) * r.2.1.val) *
          residueChar F ψ A.2.2.1.val (((qVpart D' A.2.2.1.val G.val * (-w.val)) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * (-θ.val)) * r.2.2.1.val) *
          residueChar F ψ A.2.2.2.val (((qVpart D' A.2.2.2.val G.val * (-w.val)) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * (-θ.val)) * r.2.2.2.val) := fun r => by
      rw [Finset.sum_mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun w _ => ?_
      rw [← hp1.2.2.2.2.2.2 r.1.val w.val θ.val, ← hp2.2.2.2.2.2.2 r.2.1.val w.val θ.val,
          ← hp3.2.2.2.2.2.2 r.2.2.1.val (-w.val) (-θ.val), ← hp4.2.2.2.2.2.2 r.2.2.2.val (-w.val) (-θ.val)]
      have heqG : residueChar F ψ G.val (w.val * reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
            r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val) =
          residueChar F ψ G.val (w.val * (r.1.val * (D' / A.1.val))) *
          residueChar F ψ G.val (w.val * (r.2.1.val * (D' / A.2.1.val))) *
          residueChar F ψ G.val ((-w.val) * (r.2.2.1.val * (D' / A.2.2.1.val))) *
          residueChar F ψ G.val ((-w.val) * (r.2.2.2.val * (D' / A.2.2.2.val))) := by
        rw [← residueChar_add, ← residueChar_add, ← residueChar_add]; congr 1; unfold reducedNum; ring
      have heqD : residueChar F ψ D' (X ^ (a - H) * θ.val * reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
            r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val) =
          residueChar F ψ D' (X ^ (a - H) * θ.val * (r.1.val * (D' / A.1.val))) *
          residueChar F ψ D' (X ^ (a - H) * θ.val * (r.2.1.val * (D' / A.2.1.val))) *
          residueChar F ψ D' (X ^ (a - H) * (-θ.val) * (r.2.2.1.val * (D' / A.2.2.1.val))) *
          residueChar F ψ D' (X ^ (a - H) * (-θ.val) * (r.2.2.2.val * (D' / A.2.2.2.val))) := by
        rw [← residueChar_add, ← residueChar_add, ← residueChar_add]; congr 1; unfold reducedNum; ring
      rw [heqG, heqD]; ring
    rw [Finset.sum_congr rfl fun r _ => hfact r, Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h4prod :
        ∀ (f₁ : V F h1 → ℂ) (f₂ : V F h2 → ℂ) (f₃ : V F h3 → ℂ) (f₄ : V F h4 → ℂ),
        (∑ r : V F h1 × V F h2 × V F h3 × V F h4, f₁ r.1 * f₂ r.2.1 * f₃ r.2.2.1 * f₄ r.2.2.2) =
          (∑ r₁, f₁ r₁) * (∑ r₂, f₂ r₂) * (∑ r₃, f₃ r₃) * (∑ r₄, f₄ r₄) := by
      intro f₁ f₂ f₃ f₄
      simp only [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      congr 1; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      congr 1; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    exact h4prod
      (fun r1 => residueChar F ψ A.1.val (((qVpart D' A.1.val G.val * w.val) * qEpart A.1.val (qGpart D' A.1.val G.val) + X ^ (a - H) * θ.val) * r1.val))
      (fun r2 => residueChar F ψ A.2.1.val (((qVpart D' A.2.1.val G.val * w.val) * qEpart A.2.1.val (qGpart D' A.2.1.val G.val) + X ^ (a - H) * θ.val) * r2.val))
      (fun r3 => residueChar F ψ A.2.2.1.val (((qVpart D' A.2.2.1.val G.val * (-w.val)) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * (-θ.val)) * r3.val))
      (fun r4 => residueChar F ψ A.2.2.2.val (((qVpart D' A.2.2.2.val G.val * (-w.val)) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * (-θ.val)) * r4.val))
  have hneg_mem : ∀ {Aν : F[X]}, Aν.Monic → ∀ (P : F[X]),
      (-P) %ₘ Aν ∈ V F (a - H) ↔ P %ₘ Aν ∈ V F (a - H) := fun {Aν} hAm P => by
    have hEq : (-P) %ₘ Aν = -(P %ₘ Aν) := by
      have hsub : Aν ∣ (-P) - (-(P %ₘ Aν)) := by
        have := dvd_modByMonic_sub P Aν; convert this using 1; ring
      have hlt : (-(P %ₘ Aν)).degree < Aν.degree := by rw [degree_neg]; exact degree_modByMonic_lt P hAm
      exact (modByMonic_eq_of_dvd_sub hAm hsub).trans ((modByMonic_eq_self_iff hAm).mpr hlt)
    rw [hEq]; exact ⟨fun h => by simpa using (V F _).neg_mem h, fun h => (V F _).neg_mem h⟩
  have hsum_split :
      (∑ θ : V F j, ∑ w : V F k, if
        ((qVpart D' A.1.val G.val * w.val) * qEpart A.1.val (qGpart D' A.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.1.val ∈ V F (a - H) ∧
        ((qVpart D' A.2.1.val G.val * w.val) * qEpart A.2.1.val (qGpart D' A.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.1.val ∈ V F (a - H) ∧
        ((qVpart D' A.2.2.1.val G.val * w.val) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.1.val ∈ V F (a - H) ∧
        ((qVpart D' A.2.2.2.val G.val * w.val) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.2.val ∈ V F (a - H)
        then (1 : ℝ) else 0) =
      (∑ w : V F k, if
        (qVpart D' A.1.val G.val * w.val) %ₘ (qGpart D' A.1.val G.val) ∈ V F ((qGpart D' A.1.val G.val).natDegree - h1) ∧
        (qVpart D' A.2.1.val G.val * w.val) %ₘ (qGpart D' A.2.1.val G.val) ∈ V F ((qGpart D' A.2.1.val G.val).natDegree - h2) ∧
        (qVpart D' A.2.2.1.val G.val * w.val) %ₘ (qGpart D' A.2.2.1.val G.val) ∈ V F ((qGpart D' A.2.2.1.val G.val).natDegree - h3) ∧
        (qVpart D' A.2.2.2.val G.val * w.val) %ₘ (qGpart D' A.2.2.2.val G.val) ∈ V F ((qGpart D' A.2.2.2.val G.val).natDegree - h4)
        then (1 : ℝ) else 0) +
      (∑ θ ∈ (Finset.univ : Finset (V F j)).filter (fun θ => θ.val ≠ 0), ∑ w : V F k, if
        ((qVpart D' A.1.val G.val * w.val) * qEpart A.1.val (qGpart D' A.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.1.val ∈ V F (a - H) ∧
        ((qVpart D' A.2.1.val G.val * w.val) * qEpart A.2.1.val (qGpart D' A.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.1.val ∈ V F (a - H) ∧
        ((qVpart D' A.2.2.1.val G.val * w.val) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.1.val ∈ V F (a - H) ∧
        ((qVpart D' A.2.2.2.val G.val * w.val) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.2.val ∈ V F (a - H)
        then (1 : ℝ) else 0) := by
    have h0eq : ∀ w : V F k,
        (((qVpart D' A.1.val G.val * w.val) * qEpart A.1.val (qGpart D' A.1.val G.val) + X ^ (a - H) * (0 : V F j).val) %ₘ A.1.val ∈ V F (a - H) ∧
         ((qVpart D' A.2.1.val G.val * w.val) * qEpart A.2.1.val (qGpart D' A.2.1.val G.val) + X ^ (a - H) * (0 : V F j).val) %ₘ A.2.1.val ∈ V F (a - H) ∧
         ((qVpart D' A.2.2.1.val G.val * w.val) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * (0 : V F j).val) %ₘ A.2.2.1.val ∈ V F (a - H) ∧
         ((qVpart D' A.2.2.2.val G.val * w.val) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * (0 : V F j).val) %ₘ A.2.2.2.val ∈ V F (a - H)) ↔
        ((qVpart D' A.1.val G.val * w.val) %ₘ (qGpart D' A.1.val G.val) ∈ V F ((qGpart D' A.1.val G.val).natDegree - h1) ∧
         (qVpart D' A.2.1.val G.val * w.val) %ₘ (qGpart D' A.2.1.val G.val) ∈ V F ((qGpart D' A.2.1.val G.val).natDegree - h2) ∧
         (qVpart D' A.2.2.1.val G.val * w.val) %ₘ (qGpart D' A.2.2.1.val G.val) ∈ V F ((qGpart D' A.2.2.1.val G.val).natDegree - h3) ∧
         (qVpart D' A.2.2.2.val G.val * w.val) %ₘ (qGpart D' A.2.2.2.val G.val) ∈ V F ((qGpart D' A.2.2.2.val G.val).natDegree - h4)) := fun w => by
      have hz0 : (0 : V F j).val = 0 := rfl
      rw [hz0,
        qdvd_θ0_iff hp1.1 hp1.2.2.2.2.2.1 A.1.2.1 A.1.2.2 hHa (show h1 ≤ a1 by dsimp only [h1, a1]; omega) (show a1 - h1 = a - H by dsimp only [h1, a1]; omega) w.val,
        qdvd_θ0_iff hp2.1 hp2.2.2.2.2.2.1 A.2.1.2.1 A.2.1.2.2 hHa (show h2 ≤ a2 by dsimp only [h2, a2]; omega) (show a2 - h2 = a - H by dsimp only [h2, a2]; omega) w.val,
        qdvd_θ0_iff hp3.1 hp3.2.2.2.2.2.1 A.2.2.1.2.1 A.2.2.1.2.2 hHa (show h3 ≤ a3 by dsimp only [h3, a3]; omega) (show a3 - h3 = a - H by dsimp only [h3, a3]; omega) w.val,
        qdvd_θ0_iff hp4.1 hp4.2.2.2.2.2.1 A.2.2.2.2.1 A.2.2.2.2.2 hHa (show h4 ≤ a4 by dsimp only [h4, a4]; omega) (show a4 - h4 = a - H by dsimp only [h4, a4]; omega) w.val]
    have hfeq : (Finset.univ : Finset (V F j)).filter (fun θ => θ.val ≠ 0) =
        (Finset.univ : Finset (V F j)).erase 0 := by
      ext θ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h hz => h (congrArg Subtype.val hz), fun h hz => h (Subtype.ext hz)⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : V F j)), hfeq]
    congr 1; refine Finset.sum_congr rfl fun w _ => by simp only [h0eq w]
  have hnorm : q ^ (k + j) * (Rset.card : ℝ) ≤ q ^ (4 * H - uStar) *
      ((∑ w : V F k, if
          (qVpart D' A.1.val G.val * w.val) %ₘ (qGpart D' A.1.val G.val) ∈ V F ((qGpart D' A.1.val G.val).natDegree - (H - u₁)) ∧
          (qVpart D' A.2.1.val G.val * w.val) %ₘ (qGpart D' A.2.1.val G.val) ∈ V F ((qGpart D' A.2.1.val G.val).natDegree - (H - u₂)) ∧
          (qVpart D' A.2.2.1.val G.val * w.val) %ₘ (qGpart D' A.2.2.1.val G.val) ∈ V F ((qGpart D' A.2.2.1.val G.val).natDegree - (H - u₃)) ∧
          (qVpart D' A.2.2.2.val G.val * w.val) %ₘ (qGpart D' A.2.2.2.val G.val) ∈ V F ((qGpart D' A.2.2.2.val G.val).natDegree - (H - u₄))
        then (1 : ℝ) else 0) +
       (∑ θ ∈ (Finset.univ : Finset (V F j)).filter (fun θ => θ.val ≠ 0),
        ∑ w : V F k, if
          ((qVpart D' A.1.val G.val * w.val) * qEpart A.1.val (qGpart D' A.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.1.val ∈ V F (a - H) ∧
          ((qVpart D' A.2.1.val G.val * w.val) * qEpart A.2.1.val (qGpart D' A.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.1.val ∈ V F (a - H) ∧
          ((qVpart D' A.2.2.1.val G.val * w.val) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.1.val ∈ V F (a - H) ∧
          ((qVpart D' A.2.2.2.val G.val * w.val) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.2.val ∈ V F (a - H)
        then (1 : ℝ) else 0)) := by
    have hnormL : q ^ (k + j) * (Rset.card : ℝ) = ‖((Fintype.card F : ℂ) ^ (k + j)) * (Rset.card : ℂ)‖ := by
      rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    rw [hnormL, hEq_C, ← hsum_split]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun θ _ => (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [sum_V_residueChar_mul_eq_ite (by omega : h1 ≤ a1) hψ A.1.2.1 A.1.2.2,
        sum_V_residueChar_mul_eq_ite (by omega : h2 ≤ a2) hψ A.2.1.2.1 A.2.1.2.2,
        sum_V_residueChar_mul_eq_ite (by omega : h3 ≤ a3) hψ A.2.2.1.2.1 A.2.2.1.2.2,
        sum_V_residueChar_mul_eq_ite (by omega : h4 ≤ a4) hψ A.2.2.2.2.1 A.2.2.2.2.2]
    rw [show a1 - h1 = a - H by omega, show a2 - h2 = a - H by omega,
        show a3 - h3 = a - H by omega, show a4 - h4 = a - H by omega]
    have h3neg : ((qVpart D' A.2.2.1.val G.val * (-w.val)) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * (-θ.val)) %ₘ A.2.2.1.val ∈ V F (a - H) ↔
        ((qVpart D' A.2.2.1.val G.val * w.val) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.1.val ∈ V F (a - H) := by
      rw [show (qVpart D' A.2.2.1.val G.val * (-w.val)) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * (-θ.val) =
        -((qVpart D' A.2.2.1.val G.val * w.val) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * θ.val) by ring]
      exact hneg_mem A.2.2.1.2.1 _
    have h4neg : ((qVpart D' A.2.2.2.val G.val * (-w.val)) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * (-θ.val)) %ₘ A.2.2.2.val ∈ V F (a - H) ↔
        ((qVpart D' A.2.2.2.val G.val * w.val) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.2.val ∈ V F (a - H) := by
      rw [show (qVpart D' A.2.2.2.val G.val * (-w.val)) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * (-θ.val) =
        -((qVpart D' A.2.2.2.val G.val * w.val) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * θ.val) by ring]
      exact hneg_mem A.2.2.2.2.1 _
    rw [h3neg, h4neg]
    by_cases c1 : ((qVpart D' A.1.val G.val * w.val) * qEpart A.1.val (qGpart D' A.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.1.val ∈ V F (a - H) <;>
    by_cases c2 : ((qVpart D' A.2.1.val G.val * w.val) * qEpart A.2.1.val (qGpart D' A.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.1.val ∈ V F (a - H) <;>
    by_cases c3 : ((qVpart D' A.2.2.1.val G.val * w.val) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.1.val ∈ V F (a - H) <;>
    by_cases c4 : ((qVpart D' A.2.2.2.val G.val * w.val) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.2.val ∈ V F (a - H)
    · simp only [c1, c2, c3, c4, and_self, ite_true, mul_one, norm_mul, norm_pow, Complex.norm_natCast]
      rw [← pow_add, ← pow_add, ← pow_add, show h1 + h2 + h3 + h4 = 4 * H - uStar by omega]
    all_goals simp [c1, c2, c3, c4]
  have hqkj : 0 < q ^ (k + j) := pow_pos hq0 _
  calc (Rset.card : ℝ) = (q ^ (k + j))⁻¹ * (q ^ (k + j) * (Rset.card : ℝ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hqkj.ne', one_mul]
    _ ≤ (q ^ (k + j))⁻¹ * (q ^ (4 * H - uStar) * _) := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = _ := by ring

theorem qdvd_row_theta_ne_zero_le [Fintype F] {a H j aν hν : ℕ} {Gval Gν θ : F[X]}
    (hHa : H ≤ a) (hj : j ≤ 2 * H) {Cdiv ε₁ : ℝ} (hCdiv : 1 ≤ Cdiv) (hε₁ : 0 ≤ ε₁)
    (hdiv : ∀ f : F[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (f.natDegree : ℝ)))
    (hhν : hν ≤ aν) (hdif : aν - hν = a - H) (hGne : Gval ≠ 0) (hGν : Gν ∈ monicDivisors Gval)
    (hθm : θ ∈ V F j) (hθne : θ ≠ 0) :
    (((Finset.univ : Finset (M F (aν - Gν.natDegree) × V F Gν.natDegree)).filter fun p =>
        (p.2.val * p.1.val + X ^ (a - H) * θ) %ₘ (Gν * p.1.val) ∈ V F (a - H)).card : ℝ) ≤
      Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * ((a + H : ℕ) : ℝ)) * (Fintype.card F : ℝ) ^ (a - H) := by
  let q : ℝ := Fintype.card F
  have hq1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  obtain ⟨hGm, _⟩ := (mem_monicDivisors_iff hGne).mp hGν
  by_cases hle : Gν.natDegree ≤ aν
  · exact card_one_row_theta_ne_zero_le hHa hj hle hdif hhν hGm rfl hθm hθne hCdiv hε₁ hdiv
  · have hsub : ((Finset.univ : Finset (M F (aν - Gν.natDegree) × V F Gν.natDegree)).filter fun p =>
        (p.2.val * p.1.val + X ^ (a - H) * θ) %ₘ (Gν * p.1.val) ∈ V F (a - H)).card ≤
        Fintype.card (V F (a - H)) := by
      refine Finset.card_le_card_of_injOn
        (fun p => if hr : (p.2.val * p.1.val + X ^ (a - H) * θ) %ₘ (Gν * p.1.val) ∈ V F (a - H)
          then ⟨_, hr⟩ else 0)
        (fun _ _ => Finset.mem_univ _)
        (fun p₁ hp1 p₂ hp2 hEq => by
          have e1 : p₁.1 = p₂.1 := Subtype.ext (by
            have h1' := eq_one_of_monic_natDegree_zero p₁.1.2.1 (by rw [p₁.1.2.2]; omega)
            have h2' := eq_one_of_monic_natDegree_zero p₂.1.2.1 (by rw [p₂.1.2.2]; omega)
            exact h1'.trans h2'.symm)
          have hr1 := (Finset.mem_filter.mp hp1).2
          have hr2 := (Finset.mem_filter.mp hp2).2
          dsimp only at hEq; rw [dite_eq_left hr1, dite_eq_left hr2] at hEq
          have hremEq : (p₁.2.val * p₁.1.val + X ^ (a - H) * θ) %ₘ (Gν * p₁.1.val) =
              (p₂.2.val * p₂.1.val + X ^ (a - H) * θ) %ₘ (Gν * p₂.1.val) := congrArg Subtype.val hEq
          have h1val : p₁.1.val = 1 := eq_one_of_monic_natDegree_zero p₁.1.2.1 (by rw [p₁.1.2.2]; omega)
          rw [← e1, h1val, mul_one, mul_one, mul_one] at hremEq
          have hd := dvd_sub (dvd_modByMonic_sub (p₂.2.val + X ^ (a - H) * θ) Gν)
            (dvd_modByMonic_sub (p₁.2.val + X ^ (a - H) * θ) Gν)
          rw [hremEq] at hd
          have hGd : Gν ∣ p₁.2.val - p₂.2.val := by convert hd using 1; ring
          have hηEq : p₁.2 = p₂.2 := Subtype.ext (sub_eq_zero.mp (by
            by_contra hne
            have hl := natDegree_le_of_dvd hGd hne
            have hu := Polynomial.mem_degreeLT.mp ((V F Gν.natDegree).sub_mem p₁.2.2 p₂.2.2)
            rw [degree_eq_natDegree hne, Nat.cast_lt] at hu; omega))
          exact Prod.ext e1 hηEq)
    calc _ ≤ (Fintype.card (V F (a - H)) : ℝ) := by exact_mod_cast hsub
      _ = 1 * q ^ (a - H) := by rw [card_V, Nat.cast_pow, one_mul]
      _ ≤ Cdiv * q ^ (ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (a - H) :=
          mul_le_mul_of_nonneg_right
            (by calc (1 : ℝ) = 1 * 1 := by ring
                  _ ≤ _ := mul_le_mul hCdiv (Real.one_le_rpow hq1 (by positivity)) (by norm_num) (by linarith))
            (by positivity)
end StrongDiffUnconditional

end
end OddTwin.Char3Prop26Final


end
