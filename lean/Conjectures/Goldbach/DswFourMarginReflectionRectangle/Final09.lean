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
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Final03
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Final04
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Final05
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Final06
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Final07
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Final08a
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Final08b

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
section StrongDiffUnconditional
variable {F : Type*} [Field F]

/-! ### High branch + final assembly of `strongReflectionDiffBound_unconditional` -/

theorem fourTupleNumerator_eq_C_mul_reducedNum {A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ : F[X]}
    (h1 : A₁.Monic) (h2 : A₂.Monic) (h3 : A₃.Monic) (h4 : A₄.Monic) :
    let D := lcm4 A₁ A₂ A₃ A₄
    let C := (A₁ * A₂ * A₃ * A₄) / D
    fourTupleNumerator A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ = C * reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ := by
  dsimp only
  set D := lcm4 A₁ A₂ A₃ A₄
  have hDm : D.Monic := lcm4_monic h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
  have hDC : D * ((A₁ * A₂ * A₃ * A₄) / D) = A₁ * A₂ * A₃ * A₄ :=
    EuclideanDomain.mul_div_cancel' hDm.ne_zero (lcm4_dvd_prod4 h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero)
  obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
  have hq : ∀ {A R : F[X]}, A ≠ 0 → A ∣ D → A * R = A₁ * A₂ * A₃ * A₄ →
      R = ((A₁ * A₂ * A₃ * A₄) / D) * (D / A) := fun {A R} hAne hAD hAR =>
    mul_left_cancel₀ hAne (by
      calc A * R = A₁ * A₂ * A₃ * A₄ := hAR
        _ = D * ((A₁ * A₂ * A₃ * A₄) / D) := hDC.symm
        _ = A * (D / A) * ((A₁ * A₂ * A₃ * A₄) / D) := by rw [EuclideanDomain.mul_div_cancel' hAne hAD]
        _ = A * (((A₁ * A₂ * A₃ * A₄) / D) * (D / A)) := by ring)
  have e1 := hq h1.ne_zero d1 (by ring : A₁ * (A₂ * A₃ * A₄) = _)
  have e2 := hq h2.ne_zero d2 (by ring : A₂ * (A₁ * A₃ * A₄) = _)
  have e3 := hq h3.ne_zero d3 (by ring : A₃ * (A₁ * A₂ * A₄) = _)
  have e4 := hq h4.ne_zero d4 (by ring : A₄ * (A₁ * A₂ * A₃) = _)
  unfold fourTupleNumerator reducedNum; dsimp only
  calc r₁ * A₂ * A₃ * A₄ + r₂ * A₁ * A₃ * A₄ - r₃ * A₁ * A₂ * A₄ - r₄ * A₁ * A₂ * A₃
      = ((A₁ * A₂ * A₃ * A₄) / D) * (r₁ * (D / A₁) + r₂ * (D / A₂) - r₃ * (D / A₃) - r₄ * (D / A₄)) := by
        linear_combination r₁ * e1 + r₂ * e2 - r₃ * e3 - r₄ * e4

theorem dvd_fourTupleNumerator_iff {Q A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ : F[X]}
    (h1 : A₁.Monic) (h2 : A₂.Monic) (h3 : A₃.Monic) (h4 : A₄.Monic)
    (hcop : IsCoprime Q (A₁ * A₂ * A₃ * A₄)) {d : F[X]} (hdQ : d ∣ Q) :
    d ∣ fourTupleNumerator A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ ↔ d ∣ reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ := by
  have hDm := lcm4_monic h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
  have hC_dvd : ((A₁ * A₂ * A₃ * A₄) / lcm4 A₁ A₂ A₃ A₄) ∣ A₁ * A₂ * A₃ * A₄ :=
    ⟨lcm4 A₁ A₂ A₃ A₄, (EuclideanDomain.mul_div_cancel' hDm.ne_zero
      (lcm4_dvd_prod4 h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero)).symm.trans (mul_comm _ _)⟩
  have hcQC : IsCoprime Q ((A₁ * A₂ * A₃ * A₄) / lcm4 A₁ A₂ A₃ A₄) :=
    (isCoprime_of_dvd_coprime hcop.symm hC_dvd).symm
  have hcdC : IsCoprime d ((A₁ * A₂ * A₃ * A₄) / lcm4 A₁ A₂ A₃ A₄) :=
    isCoprime_of_dvd_coprime hcQC hdQ
  rw [fourTupleNumerator_eq_C_mul_reducedNum h1 h2 h3 h4]
  exact ⟨fun h => hcdC.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩

theorem mem_V_reducedNum_exact_deg {a H g j : ℕ}
    {A₁ : M F a} {A₂ : M F a} {A₃ : M F a} {A₄ : M F a}
    (hDd : (lcm4 A₁.val A₂.val A₃.val A₄.val).natDegree = 4 * a - g)
    (hHa : H ≤ a) (hg : g ≤ 4 * a) (hj_lt : j + 1 < 3 * a + H) (r₁ r₂ r₃ r₄ : F[X]) :
    let X := reducedNum A₁.val A₂.val A₃.val A₄.val r₁ r₂ r₃ r₄
    (fourTupleNumerator A₁.val A₂.val A₃.val A₄.val r₁ r₂ r₃ r₄ ∈ V F (3 * a + H - j) ∧
     fourTupleNumerator A₁.val A₂.val A₃.val A₄.val r₁ r₂ r₃ r₄ ∉ V F (3 * a + H - (j + 1))) ↔
    (a - H + j < 4 * a - g ∧
     X ≠ 0 ∧
     X ∈ V F ((4 * a - g) + H - a - j) ∧
     X ∉ V F ((4 * a - g) + H - a - (j + 1)) ∧
     X.natDegree = (4 * a - g) + H - a - j - 1) := by
  dsimp only
  set D := lcm4 A₁.val A₂.val A₃.val A₄.val
  have hDm := lcm4_monic A₁.2.1.ne_zero A₂.2.1.ne_zero A₃.2.1.ne_zero A₄.2.1.ne_zero
  set C := (A₁.val * A₂.val * A₃.val * A₄.val) / D
  have hmulDC := EuclideanDomain.mul_div_cancel' hDm.ne_zero
    (lcm4_dvd_prod4 A₁.2.1.ne_zero A₂.2.1.ne_zero A₃.2.1.ne_zero A₄.2.1.ne_zero)
  have hCm : C.Monic := hDm.of_mul_monic_left (hmulDC.symm ▸ (((A₁.2.1.mul A₂.2.1).mul A₃.2.1).mul A₄.2.1))
  have hCd : C.natDegree = g := by
    have hd := congrArg natDegree hmulDC
    rw [hDm.natDegree_mul hCm, hDd,
      ((A₁.2.1.mul A₂.2.1).mul A₃.2.1).natDegree_mul A₄.2.1,
      (A₁.2.1.mul A₂.2.1).natDegree_mul A₃.2.1,
      A₁.2.1.natDegree_mul A₂.2.1, A₁.2.2, A₂.2.2, A₃.2.2, A₄.2.2] at hd
    omega
  set X := reducedNum A₁.val A₂.val A₃.val A₄.val r₁ r₂ r₃ r₄
  rw [fourTupleNumerator_eq_C_mul_reducedNum A₁.2.1 A₂.2.1 A₃.2.1 A₄.2.1]
  by_cases hz : X = 0
  · refine ⟨fun ⟨_, hnot⟩ => absurd (by
      dsimp only [X] at hz; rw [hz, mul_zero]; exact (V F _).zero_mem) hnot, fun ⟨_, hne, _⟩ => absurd hz hne⟩
  · constructor
    · rintro ⟨hin, hout⟩
      rw [Polynomial.mem_degreeLT, degree_eq_natDegree (mul_ne_zero hCm.ne_zero hz),
        natDegree_mul hCm.ne_zero hz, hCd, Nat.cast_lt] at hin hout
      have hpos : a - H + j < 4 * a - g := by omega
      have hXd : X.natDegree = (4 * a - g) + H - a - j - 1 := by omega
      refine ⟨hpos, hz, ?_, ?_, hXd⟩
      · rw [Polynomial.mem_degreeLT, degree_eq_natDegree hz, Nat.cast_lt]; omega
      · rw [Polynomial.mem_degreeLT, degree_eq_natDegree hz, Nat.cast_lt]; omega
    · rintro ⟨_, _, _, _, hXd⟩
      constructor
      · rw [Polynomial.mem_degreeLT, degree_eq_natDegree (mul_ne_zero hCm.ne_zero hz),
          natDegree_mul hCm.ne_zero hz, hCd, Nat.cast_lt]; omega
      · rw [Polynomial.mem_degreeLT, degree_eq_natDegree (mul_ne_zero hCm.ne_zero hz),
          natDegree_mul hCm.ne_zero hz, hCd, Nat.cast_lt]; omega

theorem poly_count_bound [Fintype F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : ℕ, ((4 * a + 1 : ℕ) : ℝ) ≤ C * (Fintype.card F : ℝ) ^ (ε * (a : ℝ)) := by
  obtain ⟨C, hC, h⟩ := nat_add_one_le_mul_rpow (F := F) (show 0 < ε / 4 by linarith)
  refine ⟨C, hC, fun a => ?_⟩
  have ha := h (4 * a)
  rw [show ε / 4 * ((4 * a : ℕ) : ℝ) = ε * (a : ℝ) by push_cast; ring] at ha
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using ha

theorem dCoprime_le_card_monicDivisors [Fintype F] {D X : F[X]} (hX : X ≠ 0) (k : ℤ) :
    (dCoprime D X k : ℝ) ≤ ((monicDivisors X).card : ℝ) := by
  unfold dCoprime
  split_ifs with hk
  · have hsub : ((Finset.univ : Finset (M F k.toNat)).filter (fun g => IsCoprime g.val D ∧ g.val ∣ X)).image Subtype.val ⊆
        monicDivisors X := fun p hp => by
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hp
      exact (mem_monicDivisors_iff hX).mpr ⟨g.2.1, (Finset.mem_filter.mp hg).2.2⟩
    have hnat : ((Finset.univ : Finset (M F k.toNat)).filter (fun g => IsCoprime g.val D ∧ g.val ∣ X)).card ≤
        (monicDivisors X).card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact Finset.card_le_card hsub
    exact_mod_cast hnat
  · simp

theorem strong_diff_j_bound_high [Fintype F]
    {a H B τ j i g : ℕ}
    (hHa : H ≤ a) (hBτ : B + τ ≤ 2 * (a + H))
    (hi : i ≤ B) (hg : g ≤ 4 * a) (hgi : τ ≤ g + i)
    {ψ : AddChar F ℂ} (α : M F a → ℂ)
    {B_α Cdiv Csm ε₁ : ℝ}
    (hBα : 0 ≤ B_α) (hCdiv : 1 ≤ Cdiv) (hCsm : 1 ≤ Csm) (hε₁ : 0 ≤ ε₁)
    (hα : ∀ A : M F a, ‖α A‖ ≤ B_α)
    (hdiv : ∀ f : F[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (f.natDegree : ℝ)))
    (hsm : ∀ (a' : ℕ) (M : F[X]) (s : ℕ), M ≠ 0 → s ≤ a' → M.natDegree ≤ 4 * a' →
      ((smoothCount (F := F) M s : ℕ) : ℝ) ≤ Csm * (Fintype.card F : ℝ) ^ (ε₁ * (a' : ℝ))) :
    let L_j := 3 * a + H - B - j
    let A_g := (Finset.univ : Finset (M F a × M F a × M F a × M F a)).filter
      (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = 4 * a - g)
    let R_all := (Finset.univ : Finset (V F H × V F H × V F H × V F H)).filter
      (fun r => r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0)
    let q : ℝ := Fintype.card F
    ‖((Fintype.card F : ℂ) ^ i)⁻¹ *
      ∑ A ∈ A_g,
        let D := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
        (smoothCount (F := F) D i : ℂ) *
        ∑ r ∈ R_all,
          let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
            r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
          if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
              X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
            refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
            ((dCoprime D X ((B : ℤ) - (i : ℤ)) : ℂ) -
             (dCoprime D X ((L_j : ℤ) - (i : ℤ) - 1) : ℂ))
          else 0‖ ≤
      2 * B_α ^ 4 * Csm * Cdiv ^ 5 * q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by
  classical
  dsimp only
  let q : ℝ := Fintype.card F
  have hq0 : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hA_card := card_A4_with_lcm_deg_eq (F := F) (a₁ := a) (a₂ := a) (a₃ := a) (a₄ := a) (d := 4 * a - g)
    (by linarith : 0 ≤ Cdiv) hε₁ hdiv
  have hB4a : B ≤ 4 * a := by omega
  have hterm_le : ∀ A ∈ (Finset.univ : Finset (M F a × M F a × M F a × M F a)).filter
      (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = 4 * a - g),
      ‖(smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
        ∑ r ∈ (Finset.univ : Finset (V F H × V F H × V F H × V F H)).filter
            (fun r => r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0),
          let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
          if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
              X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
            refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
            ((dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X ((B : ℤ) - (i : ℤ)) : ℂ) -
             (dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X (((3 * a + H - B - j : ℕ) : ℤ) - (i : ℤ) - 1) : ℂ))
          else 0‖ ≤
        (Csm * q ^ (4 * ε₁ * (a : ℝ))) * (q ^ (4 * H) * (B_α ^ 4 * (2 * Cdiv * q ^ (4 * ε₁ * (a : ℝ))))) := fun A hA => by
    have hDm := lcm4_monic A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
    have hDd := (Finset.mem_filter.mp hA).2
    have hsm_le : ((smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℕ) : ℝ) ≤
        Csm * q ^ (4 * ε₁ * (a : ℝ)) :=
      (hsm (4 * a) _ i hDm.ne_zero (by omega) (by omega)).trans_eq (by congr 2; push_cast; ring)
    rw [norm_mul, Complex.norm_natCast]
    refine mul_le_mul hsm_le ?_ (norm_nonneg _) (by positivity)
    refine (norm_sum_le _ _).trans ?_
    have hr_le : ∀ r ∈ (Finset.univ : Finset (V F H × V F H × V F H × V F H)).filter
        (fun r => r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0),
        ‖if reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ≠ 0 ∧
            reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F ((4 * a - g) + H - a - j) ∧
            reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∉ V F ((4 * a - g) + H - a - (j + 1)) then
          refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
          ((dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
              (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val) ((B : ℤ) - (i : ℤ)) : ℂ) -
           (dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
              (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val) (((3 * a + H - B - j : ℕ) : ℤ) - (i : ℤ) - 1) : ℂ))
         else (0 : ℂ)‖ ≤ B_α ^ 4 * (2 * Cdiv * q ^ (4 * ε₁ * (a : ℝ))) := fun r _ => by
      split_ifs with hc
      · rw [norm_mul]
        refine mul_le_mul (refl4Coeff_norm_le ψ α hBα hα _ _ _ _) ?_ (norm_nonneg _) (by positivity)
        have hXd : (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val).natDegree ≤ 4 * a := by
          have hlt := Polynomial.mem_degreeLT.mp hc.2.1
          rw [degree_eq_natDegree hc.1, Nat.cast_lt] at hlt; omega
        have hd_bd : ∀ k : ℤ, ‖(dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
            (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val) k : ℂ)‖ ≤
            Cdiv * q ^ (4 * ε₁ * (a : ℝ)) := fun k => by
          rw [Complex.norm_natCast]
          exact (dCoprime_le_card_monicDivisors hc.1 k).trans
            ((hdiv _ hc.1).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hq1 (by
                have hXdR : ((reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val).natDegree : ℝ) ≤ 4 * (a : ℝ) := by
                  exact_mod_cast hXd
                nlinarith)) (by linarith)))
        exact (norm_sub_le _ _).trans ((add_le_add (hd_bd _) (hd_bd _)).trans_eq (by ring))
      · rw [norm_zero]; positivity
    refine (Finset.sum_le_sum hr_le).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans_eq (by
      simp only [Finset.card_univ, Fintype.card_prod, card_V, Nat.cast_mul, Nat.cast_pow]; dsimp only [q]; ring)
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  calc (q ^ i)⁻¹ * ‖∑ A ∈ _, _‖
      ≤ (q ^ i)⁻¹ * ∑ A ∈ _, ‖_‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (q ^ i)⁻¹ * (((Finset.univ : Finset (M F a × M F a × M F a × M F a)).filter _).card *
          ((Csm * q ^ (4 * ε₁ * (a : ℝ))) * (q ^ (4 * H) * (B_α ^ 4 * (2 * Cdiv * q ^ (4 * ε₁ * (a : ℝ))))))) :=
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hterm_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])) (by positivity)
    _ ≤ (q ^ i)⁻¹ * ((Cdiv ^ 4 * q ^ (4 * ε₁ * ((4 * a - g : ℕ) : ℝ)) * q ^ (4 * a - g)) *
          ((Csm * q ^ (4 * ε₁ * (a : ℝ))) * (q ^ (4 * H) * (B_α ^ 4 * (2 * Cdiv * q ^ (4 * ε₁ * (a : ℝ))))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA_card (by positivity)) (by positivity)
    _ = 2 * B_α ^ 4 * Csm * Cdiv ^ 5 *
        (q ^ (4 * ε₁ * ((4 * a - g : ℕ) : ℝ)) * q ^ (4 * ε₁ * (a : ℝ)) * q ^ (4 * ε₁ * (a : ℝ))) *
        ((q ^ i)⁻¹ * q ^ (4 * a - g) * q ^ (4 * H)) := by ring
    _ ≤ 2 * B_α ^ 4 * Csm * Cdiv ^ 5 * q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) * (q ^ (4 * (a + H)) * q ^ (-(τ : ℤ))) := by
        have heps : q ^ (4 * ε₁ * ((4 * a - g : ℕ) : ℝ)) * q ^ (4 * ε₁ * (a : ℝ)) * q ^ (4 * ε₁ * (a : ℝ)) ≤
            q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) := by
          rw [← Real.rpow_add hq0, ← Real.rpow_add hq0]
          refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
          have : ((4 * a - g : ℕ) : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast (by omega : 4 * a - g ≤ 4 * a)
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) H]
        have hz : (q ^ i)⁻¹ * q ^ (4 * a - g) * q ^ (4 * H) ≤ q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by
          rw [← zpow_natCast q i, ← zpow_neg, ← zpow_natCast q (4 * a - g), ← zpow_natCast q (4 * H),
            ← zpow_natCast q (4 * (a + H))]
          repeat rw [← zpow_add₀ hq0.ne']
          exact zpow_le_zpow_right₀ hq1 (by omega)
        gcongr
    _ = _ := by ring

theorem strongReflectionDiffBound_unconditional (F : Type*) [Field F] [Fintype F] :
    StrongReflectionDiffBound F := by
  refine ⟨fun {ε} hε => ?_⟩
  let ε₁ : ℝ := ε / 200
  have hε₁ : 0 < ε₁ := by dsimp only [ε₁]; linarith
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  obtain ⟨Cdiv0, hCdiv0, hdiv0⟩ := card_monicDivisors_le_rpow (F := F) hε₁
  let Cdiv : ℝ := max 1 Cdiv0
  have hCdiv : 1 ≤ Cdiv := le_max_left _ _
  have hdiv : ∀ f : F[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (f.natDegree : ℝ)) :=
    fun f hf => (hdiv0 f hf).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨Csm, hCsm, hsm⟩ := smoothCount_le_rpow_reflRho (F := F) hε₁
  obtain ⟨Cρ0, hCρ0, hρ0⟩ := reflRho_inv_pow_le hq1 hε₁
  let Cρ : ℝ := max 1 Cρ0
  have hCρ : 1 ≤ Cρ := le_max_left _ _
  have hρ : ∀ (a i : ℕ), i ≤ a → (reflRho a)⁻¹ ^ i ≤ Cρ * (Fintype.card F : ℝ) ^ (ε₁ * (a : ℝ)) :=
    fun a i hia => (hρ0 a i hia).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨Cr00, hCr00, hr00⟩ := reflR0_pow_omega_le (F := F) hε₁
  let Cr0 : ℝ := max 1 Cr00
  have hCr0 : 1 ≤ Cr0 := le_max_left _ _
  have hr0 : ∀ (a : ℕ) (f : F[X]), f ≠ 0 → f.natDegree ≤ a →
      (reflR0 a) ^ (AsymmetricRough.factorSet f).card ≤ Cr0 * (Fintype.card F : ℝ) ^ (ε₁ * (a : ℝ)) :=
    fun a f hf hfd => (hr00 a f hf hfd).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨Cp, hCp, hp⟩ := poly_count_bound (F := F) hε₁
  refine ⟨32 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 * Cp ^ 16, by positivity, ?_⟩
  intro a R₀ H B τ hH hHa hτ0 hτmin hBeq hBτ ψ hψ α B_α hBα hα
  have hτa : τ ≤ a := hτmin.trans (min_le_left _ _)
  have hτ2H : τ ≤ 2 * H := hτmin.trans (min_le_right _ _)
  have hB2a : 2 * a ≤ B := hBeq ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hB4a : B ≤ 4 * a := by omega
  let q : ℝ := Fintype.card F
  have hqC_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- Rewrite each `j < τ` difference sum using `reflectionKernel_eq_filtered_ramanujan_sum` + `sum_ramanujan_coprime_Icc_eq`!
  have hdiff_j : ∀ j ∈ Finset.range τ,
      (∑ r ∈ Finset.Icc (3 * a + H - B - j) B,
        (reflectionKernel (R₀ := r) H j ψ α - reflectionKernel (R₀ := r) H (j + 1) ψ α)) ≤
      32 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 *
        ((4 * a + 1 : ℕ) : ℝ) ^ 15 * q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (-(τ : ℤ)) := fun j hj_mem => by
    have hj : j < τ := Finset.mem_range.mp hj_mem
    set L_j := 3 * a + H - B - j
    have hLB : L_j ≤ B := by dsimp only [L_j]; omega
    have hLj_le : L_j ≤ a + H := by dsimp only [L_j]; omega
    have hLj_add : a - H + τ ≤ L_j + j := by dsimp only [L_j]; omega
    let R_all := (Finset.univ : Finset (V F H × V F H × V F H × V F H)).filter
      (fun r => r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0)
    -- Express `q^{4(a+H)} * LHS` in `ℂ` as `∑ g ∈ range (4a+1), ∑ i ∈ range (B+1), ...`.
    have hLHS_C :
        ((q ^ (4 * (a + H)) * ∑ r ∈ Finset.Icc L_j B,
            (reflectionKernel (R₀ := r) H j ψ α - reflectionKernel (R₀ := r) H (j + 1) ψ α) : ℝ) : ℂ) =
        ∑ g ∈ range (4 * a + 1), ∑ i ∈ range (B + 1),
          ((Fintype.card F : ℂ) ^ i)⁻¹ *
          ∑ A ∈ (Finset.univ : Finset (M F a × M F a × M F a × M F a)).filter
              (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = 4 * a - g),
            let D := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
            (smoothCount (F := F) D i : ℂ) *
            ∑ r ∈ R_all,
              let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
              if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
                  X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
                ((dCoprime D X ((B : ℤ) - (i : ℤ)) : ℂ) -
                 (dCoprime D X ((L_j : ℤ) - (i : ℤ) - 1) : ℂ))
              else 0 := by
      have hr_eq : ∀ r ∈ Finset.Icc L_j B,
          ((q ^ (4 * (a + H)) * (reflectionKernel (R₀ := r) H j ψ α - reflectionKernel (R₀ := r) H (j + 1) ψ α) : ℝ) : ℂ) =
          ∑ A : M F a × M F a × M F a × M F a, ∑ r4 : V F H × V F H × V F H × V F H,
            if fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∈ V F (3 * a + H - j) ∧
               fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∉ V F (3 * a + H - (j + 1)) then
              refl4Coeff ψ α (A.1, r4.1) (A.2.1, r4.2.1) (A.2.2.1, r4.2.2.1) (A.2.2.2, r4.2.2.2) *
              (((Fintype.card F : ℂ) ^ r)⁻¹ *
                ∑ Q ∈ (Finset.univ : Finset (M F r)).filter (fun Q => IsCoprime Q.val (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)),
                  ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val),
                    (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
            else 0 := fun r _ => by
        have h1 := reflectionKernel_eq_filtered_ramanujan_sum (R₀ := r) (J := j) hH hHa (by omega) ψ hψ α
        have h2 := reflectionKernel_eq_filtered_ramanujan_sum (R₀ := r) (J := j + 1) hH hHa (by omega) ψ hψ α
        have hsub : ((q ^ (4 * (a + H)) * (reflectionKernel (R₀ := r) H j ψ α - reflectionKernel (R₀ := r) H (j + 1) ψ α) : ℝ) : ℂ) =
            ((Fintype.card F : ℂ) ^ r)⁻¹ *
              ((((Fintype.card F : ℝ) ^ (4 * (a + H) + r) * reflectionKernel (R₀ := r) H j ψ α : ℝ) : ℂ) -
               (((Fintype.card F : ℝ) ^ (4 * (a + H) + r) * reflectionKernel (R₀ := r) H (j + 1) ψ α : ℝ) : ℂ)) := by
          dsimp only [q]
          push_cast
          rw [pow_add]
          field_simp [pow_ne_zero r hqC_ne]
        rw [hsub, h1, h2]
        simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        have h4eq : ∀ (f : (M F a × V F H) → (M F a × V F H) → (M F a × V F H) → (M F a × V F H) → ℂ),
            (∑ x1, ∑ x2, ∑ x3, ∑ x4, f x1 x2 x3 x4) =
            ∑ A : M F a × M F a × M F a × M F a, ∑ r4 : V F H × V F H × V F H × V F H,
              f (A.1, r4.1) (A.2.1, r4.2.1) (A.2.2.1, r4.2.2.1) (A.2.2.2, r4.2.2.2) := fun f => by
          let e : ((M F a × V F H) × (M F a × V F H) × (M F a × V F H) × (M F a × V F H)) ≃
              ((M F a × M F a × M F a × M F a) × (V F H × V F H × V F H × V F H)) :=
            { toFun := fun ⟨⟨a1, r1⟩, ⟨a2, r2⟩, ⟨a3, r3⟩, ⟨a4, r4⟩⟩ => ⟨⟨a1, a2, a3, a4⟩, ⟨r1, r2, r3, r4⟩⟩
              invFun := fun ⟨⟨a1, a2, a3, a4⟩, ⟨r1, r2, r3, r4⟩⟩ => ⟨⟨a1, r1⟩, ⟨a2, r2⟩, ⟨a3, r3⟩, ⟨a4, r4⟩⟩
              left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl
              right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ => rfl }
          have h1 := Fintype.sum_equiv e
            (fun t => f t.1 t.2.1 t.2.2.1 t.2.2.2)
            (fun p => f (p.1.1, p.2.1) (p.1.2.1, p.2.2.1) (p.1.2.2.1, p.2.2.2.1) (p.1.2.2.2, p.2.2.2.2))
            fun ⟨⟨a1, r1⟩, ⟨a2, r2⟩, ⟨a3, r3⟩, ⟨a4, r4⟩⟩ => rfl
          simpa only [Fintype.sum_prod_type] using h1
        rw [h4eq]
        refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun r4 _ => ?_
        have hVsub : fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∈ V F (3 * a + H - (j + 1)) →
            fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∈ V F (3 * a + H - j) :=
          fun h => Polynomial.mem_degreeLT.mpr (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp h)
            (WithBot.coe_le_coe.mpr (Nat.sub_le_sub_left (Nat.le_succ j) _)))
        by_cases h1m : fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∈ V F (3 * a + H - j)
        · by_cases h2m : fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∈ V F (3 * a + H - (j + 1))
          · simp [h1m, h2m]
          · simp only [h1m, h2m, not_false_eq_true, and_self, ite_true, ite_false, sub_zero]
            simp_rw [← Finset.mul_sum]
            rw [mul_left_comm]
            refine congrArg _ (congrArg _ ?_)
            refine Finset.sum_congr ?_ fun Q hQ => ?_
            · ext Q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact (isCoprime_lcm4_iff A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero).symm
            · congr 1; ext d; simp only [Finset.mem_filter]
              refine and_congr_right fun hdQ => dvd_fourTupleNumerator_iff A.1.2.1 A.2.1.2.1 A.2.2.1.2.1 A.2.2.2.2.1
                ((isCoprime_lcm4_iff A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero).mp (Finset.mem_filter.mp hQ).2)
                ((mem_monicDivisors_iff Q.2.1.ne_zero).mp hdQ).2
        · have h2n : _ ∉ V F (3 * a + H - (j + 1)) := fun h => h1m (hVsub h)
          simp [h1m, h2n]
      rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      conv_lhs => arg 2; ext r; rw [← Complex.ofReal_mul]
      rw [Finset.sum_congr rfl hr_eq]
      rw [Finset.sum_comm]
      have hpartA : ∀ (f : (M F a × M F a × M F a × M F a) → ℂ),
          (∑ A : M F a × M F a × M F a × M F a, f A) =
          ∑ g ∈ range (4 * a + 1),
            ∑ A ∈ (Finset.univ : Finset (M F a × M F a × M F a × M F a)).filter
              (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = 4 * a - g), f A := fun f => by
        rw [← Finset.sum_biUnion]
        · congr 1; ext A; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, true_and, true_iff]
          have hle : (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree ≤ 4 * a := by
            have := natDegree_le_of_dvd (lcm4_dvd_prod4 A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero)
              ((((A.1.2.1.mul A.2.1.2.1).mul A.2.2.1.2.1).mul A.2.2.2.2.1).ne_zero)
            rw [((A.1.2.1.mul A.2.1.2.1).mul A.2.2.1.2.1).natDegree_mul A.2.2.2.2.1,
              (A.1.2.1.mul A.2.1.2.1).natDegree_mul A.2.2.1.2.1,
              A.1.2.1.natDegree_mul A.2.1.2.1, A.1.2.2, A.2.1.2.2, A.2.2.1.2.2, A.2.2.2.2.2] at this
            omega
          exact ⟨4 * a - (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree, by omega, by omega⟩
        · intro g1 hg1 g2 hg2 hne
          change Disjoint _ _; rw [Finset.disjoint_left]; intro A h1 h2
          have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
          have := Finset.mem_range.mp hg1; have := Finset.mem_range.mp hg2; omega
      have hswapA :
          (∑ A : M F a × M F a × M F a × M F a, ∑ r ∈ Finset.Icc L_j B, ∑ r4 : V F H × V F H × V F H × V F H,
            if fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∈ V F (3 * a + H - j) ∧
               fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∉ V F (3 * a + H - (j + 1)) then
              refl4Coeff ψ α (A.1, r4.1) (A.2.1, r4.2.1) (A.2.2.1, r4.2.2.1) (A.2.2.2, r4.2.2.2) *
              (((Fintype.card F : ℂ) ^ r)⁻¹ *
                ∑ Q ∈ (Finset.univ : Finset (M F r)).filter (fun Q => IsCoprime Q.val (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)),
                  ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val),
                    (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
            else 0) =
          ∑ g ∈ range (4 * a + 1), ∑ i ∈ range (B + 1), ((Fintype.card F : ℂ) ^ i)⁻¹ *
            ∑ A ∈ (Finset.univ : Finset (M F a × M F a × M F a × M F a)).filter
                (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = 4 * a - g),
              (smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
              ∑ r ∈ R_all,
                let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
                if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
                    X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                  refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
                  ((dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X ((B : ℤ) - (i : ℤ)) : ℂ) -
                   (dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X ((L_j : ℤ) - (i : ℤ) - 1) : ℂ))
                else 0 := by
        rw [hpartA]
        refine Finset.sum_congr rfl fun g hg => ?_
        have hg_le : g ≤ 4 * a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg)
        have hA_eq : ∀ A ∈ (Finset.univ : Finset (M F a × M F a × M F a × M F a)).filter
            (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = 4 * a - g),
            (∑ r ∈ Finset.Icc L_j B, ∑ r4 : V F H × V F H × V F H × V F H,
              if fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∈ V F (3 * a + H - j) ∧
                 fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∉ V F (3 * a + H - (j + 1)) then
                refl4Coeff ψ α (A.1, r4.1) (A.2.1, r4.2.1) (A.2.2.1, r4.2.2.1) (A.2.2.2, r4.2.2.2) *
                (((Fintype.card F : ℂ) ^ r)⁻¹ *
                  ∑ Q ∈ (Finset.univ : Finset (M F r)).filter (fun Q => IsCoprime Q.val (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)),
                    ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val),
                      (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
              else 0) =
            ∑ i ∈ range (B + 1), ((Fintype.card F : ℂ) ^ i)⁻¹ *
              ((smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
                ∑ r4 ∈ R_all,
                  let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val
                  if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
                      X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                    refl4Coeff ψ α (A.1, r4.1) (A.2.1, r4.2.1) (A.2.2.1, r4.2.2.1) (A.2.2.2, r4.2.2.2) *
                    ((dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X ((B : ℤ) - (i : ℤ)) : ℂ) -
                     (dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X ((L_j : ℤ) - (i : ℤ) - 1) : ℂ))
                  else 0) := fun A hA => by
          have hDm := lcm4_monic A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
          have hDd := (Finset.mem_filter.mp hA).2
          rw [Finset.sum_comm]
          have hdrop : ∀ r4 : V F H × V F H × V F H × V F H, r4 ∉ R_all →
              (∑ r ∈ Finset.Icc L_j B,
                if fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∈ V F (3 * a + H - j) ∧
                   fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∉ V F (3 * a + H - (j + 1)) then
                  refl4Coeff ψ α (A.1, r4.1) (A.2.1, r4.2.1) (A.2.2.1, r4.2.2.1) (A.2.2.2, r4.2.2.2) *
                  (((Fintype.card F : ℂ) ^ r)⁻¹ *
                    ∑ Q ∈ (Finset.univ : Finset (M F r)).filter (fun Q => IsCoprime Q.val (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)),
                      ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val),
                        (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
                else 0) = 0 :=
            fun r4 hnot => Finset.sum_eq_zero fun r _ => by
              have hzero : refl4Coeff ψ α (A.1, r4.1) (A.2.1, r4.2.1) (A.2.2.1, r4.2.2.1) (A.2.2.2, r4.2.2.2) = 0 := by
                have hnot' : r4.1 = 0 ∨ r4.2.1 = 0 ∨ r4.2.2.1 = 0 ∨ r4.2.2.2 = 0 := by
                  simp only [R_all, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hnot
                  rcases hnot with h | h | h | h
                  · exact Or.inl (Subtype.ext h)
                  · exact Or.inr (Or.inl (Subtype.ext h))
                  · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
                  · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
                unfold refl4Coeff reflCoeff
                rcases hnot' with h | h | h | h <;> simp [h]
              simp [hzero]
          rw [← Finset.sum_subset (Finset.subset_univ R_all) (fun r4 _ hn => hdrop r4 hn)]
          trans ∑ r4 ∈ R_all, ∑ i ∈ range (B + 1),
              let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val
              if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧ X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                ((Fintype.card F : ℂ) ^ i)⁻¹ * ((smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
                  (refl4Coeff ψ α (A.1, r4.1) (A.2.1, r4.2.1) (A.2.2.1, r4.2.2.1) (A.2.2.2, r4.2.2.2) *
                    ((dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X ((B : ℤ) - (i : ℤ)) : ℂ) -
                     (dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X ((L_j : ℤ) - (i : ℤ) - 1) : ℂ))))
              else 0
          · refine Finset.sum_congr rfl fun r4 _ => ?_
            have hiff := mem_V_reducedNum_exact_deg (H := H) (j := j) hDd hHa hg_le (by omega) r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val
            dsimp only at hiff
            by_cases hc : reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ≠ 0 ∧
                reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∈ V F ((4 * a - g) + H - a - j) ∧
                reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∉ V F ((4 * a - g) + H - a - (j + 1))
            · have hc' : fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∈ V F (3 * a + H - j) ∧
                  fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∉ V F (3 * a + H - (j + 1)) := by
                refine hiff.mpr ⟨?_, hc.1, hc.2.1, hc.2.2, ?_⟩
                · have hlt := Polynomial.mem_degreeLT.mp hc.2.1; rw [degree_eq_natDegree hc.1, Nat.cast_lt] at hlt; omega
                · have hlt1 := Polynomial.mem_degreeLT.mp hc.2.1; rw [degree_eq_natDegree hc.1, Nat.cast_lt] at hlt1
                  have hlt2 := hc.2.2; rw [Polynomial.mem_degreeLT, degree_eq_natDegree hc.1, Nat.cast_lt] at hlt2; omega
              simp_rw [ite_eq_left hc', ite_eq_left hc]
              rw [← Finset.mul_sum, sum_ramanujan_coprime_Icc_eq hDm.ne_zero _ hLB, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
            · have hc' : ¬ (fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∈ V F (3 * a + H - j) ∧
                  fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∉ V F (3 * a + H - (j + 1))) :=
                fun h => let x := hiff.mp h; hc ⟨x.2.1, x.2.2.1, x.2.2.2.1⟩
              simp [hc, hc']
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r4 _ => by dsimp only; split_ifs <;> ring
        rw [Finset.sum_congr rfl hA_eq, Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      exact hswapA
    have hgi_bd : ∀ g ∈ range (4 * a + 1), ∀ i ∈ range (B + 1),
        ‖((Fintype.card F : ℂ) ^ i)⁻¹ *
          ∑ A ∈ (Finset.univ : Finset (M F a × M F a × M F a × M F a)).filter
              (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = 4 * a - g),
            (smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
            ∑ r ∈ R_all,
              let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
              if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
                  X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
                ((dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X ((B : ℤ) - (i : ℤ)) : ℂ) -
                 (dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X ((L_j : ℤ) - (i : ℤ) - 1) : ℂ))
              else 0‖ ≤
        32 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 *
          ((4 * a + 1 : ℕ) : ℝ) ^ 13 * q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by
      intro g hg_m i hi_m
      have hg_le : g ≤ 4 * a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg_m)
      have hi_le : i ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_m)
      by_cases hhigh : τ ≤ g + i
      · have hh := strong_diff_j_bound_high (j := j) (ψ := ψ) hHa hBτ hi_le hg_le hhigh α hBα hCdiv hCsm hε₁.le hα hdiv hsm
        refine hh.trans ?_
        have hC1 : (1 : ℝ) ≤ Csm ^ 3 := one_le_pow₀ hCsm
        have hC2 : (1 : ℝ) ≤ Cdiv ^ 4 := one_le_pow₀ hCdiv
        have hC3 : (1 : ℝ) ≤ Cr0 ^ 12 := one_le_pow₀ hCr0
        have hP1 : (1 : ℝ) ≤ ((4 * a + 1 : ℕ) : ℝ) ^ 13 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 4 * a + 1))
        have hE1 : q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) ≤ q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hq1.le (by nlinarith [Nat.cast_nonneg (α := ℝ) (a + H)])
        have hconst : 2 * B_α ^ 4 * Csm * Cdiv ^ 5 ≤
            32 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 * ((4 * a + 1 : ℕ) : ℝ) ^ 13 := by
          have : B_α ^ 4 * Csm * Cdiv ^ 5 ≤ B_α ^ 4 * (Csm * Csm ^ 3) * Cρ * Cr0 ^ 12 * (Cdiv ^ 5 * Cdiv ^ 4) * ((4 * a + 1 : ℕ) : ℝ) ^ 13 := by
            calc B_α ^ 4 * Csm * Cdiv ^ 5
                = B_α ^ 4 * (Csm * 1) * 1 * 1 * (Cdiv ^ 5 * 1) * 1 := by ring
              _ ≤ B_α ^ 4 * (Csm * Csm ^ 3) * Cρ * Cr0 ^ 12 * (Cdiv ^ 5 * Cdiv ^ 4) * ((4 * a + 1 : ℕ) : ℝ) ^ 13 := by gcongr
          have hthis : B_α ^ 4 * Csm * Cdiv ^ 5 ≤
              B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 * ((4 * a + 1 : ℕ) : ℝ) ^ 13 :=
            this.trans_eq (by ring)
          have hXnn : 0 ≤ B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 * ((4 * a + 1 : ℕ) : ℝ) ^ 13 := by positivity
          linarith
        gcongr
      · have hgi : g + i < τ := by omega
        let A_g := (Finset.univ : Finset (M F a × M F a × M F a × M F a)).filter
          (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = 4 * a - g)
        have hrew_el :
            (∑ A ∈ A_g, (smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
              ∑ r ∈ R_all,
                let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
                if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
                    X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                  refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
                  ((dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X ((B : ℤ) - (i : ℤ)) : ℂ) -
                   (dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X ((L_j : ℤ) - (i : ℤ) - 1) : ℂ))
                else 0) =
            ∑ e ∈ range (B - i + 1),
              let x₀ : ℤ := (L_j : ℤ) - (i : ℤ) - (e : ℤ)
              let y₀ : ℤ := (L_j : ℤ) - (g : ℤ) + (i : ℤ)
              (if x₀ ≤ y₀ then (1 : ℂ) else -1) *
              ∑ ℓ ∈ Finset.Ico (min x₀ y₀).toNat (max x₀ y₀).toNat,
                ∑ A ∈ A_g,
                  let D := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
                  (smoothCount (F := F) D i : ℂ) *
                  ∑ r ∈ R_all,
                    let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
                    if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
                        X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                      refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
                      ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter (fun E => E.natDegree = e),
                        (moebius F E : ℂ) * deltaEll (X / E) ℓ
                    else 0 := by
          have hinner_eq : ∀ A ∈ A_g, ∀ r ∈ R_all,
              reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ≠ 0 →
              reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F ((4 * a - g) + H - a - j) →
              reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∉ V F ((4 * a - g) + H - a - (j + 1)) →
              ((dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
                  (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val) ((B : ℤ) - (i : ℤ)) : ℂ) -
               (dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
                  (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val) ((L_j : ℤ) - (i : ℤ) - 1) : ℂ)) =
              ∑ e ∈ range (B - i + 1),
                let x₀ : ℤ := (L_j : ℤ) - (i : ℤ) - (e : ℤ)
                let y₀ : ℤ := (L_j : ℤ) - (g : ℤ) + (i : ℤ)
                (if x₀ ≤ y₀ then (1 : ℂ) else -1) *
                ∑ ℓ ∈ Finset.Ico (min x₀ y₀).toNat (max x₀ y₀).toNat,
                  ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
                      (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val))).filter (fun E => E.natDegree = e),
                    (moebius F E : ℂ) * deltaEll (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / E) ℓ := by
            intro A hA r _ hXne hXV hXnV
            set D := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
            set X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
            have hDm := lcm4_monic A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
            have hDd := (Finset.mem_filter.mp hA).2
            have hXd : X.natDegree = (4 * a - g) + H - a - j - 1 := by
              have h1 := Polynomial.mem_degreeLT.mp hXV; rw [degree_eq_natDegree hXne, Nat.cast_lt] at h1
              have h2 := hXnV; rw [Polynomial.mem_degreeLT, degree_eq_natDegree hXne, Nat.cast_lt] at h2; omega
            have hXpos : a - H + j < 4 * a - g := by
              have h1 := Polynomial.mem_degreeLT.mp hXV; rw [degree_eq_natDegree hXne, Nat.cast_lt] at h1; omega
            rw [dCoprime_eq_sum_moebius_dAll hDm.ne_zero hXne ((B : ℤ) - (i : ℤ)),
                dCoprime_eq_sum_moebius_dAll hDm.ne_zero hXne ((L_j : ℤ) - (i : ℤ) - 1),
                ← Finset.sum_sub_distrib]
            have hsq_eq : (∑ E ∈ squarefreeMonicDivisors (EuclideanDomain.gcd D X),
                ((moebius F E : ℂ) * (dAll (X / E) ((B : ℤ) - (i : ℤ) - (E.natDegree : ℤ)) : ℂ) -
                 (moebius F E : ℂ) * (dAll (X / E) ((L_j : ℤ) - (i : ℤ) - 1 - (E.natDegree : ℤ)) : ℂ))) =
                ∑ e ∈ range (B - i + 1),
                  ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter (fun E => E.natDegree = e),
                    (moebius F E : ℂ) * ((dAll (X / E) ((B : ℤ) - (i : ℤ) - (e : ℤ)) : ℂ) -
                      (dAll (X / E) ((L_j : ℤ) - (i : ℤ) - 1 - (e : ℤ)) : ℂ)) := by
              have hGne : EuclideanDomain.gcd D X ≠ 0 :=
                fun hz => hDm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
              rw [← Finset.sum_subset (Finset.filter_subset (fun E => E.natDegree ≤ B - i) _) fun E hE hnot => by
                have hgt : B - i < E.natDegree := by
                  simp only [Finset.mem_filter, hE, true_and, not_le] at hnot; exact hnot
                have hz1 : dAll (X / E) ((B : ℤ) - (i : ℤ) - (E.natDegree : ℤ)) = 0 := by
                  unfold dAll; rw [dite_eq_right (by omega)]
                have hz2 : dAll (X / E) ((L_j : ℤ) - (i : ℤ) - 1 - (E.natDegree : ℤ)) = 0 := by
                  unfold dAll; rw [dite_eq_right (by omega)]
                simp [hz1, hz2]]
              rw [show (squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter (fun E => E.natDegree ≤ B - i) =
                  (range (B - i + 1)).biUnion (fun e =>
                    (squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter (fun E => E.natDegree = e)) by
                ext E; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
                exact ⟨fun h => ⟨E.natDegree, by omega, h.1, rfl⟩, fun ⟨e, he, hE, hed⟩ => ⟨hE, by omega⟩⟩]
              rw [Finset.sum_biUnion fun e1 _ e2 _ hne => Finset.disjoint_left.mpr fun E h1 h2 =>
                hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)]
              refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun E hE => by
                rw [(Finset.mem_filter.mp hE).2]; ring
            rw [hsq_eq]
            refine Finset.sum_congr rfl fun e _ => ?_
            set x₀ : ℤ := (L_j : ℤ) - (i : ℤ) - (e : ℤ)
            set y₀ : ℤ := (L_j : ℤ) - (g : ℤ) + (i : ℤ)
            have hE_eq : ∀ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter (fun E => E.natDegree = e),
                (moebius F E : ℂ) * ((dAll (X / E) ((B : ℤ) - (i : ℤ) - (e : ℤ)) : ℂ) -
                  (dAll (X / E) ((L_j : ℤ) - (i : ℤ) - 1 - (e : ℤ)) : ℂ)) =
                (if x₀ ≤ y₀ then (1 : ℂ) else -1) *
                  ∑ ℓ ∈ Finset.Ico (min x₀ y₀).toNat (max x₀ y₀).toNat, (moebius F E : ℂ) * deltaEll (X / E) ℓ := by
              intro E hE
              have hGne : EuclideanDomain.gcd D X ≠ 0 :=
                fun hz => hDm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
              have hEm : E.Monic := ((mem_sqfreeMonicDiv_iff hGne).mp (Finset.mem_filter.mp hE).1).1
              have hEX : E ∣ X := ((mem_sqfreeMonicDiv_iff hGne).mp (Finset.mem_filter.mp hE).1).2.2.trans (EuclideanDomain.gcd_dvd_right _ _)
              have hEd : E.natDegree = e := (Finset.mem_filter.mp hE).2
              have hmul := EuclideanDomain.mul_div_cancel' hEm.ne_zero hEX
              have hQne : X / E ≠ 0 := fun hz => by rw [hz, mul_zero] at hmul; exact hXne hmul.symm
              have hQd : (X / E).natDegree = X.natDegree - e := by
                have hd := congrArg natDegree hmul
                rw [natDegree_mul hEm.ne_zero hQne, hEd] at hd; omega
              have hcomp := dAll_complement_eq hQne ((B : ℤ) - (i : ℤ) - (e : ℤ))
              have heX : e ≤ X.natDegree := by
                have := natDegree_le_of_dvd hEX hXne; rwa [hEd] at this
              rw [show ((X / E).natDegree : ℤ) - ((B : ℤ) - (i : ℤ) - (e : ℤ)) = y₀ - 1 by
                dsimp only [y₀, L_j]; rw [hQd, hXd]; omega] at hcomp
              rw [hcomp, show (L_j : ℤ) - (i : ℤ) - 1 - (e : ℤ) = x₀ - 1 by dsimp only [x₀]; ring,
                dAll_sub_eq_signed_sum_deltaEll (X / E) x₀ y₀]
              rw [← Finset.mul_sum]
              by_cases hle : x₀ ≤ y₀
              · rw [ite_eq_left hle, ite_eq_left hle, min_eq_left hle, max_eq_right hle, one_mul]
              · rw [ite_eq_right hle, ite_eq_right hle, min_eq_right (le_of_not_ge hle),
                  max_eq_left (le_of_not_ge hle)]; ring
            rw [Finset.sum_congr rfl hE_eq, ← Finset.mul_sum, Finset.sum_comm]
          have h1 : (∑ A ∈ A_g, (smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
                ∑ r ∈ R_all,
                  let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
                  if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
                      X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                    refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
                    ((dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X ((B : ℤ) - (i : ℤ)) : ℂ) -
                     (dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X ((L_j : ℤ) - (i : ℤ) - 1) : ℂ))
                  else 0) =
              ∑ A ∈ A_g, ∑ r ∈ R_all, ∑ e ∈ range (B - i + 1),
                let x₀ : ℤ := (L_j : ℤ) - (i : ℤ) - (e : ℤ)
                let y₀ : ℤ := (L_j : ℤ) - (g : ℤ) + (i : ℤ)
                (if x₀ ≤ y₀ then (1 : ℂ) else -1) *
                  ∑ ℓ ∈ Finset.Ico (min x₀ y₀).toNat (max x₀ y₀).toNat,
                    (smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
                      (if reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ≠ 0 ∧
                          reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F ((4 * a - g) + H - a - j) ∧
                          reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                        refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
                        ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
                            (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val))).filter (fun E => E.natDegree = e),
                          (moebius F E : ℂ) * deltaEll (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / E) ℓ
                       else 0) :=
            Finset.sum_congr rfl fun A hA => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr => ?_
              dsimp only
              split_ifs with hc
              · rw [hinner_eq A hA r hr hc.1 hc.2.1 hc.2.2, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun e _ => ?_
                dsimp only
                rw [show ∀ a b c d : ℂ, a * (b * (c * d)) = c * (a * (b * d)) from fun _ _ _ _ => by ring]
                exact congrArg _ ((congrArg _ (Finset.mul_sum _ _ _)).trans (Finset.mul_sum _ _ _))
              · simp
          rw [h1]
          trans ∑ e ∈ range (B - i + 1),
              (if (L_j : ℤ) - (i : ℤ) - (e : ℤ) ≤ (L_j : ℤ) - (g : ℤ) + (i : ℤ) then (1 : ℂ) else -1) *
              ∑ ℓ ∈ Finset.Ico (min ((L_j : ℤ) - (i : ℤ) - (e : ℤ)) ((L_j : ℤ) - (g : ℤ) + (i : ℤ))).toNat
                  (max ((L_j : ℤ) - (i : ℤ) - (e : ℤ)) ((L_j : ℤ) - (g : ℤ) + (i : ℤ))).toNat,
                ∑ A ∈ A_g, ∑ r ∈ R_all,
                  (smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
                    (if reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ≠ 0 ∧
                        reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F ((4 * a - g) + H - a - j) ∧
                        reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                      refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
                      ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
                          (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val))).filter (fun E => E.natDegree = e),
                        (moebius F E : ℂ) * deltaEll (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / E) ℓ
                     else 0)
          · rw [Finset.sum_congr rfl fun A _ => Finset.sum_comm, Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            simp_rw [← Finset.mul_sum]
            congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_congr rfl fun A _ => Finset.sum_comm, Finset.sum_comm]
          · refine Finset.sum_congr rfl fun e _ => by
              congr 1; refine Finset.sum_congr rfl fun ℓ _ =>
                Finset.sum_congr rfl fun A _ => by rw [Finset.mul_sum]
        rw [hrew_el, Finset.mul_sum]
        have he_bd : ∀ e ∈ range (B - i + 1),
            ‖((Fintype.card F : ℂ) ^ i)⁻¹ *
              ((if (L_j : ℤ) - (i : ℤ) - (e : ℤ) ≤ (L_j : ℤ) - (g : ℤ) + (i : ℤ) then (1 : ℂ) else -1) *
              ∑ ℓ ∈ Finset.Ico (min ((L_j : ℤ) - (i : ℤ) - (e : ℤ)) ((L_j : ℤ) - (g : ℤ) + (i : ℤ))).toNat
                  (max ((L_j : ℤ) - (i : ℤ) - (e : ℤ)) ((L_j : ℤ) - (g : ℤ) + (i : ℤ))).toNat,
                ∑ A ∈ A_g,
                  let D := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
                  (smoothCount (F := F) D i : ℂ) *
                  ∑ r ∈ R_all,
                    let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
                    if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
                        X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                      refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
                      ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter (fun E => E.natDegree = e),
                        (moebius F E : ℂ) * deltaEll (X / E) ℓ
                    else 0)‖ ≤
            32 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 *
              ((4 * a + 1 : ℕ) : ℝ) ^ 12 * q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by
          intro e he
          have he_le : e ≤ B - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
          set x₀ : ℤ := (L_j : ℤ) - (i : ℤ) - (e : ℤ)
          set y₀ : ℤ := (L_j : ℤ) - (g : ℤ) + (i : ℤ)
          have hsgn : ‖if x₀ ≤ y₀ then (1 : ℂ) else -1‖ = 1 := by split_ifs <;> simp
          rw [mul_left_comm, norm_mul, hsgn, one_mul, Finset.mul_sum]
          refine (norm_sum_le _ _).trans ?_
          have hℓ_bd : ∀ ℓ ∈ Finset.Ico (min x₀ y₀).toNat (max x₀ y₀).toNat,
              ‖((Fintype.card F : ℂ) ^ i)⁻¹ *
                ∑ A ∈ A_g,
                  let D := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
                  (smoothCount (F := F) D i : ℂ) *
                  ∑ r ∈ R_all,
                    let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
                    if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
                        X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                      refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
                      ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter (fun E => E.natDegree = e),
                        (moebius F E : ℂ) * deltaEll (X / E) ℓ
                    else 0‖ ≤
              32 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 *
                ((4 * a + 1 : ℕ) : ℝ) ^ 11 * q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by
            intro ℓ hℓ
            have hℓ_lo : min x₀ y₀ ≤ (ℓ : ℤ) := by have := (Finset.mem_Ico.mp hℓ).1; omega
            have hℓ_hi_Z : (ℓ : ℤ) < max x₀ y₀ := by have := (Finset.mem_Ico.mp hℓ).2; omega
            have hℓ_hi : ℓ ≤ a + H + i := by
              have hx : x₀ ≤ (a + H + i : ℕ) := by dsimp only [x₀]; omega
              have hy : y₀ ≤ (a + H + i : ℕ) := by dsimp only [y₀]; omega
              have := max_le hx hy; omega
            have hℓ_le_3a : ℓ ≤ 3 * a := by omega
            have hdvd := strong_diff_low_dvd_bound (B := B) (e := e) (ℓ := ℓ) hH hHa hτ0 hτa hτ2H hBτ hj hgi hℓ_lo hℓ_le_3a
              hψ α hBα hCdiv hCsm hε₁.le hα hdiv hsm
            have hndvd := strong_diff_low_ndvd_bound (B := B) (e := e) (ℓ := ℓ) hH hHa hτ0 hτa hτ2H hBτ hj hgi hℓ_hi
              hψ α hBα hCdiv hCsm (by linarith) (by linarith) hε₁.le hα hdiv hsm (hρ a i (by omega)) (hr0 a)
            -- Split `deltaEll (X / E) ℓ` by `Q.val ∣ canonD' A E` vs `¬ Q.val ∣ canonD' A E`.
            have hsplit_Q :
                (∑ A ∈ A_g, (smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
                  ∑ r ∈ R_all,
                    let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
                    if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
                        X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                      refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
                      ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X)).filter (fun E => E.natDegree = e),
                        (moebius F E : ℂ) * deltaEll (X / E) ℓ
                    else 0) =
                (∑ A ∈ A_g, (smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
                  ∑ r ∈ R_all,
                    let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
                    if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
                        X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                      refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
                      ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X)).filter (fun E => E.natDegree = e),
                        (moebius F E : ℂ) *
                          (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                            ∑ Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
                              ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ X / E),
                                (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
                    else 0) +
                (∑ A ∈ A_g, (smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
                  ∑ r ∈ R_all,
                    let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
                    if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
                        X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                      refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
                      ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X)).filter (fun E => E.natDegree = e),
                        (moebius F E : ℂ) *
                          (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                            ∑ Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => ¬ Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
                              ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ X / E),
                                (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
                    else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun A _ => ?_
              rw [← mul_add, ← Finset.sum_add_distrib]
              congr 1; refine Finset.sum_congr rfl fun r _ => ?_
              by_cases hc : reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ≠ 0 ∧
                  reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F ((4 * a - g) + H - a - j) ∧
                  reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∉ V F ((4 * a - g) + H - a - (j + 1))
              · simp only [ite_eq_left hc]
                rw [← mul_add, ← Finset.sum_add_distrib]
                congr 1; refine Finset.sum_congr rfl fun E _ => ?_
                rw [← mul_add, ← mul_add, Finset.sum_filter_add_sum_filter_not]; rfl
              · simp [ite_eq_right hc]
            rw [hsplit_Q, mul_add]
            refine (norm_add_le _ _).trans ((add_le_add hdvd hndvd).trans ?_)
            have hP_a1 : ((a + 1 : ℕ) : ℝ) ≤ ((4 * a + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ 4 * a + 1)
            have hP_3a1 : ((3 * a + 1 : ℕ) : ℝ) ≤ ((4 * a + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 * a + 1 ≤ 4 * a + 1)
            have hP1 : (1 : ℝ) ≤ ((4 * a + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * a + 1)
            have hE40 : q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) ≤ q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hq1.le (by nlinarith [Nat.cast_nonneg (α := ℝ) (a + H)])
            have ht1 :
                B_α ^ 4 * Csm * Cdiv ^ 9 * ((a + 1 : ℕ) : ℝ) ^ 4 * ((3 * a + 1 : ℕ) : ℝ) *
                  q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * (2 * q ^ (-(τ : ℤ))) ≤
                2 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 *
                  ((4 * a + 1 : ℕ) : ℝ) ^ 11 * q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by
              have hC1 : (1 : ℝ) ≤ Csm ^ 3 := one_le_pow₀ hCsm
              have hC3 : (1 : ℝ) ≤ Cr0 ^ 12 := one_le_pow₀ hCr0
              have hP6 : (1 : ℝ) ≤ ((4 * a + 1 : ℕ) : ℝ) ^ 6 := one_le_pow₀ hP1
              calc _ = 2 * B_α ^ 4 * (Csm * 1) * 1 * 1 * Cdiv ^ 9 *
                      (((a + 1 : ℕ) : ℝ) ^ 4 * ((3 * a + 1 : ℕ) : ℝ) * 1) *
                      q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by ring
                _ ≤ 2 * B_α ^ 4 * (Csm * Csm ^ 3) * Cρ * Cr0 ^ 12 * Cdiv ^ 9 *
                      (((4 * a + 1 : ℕ) : ℝ) ^ 4 * ((4 * a + 1 : ℕ) : ℝ) * ((4 * a + 1 : ℕ) : ℝ) ^ 6) *
                      q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by gcongr
                _ = _ := by ring
            have ht2 :
                2 * Cdiv * Csm ^ 4 * Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
                  ((a + 1 : ℕ) : ℝ) ^ 10 *
                  q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) ≤
                16 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 *
                  ((4 * a + 1 : ℕ) : ℝ) ^ 11 * q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by
              have hC2 : (1 : ℝ) ≤ Cdiv ^ 5 := one_le_pow₀ hCdiv
              have ha1_eq : (a : ℝ) + 1 = ((a + 1 : ℕ) : ℝ) := by push_cast; ring
              calc _ = 16 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * (Cdiv ^ 4 * 1) *
                      ((a + 1 : ℕ) : ℝ) ^ 11 *
                      q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by rw [ha1_eq]; ring
                _ ≤ 16 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * (Cdiv ^ 4 * Cdiv ^ 5) *
                      ((4 * a + 1 : ℕ) : ℝ) ^ 11 *
                      q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by gcongr
                _ = _ := by ring
            have hnonneg : 0 ≤ B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 *
                ((4 * a + 1 : ℕ) : ℝ) ^ 11 * q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by positivity
            dsimp only [q] at ht1 ht2 hnonneg ⊢; linarith
          refine (Finset.sum_le_sum hℓ_bd).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard_ℓ : ((Finset.Ico (min x₀ y₀).toNat (max x₀ y₀).toNat).card : ℝ) ≤ ((4 * a + 1 : ℕ) : ℝ) := by
            have hle_max : (max x₀ y₀).toNat ≤ 4 * a + 1 := by
              have hx : x₀ ≤ (a + H + i : ℕ) := by dsimp only [x₀]; omega
              have hy : y₀ ≤ (a + H + i : ℕ) := by dsimp only [y₀]; omega
              have := max_le hx hy; omega
            rw [Nat.card_Ico]; exact_mod_cast (by omega : (max x₀ y₀).toNat - (min x₀ y₀).toNat ≤ 4 * a + 1)
          exact (mul_le_mul_of_nonneg_right hcard_ℓ (by positivity)).trans_eq (by ring)
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum he_bd).trans ?_)
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
        have hcard_e : ((B - i + 1 : ℕ) : ℝ) ≤ ((4 * a + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : B - i + 1 ≤ 4 * a + 1)
        exact (mul_le_mul_of_nonneg_right hcard_e (by positivity)).trans_eq (by ring)
    have hnorm_le : q ^ (4 * (a + H)) * ∑ r ∈ Finset.Icc L_j B,
        (reflectionKernel (R₀ := r) H j ψ α - reflectionKernel (R₀ := r) H (j + 1) ψ α) ≤
        32 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 *
          ((4 * a + 1 : ℕ) : ℝ) ^ 15 * q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by
      have hre : q ^ (4 * (a + H)) * ∑ r ∈ Finset.Icc L_j B,
          (reflectionKernel (R₀ := r) H j ψ α - reflectionKernel (R₀ := r) H (j + 1) ψ α) ≤
          ‖((q ^ (4 * (a + H)) * ∑ r ∈ Finset.Icc L_j B,
            (reflectionKernel (R₀ := r) H j ψ α - reflectionKernel (R₀ := r) H (j + 1) ψ α) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
      refine hre.trans ?_
      rw [hLHS_C]
      refine (norm_sum_le _ _).trans ?_
      have hg_bd : ∀ g ∈ range (4 * a + 1),
          ‖∑ i ∈ range (B + 1), _‖ ≤
            32 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 *
              ((4 * a + 1 : ℕ) : ℝ) ^ 14 * q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) :=
        fun g hg => by
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (hgi_bd g hg)).trans ?_)
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
          have hcard_i : ((B + 1 : ℕ) : ℝ) ≤ ((4 * a + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : B + 1 ≤ 4 * a + 1)
          exact (mul_le_mul_of_nonneg_right hcard_i (by positivity)).trans_eq (by ring)
      refine (Finset.sum_le_sum hg_bd).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]; ring_nf; rfl
    have hqpow_pos : (0 : ℝ) < q ^ (4 * (a + H)) := pow_pos hq0 _
    exact le_of_mul_le_mul_left (hnorm_le.trans_eq (by ring)) hqpow_pos
  -- Sum `hdiff_j` over `j ∈ range τ` and apply `poly_count_bound`!
  refine (Finset.sum_le_sum hdiff_j).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  have hτ_le : (τ : ℝ) ≤ ((4 * a + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : τ ≤ 4 * a + 1)
  have hpoly16 : ((4 * a + 1 : ℕ) : ℝ) ^ 16 ≤ Cp ^ 16 * q ^ (16 * ε₁ * (a : ℝ)) := by
    calc ((4 * a + 1 : ℕ) : ℝ) ^ 16
        ≤ (Cp * q ^ (ε₁ * (a : ℝ))) ^ 16 := pow_le_pow_left₀ (by positivity) (hp a) 16
      _ = Cp ^ 16 * (q ^ (ε₁ * (a : ℝ))) ^ 16 := mul_pow _ _ _
      _ = Cp ^ 16 * q ^ (16 * ε₁ * (a : ℝ)) := by
          rw [← Real.rpow_natCast (q ^ (ε₁ * (a : ℝ))) 16, ← Real.rpow_mul hq0.le]
          congr 2; push_cast; ring
  have heps : q ^ (16 * ε₁ * (a : ℝ)) * q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) ≤ q ^ (ε * ((a + H : ℕ) : ℝ)) := by
    rw [← Real.rpow_add hq0]
    refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
    dsimp only [ε₁]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) H]
  calc (τ : ℝ) * (32 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 *
          ((4 * a + 1 : ℕ) : ℝ) ^ 15 * q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (-(τ : ℤ)))
      ≤ ((4 * a + 1 : ℕ) : ℝ) * (32 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 *
          ((4 * a + 1 : ℕ) : ℝ) ^ 15 * q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (-(τ : ℤ))) := by gcongr
    _ = 32 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 * ((4 * a + 1 : ℕ) : ℝ) ^ 16 *
          q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (-(τ : ℤ)) := by ring
    _ ≤ 32 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 * (Cp ^ 16 * q ^ (16 * ε₁ * (a : ℝ))) *
          q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (-(τ : ℤ)) := by gcongr
    _ = B_α ^ 4 * (32 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 * Cp ^ 16) *
          (q ^ (16 * ε₁ * (a : ℝ)) * q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ))) * q ^ (-(τ : ℤ)) := by ring
    _ ≤ B_α ^ 4 * (32 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 * Cp ^ 16) *
          q ^ (ε * ((a + H : ℕ) : ℝ)) * q ^ (-(τ : ℤ)) := by gcongr

/-- **UNCONDITIONAL Lemma 2.5(2) Strong Fourth-Moment Reflection Bound** (`Char3Prop26Closure`). -/
theorem lemma25_strong_reflection_bound_unconditional [Fintype F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a R₀ H τ : ℕ}, 0 < H → H ≤ a → 0 < τ → τ ≤ min a (2 * H) →
      max R₀ (max (3 * a + H - R₀) (2 * a)) + τ ≤ 2 * (a + H) →
      ∀ (ψ : AddChar F ℂ), ψ ≠ 1 → ∀ (α : M F a → ℂ) {B_α : ℝ}, 0 ≤ B_α →
      (∀ A : M F a, ‖α A‖ ≤ B_α) →
      reflectionKernelAtZero (R₀ := R₀) H ψ α ≤
        B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (-(τ : ℤ)) :=
  lemma25_strong_reflection_bound_of_diff_bound (strongReflectionDiffBound_unconditional F) hε

/-- **UNCONDITIONAL Strong Type-II Bilinear Dispersion Bound (`A_* ≥ 0`)**. -/
theorem heath_brown_typeII_strong_dispersion_unconditional [Fintype F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a R₀ H τ : ℕ}, 0 < H → H ≤ a → H ≤ R₀ → 0 < τ → τ ≤ min a (2 * H) →
      max R₀ (max (3 * a + H - R₀) (2 * a)) + τ ≤ 2 * (a + H) →
      ∀ (ψ : AddChar F ℂ), ψ ≠ 1 →
      ∀ (α : M F a → ℂ) (β : M F R₀ → V F R₀ → ℂ) {B_α Bmax : ℝ},
      0 ≤ B_α → 0 ≤ Bmax → (∀ A, ‖α A‖ ≤ B_α) → (∀ Q w, ‖β Q w‖ ≤ Bmax) →
      ‖∑ Q : M F R₀, ∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
          β Q w * apCentered H Q w.val α‖ ^ 4 ≤
        Bmax ^ 4 * B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (4 * a + 7 * R₀) *
          (Fintype.card F : ℝ) ^ (-(τ : ℤ)) :=
  heath_brown_typeII_strong_dispersion_saving (strongReflectionDiffBound_unconditional F) hε

end StrongDiffUnconditional

end
end OddTwin.Char3Prop26Final


end
