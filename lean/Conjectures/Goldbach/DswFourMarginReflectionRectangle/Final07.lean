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

section StrongDiffUnconditional
set_option maxHeartbeats 800000 in
theorem strong_diff_low_dvd_bound [Fintype F]
    {a H B τ j i g e ℓ : ℕ}
    (hH : 0 < H) (hHa : H ≤ a) (_hτ0 : 0 < τ) (hτa : τ ≤ a) (hτ2H : τ ≤ 2 * H)
    (hBτ : B + τ ≤ 2 * (a + H))
    (hj : j < τ) (hgi : g + i < τ)
    (hℓ_lo : min ((3 * a + H - B - j : ℕ) - (i : ℤ) - (e : ℤ))
        ((3 * a + H - B - j : ℕ) - (g : ℤ) + (i : ℤ)) ≤ (ℓ : ℤ))
    (hℓ_le_3a : ℓ ≤ 3 * a)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (α : M F a → ℂ)
    {B_α Cdiv Csm ε₁ : ℝ}
    (hBα : 0 ≤ B_α) (hCdiv : 1 ≤ Cdiv) (hCsm : 1 ≤ Csm) (hε₁ : 0 ≤ ε₁)
    (hα : ∀ A : M F a, ‖α A‖ ≤ B_α)
    (hdiv : ∀ f : F[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (f.natDegree : ℝ)))
    (hsm : ∀ (a' : ℕ) (M : F[X]) (s : ℕ), M ≠ 0 → s ≤ a' → M.natDegree ≤ 4 * a' →
      ((smoothCount (F := F) M s : ℕ) : ℝ) ≤ Csm * (Fintype.card F : ℝ) ^ (ε₁ * (a' : ℝ))) :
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
            ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter (fun E => E.natDegree = e),
              (moebius F E : ℂ) *
                (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                  ∑ Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
                    ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ X / E),
                      (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
          else 0‖ ≤
      B_α ^ 4 * Csm * Cdiv ^ 9 * ((a + 1 : ℕ) : ℝ) ^ 4 * ((3 * a + 1 : ℕ) : ℝ) *
        q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * (2 * q ^ (-(τ : ℤ))) := by
  classical
  dsimp only
  let q : ℝ := Fintype.card F
  have hq0 : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  let L_j := 3 * a + H - B - j
  have hLj_add : a - H + τ ≤ L_j + j := by dsimp only [L_j]; omega
  let A_g := (Finset.univ : Finset (M F a × M F a × M F a × M F a)).filter
    (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = 4 * a - g)
  let R_all := (Finset.univ : Finset (V F H × V F H × V F H × V F H)).filter
    (fun r => r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0)
  -- Index tuple `Big` of all valid `(A, r, E, Q, d)`.
  let Big : Finset ((M F a × M F a × M F a × M F a) × (V F H × V F H × V F H × V F H) × F[X] × M F ℓ × F[X]) :=
    A_g.biUnion fun A => R_all.biUnion fun r =>
      let D := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
      let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
      if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
          X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
        ((squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter (fun E => E.natDegree = e)).biUnion fun E =>
          ((Finset.univ : Finset (M F ℓ)).filter (fun Q => Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E)).biUnion fun Q =>
            ((monicDivisors Q.val).filter (fun d => d ∣ X / E)).image fun d => (A, r, E, Q, d)
      else ∅
  -- Step 1: triangle inequality into `∑ t ∈ Big, q^d.natDegree`.
  have htri :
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
              ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter (fun E => E.natDegree = e),
                (moebius F E : ℂ) *
                  (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                    ∑ Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
                      ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ X / E),
                        (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
            else 0‖ ≤
      (q ^ i)⁻¹ * (B_α ^ 4 * (Csm * q ^ (ε₁ * (a : ℝ))) * (q ^ ℓ)⁻¹) *
        ∑ t ∈ Big, q ^ t.2.2.2.2.natDegree := by
    have hsum_big : (∑ t ∈ Big, q ^ t.2.2.2.2.natDegree) =
        ∑ A ∈ A_g, ∑ r ∈ R_all,
          let D := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
          let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
          if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
              X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
            ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter (fun E => E.natDegree = e),
              ∑ Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
                ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ X / E), q ^ d.natDegree
          else 0 := by
      dsimp only [Big]
      rw [Finset.sum_biUnion (fun A₁ _ A₂ _ hne => Finset.disjoint_left.mpr fun t h1 h2 => by
        simp only [Finset.mem_biUnion] at h1 h2
        obtain ⟨r₁, _, h1⟩ := h1; obtain ⟨r₂, _, h2⟩ := h2
        split_ifs at h1 with hc1
        · split_ifs at h2 with hc2
          · simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
            obtain ⟨_, _, _, _, _, _, rfl⟩ := h1
            obtain ⟨_, _, _, _, _, _, hEq⟩ := h2
            exact hne (congrArg Prod.fst hEq).symm
          · simp at h2
        · simp at h1)]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_biUnion (fun r₁ _ r₂ _ hne => Finset.disjoint_left.mpr fun t h1 h2 => by
        split_ifs at h1 with hc1
        · simp only [Finset.mem_biUnion, Finset.mem_image] at h1
          obtain ⟨_, _, _, _, _, _, rfl⟩ := h1
          split_ifs at h2 with hc2
          · simp only [Finset.mem_biUnion, Finset.mem_image] at h2
            obtain ⟨_, _, _, _, _, _, hEq⟩ := h2
            exact hne (congrArg (fun z => z.2.1) hEq).symm
          · simp at h2
        · simp at h1)]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs with hc
      · rw [Finset.sum_biUnion (fun E₁ _ E₂ _ hne => Finset.disjoint_left.mpr fun t h1 h2 => by
          simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
          obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, hEq⟩ := h2
          exact hne (congrArg (fun z => z.2.2.1) hEq).symm)]
        refine Finset.sum_congr rfl fun E _ => ?_
        rw [Finset.sum_biUnion (fun Q₁ _ Q₂ _ hne => Finset.disjoint_left.mpr fun t h1 h2 => by
          simp only [Finset.mem_image] at h1 h2
          obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, hEq⟩ := h2
          exact hne (congrArg (fun z => z.2.2.2.1) hEq).symm)]
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [Finset.sum_image (fun d₁ _ d₂ _ hEq => congrArg (fun z => z.2.2.2.2) hEq)]
      · simp
    rw [hsum_big, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    have hassoc : (q ^ i)⁻¹ * (B_α ^ 4 * (Csm * q ^ (ε₁ * (a : ℝ))) * (q ^ ℓ)⁻¹) * ∑ A ∈ A_g, ∑ r ∈ R_all,
          (if reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ≠ 0 ∧
              reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F ((4 * a - g) + H - a - j) ∧
              reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∉ V F ((4 * a - g) + H - a - (j + 1)) then
            ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
              (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val))).filter (fun E => E.natDegree = e),
              ∑ Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
                ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / E),
                  q ^ d.natDegree
           else 0) =
        (q ^ i)⁻¹ * (B_α ^ 4 * (Csm * q ^ (ε₁ * (a : ℝ))) * (q ^ ℓ)⁻¹ * ∑ A ∈ A_g, ∑ r ∈ R_all,
          (if reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ≠ 0 ∧
              reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F ((4 * a - g) + H - a - j) ∧
              reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∉ V F ((4 * a - g) + H - a - (j + 1)) then
            ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
              (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val))).filter (fun E => E.natDegree = e),
              ∑ Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
                ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / E),
                  q ^ d.natDegree
           else 0)) := by ring
    rw [hassoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A hA => ?_)
    have hDm : (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).Monic :=
      lcm4_monic A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
    have hDd : (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = 4 * a - g :=
      (Finset.mem_filter.mp hA).2
    have hsm_A : ((smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℕ) : ℝ) ≤
        Csm * q ^ (ε₁ * (a : ℝ)) :=
      hsm a _ i hDm.ne_zero (by omega) (by omega)
    rw [norm_mul, Complex.norm_natCast, Finset.mul_sum]
    refine (mul_le_mul hsm_A (norm_sum_le _ _) (norm_nonneg _) (by positivity)).trans ?_
    refine (Finset.mul_sum _ _ _).le.trans (Finset.sum_le_sum fun r _ => ?_)
    dsimp only
    split_ifs with hc
    · rw [norm_mul]
      have hrc := refl4Coeff_norm_le ψ α hBα hα (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2)
      have hE_bd :
          ‖∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
                (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val))).filter
                (fun E => E.natDegree = e),
              (moebius F E : ℂ) * (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                ∑ Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
                  ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / E),
                    (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)‖ ≤
          (q ^ ℓ)⁻¹ *
            ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
                (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val))).filter
                (fun E => E.natDegree = e),
              ∑ Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
                ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / E),
                  q ^ d.natDegree := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun E _ => ?_)
        rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
        have hQ_bd : ∀ Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
            ‖∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / E),
                (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree‖ ≤
            ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / E),
              q ^ d.natDegree := fun Q _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => by
            rw [norm_mul, norm_pow, Complex.norm_natCast]
            exact (mul_le_mul_of_nonneg_right (norm_moebius_le_one _) (by positivity)).trans_eq (one_mul _))
        refine (mul_le_mul (norm_moebius_le_one E)
          (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hQ_bd)) (by positivity))
          (by positivity) zero_le_one).trans_eq (one_mul _)
      calc Csm * q ^ (ε₁ * (a : ℝ)) * (‖refl4Coeff _ _ _ _ _ _‖ * ‖_‖)
          ≤ Csm * q ^ (ε₁ * (a : ℝ)) * (B_α ^ 4 * ((q ^ ℓ)⁻¹ * _)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hrc hE_bd (norm_nonneg _) (by positivity)) (by positivity)
        _ = _ := by ring
    · rw [norm_zero, mul_zero, mul_zero]
  -- Step 2: partition `Big` by `u : Fin 4 → Fin (a + 1)` and `k : Fin (3 * a + 1)`.
  let Uk (u : Fin 4 → Fin (a + 1)) (k : Fin (3 * a + 1)) : ℝ :=
    let uStar := (u 0).val + (u 1).val + (u 2).val + (u 3).val
    let dD' := 4 * a - g - uStar
    if (∀ ν, (u ν).val < H) ∧ uStar ≤ e ∧ e - uStar ≤ g ∧ k.val ≤ ℓ ∧ a - H + j < dD' then
      (q ^ k.val / q ^ ℓ) * q ^ uStar * (Cdiv * q ^ (4 * ε₁ * (a : ℝ))) *
      ∑ A' ∈ (Finset.univ : Finset (M F (a - (u 0).val) × M F (a - (u 1).val) ×
          M F (a - (u 2).val) × M F (a - (u 3).val))).filter
          (fun A' => (lcm4 A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val).natDegree = dD'),
        let D' := lcm4 A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
        ∑ G ∈ (Finset.univ : Finset (M F k.val)).filter (fun G => G.val ∣ D'),
          ∑ _Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ D'),
            (((Finset.univ : Finset (V F (H - (u 0).val) × V F (H - (u 1).val) ×
                V F (H - (u 2).val) × V F (H - (u 3).val))).filter
              (fun r' => G.val ∣ reducedNum A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
                  r'.1.val r'.2.1.val r'.2.2.1.val r'.2.2.2.val ∧
                reducedNum A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
                  r'.1.val r'.2.1.val r'.2.2.1.val r'.2.2.2.val ∈ V F (dD' + H - a - j))).card : ℝ)
    else 0
  let Fiber (u : Fin 4 → Fin (a + 1)) (k : Fin (3 * a + 1)) :=
    Big.filter fun t =>
      let Ap := (t.1.1.val, t.1.2.1.val, t.1.2.2.1.val, t.1.2.2.2.val)
      t.2.2.2.2.natDegree = k.val ∧
      (∀ ν : Fin 4, (canonU Ap t.2.2.1 ν).natDegree = (u ν).val)
  have hBig_le : (q ^ ℓ)⁻¹ * (∑ t ∈ Big, q ^ t.2.2.2.2.natDegree) ≤
      ∑ u : Fin 4 → Fin (a + 1), ∑ k : Fin (3 * a + 1), Uk u k := by
    have hmem_unpack : ∀ t ∈ Big,
        let A := t.1; let r := t.2.1; let E := t.2.2.1; let Q := t.2.2.2.1; let d := t.2.2.2.2
        let D := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
        let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
        A ∈ A_g ∧ r ∈ R_all ∧ X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
        E.Monic ∧ Squarefree E ∧ E ∣ D ∧ E ∣ X ∧ E.natDegree = e ∧
        Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E ∧
        d.Monic ∧ d ∣ Q.val ∧ d ∣ X / E := fun t ht => by
      simp only [Big, Finset.mem_biUnion] at ht
      obtain ⟨A, hA, r, hr, hif⟩ := ht
      split_ifs at hif with hc
      · simp only [Finset.mem_biUnion, Finset.mem_image] at hif
        obtain ⟨E, hE, Q, hQ, d, hd, rfl⟩ := hif
        have hDm := lcm4_monic A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
        have hgne : EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
            (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val) ≠ 0 :=
          fun hz => hDm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
        have hE1 := (mem_sqfreeMonicDiv_iff hgne).mp (Finset.mem_filter.mp hE).1
        have hdm := (mem_monicDivisors_iff Q.2.1.ne_zero).mp (Finset.mem_filter.mp hd).1
        exact ⟨hA, hr, hc.1, hc.2.1, hE1.1, hE1.2.1,
          hE1.2.2.trans (EuclideanDomain.gcd_dvd_left _ _),
          hE1.2.2.trans (EuclideanDomain.gcd_dvd_right _ _),
          (Finset.mem_filter.mp hE).2, (Finset.mem_filter.mp hQ).2,
          hdm.1, hdm.2, (Finset.mem_filter.mp hd).2⟩
      · simp at hif
    have hcov : (q ^ ℓ)⁻¹ * (∑ t ∈ Big, q ^ t.2.2.2.2.natDegree) =
        ∑ u : Fin 4 → Fin (a + 1), ∑ k : Fin (3 * a + 1),
          (q ^ k.val / q ^ ℓ) * ((Fiber u k).card : ℝ) := by
      have hterm : ∀ t ∈ Big, q ^ t.2.2.2.2.natDegree =
          ∑ u : Fin 4 → Fin (a + 1), ∑ k : Fin (3 * a + 1),
            if t ∈ Fiber u k then q ^ k.val else 0 := fun t ht => by
        obtain ⟨hA, hr, _, _, hEm, hEsq, hED, hEX, _, _, _, hdQ, _⟩ := hmem_unpack t ht
        have hrnz := (Finset.mem_filter.mp hr).2
        have hsp := canon_split_spec t.1.1.2.1 t.1.2.1.2.1 t.1.2.2.1.2.1 t.1.2.2.2.2.1 hEm hEsq hED hEX
        obtain ⟨_, hU0m, hU1m, hU2m, hU3m, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          hr0, hr1, hr2, hr3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hsp
        have hU_lt : ∀ ν : Fin 4, (canonU (t.1.1.val, t.1.2.1.val, t.1.2.2.1.val, t.1.2.2.2.val) t.2.2.1 ν).natDegree < H := fun ν => by
          have hrow : ∀ {Uν rν : F[X]} (r'ν : F[X]), Uν.Monic → rν ≠ 0 → rν ∈ V F H → rν = Uν * r'ν → Uν.natDegree < H :=
            fun r'ν _ hrne hrV hreq => by
              have hlt := Polynomial.mem_degreeLT.mp hrV
              rw [degree_eq_natDegree hrne, Nat.cast_lt] at hlt
              exact lt_of_le_of_lt (natDegree_le_of_dvd ⟨r'ν, hreq⟩ hrne) hlt
          fin_cases ν
          · exact hrow _ hU0m hrnz.1 t.2.1.1.2 hr0
          · exact hrow _ hU1m hrnz.2.1 t.2.1.2.1.2 hr1
          · exact hrow _ hU2m hrnz.2.2.1 t.2.1.2.2.1.2 hr2
          · exact hrow _ hU3m hrnz.2.2.2 t.2.1.2.2.2.2 hr3
        let u₀ : Fin 4 → Fin (a + 1) := fun ν => ⟨(canonU (t.1.1.val, t.1.2.1.val, t.1.2.2.1.val, t.1.2.2.2.val) t.2.2.1 ν).natDegree,
          by have := hU_lt ν; omega⟩
        have hkd : t.2.2.2.2.natDegree ≤ ℓ := by
          have := natDegree_le_of_dvd hdQ t.2.2.2.1.2.1.ne_zero; rwa [t.2.2.2.1.2.2] at this
        let k₀ : Fin (3 * a + 1) := ⟨t.2.2.2.2.natDegree, by omega⟩
        rw [Finset.sum_eq_single u₀]
        · rw [Finset.sum_eq_single k₀]
          · simp [Fiber, ht, u₀, k₀]
          · intro k _ hne; simp only [Fiber, Finset.mem_filter, ht, true_and]
            exact ite_eq_right fun h => hne (Fin.ext h.1.symm)
          · intro h; exact absurd (Finset.mem_univ k₀) h
        · intro u _ hne
          refine Finset.sum_eq_zero fun k _ => ?_
          simp only [Fiber, Finset.mem_filter, ht, true_and]
          exact ite_eq_right fun h => hne (funext fun ν => Fin.ext (h.2 ν).symm)
        · intro h; exact absurd (Finset.mem_univ u₀) h
      calc (q ^ ℓ)⁻¹ * ∑ t ∈ Big, q ^ t.2.2.2.2.natDegree
          = (q ^ ℓ)⁻¹ * ∑ t ∈ Big, ∑ u : Fin 4 → Fin (a + 1), ∑ k : Fin (3 * a + 1),
              if t ∈ Fiber u k then q ^ k.val else 0 := by rw [Finset.sum_congr rfl hterm]
        _ = (q ^ ℓ)⁻¹ * ∑ u : Fin 4 → Fin (a + 1), ∑ k : Fin (3 * a + 1),
              ∑ t ∈ Big, if t ∈ Fiber u k then q ^ k.val else 0 := by
            congr 1; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ u : Fin 4 → Fin (a + 1), ∑ k : Fin (3 * a + 1),
              (q ^ k.val / q ^ ℓ) * ((Fiber u k).card : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_filter, show Big.filter (· ∈ Fiber u k) = Fiber u k by
              ext t; simp [Fiber], Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]; ring
    refine hcov.le.trans (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun k _ => ?_)
    dsimp only [Uk]
    by_cases hne : (Fiber u k).Nonempty
    · obtain ⟨t₀, ht₀⟩ := hne
      obtain ⟨ht₀B, hk0, hu0⟩ := Finset.mem_filter.mp ht₀
      obtain ⟨hA0, hr0, hX0ne, hX0V, hE0m, hE0sq, hE0D, hE0X, hE0d, hQ0d, _, hd0Q, _⟩ := hmem_unpack t₀ ht₀B
      have hr0nz := (Finset.mem_filter.mp hr0).2
      have hsp0 := canon_split_spec t₀.1.1.2.1 t₀.1.2.1.2.1 t₀.1.2.2.1.2.1 t₀.1.2.2.2.2.1 hE0m hE0sq hE0D hE0X
      obtain ⟨hF₀0m, hU00m, hU01m, hU02m, hU03m, hA'00m, hA'01m, hA'02m, hA'03m,
        hF₀0R, _, _, _, _, _, hE0eq, hA01, hA02, hA03, hA04, hr01, hr02, hr03, hr04,
        hD0eq, hC0eq, hF₀0X', hX0div, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hsp0
      set Ap0 := (t₀.1.1.val, t₀.1.2.1.val, t₀.1.2.2.1.val, t₀.1.2.2.2.val)
      set uStar := (u 0).val + (u 1).val + (u 2).val + (u 3).val
      set dD' := 4 * a - g - uStar
      have hu_lt : ∀ ν : Fin 4, (u ν).val < H := fun ν => by
        rw [← hu0 ν]
        have hrow : ∀ {Uν rν : F[X]} (r'ν : F[X]), Uν.Monic → rν ≠ 0 → rν ∈ V F H → rν = Uν * r'ν → Uν.natDegree < H :=
          fun r'ν _ hrne hrV hreq => by
            have hlt := Polynomial.mem_degreeLT.mp hrV
            rw [degree_eq_natDegree hrne, Nat.cast_lt] at hlt
            exact lt_of_le_of_lt (natDegree_le_of_dvd ⟨r'ν, hreq⟩ hrne) hlt
        fin_cases ν
        · exact hrow _ hU00m hr0nz.1 t₀.2.1.1.2 hr01
        · exact hrow _ hU01m hr0nz.2.1 t₀.2.1.2.1.2 hr02
        · exact hrow _ hU02m hr0nz.2.2.1 t₀.2.1.2.2.1.2 hr03
        · exact hrow _ hU03m hr0nz.2.2.2 t₀.2.1.2.2.2.2 hr04
      have he_eq0 : (canonF0 Ap0 t₀.2.2.1).natDegree + uStar = e := by
        have hd := congrArg natDegree hE0eq
        rw [(((hF₀0m.mul hU00m).mul hU01m).mul hU02m).natDegree_mul hU03m,
          ((hF₀0m.mul hU00m).mul hU01m).natDegree_mul hU02m,
          (hF₀0m.mul hU00m).natDegree_mul hU01m, hF₀0m.natDegree_mul hU00m,
          hu0 0, hu0 1, hu0 2, hu0 3, hE0d] at hd
        dsimp only [uStar]; omega
      have hD0m : (lcm4 t₀.1.1.val t₀.1.2.1.val t₀.1.2.2.1.val t₀.1.2.2.2.val).Monic :=
        lcm4_monic t₀.1.1.2.1.ne_zero t₀.1.2.1.2.1.ne_zero t₀.1.2.2.1.2.1.ne_zero t₀.1.2.2.2.2.1.ne_zero
      have hD'0m : (canonD' Ap0 t₀.2.2.1).Monic :=
        lcm4_monic hA'00m.ne_zero hA'01m.ne_zero hA'02m.ne_zero hA'03m.ne_zero
      have hC0m : ((t₀.1.1.val * t₀.1.2.1.val * t₀.1.2.2.1.val * t₀.1.2.2.2.val) /
          lcm4 t₀.1.1.val t₀.1.2.1.val t₀.1.2.2.1.val t₀.1.2.2.2.val).Monic :=
        hD0m.of_mul_monic_left ((EuclideanDomain.mul_div_cancel' hD0m.ne_zero
          (lcm4_dvd_prod4 t₀.1.1.2.1.ne_zero t₀.1.2.1.2.1.ne_zero t₀.1.2.2.1.2.1.ne_zero t₀.1.2.2.2.2.1.ne_zero)).symm ▸
          (((t₀.1.1.2.1.mul t₀.1.2.1.2.1).mul t₀.1.2.2.1.2.1).mul t₀.1.2.2.2.2.1))
      have hC0d : ((t₀.1.1.val * t₀.1.2.1.val * t₀.1.2.2.1.val * t₀.1.2.2.2.val) /
          lcm4 t₀.1.1.val t₀.1.2.1.val t₀.1.2.2.1.val t₀.1.2.2.2.val).natDegree = g := by
        have hm := EuclideanDomain.mul_div_cancel' hD0m.ne_zero
          (lcm4_dvd_prod4 t₀.1.1.2.1.ne_zero t₀.1.2.1.2.1.ne_zero t₀.1.2.2.1.2.1.ne_zero t₀.1.2.2.2.2.1.ne_zero)
        have hd := congrArg natDegree hm
        rw [hD0m.natDegree_mul hC0m, (Finset.mem_filter.mp hA0).2,
          ((t₀.1.1.2.1.mul t₀.1.2.1.2.1).mul t₀.1.2.2.1.2.1).natDegree_mul t₀.1.2.2.2.2.1,
          (t₀.1.1.2.1.mul t₀.1.2.1.2.1).natDegree_mul t₀.1.2.2.1.2.1,
          t₀.1.1.2.1.natDegree_mul t₀.1.2.1.2.1, t₀.1.1.2.2, t₀.1.2.1.2.2, t₀.1.2.2.1.2.2, t₀.1.2.2.2.2.2] at hd
        omega
      have hf_le_g : e - uStar ≤ g := by
        have h1 : (canonF0 Ap0 t₀.2.2.1).natDegree ≤ (polyRad _).natDegree :=
          natDegree_le_of_dvd hF₀0R (polyRad_monic _).ne_zero
        have h2 : (polyRad _).natDegree ≤ g :=
          (natDegree_le_of_dvd (polyRad_dvd hC0m.ne_zero) hC0m.ne_zero).trans_eq hC0d
        omega
      have hkℓ : k.val ≤ ℓ := by
        rw [← hk0]; have := natDegree_le_of_dvd hd0Q t₀.2.2.2.1.2.1.ne_zero; rwa [t₀.2.2.2.1.2.2] at this
      have hD'0d : (canonD' Ap0 t₀.2.2.1).natDegree = dD' := by
        have hd := congrArg natDegree hD0eq
        rw [(((hU00m.mul hU01m).mul hU02m).mul hU03m).natDegree_mul hD'0m,
          ((hU00m.mul hU01m).mul hU02m).natDegree_mul hU03m,
          (hU00m.mul hU01m).natDegree_mul hU02m, hU00m.natDegree_mul hU01m,
          hu0 0, hu0 1, hu0 2, hu0 3, (Finset.mem_filter.mp hA0).2] at hd
        dsimp only [dD', uStar]; omega
      have hX'0ne : reducedNum (t₀.1.1.val / canonU Ap0 t₀.2.2.1 0) (t₀.1.2.1.val / canonU Ap0 t₀.2.2.1 1)
          (t₀.1.2.2.1.val / canonU Ap0 t₀.2.2.1 2) (t₀.1.2.2.2.val / canonU Ap0 t₀.2.2.1 3)
          (t₀.2.1.1.val / canonU Ap0 t₀.2.2.1 0) (t₀.2.1.2.1.val / canonU Ap0 t₀.2.2.1 1)
          (t₀.2.1.2.2.1.val / canonU Ap0 t₀.2.2.1 2) (t₀.2.1.2.2.2.val / canonU Ap0 t₀.2.2.1 3) ≠ 0 := by
        intro hz
        have hq0 : reducedNum t₀.1.1.val t₀.1.2.1.val t₀.1.2.2.1.val t₀.1.2.2.2.val
            t₀.2.1.1.val t₀.2.1.2.1.val t₀.2.1.2.2.1.val t₀.2.1.2.2.2.val / t₀.2.2.1 = 0 := by
          rw [hX0div, hz, EuclideanDomain.zero_div]
        have := EuclideanDomain.mul_div_cancel' hE0m.ne_zero hE0X
        rw [hq0, mul_zero] at this; exact hX0ne this.symm
      have hX'0V : reducedNum (t₀.1.1.val / canonU Ap0 t₀.2.2.1 0) (t₀.1.2.1.val / canonU Ap0 t₀.2.2.1 1)
          (t₀.1.2.2.1.val / canonU Ap0 t₀.2.2.1 2) (t₀.1.2.2.2.val / canonU Ap0 t₀.2.2.1 3)
          (t₀.2.1.1.val / canonU Ap0 t₀.2.2.1 0) (t₀.2.1.2.1.val / canonU Ap0 t₀.2.2.1 1)
          (t₀.2.1.2.2.1.val / canonU Ap0 t₀.2.2.1 2) (t₀.2.1.2.2.2.val / canonU Ap0 t₀.2.2.1 3) ∈
            V F (dD' + H - a - j) := by
        have hXeq : reducedNum t₀.1.1.val t₀.1.2.1.val t₀.1.2.2.1.val t₀.1.2.2.2.val
            t₀.2.1.1.val t₀.2.1.2.1.val t₀.2.1.2.2.1.val t₀.2.1.2.2.2.val =
            (canonU Ap0 t₀.2.2.1 0 * canonU Ap0 t₀.2.2.1 1 * canonU Ap0 t₀.2.2.1 2 * canonU Ap0 t₀.2.2.1 3) *
            reducedNum (t₀.1.1.val / canonU Ap0 t₀.2.2.1 0) (t₀.1.2.1.val / canonU Ap0 t₀.2.2.1 1)
              (t₀.1.2.2.1.val / canonU Ap0 t₀.2.2.1 2) (t₀.1.2.2.2.val / canonU Ap0 t₀.2.2.1 3)
              (t₀.2.1.1.val / canonU Ap0 t₀.2.2.1 0) (t₀.2.1.2.1.val / canonU Ap0 t₀.2.2.1 1)
              (t₀.2.1.2.2.1.val / canonU Ap0 t₀.2.2.1 2) (t₀.2.1.2.2.2.val / canonU Ap0 t₀.2.2.1 3) := by
          have h1 := EuclideanDomain.mul_div_cancel' hE0m.ne_zero hE0X
          have h2 := EuclideanDomain.mul_div_cancel' hF₀0m.ne_zero hF₀0X'
          calc _ = t₀.2.2.1 * (reducedNum t₀.1.1.val t₀.1.2.1.val t₀.1.2.2.1.val t₀.1.2.2.2.val
                  t₀.2.1.1.val t₀.2.1.2.1.val t₀.2.1.2.2.1.val t₀.2.1.2.2.2.val / t₀.2.2.1) := h1.symm
            _ = (canonU Ap0 t₀.2.2.1 0 * canonU Ap0 t₀.2.2.1 1 * canonU Ap0 t₀.2.2.1 2 * canonU Ap0 t₀.2.2.1 3) *
                  (canonF0 Ap0 t₀.2.2.1 * (reducedNum (t₀.1.1.val / canonU Ap0 t₀.2.2.1 0) (t₀.1.2.1.val / canonU Ap0 t₀.2.2.1 1)
                    (t₀.1.2.2.1.val / canonU Ap0 t₀.2.2.1 2) (t₀.1.2.2.2.val / canonU Ap0 t₀.2.2.1 3)
                    (t₀.2.1.1.val / canonU Ap0 t₀.2.2.1 0) (t₀.2.1.2.1.val / canonU Ap0 t₀.2.2.1 1)
                    (t₀.2.1.2.2.1.val / canonU Ap0 t₀.2.2.1 2) (t₀.2.1.2.2.2.val / canonU Ap0 t₀.2.2.1 3) / canonF0 Ap0 t₀.2.2.1)) := by
                dsimp only [Ap0]; rw [hX0div]
                conv_lhs => arg 1; rw [hE0eq]
                ring
            _ = _ := by rw [h2]
        have hlt := Polynomial.mem_degreeLT.mp hX0V
        rw [hXeq, degree_eq_natDegree (mul_ne_zero (((hU00m.mul hU01m).mul hU02m).mul hU03m).ne_zero hX'0ne),
          natDegree_mul (((hU00m.mul hU01m).mul hU02m).mul hU03m).ne_zero hX'0ne,
          ((hU00m.mul hU01m).mul hU02m).natDegree_mul hU03m,
          (hU00m.mul hU01m).natDegree_mul hU02m, hU00m.natDegree_mul hU01m,
          hu0 0, hu0 1, hu0 2, hu0 3, Nat.cast_lt] at hlt
        refine Polynomial.mem_degreeLT.mpr ?_
        rw [degree_eq_natDegree hX'0ne, Nat.cast_lt]; dsimp only [dD', uStar]; omega
      have hdD_pos : a - H + j < dD' := by
        have hlt := Polynomial.mem_degreeLT.mp hX'0V
        rw [degree_eq_natDegree hX'0ne, Nat.cast_lt] at hlt; omega
      have hcond : (∀ ν, (u ν).val < H) ∧ uStar ≤ e ∧ e - uStar ≤ g ∧ k.val ≤ ℓ ∧ a - H + j < dD' :=
        ⟨hu_lt, by omega, hf_le_g, hkℓ, hdD_pos⟩
      rw [ite_eq_left hcond]
      -- Now inject `Fiber u k` into `(U_0..U_3, A', G, Q, r', F₀)`!
      let S_A := (Finset.univ : Finset (M F (a - (u 0).val) × M F (a - (u 1).val) ×
          M F (a - (u 2).val) × M F (a - (u 3).val))).filter
        (fun A' => (lcm4 A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val).natDegree = dD')
      let S_U := (Finset.univ : Finset (M F (u 0).val × M F (u 1).val × M F (u 2).val × M F (u 3).val))
      let Target := S_U ×ˢ S_A.biUnion fun A' =>
        let D' := lcm4 A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
        (monicDivisors D').biUnion fun F₀ =>
          ((Finset.univ : Finset (M F k.val)).filter (fun G => G.val ∣ D')).biUnion fun G =>
            ((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ D')).biUnion fun Q =>
              ((Finset.univ : Finset (V F (H - (u 0).val) × V F (H - (u 1).val) ×
                  V F (H - (u 2).val) × V F (H - (u 3).val))).filter
                (fun r' => G.val ∣ reducedNum A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
                    r'.1.val r'.2.1.val r'.2.2.1.val r'.2.2.2.val ∧
                  reducedNum A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
                    r'.1.val r'.2.1.val r'.2.2.1.val r'.2.2.2.val ∈ V F (dD' + H - a - j))).image
                fun r' => (A', F₀, G, Q, r')
      have hcard_le : (Fiber u k).card ≤ Target.card := by
        let φ (t : (M F a × M F a × M F a × M F a) × (V F H × V F H × V F H × V F H) × F[X] × M F ℓ × F[X]) :
            (M F (u 0).val × M F (u 1).val × M F (u 2).val × M F (u 3).val) ×
            ((M F (a - (u 0).val) × M F (a - (u 1).val) × M F (a - (u 2).val) × M F (a - (u 3).val)) ×
              F[X] × M F k.val × M F ℓ ×
              (V F (H - (u 0).val) × V F (H - (u 1).val) × V F (H - (u 2).val) × V F (H - (u 3).val))) :=
          let Ap := (t.1.1.val, t.1.2.1.val, t.1.2.2.1.val, t.1.2.2.2.val)
          let mkM {n : ℕ} (p : F[X]) : M F n :=
            if h : p ∈ M F n then ⟨p, h⟩ else ⟨X ^ n, monic_X_pow n, natDegree_X_pow n⟩
          let mkV {n : ℕ} (p : F[X]) : V F n :=
            if h : p ∈ V F n then ⟨p, h⟩ else 0
          ((mkM (canonU Ap t.2.2.1 0), mkM (canonU Ap t.2.2.1 1),
            mkM (canonU Ap t.2.2.1 2), mkM (canonU Ap t.2.2.1 3)),
           ((mkM (t.1.1.val / canonU Ap t.2.2.1 0), mkM (t.1.2.1.val / canonU Ap t.2.2.1 1),
             mkM (t.1.2.2.1.val / canonU Ap t.2.2.1 2), mkM (t.1.2.2.2.val / canonU Ap t.2.2.1 3)),
            canonF0 Ap t.2.2.1, mkM t.2.2.2.2, t.2.2.2.1,
            (mkV (t.2.1.1.val / canonU Ap t.2.2.1 0), mkV (t.2.1.2.1.val / canonU Ap t.2.2.1 1),
             mkV (t.2.1.2.2.1.val / canonU Ap t.2.2.1 2), mkV (t.2.1.2.2.2.val / canonU Ap t.2.2.1 3))))
        refine Finset.card_le_card_of_injOn φ ?_ ?_
        · intro t ht
          obtain ⟨htB, htk, htu⟩ := Finset.mem_filter.mp ht
          obtain ⟨hA, hr, hXne, hXV, hEm, hEsq, hED, hEX, _, hQd, hdm, hdQ, hdX⟩ := hmem_unpack t htB
          have hrnz := (Finset.mem_filter.mp hr).2
          have hsp := canon_split_spec t.1.1.2.1 t.1.2.1.2.1 t.1.2.2.1.2.1 t.1.2.2.2.2.1 hEm hEsq hED hEX
          obtain ⟨hF₀m, hU0m, hU1m, hU2m, hU3m, hA'0m, hA'1m, hA'2m, hA'3m,
            hF₀R, _, _, _, _, _, hEeq_t, hA1, hA2, hA3, hA4, hr1, hr2, hr3, hr4,
            hDeq, hCeq_t, hF₀X', hXdiv, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hsp
          set Ap := (t.1.1.val, t.1.2.1.val, t.1.2.2.1.val, t.1.2.2.2.val)
          have hUmem : ∀ ν : Fin 4, canonU Ap t.2.2.1 ν ∈ M F (u ν).val := fun ν => by
            fin_cases ν; exact ⟨hU0m, htu 0⟩; exact ⟨hU1m, htu 1⟩; exact ⟨hU2m, htu 2⟩; exact ⟨hU3m, htu 3⟩
          have hA'mem0 : t.1.1.val / canonU Ap t.2.2.1 0 ∈ M F (a - (u 0).val) := ⟨hA'0m, by
            have := congrArg natDegree hA1; rw [hU0m.natDegree_mul hA'0m, htu 0, t.1.1.2.2] at this; omega⟩
          have hA'mem1 : t.1.2.1.val / canonU Ap t.2.2.1 1 ∈ M F (a - (u 1).val) := ⟨hA'1m, by
            have := congrArg natDegree hA2; rw [hU1m.natDegree_mul hA'1m, htu 1, t.1.2.1.2.2] at this; omega⟩
          have hA'mem2 : t.1.2.2.1.val / canonU Ap t.2.2.1 2 ∈ M F (a - (u 2).val) := ⟨hA'2m, by
            have := congrArg natDegree hA3; rw [hU2m.natDegree_mul hA'2m, htu 2, t.1.2.2.1.2.2] at this; omega⟩
          have hA'mem3 : t.1.2.2.2.val / canonU Ap t.2.2.1 3 ∈ M F (a - (u 3).val) := ⟨hA'3m, by
            have := congrArg natDegree hA4; rw [hU3m.natDegree_mul hA'3m, htu 3, t.1.2.2.2.2.2] at this; omega⟩
          have hr'mem : ∀ {Uν rν : F[X]} {uν : ℕ}, Uν.Monic → Uν.natDegree = uν →
              rν ≠ 0 → rν ∈ V F H → rν = Uν * (rν / Uν) → rν / Uν ∈ V F (H - uν) :=
            fun {Uν rν uν} hUm hUd hrne hrV hreq => by
              have hqne : rν / Uν ≠ 0 := fun hz => by rw [hz, mul_zero] at hreq; exact hrne hreq
              have hlt := Polynomial.mem_degreeLT.mp hrV
              rw [hreq, degree_eq_natDegree (mul_ne_zero hUm.ne_zero hqne), natDegree_mul hUm.ne_zero hqne, hUd, Nat.cast_lt] at hlt
              exact Polynomial.mem_degreeLT.mpr (by rw [degree_eq_natDegree hqne, Nat.cast_lt]; omega)
          have hr'0 := hr'mem hU0m (htu 0) hrnz.1 t.2.1.1.2 hr1
          have hr'1 := hr'mem hU1m (htu 1) hrnz.2.1 t.2.1.2.1.2 hr2
          have hr'2 := hr'mem hU2m (htu 2) hrnz.2.2.1 t.2.1.2.2.1.2 hr3
          have hr'3 := hr'mem hU3m (htu 3) hrnz.2.2.2 t.2.1.2.2.2.2 hr4
          have hdm_mem : t.2.2.2.2 ∈ M F k.val := ⟨hdm, htk⟩
          have hD'm : (canonD' Ap t.2.2.1).Monic := lcm4_monic hA'0m.ne_zero hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero
          have hD'd : (canonD' Ap t.2.2.1).natDegree = dD' := by
            have hd := congrArg natDegree hDeq
            rw [(((hU0m.mul hU1m).mul hU2m).mul hU3m).natDegree_mul hD'm,
              ((hU0m.mul hU1m).mul hU2m).natDegree_mul hU3m,
              (hU0m.mul hU1m).natDegree_mul hU2m, hU0m.natDegree_mul hU1m,
              htu 0, htu 1, htu 2, htu 3, (Finset.mem_filter.mp hA).2] at hd
            dsimp only [dD', uStar]; omega
          have hDm := lcm4_monic t.1.1.2.1.ne_zero t.1.2.1.2.1.ne_zero t.1.2.2.1.2.1.ne_zero t.1.2.2.2.2.1.ne_zero
          have hCm : ((t.1.1.val * t.1.2.1.val * t.1.2.2.1.val * t.1.2.2.2.val) /
              lcm4 t.1.1.val t.1.2.1.val t.1.2.2.1.val t.1.2.2.2.val).Monic :=
            hDm.of_mul_monic_left ((EuclideanDomain.mul_div_cancel' hDm.ne_zero
              (lcm4_dvd_prod4 t.1.1.2.1.ne_zero t.1.2.1.2.1.ne_zero t.1.2.2.1.2.1.ne_zero t.1.2.2.2.2.1.ne_zero)).symm ▸
              (((t.1.1.2.1.mul t.1.2.1.2.1).mul t.1.2.2.1.2.1).mul t.1.2.2.2.2.1))
          have hF₀D' : canonF0 Ap t.2.2.1 ∈ monicDivisors (canonD' Ap t.2.2.1) := by
            refine (mem_monicDivisors_iff hD'm.ne_zero).mpr ⟨hF₀m, hF₀R.trans ?_⟩
            refine polyRad_dvd_of_dvd hCm.ne_zero hD'm.ne_zero fun p hpi hpC => ?_
            have hpP : p ∣ (t.1.1.val / canonU Ap t.2.2.1 0) * (t.1.2.1.val / canonU Ap t.2.2.1 1) *
                (t.1.2.2.1.val / canonU Ap t.2.2.1 2) * (t.1.2.2.2.val / canonU Ap t.2.2.1 3) := by
              rw [← hCeq_t] at hpC
              exact hpC.trans (by
                have hm := EuclideanDomain.mul_div_cancel' hD'm.ne_zero
                  (lcm4_dvd_prod4 hA'0m.ne_zero hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero)
                exact ⟨canonD' Ap t.2.2.1, hm.symm.trans (mul_comm _ _)⟩)
            obtain ⟨e1, e2, e3, e4⟩ := dvd_lcm4_all hA'0m.ne_zero hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero
            rcases hpi.prime.dvd_mul.mp hpP with h123 | h4d
            · rcases hpi.prime.dvd_mul.mp h123 with h12d | h3d
              · rcases hpi.prime.dvd_mul.mp h12d with h1d | h2d
                · exact h1d.trans e1
                · exact h2d.trans e2
              · exact h3d.trans e3
            · exact h4d.trans e4
          have hdX' : t.2.2.2.2 ∣ reducedNum (t.1.1.val / canonU Ap t.2.2.1 0) (t.1.2.1.val / canonU Ap t.2.2.1 1)
              (t.1.2.2.1.val / canonU Ap t.2.2.1 2) (t.1.2.2.2.val / canonU Ap t.2.2.1 3)
              (t.2.1.1.val / canonU Ap t.2.2.1 0) (t.2.1.2.1.val / canonU Ap t.2.2.1 1)
              (t.2.1.2.2.1.val / canonU Ap t.2.2.1 2) (t.2.1.2.2.2.val / canonU Ap t.2.2.1 3) := by
            rw [hXdiv] at hdX
            exact hdX.trans ⟨canonF0 Ap t.2.2.1, by rw [mul_comm, EuclideanDomain.mul_div_cancel' hF₀m.ne_zero hF₀X']⟩
          have hX'V : reducedNum (t.1.1.val / canonU Ap t.2.2.1 0) (t.1.2.1.val / canonU Ap t.2.2.1 1)
              (t.1.2.2.1.val / canonU Ap t.2.2.1 2) (t.1.2.2.2.val / canonU Ap t.2.2.1 3)
              (t.2.1.1.val / canonU Ap t.2.2.1 0) (t.2.1.2.1.val / canonU Ap t.2.2.1 1)
              (t.2.1.2.2.1.val / canonU Ap t.2.2.1 2) (t.2.1.2.2.2.val / canonU Ap t.2.2.1 3) ∈
                V F (dD' + H - a - j) := by
            have hX'ne : reducedNum (t.1.1.val / canonU Ap t.2.2.1 0) (t.1.2.1.val / canonU Ap t.2.2.1 1)
                (t.1.2.2.1.val / canonU Ap t.2.2.1 2) (t.1.2.2.2.val / canonU Ap t.2.2.1 3)
                (t.2.1.1.val / canonU Ap t.2.2.1 0) (t.2.1.2.1.val / canonU Ap t.2.2.1 1)
                (t.2.1.2.2.1.val / canonU Ap t.2.2.1 2) (t.2.1.2.2.2.val / canonU Ap t.2.2.1 3) ≠ 0 := fun hz => by
              have h0 : reducedNum t.1.1.val t.1.2.1.val t.1.2.2.1.val t.1.2.2.2.val
                  t.2.1.1.val t.2.1.2.1.val t.2.1.2.2.1.val t.2.1.2.2.2.val / t.2.2.1 = 0 := by
                rw [hXdiv, hz, EuclideanDomain.zero_div]
              have := EuclideanDomain.mul_div_cancel' hEm.ne_zero hEX
              rw [h0, mul_zero] at this; exact hXne this.symm
            have hXeq : reducedNum t.1.1.val t.1.2.1.val t.1.2.2.1.val t.1.2.2.2.val
                t.2.1.1.val t.2.1.2.1.val t.2.1.2.2.1.val t.2.1.2.2.2.val =
                (canonU Ap t.2.2.1 0 * canonU Ap t.2.2.1 1 * canonU Ap t.2.2.1 2 * canonU Ap t.2.2.1 3) *
                reducedNum (t.1.1.val / canonU Ap t.2.2.1 0) (t.1.2.1.val / canonU Ap t.2.2.1 1)
                  (t.1.2.2.1.val / canonU Ap t.2.2.1 2) (t.1.2.2.2.val / canonU Ap t.2.2.1 3)
                  (t.2.1.1.val / canonU Ap t.2.2.1 0) (t.2.1.2.1.val / canonU Ap t.2.2.1 1)
                  (t.2.1.2.2.1.val / canonU Ap t.2.2.1 2) (t.2.1.2.2.2.val / canonU Ap t.2.2.1 3) := by
              have h1 := EuclideanDomain.mul_div_cancel' hEm.ne_zero hEX
              have h2 := EuclideanDomain.mul_div_cancel' hF₀m.ne_zero hF₀X'
              calc _ = t.2.2.1 * (reducedNum t.1.1.val t.1.2.1.val t.1.2.2.1.val t.1.2.2.2.val
                      t.2.1.1.val t.2.1.2.1.val t.2.1.2.2.1.val t.2.1.2.2.2.val / t.2.2.1) := h1.symm
                _ = (canonU Ap t.2.2.1 0 * canonU Ap t.2.2.1 1 * canonU Ap t.2.2.1 2 * canonU Ap t.2.2.1 3) *
                      (canonF0 Ap t.2.2.1 * (reducedNum (t.1.1.val / canonU Ap t.2.2.1 0) (t.1.2.1.val / canonU Ap t.2.2.1 1)
                        (t.1.2.2.1.val / canonU Ap t.2.2.1 2) (t.1.2.2.2.val / canonU Ap t.2.2.1 3)
                        (t.2.1.1.val / canonU Ap t.2.2.1 0) (t.2.1.2.1.val / canonU Ap t.2.2.1 1)
                        (t.2.1.2.2.1.val / canonU Ap t.2.2.1 2) (t.2.1.2.2.2.val / canonU Ap t.2.2.1 3) / canonF0 Ap t.2.2.1)) := by
                    dsimp only [Ap]; rw [hXdiv]
                    conv_lhs => arg 1; rw [hEeq_t]
                    ring
                _ = _ := by rw [h2]
            have hlt := Polynomial.mem_degreeLT.mp hXV
            rw [hXeq, degree_eq_natDegree (mul_ne_zero (((hU0m.mul hU1m).mul hU2m).mul hU3m).ne_zero hX'ne),
              natDegree_mul (((hU0m.mul hU1m).mul hU2m).mul hU3m).ne_zero hX'ne,
              ((hU0m.mul hU1m).mul hU2m).natDegree_mul hU3m,
              (hU0m.mul hU1m).natDegree_mul hU2m, hU0m.natDegree_mul hU1m,
              htu 0, htu 1, htu 2, htu 3, Nat.cast_lt] at hlt
            refine Polynomial.mem_degreeLT.mpr ?_
            rw [degree_eq_natDegree hX'ne, Nat.cast_lt]; dsimp only [dD', uStar]; omega
          dsimp only [Target, φ]
          let mkM' {n : ℕ} (p : F[X]) : M F n :=
            if h : p ∈ M F n then ⟨p, h⟩ else ⟨X ^ n, monic_X_pow n, natDegree_X_pow n⟩
          let mkV' {n : ℕ} (p : F[X]) : V F n :=
            if h : p ∈ V F n then ⟨p, h⟩ else 0
          have hm0 : mkM' (t.1.1.val / canonU Ap t.2.2.1 0) = ⟨t.1.1.val / canonU Ap t.2.2.1 0, hA'mem0⟩ := dite_eq_left hA'mem0
          have hm1 : mkM' (t.1.2.1.val / canonU Ap t.2.2.1 1) = ⟨t.1.2.1.val / canonU Ap t.2.2.1 1, hA'mem1⟩ := dite_eq_left hA'mem1
          have hm2 : mkM' (t.1.2.2.1.val / canonU Ap t.2.2.1 2) = ⟨t.1.2.2.1.val / canonU Ap t.2.2.1 2, hA'mem2⟩ := dite_eq_left hA'mem2
          have hm3 : mkM' (t.1.2.2.2.val / canonU Ap t.2.2.1 3) = ⟨t.1.2.2.2.val / canonU Ap t.2.2.1 3, hA'mem3⟩ := dite_eq_left hA'mem3
          have hmd : mkM' t.2.2.2.2 = ⟨t.2.2.2.2, hdm_mem⟩ := dite_eq_left hdm_mem
          have hv0 : mkV' (t.2.1.1.val / canonU Ap t.2.2.1 0) = ⟨t.2.1.1.val / canonU Ap t.2.2.1 0, hr'0⟩ := dite_eq_left hr'0
          have hv1 : mkV' (t.2.1.2.1.val / canonU Ap t.2.2.1 1) = ⟨t.2.1.2.1.val / canonU Ap t.2.2.1 1, hr'1⟩ := dite_eq_left hr'1
          have hv2 : mkV' (t.2.1.2.2.1.val / canonU Ap t.2.2.1 2) = ⟨t.2.1.2.2.1.val / canonU Ap t.2.2.1 2, hr'2⟩ := dite_eq_left hr'2
          have hv3 : mkV' (t.2.1.2.2.2.val / canonU Ap t.2.2.1 3) = ⟨t.2.1.2.2.2.val / canonU Ap t.2.2.1 3, hr'3⟩ := dite_eq_left hr'3
          change ((mkM' _, mkM' _, mkM' _, mkM' _),
            ((mkM' (t.1.1.val / canonU Ap t.2.2.1 0), mkM' (t.1.2.1.val / canonU Ap t.2.2.1 1),
              mkM' (t.1.2.2.1.val / canonU Ap t.2.2.1 2), mkM' (t.1.2.2.2.val / canonU Ap t.2.2.1 3)),
             canonF0 Ap t.2.2.1, mkM' t.2.2.2.2, t.2.2.2.1,
             (mkV' (t.2.1.1.val / canonU Ap t.2.2.1 0), mkV' (t.2.1.2.1.val / canonU Ap t.2.2.1 1),
              mkV' (t.2.1.2.2.1.val / canonU Ap t.2.2.1 2), mkV' (t.2.1.2.2.2.val / canonU Ap t.2.2.1 3)))) ∈ _
          rw [hm0, hm1, hm2, hm3, hmd, hv0, hv1, hv2, hv3]
          refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
          refine Finset.mem_biUnion.mpr
            ⟨(⟨t.1.1.val / canonU Ap t.2.2.1 0, hA'mem0⟩, ⟨t.1.2.1.val / canonU Ap t.2.2.1 1, hA'mem1⟩,
              ⟨t.1.2.2.1.val / canonU Ap t.2.2.1 2, hA'mem2⟩, ⟨t.1.2.2.2.val / canonU Ap t.2.2.1 3, hA'mem3⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD'd⟩, ?_⟩
          refine Finset.mem_biUnion.mpr ⟨canonF0 Ap t.2.2.1, hF₀D', ?_⟩
          refine Finset.mem_biUnion.mpr ⟨⟨t.2.2.2.2, hdm_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdQ.trans hQd⟩, ?_⟩
          refine Finset.mem_biUnion.mpr ⟨t.2.2.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdQ, hQd⟩, ?_⟩
          exact Finset.mem_image.mpr
            ⟨(⟨t.2.1.1.val / canonU Ap t.2.2.1 0, hr'0⟩, ⟨t.2.1.2.1.val / canonU Ap t.2.2.1 1, hr'1⟩,
              ⟨t.2.1.2.2.1.val / canonU Ap t.2.2.1 2, hr'2⟩, ⟨t.2.1.2.2.2.val / canonU Ap t.2.2.1 3, hr'3⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdX', hX'V⟩, rfl⟩
        · intro t₁ ht₁ t₂ ht₂ hEq
          obtain ⟨ht₁B, htk1, htu1⟩ := Finset.mem_filter.mp ht₁
          obtain ⟨ht₂B, htk2, htu2⟩ := Finset.mem_filter.mp ht₂
          obtain ⟨_, hr1, _, _, hE1m, hE1sq, hE1D, hE1X, _, _, hd1m, _, _⟩ := hmem_unpack t₁ ht₁B
          obtain ⟨_, hr2, _, _, hE2m, hE2sq, hE2D, hE2X, _, _, hd2m, _, _⟩ := hmem_unpack t₂ ht₂B
          have hsp1 := canon_split_spec t₁.1.1.2.1 t₁.1.2.1.2.1 t₁.1.2.2.1.2.1 t₁.1.2.2.2.2.1 hE1m hE1sq hE1D hE1X
          have hsp2 := canon_split_spec t₂.1.1.2.1 t₂.1.2.1.2.1 t₂.1.2.2.1.2.1 t₂.1.2.2.2.2.1 hE2m hE2sq hE2D hE2X
          have hval : ∀ {n : ℕ} (p : F[X]), p ∈ M F n → (if h : p ∈ M F n then (⟨p, h⟩ : M F n) else ⟨X ^ n, monic_X_pow n, natDegree_X_pow n⟩).val = p :=
            fun p hp => by rw [dite_eq_left hp]
          have hvalV : ∀ {n : ℕ} (p : F[X]), p ∈ V F n → (if h : p ∈ V F n then (⟨p, h⟩ : V F n) else 0).val = p :=
            fun p hp => by rw [dite_eq_left hp]
          obtain ⟨_, h1U0, h1U1, h1U2, h1U3, h1A0, h1A1, h1A2, h1A3, _, _, _, _, _, _, h1E,
            h1Ae0, h1Ae1, h1Ae2, h1Ae3, h1re0, h1re1, h1re2, h1re3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hsp1
          obtain ⟨_, h2U0, h2U1, h2U2, h2U3, h2A0, h2A1, h2A2, h2A3, _, _, _, _, _, _, h2E,
            h2Ae0, h2Ae1, h2Ae2, h2Ae3, h2re0, h2re1, h2re2, h2re3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hsp2
          have hUn1 : ∀ ν : Fin 4, canonU (t₁.1.1.val, t₁.1.2.1.val, t₁.1.2.2.1.val, t₁.1.2.2.2.val) t₁.2.2.1 ν ∈ M F (u ν).val := fun ν => by
            fin_cases ν; exact ⟨h1U0, htu1 0⟩; exact ⟨h1U1, htu1 1⟩; exact ⟨h1U2, htu1 2⟩; exact ⟨h1U3, htu1 3⟩
          have hUn2 : ∀ ν : Fin 4, canonU (t₂.1.1.val, t₂.1.2.1.val, t₂.1.2.2.1.val, t₂.1.2.2.2.val) t₂.2.2.1 ν ∈ M F (u ν).val := fun ν => by
            fin_cases ν; exact ⟨h2U0, htu2 0⟩; exact ⟨h2U1, htu2 1⟩; exact ⟨h2U2, htu2 2⟩; exact ⟨h2U3, htu2 3⟩
          dsimp only [φ] at hEq
          have hU0e : canonU (t₁.1.1.val, t₁.1.2.1.val, t₁.1.2.2.1.val, t₁.1.2.2.2.val) t₁.2.2.1 0 =
              canonU (t₂.1.1.val, t₂.1.2.1.val, t₂.1.2.2.1.val, t₂.1.2.2.2.val) t₂.2.2.1 0 := by
            have := congrArg (fun z => z.1.1.val) hEq; rwa [hval _ (hUn1 0), hval _ (hUn2 0)] at this
          have hU1e : canonU (t₁.1.1.val, t₁.1.2.1.val, t₁.1.2.2.1.val, t₁.1.2.2.2.val) t₁.2.2.1 1 =
              canonU (t₂.1.1.val, t₂.1.2.1.val, t₂.1.2.2.1.val, t₂.1.2.2.2.val) t₂.2.2.1 1 := by
            have := congrArg (fun z => z.1.2.1.val) hEq; rwa [hval _ (hUn1 1), hval _ (hUn2 1)] at this
          have hU2e : canonU (t₁.1.1.val, t₁.1.2.1.val, t₁.1.2.2.1.val, t₁.1.2.2.2.val) t₁.2.2.1 2 =
              canonU (t₂.1.1.val, t₂.1.2.1.val, t₂.1.2.2.1.val, t₂.1.2.2.2.val) t₂.2.2.1 2 := by
            have := congrArg (fun z => z.1.2.2.1.val) hEq; rwa [hval _ (hUn1 2), hval _ (hUn2 2)] at this
          have hU3e : canonU (t₁.1.1.val, t₁.1.2.1.val, t₁.1.2.2.1.val, t₁.1.2.2.2.val) t₁.2.2.1 3 =
              canonU (t₂.1.1.val, t₂.1.2.1.val, t₂.1.2.2.1.val, t₂.1.2.2.2.val) t₂.2.2.1 3 := by
            have := congrArg (fun z => z.1.2.2.2.val) hEq; rwa [hval _ (hUn1 3), hval _ (hUn2 3)] at this
          have hF0e : canonF0 (t₁.1.1.val, t₁.1.2.1.val, t₁.1.2.2.1.val, t₁.1.2.2.2.val) t₁.2.2.1 =
              canonF0 (t₂.1.1.val, t₂.1.2.1.val, t₂.1.2.2.1.val, t₂.1.2.2.2.val) t₂.2.2.1 :=
            congrArg (fun z => z.2.2.1) hEq
          have hEe : t₁.2.2.1 = t₂.2.2.1 := by rw [h1E, h2E, hF0e, hU0e, hU1e, hU2e, hU3e]
          have hQe : t₁.2.2.2.1 = t₂.2.2.2.1 := congrArg (fun z => z.2.2.2.2.1) hEq
          have hde : t₁.2.2.2.2 = t₂.2.2.2.2 := by
            have := congrArg (fun z => z.2.2.2.1.val) hEq; rwa [hval _ ⟨hd1m, htk1⟩, hval _ ⟨hd2m, htk2⟩] at this
          have hA1m1 : t₁.1.1.val / canonU (t₁.1.1.val, t₁.1.2.1.val, t₁.1.2.2.1.val, t₁.1.2.2.2.val) t₁.2.2.1 0 ∈ M F (a - (u 0).val) :=
            ⟨h1A0, by have := congrArg natDegree h1Ae0; rw [h1U0.natDegree_mul h1A0, htu1 0, t₁.1.1.2.2] at this; omega⟩
          have hA1m2 : t₂.1.1.val / canonU (t₂.1.1.val, t₂.1.2.1.val, t₂.1.2.2.1.val, t₂.1.2.2.2.val) t₂.2.2.1 0 ∈ M F (a - (u 0).val) :=
            ⟨h2A0, by have := congrArg natDegree h2Ae0; rw [h2U0.natDegree_mul h2A0, htu2 0, t₂.1.1.2.2] at this; omega⟩
          have hA2m1 : t₁.1.2.1.val / canonU (t₁.1.1.val, t₁.1.2.1.val, t₁.1.2.2.1.val, t₁.1.2.2.2.val) t₁.2.2.1 1 ∈ M F (a - (u 1).val) :=
            ⟨h1A1, by have := congrArg natDegree h1Ae1; rw [h1U1.natDegree_mul h1A1, htu1 1, t₁.1.2.1.2.2] at this; omega⟩
          have hA2m2 : t₂.1.2.1.val / canonU (t₂.1.1.val, t₂.1.2.1.val, t₂.1.2.2.1.val, t₂.1.2.2.2.val) t₂.2.2.1 1 ∈ M F (a - (u 1).val) :=
            ⟨h2A1, by have := congrArg natDegree h2Ae1; rw [h2U1.natDegree_mul h2A1, htu2 1, t₂.1.2.1.2.2] at this; omega⟩
          have hA3m1 : t₁.1.2.2.1.val / canonU (t₁.1.1.val, t₁.1.2.1.val, t₁.1.2.2.1.val, t₁.1.2.2.2.val) t₁.2.2.1 2 ∈ M F (a - (u 2).val) :=
            ⟨h1A2, by have := congrArg natDegree h1Ae2; rw [h1U2.natDegree_mul h1A2, htu1 2, t₁.1.2.2.1.2.2] at this; omega⟩
          have hA3m2 : t₂.1.2.2.1.val / canonU (t₂.1.1.val, t₂.1.2.1.val, t₂.1.2.2.1.val, t₂.1.2.2.2.val) t₂.2.2.1 2 ∈ M F (a - (u 2).val) :=
            ⟨h2A2, by have := congrArg natDegree h2Ae2; rw [h2U2.natDegree_mul h2A2, htu2 2, t₂.1.2.2.1.2.2] at this; omega⟩
          have hA4m1 : t₁.1.2.2.2.val / canonU (t₁.1.1.val, t₁.1.2.1.val, t₁.1.2.2.1.val, t₁.1.2.2.2.val) t₁.2.2.1 3 ∈ M F (a - (u 3).val) :=
            ⟨h1A3, by have := congrArg natDegree h1Ae3; rw [h1U3.natDegree_mul h1A3, htu1 3, t₁.1.2.2.2.2.2] at this; omega⟩
          have hA4m2 : t₂.1.2.2.2.val / canonU (t₂.1.1.val, t₂.1.2.1.val, t₂.1.2.2.1.val, t₂.1.2.2.2.val) t₂.2.2.1 3 ∈ M F (a - (u 3).val) :=
            ⟨h2A3, by have := congrArg natDegree h2Ae3; rw [h2U3.natDegree_mul h2A3, htu2 3, t₂.1.2.2.2.2.2] at this; omega⟩
          have hr'm : ∀ {Uν rν : F[X]} {uν : ℕ}, Uν.Monic → Uν.natDegree = uν →
              rν ≠ 0 → rν ∈ V F H → rν = Uν * (rν / Uν) → rν / Uν ∈ V F (H - uν) :=
            fun {Uν rν uν} hUm hUd hrne hrV hreq => by
              have hqne : rν / Uν ≠ 0 := fun hz => by rw [hz, mul_zero] at hreq; exact hrne hreq
              have hlt := Polynomial.mem_degreeLT.mp hrV
              rw [hreq, degree_eq_natDegree (mul_ne_zero hUm.ne_zero hqne), natDegree_mul hUm.ne_zero hqne, hUd, Nat.cast_lt] at hlt
              exact Polynomial.mem_degreeLT.mpr (by rw [degree_eq_natDegree hqne, Nat.cast_lt]; omega)
          have hr1nz := (Finset.mem_filter.mp hr1).2; have hr2nz := (Finset.mem_filter.mp hr2).2
          have hAe : t₁.1 = t₂.1 := Prod.ext
            (Subtype.ext (by
              have e := congrArg (fun z => z.2.1.1.val) hEq; rw [hval _ hA1m1, hval _ hA1m2] at e
              calc t₁.1.1.val = _ := h1Ae0
                _ = _ := by rw [e, hU0e]
                _ = t₂.1.1.val := h2Ae0.symm))
            (Prod.ext
              (Subtype.ext (by
                have e := congrArg (fun z => z.2.1.2.1.val) hEq; rw [hval _ hA2m1, hval _ hA2m2] at e
                calc t₁.1.2.1.val = _ := h1Ae1
                  _ = _ := by rw [e, hU1e]
                  _ = t₂.1.2.1.val := h2Ae1.symm))
              (Prod.ext
                (Subtype.ext (by
                  have e := congrArg (fun z => z.2.1.2.2.1.val) hEq; rw [hval _ hA3m1, hval _ hA3m2] at e
                  calc t₁.1.2.2.1.val = _ := h1Ae2
                    _ = _ := by rw [e, hU2e]
                    _ = t₂.1.2.2.1.val := h2Ae2.symm))
                (Subtype.ext (by
                  have e := congrArg (fun z => z.2.1.2.2.2.val) hEq; rw [hval _ hA4m1, hval _ hA4m2] at e
                  calc t₁.1.2.2.2.val = _ := h1Ae3
                    _ = _ := by rw [e, hU3e]
                    _ = t₂.1.2.2.2.val := h2Ae3.symm))))
          have hre : t₁.2.1 = t₂.2.1 := Prod.ext
            (Subtype.ext (by
              have e := congrArg (fun z => z.2.2.2.2.2.1.val) hEq
              rw [hvalV _ (hr'm h1U0 (htu1 0) hr1nz.1 t₁.2.1.1.2 h1re0),
                  hvalV _ (hr'm h2U0 (htu2 0) hr2nz.1 t₂.2.1.1.2 h2re0)] at e
              calc t₁.2.1.1.val = _ := h1re0
                _ = _ := by rw [e, hU0e]
                _ = t₂.2.1.1.val := h2re0.symm))
            (Prod.ext
              (Subtype.ext (by
                have e := congrArg (fun z => z.2.2.2.2.2.2.1.val) hEq
                rw [hvalV _ (hr'm h1U1 (htu1 1) hr1nz.2.1 t₁.2.1.2.1.2 h1re1),
                    hvalV _ (hr'm h2U1 (htu2 1) hr2nz.2.1 t₂.2.1.2.1.2 h2re1)] at e
                calc t₁.2.1.2.1.val = _ := h1re1
                  _ = _ := by rw [e, hU1e]
                  _ = t₂.2.1.2.1.val := h2re1.symm))
              (Prod.ext
                (Subtype.ext (by
                  have e := congrArg (fun z => z.2.2.2.2.2.2.2.1.val) hEq
                  rw [hvalV _ (hr'm h1U2 (htu1 2) hr1nz.2.2.1 t₁.2.1.2.2.1.2 h1re2),
                      hvalV _ (hr'm h2U2 (htu2 2) hr2nz.2.2.1 t₂.2.1.2.2.1.2 h2re2)] at e
                  calc t₁.2.1.2.2.1.val = _ := h1re2
                    _ = _ := by rw [e, hU2e]
                    _ = t₂.2.1.2.2.1.val := h2re2.symm))
                (Subtype.ext (by
                  have e := congrArg (fun z => z.2.2.2.2.2.2.2.2.val) hEq
                  rw [hvalV _ (hr'm h1U3 (htu1 3) hr1nz.2.2.2 t₁.2.1.2.2.2.2 h1re3),
                      hvalV _ (hr'm h2U3 (htu2 3) hr2nz.2.2.2 t₂.2.1.2.2.2.2 h2re3)] at e
                  calc t₁.2.1.2.2.2.val = _ := h1re3
                    _ = _ := by rw [e, hU3e]
                    _ = t₂.2.1.2.2.2.val := h2re3.symm))))
          exact Prod.ext hAe (Prod.ext hre (Prod.ext hEe (Prod.ext hQe hde)))
      have hTarget_le : (Target.card : ℝ) ≤ q ^ uStar * (Cdiv * q ^ (4 * ε₁ * (a : ℝ))) *
          ∑ A' ∈ S_A, let D' := lcm4 A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
          ∑ G ∈ (Finset.univ : Finset (M F k.val)).filter (fun G => G.val ∣ D'),
            ∑ _Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ D'),
              (((Finset.univ : Finset (V F (H - (u 0).val) × V F (H - (u 1).val) ×
                  V F (H - (u 2).val) × V F (H - (u 3).val))).filter
                (fun r' => G.val ∣ reducedNum A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
                    r'.1.val r'.2.1.val r'.2.2.1.val r'.2.2.2.val ∧
                  reducedNum A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
                    r'.1.val r'.2.1.val r'.2.2.1.val r'.2.2.2.val ∈ V F (dD' + H - a - j))).card : ℝ) := by
        dsimp only [Target]
        rw [Finset.card_product, Nat.cast_mul]
        have hSU : (S_U.card : ℝ) = q ^ uStar := by
          dsimp only [S_U, q]
          simp only [Finset.card_univ, Fintype.card_prod, card_M, Nat.cast_pow, ← pow_add]
          congr 1; dsimp only [uStar]; omega
        rw [hSU, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0.le uStar)
        have hbi_le :
            ((S_A.biUnion fun A' =>
              let D' := lcm4 A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
              (monicDivisors D').biUnion fun F₀ =>
                ((Finset.univ : Finset (M F k.val)).filter (fun G => G.val ∣ D')).biUnion fun G =>
                  ((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ D')).biUnion fun Q =>
                    ((Finset.univ : Finset (V F (H - (u 0).val) × V F (H - (u 1).val) ×
                        V F (H - (u 2).val) × V F (H - (u 3).val))).filter
                      (fun r' => G.val ∣ reducedNum A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
                          r'.1.val r'.2.1.val r'.2.2.1.val r'.2.2.2.val ∧
                        reducedNum A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
                          r'.1.val r'.2.1.val r'.2.2.1.val r'.2.2.2.val ∈ V F (dD' + H - a - j))).image
                      fun r' => (A', F₀, G, Q, r')).card : ℝ) ≤
            ∑ A' ∈ S_A,
            ((monicDivisors (lcm4 A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val)).card : ℝ) *
              ∑ G ∈ (Finset.univ : Finset (M F k.val)).filter (fun G => G.val ∣ lcm4 A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val),
                ∑ _Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ lcm4 A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val),
                  (((Finset.univ : Finset (V F (H - (u 0).val) × V F (H - (u 1).val) ×
                      V F (H - (u 2).val) × V F (H - (u 3).val))).filter
                    (fun r' => G.val ∣ reducedNum A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
                        r'.1.val r'.2.1.val r'.2.2.1.val r'.2.2.2.val ∧
                      reducedNum A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
                        r'.1.val r'.2.1.val r'.2.2.1.val r'.2.2.2.val ∈ V F (dD' + H - a - j))).card : ℝ) := by
          calc _ ≤ ∑ A' ∈ S_A, ((((monicDivisors _).biUnion _).card : ℕ) : ℝ) := by
                  exact_mod_cast Finset.card_biUnion_le
            _ ≤ ∑ A' ∈ S_A, _ := Finset.sum_le_sum fun A' _ => by
                let D' := lcm4 A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
                let sG := (Finset.univ : Finset (M F k.val)).filter (fun G => G.val ∣ D')
                let sQ (G : M F k.val) := (Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ D')
                let sR (G : M F k.val) := (Finset.univ : Finset (V F (H - (u 0).val) × V F (H - (u 1).val) ×
                    V F (H - (u 2).val) × V F (H - (u 3).val))).filter
                  (fun r' => G.val ∣ reducedNum A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
                      r'.1.val r'.2.1.val r'.2.2.1.val r'.2.2.2.val ∧
                    reducedNum A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
                      r'.1.val r'.2.1.val r'.2.2.1.val r'.2.2.2.val ∈ V F (dD' + H - a - j))
                have h1 : (((monicDivisors D').biUnion fun F₀ => sG.biUnion fun G => (sQ G).biUnion fun Q =>
                    (sR G).image fun r' => (A', F₀, G, Q, r')).card : ℕ) ≤
                    ∑ _F₀ ∈ monicDivisors D', ∑ G ∈ sG, ∑ _Q ∈ sQ G, (sR G).card :=
                  Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
                    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
                      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)))
                have h2 : (((monicDivisors D').biUnion fun F₀ => sG.biUnion fun G => (sQ G).biUnion fun Q =>
                    (sR G).image fun r' => (A', F₀, G, Q, r')).card : ℝ) ≤
                    ∑ _F₀ ∈ monicDivisors D', ∑ G ∈ sG, ∑ _Q ∈ sQ G, ((sR G).card : ℝ) := by exact_mod_cast h1
                exact h2.trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
        refine hbi_le.trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun A' hA' => mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
        have hD'm := lcm4_monic A'.1.2.1.ne_zero A'.2.1.2.1.ne_zero A'.2.2.1.2.1.ne_zero A'.2.2.2.2.1.ne_zero
        have hD'd := (Finset.mem_filter.mp hA').2
        exact (hdiv _ hD'm.ne_zero).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hq1 (by
            rw [hD'd]
            have hle : (dD' : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast (by dsimp only [dD']; omega : dD' ≤ 4 * a)
            nlinarith))
          (by linarith))
      exact (mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ).mpr hcard_le).trans hTarget_le)
        (div_nonneg (pow_nonneg hq0.le _) (pow_nonneg hq0.le _))).trans_eq (by rw [← mul_assoc, ← mul_assoc])
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, mul_zero]
      split_ifs
      · exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg hq0.le _) (pow_nonneg hq0.le _))
            (pow_nonneg hq0.le _)) (mul_nonneg (by linarith) (Real.rpow_nonneg hq0.le _)))
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      · exact le_rfl
  -- Step 3: bound each `Uk u k` by `q_dvd_Dprime_sum_bound`!
  have hUk_le : ∀ (u : Fin 4 → Fin (a + 1)) (k : Fin (3 * a + 1)),
      Uk u k ≤ Cdiv ^ 9 * q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) *
        q ^ (i : ℤ) * (2 * q ^ (-(τ : ℤ))) := fun u k => by
    dsimp only [Uk]
    split_ifs with hcond
    · obtain ⟨hu_lt, hu_le_e, hf_le_g, hkℓ, hdD_pos⟩ := hcond
      set uStar := (u 0).val + (u 1).val + (u 2).val + (u 3).val
      have hqd := q_dvd_Dprime_sum_bound (F := F) (a := a) (H := H) (g := g)
        (u₁ := (u 0).val) (u₂ := (u 1).val) (u₃ := (u 2).val) (u₄ := (u 3).val)
        (j := j) (ℓ := ℓ) (k := k.val)
        hH hHa (hu_lt 0).le (hu_lt 1).le (hu_lt 2).le (hu_lt 3).le (by omega) hkℓ hdD_pos
        hψ hCdiv hε₁ hdiv
      dsimp only at hqd
      have h1 := mul_le_mul_of_nonneg_right hqd (show 0 ≤ q ^ uStar * (Cdiv * q ^ (4 * ε₁ * (a : ℝ))) by positivity)
      have he1 : -(g : ℤ) - 2 * (uStar : ℤ) - (j : ℤ) - (ℓ : ℤ) +
          ((max (a - H) (k.val + uStar - 2 * H) : ℕ) : ℤ) + (uStar : ℤ) ≤ (i : ℤ) - (τ : ℤ) := by
        have hmax_le : ((max (a - H) (k.val + uStar - 2 * H) : ℕ) : ℤ) =
            max ((a - H : ℕ) : ℤ) ((k.val + uStar - 2 * H : ℕ) : ℤ) := by
          rcases le_total (a - H) (k.val + uStar - 2 * H) with h | h <;> simp [h]
        rw [hmax_le]
        by_cases hbr : a - H ≤ k.val + uStar - 2 * H
        · rw [max_eq_right (by exact_mod_cast hbr)]; omega
        · rw [max_eq_left (by omega)]
          have hmin := hℓ_lo
          rcases min_le_iff.mp hmin with hx | hy <;> omega
      have he2 : -4 * (H : ℤ) - (uStar : ℤ) + (uStar : ℤ) ≤ (i : ℤ) - (τ : ℤ) := by omega
      have hpow_sum : q ^ (-(g : ℤ) - 2 * (uStar : ℤ) - (j : ℤ) - (ℓ : ℤ) +
            ((max (a - H) (k.val + uStar - 2 * H) : ℕ) : ℤ)) * q ^ uStar +
          q ^ (-4 * (H : ℤ) - (uStar : ℤ)) * q ^ uStar ≤
          q ^ (i : ℤ) * (2 * q ^ (-(τ : ℤ))) := by
        rw [← zpow_natCast q uStar, ← zpow_add₀ hq0.ne', ← zpow_add₀ hq0.ne']
        have h1' : q ^ (-(g : ℤ) - 2 * (uStar : ℤ) - (j : ℤ) - (ℓ : ℤ) +
            ((max (a - H) (k.val + uStar - 2 * H) : ℕ) : ℤ) + (uStar : ℤ)) ≤ q ^ ((i : ℤ) - (τ : ℤ)) :=
          zpow_le_zpow_right₀ hq1 he1
        have h2' : q ^ (-4 * (H : ℤ) - (uStar : ℤ) + (uStar : ℤ)) ≤ q ^ ((i : ℤ) - (τ : ℤ)) :=
          zpow_le_zpow_right₀ hq1 he2
        calc q ^ (-(g : ℤ) - 2 * (uStar : ℤ) - (j : ℤ) - (ℓ : ℤ) +
                ((max (a - H) (k.val + uStar - 2 * H) : ℕ) : ℤ) + (uStar : ℤ)) +
              q ^ (-4 * (H : ℤ) - (uStar : ℤ) + (uStar : ℤ))
            ≤ q ^ ((i : ℤ) - (τ : ℤ)) + q ^ ((i : ℤ) - (τ : ℤ)) := add_le_add h1' h2'
          _ = q ^ (i : ℤ) * (2 * q ^ (-(τ : ℤ))) := by
              rw [show (i : ℤ) - (τ : ℤ) = (i : ℤ) + -(τ : ℤ) by ring, zpow_add₀ hq0.ne']; ring
      have heps : q ^ (24 * ε₁ * ((a + H : ℕ) : ℝ) + 4 * ε₁ * (ℓ : ℝ)) * q ^ (4 * ε₁ * (a : ℝ)) ≤
          q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hq0]
        refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
        have hℓR : (ℓ : ℝ) ≤ 3 * (a : ℝ) := by exact_mod_cast hℓ_le_3a
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) H]
      calc _ = (q ^ k.val / q ^ ℓ * ∑ A' ∈ _, _) * (q ^ uStar * (Cdiv * q ^ (4 * ε₁ * (a : ℝ)))) := by ring
        _ ≤ (Cdiv ^ 8 * q ^ (4 * (a + H)) * q ^ (24 * ε₁ * ((a + H : ℕ) : ℝ) + 4 * ε₁ * (ℓ : ℝ)) *
              (q ^ (-(g : ℤ) - 2 * (uStar : ℤ) - (j : ℤ) - (ℓ : ℤ) +
                  ((max (a - H) (k.val + uStar - 2 * H) : ℕ) : ℤ)) +
                q ^ (-4 * (H : ℤ) - (uStar : ℤ)))) *
            (q ^ uStar * (Cdiv * q ^ (4 * ε₁ * (a : ℝ)))) := h1
        _ = Cdiv ^ 9 * (q ^ (24 * ε₁ * ((a + H : ℕ) : ℝ) + 4 * ε₁ * (ℓ : ℝ)) * q ^ (4 * ε₁ * (a : ℝ))) *
            q ^ (4 * (a + H)) *
            (q ^ (-(g : ℤ) - 2 * (uStar : ℤ) - (j : ℤ) - (ℓ : ℤ) +
                  ((max (a - H) (k.val + uStar - 2 * H) : ℕ) : ℤ)) * q ^ uStar +
              q ^ (-4 * (H : ℤ) - (uStar : ℤ)) * q ^ uStar) := by ring
        _ ≤ Cdiv ^ 9 * q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) *
            (q ^ (i : ℤ) * (2 * q ^ (-(τ : ℤ)))) := by gcongr
        _ = Cdiv ^ 9 * q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) *
            q ^ (i : ℤ) * (2 * q ^ (-(τ : ℤ))) := by ring
    · positivity
  have htot := htri.trans_eq (by ring :
    (q ^ i)⁻¹ * (B_α ^ 4 * (Csm * q ^ (ε₁ * (a : ℝ))) * (q ^ ℓ)⁻¹) * ∑ t ∈ Big, q ^ t.2.2.2.2.natDegree =
      (q ^ i)⁻¹ * B_α ^ 4 * Csm * q ^ (ε₁ * (a : ℝ)) * ((q ^ ℓ)⁻¹ * ∑ t ∈ Big, q ^ t.2.2.2.2.natDegree))
  refine htot.trans ?_
  have hsum_uk : (∑ u : Fin 4 → Fin (a + 1), ∑ k : Fin (3 * a + 1), Uk u k) ≤
      ((a + 1 : ℕ) : ℝ) ^ 4 * ((3 * a + 1 : ℕ) : ℝ) *
        (Cdiv ^ 9 * q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) *
          q ^ (i : ℤ) * (2 * q ^ (-(τ : ℤ)))) := by
    calc _ ≤ ∑ _u : Fin 4 → Fin (a + 1), ∑ _k : Fin (3 * a + 1), _ :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun k _ => hUk_le u k
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]; ring
  calc (q ^ i)⁻¹ * B_α ^ 4 * Csm * q ^ (ε₁ * (a : ℝ)) * ((q ^ ℓ)⁻¹ * ∑ t ∈ Big, q ^ t.2.2.2.2.natDegree)
      ≤ (q ^ i)⁻¹ * B_α ^ 4 * Csm * q ^ (ε₁ * (a : ℝ)) * ∑ u : Fin 4 → Fin (a + 1), ∑ k : Fin (3 * a + 1), Uk u k :=
        mul_le_mul_of_nonneg_left hBig_le (by positivity)
    _ ≤ (q ^ i)⁻¹ * B_α ^ 4 * Csm * q ^ (ε₁ * (a : ℝ)) *
          (((a + 1 : ℕ) : ℝ) ^ 4 * ((3 * a + 1 : ℕ) : ℝ) *
            (Cdiv ^ 9 * q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) *
              q ^ (i : ℤ) * (2 * q ^ (-(τ : ℤ))))) :=
        mul_le_mul_of_nonneg_left hsum_uk (by positivity)
    _ = ((q ^ i)⁻¹ * q ^ i) * B_α ^ 4 * Csm * Cdiv ^ 9 * ((a + 1 : ℕ) : ℝ) ^ 4 * ((3 * a + 1 : ℕ) : ℝ) *
        (q ^ (ε₁ * (a : ℝ)) * q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ))) * q ^ (4 * (a + H)) * (2 * q ^ (-(τ : ℤ))) := by
        rw [zpow_natCast]; ring
    _ = B_α ^ 4 * Csm * Cdiv ^ 9 * ((a + 1 : ℕ) : ℝ) ^ 4 * ((3 * a + 1 : ℕ) : ℝ) *
        q ^ (ε₁ * (a : ℝ) + 40 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * (2 * q ^ (-(τ : ℤ))) := by
        rw [inv_mul_cancel₀ (pow_ne_zero i hq0.ne'), one_mul, ← Real.rpow_add hq0]
    _ ≤ B_α ^ 4 * Csm * Cdiv ^ 9 * ((a + 1 : ℕ) : ℝ) ^ 4 * ((3 * a + 1 : ℕ) : ℝ) *
        q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * (2 * q ^ (-(τ : ℤ))) := by
        have hεle : q ^ (ε₁ * (a : ℝ) + 40 * ε₁ * ((a + H : ℕ) : ℝ)) ≤ q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hq1 (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) H])
        gcongr

/-! ### Low-branch `¬ Q ∣ D'` bound (`strong_diff_low_ndvd`) -/

noncomputable def canonSmoothPart {F : Type*} [Field F] (M A : F[X]) : F[X] := by
  classical
  exact ∏ p ∈ (AsymmetricRough.factorSet A).filter (· ∈ AsymmetricRough.factorSet M),
    p ^ (normalizedFactors A).count p

theorem canonSmoothPart_spec {F : Type*} [Field F] {M A : F[X]}
    (hM : M ≠ 0) (hAm : A.Monic) :
    let g := canonSmoothPart M A
    let B := A / g
    g.Monic ∧ B.Monic ∧ A = g * B ∧
    AsymmetricRough.factorSet g ⊆ AsymmetricRough.factorSet M ∧
    IsCoprime B M ∧
    (∀ (g' B' : F[X]), g'.Monic → B'.Monic → A = g' * B' →
      AsymmetricRough.factorSet g' ⊆ AsymmetricRough.factorSet M → IsCoprime B' M →
      g' = g ∧ B' = B) := by
  classical
  dsimp only
  obtain ⟨g, B, hgm, hBm, hAgB, hgsub, hBM⟩ := exists_smooth_coprime_split hAm hM
  have hcanon_eq : ∀ (g' B' : F[X]), g'.Monic → B'.Monic → A = g' * B' →
      AsymmetricRough.factorSet g' ⊆ AsymmetricRough.factorSet M → IsCoprime B' M →
      g' = canonSmoothPart M A ∧ B' = A / canonSmoothPart M A := fun g' B' hg'm hB'm hAeq hg'sub hB'M => by
    have hg'_eq : g' = canonSmoothPart M A := by
      unfold canonSmoothPart
      have hS_A : ∀ p ∈ AsymmetricRough.factorSet A, p.Monic ∧ Irreducible p := fun p hp =>
        let h := (AsymmetricRough.mem_factorSet hAm.ne_zero).mp hp; ⟨h.2.1, h.1⟩
      have hnfA : normalizedFactors A = normalizedFactors g' + normalizedFactors B' := by
        rw [hAeq, normalizedFactors_mul hg'm.ne_zero hB'm.ne_zero]
      have hdisj : Disjoint (AsymmetricRough.factorSet B') (AsymmetricRough.factorSet M) :=
        disjoint_factorSet_of_isCoprime hB'm.ne_zero hM hB'M
      have hfilt : (AsymmetricRough.factorSet A).filter (· ∈ AsymmetricRough.factorSet M) =
          AsymmetricRough.factorSet g' := by
        ext p
        rw [Finset.mem_filter, hAeq, factorSet_mul_eq hg'm.ne_zero hB'm.ne_zero, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h2, hpm⟩
          · exact h1
          · exact absurd hpm (Finset.disjoint_left.mp hdisj h2)
        · intro hp; exact ⟨Or.inl hp, hg'sub hp⟩
      rw [hfilt]
      have hcnt : ∀ p ∈ AsymmetricRough.factorSet g',
          (normalizedFactors A).count p = (normalizedFactors g').count p := fun p hp => by
        rw [hnfA, Multiset.count_add]
        have hz : (normalizedFactors B').count p = 0 := Multiset.count_eq_zero.mpr fun hmem =>
          Finset.disjoint_left.mp hdisj (Multiset.mem_toFinset.mpr hmem) (hg'sub hp)
        omega
      rw [Finset.prod_congr rfl fun p hp => by rw [hcnt p hp]]
      exact (eq_prod_prime_pow_of_subset (fun p hp => hS_A p (by
        rw [hAeq, factorSet_mul_eq hg'm.ne_zero hB'm.ne_zero]; exact Finset.mem_union_left _ hp))
        hg'm (Finset.Subset.refl _)).symm
    have hB'_eq : B' = A / canonSmoothPart M A :=
      mul_left_cancel₀ (hg'_eq ▸ hg'm).ne_zero (by
        rw [EuclideanDomain.mul_div_cancel' (hg'_eq ▸ hg'm).ne_zero ⟨B', by rw [← hg'_eq, hAeq]⟩, ← hg'_eq, hAeq])
    exact ⟨hg'_eq, hB'_eq⟩
  have hgsub' : AsymmetricRough.factorSet g ⊆ AsymmetricRough.factorSet M := fun p hp =>
    let ⟨hpi, hpm, _⟩ := (AsymmetricRough.mem_factorSet hgm.ne_zero).mp hp
    (AsymmetricRough.mem_factorSet hM).mpr ⟨hpi, hpm, hgsub.2 p hp⟩
  obtain ⟨hg_eq, hB_eq⟩ := hcanon_eq g B hgm hBm hAgB.symm hgsub' hBM
  have hB_eq' : B = A / g := by rw [hg_eq]; exact hB_eq
  rw [← hg_eq, ← hB_eq']
  exact ⟨hgm, hBm, hAgB.symm, hgsub', hBM, fun g' B' hg'm hB'm hAeq hg'sub hB'M => by
    obtain ⟨e1, e2⟩ := hcanon_eq g' B' hg'm hB'm hAeq hg'sub hB'M
    exact ⟨e1.trans hg_eq.symm, e2.trans hB_eq.symm⟩⟩

theorem canon_validG_helper {F : Type*} [Field F]
    {A0 A1 A2 A3 U0 U1 U2 U3 g0 g1 g2 g3 F0 R0 Cbig D' Q : F[X]} {g : ℕ}
    (hF0m : F0.Monic) (hF0R : F0 ∣ R0) (hF0sq : Squarefree F0)
    (hU0m : U0.Monic) (hU1m : U1.Monic) (hU2m : U2.Monic) (hU3m : U3.Monic)
    (hU0sq : Squarefree U0) (hU1sq : Squarefree U1) (hU2sq : Squarefree U2) (hU3sq : Squarefree U3)
    (hA'0m : (A0 / U0).Monic) (hA'1m : (A1 / U1).Monic) (hA'2m : (A2 / U2).Monic) (hA'3m : (A3 / U3).Monic)
    (hA0s : A0 = U0 * (A0 / U0)) (hA1s : A1 = U1 * (A1 / U1))
    (hA2s : A2 = U2 * (A2 / U2)) (hA3s : A3 = U3 * (A3 / U3))
    (hCeq : ((A0 / U0) * (A1 / U1) * (A2 / U2) * (A3 / U3)) / D' = Cbig)
    (hD'def : D' = lcm4 (A0 / U0) (A1 / U1) (A2 / U2) (A3 / U3))
    (hUC : IsCoprime (U0 * U1 * U2 * U3) Cbig)
    (h12 : IsCoprime U0 A1) (h13 : IsCoprime U0 A2) (h14 : IsCoprime U0 A3)
    (h21 : IsCoprime U1 A0) (h23 : IsCoprime U1 A2) (h24 : IsCoprime U1 A3)
    (h31 : IsCoprime U2 A0) (h32 : IsCoprime U2 A1) (h34 : IsCoprime U2 A3)
    (h41 : IsCoprime U3 A0) (h42 : IsCoprime U3 A1) (h43 : IsCoprime U3 A2)
    (hCbig_m : Cbig.Monic) (hCbig_d : Cbig.natDegree = g)
    (hR0def : R0 = polyRad Cbig) (hR0m : R0.Monic) (hR0sq : Squarefree R0)
    (hQm : Q.Monic) (hQndvd : ¬ Q ∣ D')
    (hg0m : g0.Monic) (hg1m : g1.Monic) (hg2m : g2.Monic) (hg3m : g3.Monic)
    (hB0m : ((A0 / U0) / g0).Monic) (hB1m : ((A1 / U1) / g1).Monic)
    (hB2m : ((A2 / U2) / g2).Monic) (hB3m : ((A3 / U3) / g3).Monic)
    (heq0 : A0 / U0 = g0 * ((A0 / U0) / g0)) (heq1 : A1 / U1 = g1 * ((A1 / U1) / g1))
    (heq2 : A2 / U2 = g2 * ((A2 / U2) / g2)) (heq3 : A3 / U3 = g3 * ((A3 / U3) / g3))
    (hfs0 : AsymmetricRough.factorSet g0 ⊆ AsymmetricRough.factorSet (Cbig * Q))
    (hfs1 : AsymmetricRough.factorSet g1 ⊆ AsymmetricRough.factorSet (Cbig * Q))
    (hfs2 : AsymmetricRough.factorSet g2 ⊆ AsymmetricRough.factorSet (Cbig * Q))
    (hfs3 : AsymmetricRough.factorSet g3 ⊆ AsymmetricRough.factorSet (Cbig * Q))
    (hbc0 : IsCoprime ((A0 / U0) / g0) (Cbig * Q)) (hbc1 : IsCoprime ((A1 / U1) / g1) (Cbig * Q))
    (hbc2 : IsCoprime ((A2 / U2) / g2) (Cbig * Q)) (hbc3 : IsCoprime ((A3 / U3) / g3) (Cbig * Q)) :
    let U : Fin 4 → F[X] := ![U0, U1, U2, U3]
    let gpoly : Fin 4 → F[X] := ![g0, g1, g2, g3]
    R0.Monic ∧ R0.natDegree = R0.natDegree ∧ Squarefree R0 ∧
    F0 ∈ monicDivisors R0 ∧ F0.natDegree = F0.natDegree ∧ Squarefree F0 ∧
    (∀ ν : Fin 4, (U ν).Monic ∧ (U ν).natDegree = (U ν).natDegree ∧ Squarefree (U ν)) ∧
    (∀ ν μ : Fin 4, ν ≠ μ → IsCoprime (U ν) (U μ)) ∧
    (∀ ν : Fin 4, (gpoly ν).Monic ∧ (gpoly ν).natDegree = (gpoly ν).natDegree ∧
      AsymmetricRough.factorSet (gpoly ν) ⊆ AsymmetricRough.factorSet (R0 * Q)) ∧
    (∀ ν μ : Fin 4, ν ≠ μ → IsCoprime (U ν) (gpoly μ)) ∧
    let G_lcm := lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3)
    let C := (gpoly 0 * gpoly 1 * gpoly 2 * gpoly 3) / G_lcm
    G_lcm.natDegree = (g0.natDegree + g1.natDegree + g2.natDegree + g3.natDegree) - g ∧
    polyRad C = R0 ∧
    IsCoprime (U 0 * U 1 * U 2 * U 3) C ∧
    ¬ Q ∣ G_lcm ∧
    F0 ∣ G_lcm ∧
    2 * R0.natDegree ≤ g0.natDegree + g1.natDegree + g2.natDegree + g3.natDegree ∧
    (∀ ν : Fin 4, R0.natDegree ≤ (g0.natDegree + g1.natDegree + g2.natDegree + g3.natDegree) - (gpoly ν).natDegree) ∧
    (∀ ν : Fin 4, g ≤ (g0.natDegree + g1.natDegree + g2.natDegree + g3.natDegree) - (gpoly ν).natDegree) ∧
    g ≤ g0.natDegree + g1.natDegree + g2.natDegree + g3.natDegree := by
  classical
  have hfs_eq : AsymmetricRough.factorSet (Cbig * Q) = AsymmetricRough.factorSet (R0 * Q) := by
    rw [factorSet_mul_eq hCbig_m.ne_zero hQm.ne_zero, factorSet_mul_eq hR0m.ne_zero hQm.ne_zero,
      hR0def, factorSet_polyRad hCbig_m.ne_zero]
  set A'0 := A0 / U0; set A'1 := A1 / U1; set A'2 := A2 / U2; set A'3 := A3 / U3
  set B0 := A'0 / g0; set B1 := A'1 / g1; set B2 := A'2 / g2; set B3 := A'3 / g3
  have hD'm : D'.Monic := hD'def ▸ lcm4_monic hA'0m.ne_zero hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero
  have hDC' : D' * Cbig = A'0 * A'1 * A'2 * A'3 := by
    rw [← hCeq]; exact EuclideanDomain.mul_div_cancel' hD'm.ne_zero
      (hD'def ▸ lcm4_dvd_prod4 hA'0m.ne_zero hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero)
  have hBpair : ∀ {x y : F[X]}, x.Monic → y.Monic → IsCoprime x (Cbig * Q) →
      (∀ p, Irreducible p → p ∣ x → p ∣ y → p ∣ Cbig) → IsCoprime x y :=
    fun hxm _ hxCQ htoC => by
      by_contra hnot
      obtain ⟨p, hpi, hpx, hpy⟩ := exists_irred_dvd_of_not_coprime hnot hxm.ne_zero
      obtain ⟨s1, t1, hst⟩ := hxCQ.of_mul_right_left
      exact hpi.not_isUnit (isUnit_of_dvd_one (by
        rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hpx s1) (dvd_mul_of_dvd_right (htoC p hpi hpx hpy) t1)))
  have hdB0 : B0 ∣ A'0 := ⟨g0, by rw [mul_comm]; exact heq0⟩
  have hdB1 : B1 ∣ A'1 := ⟨g1, by rw [mul_comm]; exact heq1⟩
  have hdB2 : B2 ∣ A'2 := ⟨g2, by rw [mul_comm]; exact heq2⟩
  have hdB3 : B3 ∣ A'3 := ⟨g3, by rw [mul_comm]; exact heq3⟩
  have hc12 := hBpair hB0m hB1m hbc0 fun p hpi hx hy =>
    lcm4_pair_dvd_C hD'm hCbig_m hpi hA'0m hA'1m hA'2m hA'3m hD'def.symm hDC' (hx.trans hdB0) (hy.trans hdB1)
  have hc13 := hBpair hB0m hB2m hbc0 fun p hpi hx hy =>
    lcm4_pair_dvd_C hD'm hCbig_m hpi hA'0m hA'2m hA'1m hA'3m
      ((lcm4_swap23 hA'0m.ne_zero hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero).trans hD'def.symm)
      (by rw [hDC']; ring) (hx.trans hdB0) (hy.trans hdB2)
  have hc14 := hBpair hB0m hB3m hbc0 fun p hpi hx hy =>
    lcm4_pair_dvd_C hD'm hCbig_m hpi hA'0m hA'3m hA'2m hA'1m
      ((lcm4_swap24 hA'0m.ne_zero hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero).trans hD'def.symm)
      (by rw [hDC']; ring) (hx.trans hdB0) (hy.trans hdB3)
  have hc23 := hBpair hB1m hB2m hbc1 fun p hpi hx hy =>
    lcm4_pair_dvd_C hD'm hCbig_m hpi hA'1m hA'2m hA'0m hA'3m
      ((lcm4_rot12 hA'0m.ne_zero hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero).trans hD'def.symm)
      (by rw [hDC']; ring) (hx.trans hdB1) (hy.trans hdB2)
  have hc24 := hBpair hB1m hB3m hbc1 fun p hpi hx hy =>
    lcm4_pair_dvd_C hD'm hCbig_m hpi hA'1m hA'3m hA'0m hA'2m (by
      obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all hA'0m.ne_zero hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero
      obtain ⟨e1, e2, e3, e4⟩ := dvd_lcm4_all hA'1m.ne_zero hA'3m.ne_zero hA'0m.ne_zero hA'2m.ne_zero
      exact (lcm4_eq_of_dvd hA'1m.ne_zero hA'3m.ne_zero hA'0m.ne_zero hA'2m.ne_zero
        hA'0m.ne_zero hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero d2 d4 d1 d3 e3 e1 e4 e2).trans hD'def.symm)
      (by rw [hDC']; ring) (hx.trans hdB1) (hy.trans hdB3)
  have hc34 := hBpair hB2m hB3m hbc2 fun p hpi hx hy =>
    lcm4_pair_dvd_C hD'm hCbig_m hpi hA'2m hA'3m hA'0m hA'1m
      ((lcm4_rot34 hA'0m.ne_zero hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero).trans hD'def.symm)
      (by rw [hDC']; ring) (hx.trans hdB2) (hy.trans hdB3)
  have hBc : ∀ {Bx : F[X]}, Bx.Monic → IsCoprime Bx (Cbig * Q) → IsCoprime Bx (g0 * g1 * g2 * g3) :=
    fun hBm hBCQ => by
      have hc_g : ∀ {gp : F[X]}, gp.Monic → AsymmetricRough.factorSet gp ⊆ AsymmetricRough.factorSet (Cbig * Q) → IsCoprime _ gp :=
        fun hgm hsub => isCoprime_of_disjoint_factorSet hBm.ne_zero hgm.ne_zero
          (Finset.disjoint_of_subset_right hsub (disjoint_factorSet_of_isCoprime hBm.ne_zero (hCbig_m.mul hQm).ne_zero hBCQ))
      exact (((hc_g hg0m hfs0).mul_right (hc_g hg1m hfs1)).mul_right
        (hc_g hg2m hfs2)).mul_right (hc_g hg3m hfs3)
  have hlcm_eq := lcm4_smooth_coprime_eq hg0m hg1m hg2m hg3m hB0m hB1m hB2m hB3m
    hc12 hc13 hc14 hc23 hc24 hc34 (hBc hB0m hbc0) (hBc hB1m hbc1) (hBc hB2m hbc2) (hBc hB3m hbc3)
  have hD_fac : D' = (B0 * B1 * B2 * B3) * lcm4 g0 g1 g2 g3 := by
    rw [hD'def, heq0, heq1, heq2, heq3, hlcm_eq]; ring
  have hBm : (B0 * B1 * B2 * B3).Monic := ((hB0m.mul hB1m).mul hB2m).mul hB3m
  have hGm : (lcm4 g0 g1 g2 g3).Monic := lcm4_monic hg0m.ne_zero hg1m.ne_zero hg2m.ne_zero hg3m.ne_zero
  have hD_prod : lcm4 g0 g1 g2 g3 * Cbig = g0 * g1 * g2 * g3 :=
    mul_left_cancel₀ hBm.ne_zero (by
      calc (B0 * B1 * B2 * B3) * (lcm4 g0 g1 g2 g3 * Cbig)
          = D' * Cbig := by rw [hD_fac]; ring
        _ = A'0 * A'1 * A'2 * A'3 := hDC'
        _ = (B0 * B1 * B2 * B3) * (g0 * g1 * g2 * g3) := by rw [heq0, heq1, heq2, heq3]; ring)
  have hCg_eq : (g0 * g1 * g2 * g3) / lcm4 g0 g1 g2 g3 = Cbig :=
    mul_left_cancel₀ hGm.ne_zero (by rw [EuclideanDomain.mul_div_cancel' hGm.ne_zero ⟨Cbig, hD_prod.symm⟩, hD_prod])
  have hrad := radC_degree_ineqs hg0m hg1m hg2m hg3m
  dsimp only at hrad; rw [hCg_eq] at hrad
  obtain ⟨_, h2R, hR1, hR2, hR3, hR4, hC1, hC2, hC3, hC4⟩ := hrad
  rw [hCbig_d] at hC1 hC2 hC3 hC4
  have hGdeg : (lcm4 g0 g1 g2 g3).natDegree = (g0.natDegree + g1.natDegree + g2.natDegree + g3.natDegree) - g := by
    have hd := congrArg natDegree hD_prod
    rw [hGm.natDegree_mul hCbig_m, hCbig_d,
      ((hg0m.mul hg1m).mul hg2m).natDegree_mul hg3m,
      (hg0m.mul hg1m).natDegree_mul hg2m, hg0m.natDegree_mul hg1m] at hd
    omega
  have hF0_dvd_G : F0 ∣ lcm4 g0 g1 g2 g3 := (hR0def ▸ hF0R).trans
    (polyRad_dvd_of_dvd hCbig_m.ne_zero hGm.ne_zero fun p hpi hpC => by
      have hp4 : p ∣ g0 * g1 * g2 * g3 := hpC.trans ⟨lcm4 g0 g1 g2 g3, hD_prod.symm.trans (mul_comm _ _)⟩
      obtain ⟨e1, e2, e3, e4⟩ := dvd_lcm4_all hg0m.ne_zero hg1m.ne_zero hg2m.ne_zero hg3m.ne_zero
      rcases hpi.prime.dvd_mul.mp hp4 with h123 | h4d
      · rcases hpi.prime.dvd_mul.mp h123 with h12d | h3d
        · rcases hpi.prime.dvd_mul.mp h12d with h1d | h2d
          · exact h1d.trans e1
          · exact h2d.trans e2
        · exact h3d.trans e3
      · exact h4d.trans e4)
  have hG_dvd_D' : lcm4 g0 g1 g2 g3 ∣ D' := ⟨B0 * B1 * B2 * B3, by rw [hD_fac, mul_comm]⟩
  have hd0 : g0 ∣ A0 := dvd_trans ⟨B0, heq0⟩ ⟨U0, by rw [hA0s, mul_comm]⟩
  have hd1 : g1 ∣ A1 := dvd_trans ⟨B1, heq1⟩ ⟨U1, by rw [hA1s, mul_comm]⟩
  have hd2 : g2 ∣ A2 := dvd_trans ⟨B2, heq2⟩ ⟨U2, by rw [hA2s, mul_comm]⟩
  have hd3 : g3 ∣ A3 := dvd_trans ⟨B3, heq3⟩ ⟨U3, by rw [hA3s, mul_comm]⟩
  refine ⟨hR0m, rfl, hR0sq, (mem_monicDivisors_iff hR0m.ne_zero).mpr ⟨hF0m, hF0R⟩, rfl, hF0sq,
    fun ν => by fin_cases ν <;> first | exact ⟨hU0m, rfl, hU0sq⟩ | exact ⟨hU1m, rfl, hU1sq⟩ | exact ⟨hU2m, rfl, hU2sq⟩ | exact ⟨hU3m, rfl, hU3sq⟩,
    fun ν μ hne => by
      fin_cases ν <;> fin_cases μ <;> first
        | exact absurd rfl hne
        | exact (isCoprime_of_dvd_coprime h12.symm ⟨_, hA1s⟩).symm
        | exact (isCoprime_of_dvd_coprime h13.symm ⟨_, hA2s⟩).symm
        | exact (isCoprime_of_dvd_coprime h14.symm ⟨_, hA3s⟩).symm
        | exact (isCoprime_of_dvd_coprime h21.symm ⟨_, hA0s⟩).symm
        | exact (isCoprime_of_dvd_coprime h23.symm ⟨_, hA2s⟩).symm
        | exact (isCoprime_of_dvd_coprime h24.symm ⟨_, hA3s⟩).symm
        | exact (isCoprime_of_dvd_coprime h31.symm ⟨_, hA0s⟩).symm
        | exact (isCoprime_of_dvd_coprime h32.symm ⟨_, hA1s⟩).symm
        | exact (isCoprime_of_dvd_coprime h34.symm ⟨_, hA3s⟩).symm
        | exact (isCoprime_of_dvd_coprime h41.symm ⟨_, hA0s⟩).symm
        | exact (isCoprime_of_dvd_coprime h42.symm ⟨_, hA1s⟩).symm
        | exact (isCoprime_of_dvd_coprime h43.symm ⟨_, hA2s⟩).symm,
    fun ν => by fin_cases ν <;> first
      | exact ⟨hg0m, rfl, hfs_eq ▸ hfs0⟩ | exact ⟨hg1m, rfl, hfs_eq ▸ hfs1⟩
      | exact ⟨hg2m, rfl, hfs_eq ▸ hfs2⟩ | exact ⟨hg3m, rfl, hfs_eq ▸ hfs3⟩,
    fun ν μ hne => by
      fin_cases ν <;> fin_cases μ <;> first
        | exact absurd rfl hne
        | exact (isCoprime_of_dvd_coprime h12.symm hd1).symm
        | exact (isCoprime_of_dvd_coprime h13.symm hd2).symm
        | exact (isCoprime_of_dvd_coprime h14.symm hd3).symm
        | exact (isCoprime_of_dvd_coprime h21.symm hd0).symm
        | exact (isCoprime_of_dvd_coprime h23.symm hd2).symm
        | exact (isCoprime_of_dvd_coprime h24.symm hd3).symm
        | exact (isCoprime_of_dvd_coprime h31.symm hd0).symm
        | exact (isCoprime_of_dvd_coprime h32.symm hd1).symm
        | exact (isCoprime_of_dvd_coprime h34.symm hd3).symm
        | exact (isCoprime_of_dvd_coprime h41.symm hd0).symm
        | exact (isCoprime_of_dvd_coprime h42.symm hd1).symm
        | exact (isCoprime_of_dvd_coprime h43.symm hd2).symm,
    hGdeg, by change polyRad ((g0 * g1 * g2 * g3) / lcm4 g0 g1 g2 g3) = R0; rw [hCg_eq, hR0def],
    by change IsCoprime (U0 * U1 * U2 * U3) ((g0 * g1 * g2 * g3) / lcm4 g0 g1 g2 g3); rw [hCg_eq]; exact hUC,
    fun h => hQndvd (h.trans hG_dvd_D'), hF0_dvd_G,
    by rw [hR0def]; exact h2R,
    fun ν => by fin_cases ν <;> rw [hR0def] <;> first
      | exact hR1.trans_eq (by change _ = _ - g0.natDegree; omega)
      | exact hR2.trans_eq (by change _ = _ - g1.natDegree; omega)
      | exact hR3.trans_eq (by change _ = _ - g2.natDegree; omega)
      | exact hR4.trans_eq (by change _ = _ - g3.natDegree; omega),
    fun ν => by fin_cases ν <;> first
      | exact hC1.trans_eq (by change _ = _ - g0.natDegree; omega)
      | exact hC2.trans_eq (by change _ = _ - g1.natDegree; omega)
      | exact hC3.trans_eq (by change _ = _ - g2.natDegree; omega)
      | exact hC4.trans_eq (by change _ = _ - g3.natDegree; omega),
    hC1.trans (by omega)⟩

end StrongDiffUnconditional

end
end OddTwin.Char3Prop26Final


end
