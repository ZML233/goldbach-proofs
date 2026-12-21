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

theorem strong_diff_low_ndvd_bound [Fintype F]
    {a H B τ j i g e ℓ : ℕ}
    (hH : 0 < H) (hHa : H ≤ a) (_hτ0 : 0 < τ) (hτa : τ ≤ a) (hτ2H : τ ≤ 2 * H)
    (hBτ : B + τ ≤ 2 * (a + H))
    (hj : j < τ) (hgi : g + i < τ)
    (hℓ_hi : ℓ ≤ a + H + i)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (α : M F a → ℂ)
    {B_α Cdiv Csm Cρ Cr0 ε₁ : ℝ}
    (hBα : 0 ≤ B_α) (hCdiv : 1 ≤ Cdiv) (hCsm : 1 ≤ Csm) (hCρ : 0 < Cρ) (hCr0 : 0 < Cr0) (hε₁ : 0 ≤ ε₁)
    (hα : ∀ A : M F a, ‖α A‖ ≤ B_α)
    (hdiv : ∀ f : F[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (f.natDegree : ℝ)))
    (hsm : ∀ (a' : ℕ) (M : F[X]) (s : ℕ), M ≠ 0 → s ≤ a' → M.natDegree ≤ 4 * a' →
      ((smoothCount (F := F) M s : ℕ) : ℝ) ≤ Csm * (Fintype.card F : ℝ) ^ (ε₁ * (a' : ℝ)))
    (hρ : (reflRho a)⁻¹ ^ i ≤ Cρ * (Fintype.card F : ℝ) ^ (ε₁ * (a : ℝ)))
    (hr0 : ∀ f : F[X], f ≠ 0 → f.natDegree ≤ a →
      (reflR0 a) ^ (AsymmetricRough.factorSet f).card ≤ Cr0 * (Fintype.card F : ℝ) ^ (ε₁ * (a : ℝ))) :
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
                  ∑ Q ∈ (Finset.univ : Finset (M F ℓ)).filter
                      (fun Q => ¬ Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
                    ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ X / E),
                      (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
          else 0‖ ≤
      2 * Cdiv * Csm ^ 4 * Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
        ((a + 1 : ℕ) : ℝ) ^ 10 *
        q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by
  classical
  dsimp only
  let q : ℝ := Fintype.card F
  have hq0 : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hi_le_a : i ≤ a := by omega
  have hℓ_le_3a : ℓ ≤ 3 * a := by omega
  let A_g := (Finset.univ : Finset (M F a × M F a × M F a × M F a)).filter
    (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = 4 * a - g)
  let R_all := (Finset.univ : Finset (V F H × V F H × V F H × V F H)).filter
    (fun r => r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0)
  -- Move `∑ Q : M F ℓ` to the outside and apply the triangle inequality over `Q`.
  let InnerQ (Q : M F ℓ) : ℂ :=
    ∑ A ∈ A_g,
      let D := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
      (smoothCount (F := F) D i : ℂ) *
      ∑ r ∈ R_all,
        let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
          r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
        if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
            X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
          refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
          ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter
              (fun E => E.natDegree = e ∧ ¬ Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
            (moebius F E : ℂ) *
              (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ X / E),
                  (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
        else 0
  have hswapQ :
      (∑ A ∈ A_g, (smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
        ∑ r ∈ R_all,
          if reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ≠ 0 ∧
              reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F ((4 * a - g) + H - a - j) ∧
              reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∉ V F ((4 * a - g) + H - a - (j + 1)) then
            refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
            ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
                (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val))).filter (fun E => E.natDegree = e),
              (moebius F E : ℂ) *
                (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                  ∑ Q ∈ (Finset.univ : Finset (M F ℓ)).filter
                      (fun Q => ¬ Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
                    ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / E),
                      (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
          else 0) =
      ∑ Q : M F ℓ, InnerQ Q := by
    dsimp only [InnerQ]
    trans ∑ A ∈ A_g, ∑ Q : M F ℓ,
        (smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
        ∑ r ∈ R_all,
          if reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ≠ 0 ∧
              reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F ((4 * a - g) + H - a - j) ∧
              reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∉ V F ((4 * a - g) + H - a - (j + 1)) then
            refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
            ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
                (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val))).filter
                  (fun E => E.natDegree = e ∧ ¬ Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
              (moebius F E : ℂ) *
                (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                  ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / E),
                    (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
          else 0
    · refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs with hc
      · rw [← Finset.mul_sum]; congr 1
        simp_rw [Finset.sum_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun E _ => ?_
        by_cases he : E.natDegree = e
        · simp only [he, true_and, ite_true]
          refine Finset.sum_congr rfl fun Q _ => by
            by_cases hQ : Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E
            · simp [hQ]
            · simp [hQ, Finset.mul_sum]
        · simp [he]
      · simp
    · exact Finset.sum_comm
  -- Bound each `‖InnerQ Q‖` by grouping over `(v₀, f₀, u, s, R, F₀, U, gpoly)`!
  have hInnerQ_le : ∀ Q : M F ℓ,
      ‖InnerQ Q‖ ≤
        2 * Cdiv * Csm ^ 4 * Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
          ((a + 1 : ℕ) : ℝ) ^ 10 *
          q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (i : ℤ) * q ^ (-(ℓ : ℤ)) * q ^ (-(τ : ℤ)) := fun Q => by
    -- Partition by `(v₀, f₀, u, s)` where `v₀ ≤ g < τ ≤ a`, `f₀ ≤ v₀ ≤ a`, `u ν < H ≤ a`, `s ν ≤ a - u ν`.
    let validG (v₀ f₀ : ℕ) (u s : Fin 4 → ℕ) (R : F[X]) (F₀ : F[X]) (U gpoly : Fin 4 → F[X]) : Prop :=
      R.Monic ∧ R.natDegree = v₀ ∧ Squarefree R ∧
      F₀ ∈ monicDivisors R ∧ F₀.natDegree = f₀ ∧ Squarefree F₀ ∧
      (∀ ν, (U ν).Monic ∧ (U ν).natDegree = u ν ∧ Squarefree (U ν)) ∧
      (∀ ν μ, ν ≠ μ → IsCoprime (U ν) (U μ)) ∧
      (∀ ν, (gpoly ν).Monic ∧ (gpoly ν).natDegree = s ν ∧
        AsymmetricRough.factorSet (gpoly ν) ⊆ AsymmetricRough.factorSet (R * Q.val)) ∧
      (∀ ν μ, ν ≠ μ → IsCoprime (U ν) (gpoly μ)) ∧
      let G_lcm := lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3)
      let C := (gpoly 0 * gpoly 1 * gpoly 2 * gpoly 3) / G_lcm
      G_lcm.natDegree = (s 0 + s 1 + s 2 + s 3) - g ∧
      polyRad C = R ∧
      IsCoprime (U 0 * U 1 * U 2 * U 3) C ∧
      ¬ Q.val ∣ G_lcm ∧
      F₀ ∣ G_lcm ∧
      2 * v₀ ≤ s 0 + s 1 + s 2 + s 3 ∧
      (∀ ν : Fin 4, v₀ ≤ (s 0 + s 1 + s 2 + s 3) - s ν) ∧
      (∀ ν : Fin 4, g ≤ (s 0 + s 1 + s 2 + s 3) - s ν) ∧
      g ≤ s 0 + s 1 + s 2 + s 3
    let U_other (U : Fin 4 → F[X]) (ν : Fin 4) : F[X] :=
      ∏ μ ∈ (Finset.univ : Finset (Fin 4)).filter (· ≠ ν), U μ
    let sliceSum (u s : Fin 4 → ℕ) (F₀ : F[X]) (U gpoly : Fin 4 → F[X]) : ℂ :=
      let uStar := u 0 + u 1 + u 2 + u 3
      let dD' := 4 * a - g - uStar
      let U_all := U 0 * U 1 * U 2 * U 3
      let G_lcm := lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3)
      let AllB4 :=
        ((Finset.univ : Finset (M F (a - u 0 - s 0))).filter (fun B => IsCoprime B.val (U_other U 0 * G_lcm * Q.val))) ×ˢ
        (((Finset.univ : Finset (M F (a - u 1 - s 1))).filter (fun B => IsCoprime B.val (U_other U 1 * G_lcm * Q.val))) ×ˢ
         (((Finset.univ : Finset (M F (a - u 2 - s 2))).filter (fun B => IsCoprime B.val (U_other U 2 * G_lcm * Q.val))) ×ˢ
          ((Finset.univ : Finset (M F (a - u 3 - s 3))).filter (fun B => IsCoprime B.val (U_other U 3 * G_lcm * Q.val)))))
      let GoodB4 := AllB4.filter fun B =>
        IsCoprime B.1.val B.2.1.val ∧ IsCoprime B.1.val B.2.2.1.val ∧ IsCoprime B.1.val B.2.2.2.val ∧
        IsCoprime B.2.1.val B.2.2.1.val ∧ IsCoprime B.2.1.val B.2.2.2.val ∧ IsCoprime B.2.2.1.val B.2.2.2.val
      let GoodR4 := (Finset.univ : Finset (V F (H - u 0) × V F (H - u 1) × V F (H - u 2) × V F (H - u 3))).filter fun r =>
        r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0
      (moebius F (F₀ * U_all) : ℂ) *
      ∑ B ∈ GoodB4,
        (smoothCount (F := F) (U_all * G_lcm * B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) i : ℂ) *
        ∑ r ∈ GoodR4,
          let X' := reducedNum (gpoly 0 * B.1.val) (gpoly 1 * B.2.1.val) (gpoly 2 * B.2.2.1.val) (gpoly 3 * B.2.2.2.val)
            r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
          if hU : (∀ ν, (U ν).Monic ∧ (U ν).natDegree = u ν) ∧ (∀ ν, (gpoly ν).Monic ∧ (gpoly ν).natDegree = s ν) ∧
              (∀ ν, u ν < H) ∧ (∀ ν, s ν ≤ a - u ν) then
            let mkA (ν : Fin 4) (Bv : F[X]) (hBm : Bv.Monic) (hBd : Bv.natDegree = a - u ν - s ν) : M F a :=
              ⟨U ν * gpoly ν * Bv, ((hU.1 ν).1.mul (hU.2.1 ν).1).mul hBm, by
                rw [((hU.1 ν).1.mul (hU.2.1 ν).1).natDegree_mul hBm, (hU.1 ν).1.natDegree_mul (hU.2.1 ν).1,
                  (hU.1 ν).2, (hU.2.1 ν).2, hBd]; have := hU.2.2.1 ν; have := hU.2.2.2 ν; omega⟩
            let mkR (ν : Fin 4) (rv : V F (H - u ν)) : V F H :=
              ⟨U ν * rv.val, Polynomial.mem_degreeLT.mpr (by
                by_cases hz : rv.val = 0
                · simp [hz]
                · have hlt : rv.val.natDegree < H - u ν := by
                    have := Polynomial.mem_degreeLT.mp rv.2; rwa [degree_eq_natDegree hz, Nat.cast_lt] at this
                  rw [degree_eq_natDegree (mul_ne_zero (hU.1 ν).1.ne_zero hz), natDegree_mul (hU.1 ν).1.ne_zero hz,
                    (hU.1 ν).2, Nat.cast_lt]; have := hU.2.2.1 ν; omega)⟩
            if X' ∈ V F (dD' + H - a - j) ∧ X' ∉ V F (dD' + H - a - (j + 1)) ∧ F₀ ∣ X' then
              refl4Coeff ψ α
                (mkA 0 B.1.val B.1.2.1 B.1.2.2, mkR 0 r.1)
                (mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2, mkR 1 r.2.1)
                (mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2, mkR 2 r.2.2.1)
                (mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2, mkR 3 r.2.2.2) *
              (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ X' / F₀),
                  (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
            else 0
          else 0
    -- Each valid slice with `j + 1 ≤ dD' + H - a` is bounded by `2 * q_ndvd_fixed_g_bound`!
    have hslice_le : ∀ (v₀ f₀ : ℕ) (u s : Fin 4 → ℕ) (R F₀ : F[X]) (U gpoly : Fin 4 → F[X]),
        v₀ ≤ g → f₀ ≤ v₀ → (∀ ν, u ν < H) → (∀ ν, s ν ≤ a - u ν) →
        validG v₀ f₀ u s R F₀ U gpoly →
        ‖sliceSum u s F₀ U gpoly‖ ≤
          2 * Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
            q ^ (13 * ε₁ * (a : ℝ) + 2 * ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) *
            q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀ : ℤ) - (ℓ : ℤ) - ((u 0 + u 1 + u 2 + u 3 : ℕ) : ℤ) - (τ : ℤ)) := by
      intro v₀ f₀ u s R F₀ U gpoly hv₀g hf₀v hu_lt hs_le hval
      obtain ⟨hRm, hRd, _, hF₀R, hF₀d, _, hUp, hUcop, hgp, _, hGdeg, _, _, hQndvd, hF₀G, h2v, hvS, hgS, hgS0⟩ := hval
      have hF₀m : F₀.Monic := ((mem_monicDivisors_iff hRm.ne_zero).mp hF₀R).1
      set uStar := u 0 + u 1 + u 2 + u 3
      set dD' := 4 * a - g - uStar
      by_cases hdD : j + 1 ≤ dD' + H - a
      · have hU_cond : (∀ ν, (U ν).Monic ∧ (U ν).natDegree = u ν) ∧ (∀ ν, (gpoly ν).Monic ∧ (gpoly ν).natDegree = s ν) ∧
            (∀ ν, u ν < H) ∧ (∀ ν, s ν ≤ a - u ν) :=
          ⟨fun ν => ⟨(hUp ν).1, (hUp ν).2.1⟩, fun ν => ⟨(hgp ν).1, (hgp ν).2.1⟩, hu_lt, hs_le⟩
        have hsub_eq : ∀ (X' : F[X]) (z : ℂ),
            (if X' ∈ V F (dD' + H - a - j) ∧ X' ∉ V F (dD' + H - a - (j + 1)) ∧ F₀ ∣ X' then z else 0) =
            (if X' ∈ V F (dD' + H - a - j) ∧ F₀ ∣ X' then z else 0) -
            (if X' ∈ V F (dD' + H - a - (j + 1)) ∧ F₀ ∣ X' then z else 0) := fun X' z => by
          have hsubV : X' ∈ V F (dD' + H - a - (j + 1)) → X' ∈ V F (dD' + H - a - j) := fun h =>
            Polynomial.mem_degreeLT.mpr (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp h)
              (WithBot.coe_le_coe.mpr (Nat.sub_le_sub_left (Nat.le_succ j) _)))
          by_cases h1 : X' ∈ V F (dD' + H - a - j)
          · by_cases h2 : X' ∈ V F (dD' + H - a - (j + 1))
            · by_cases h3 : F₀ ∣ X' <;> simp [h1, h2, h3]
            · by_cases h3 : F₀ ∣ X' <;> simp [h1, h2, h3]
          · have h2 : X' ∉ V F (dD' + H - a - (j + 1)) := fun h => h1 (hsubV h)
            simp [h1, h2]
        have hbdJ := fun (J : ℕ) (hJj : J ≤ j + 1) =>
          q_ndvd_fixed_g_bound (F := F) (a := a) (H := H) (τ := τ) (j := j) (i := i) (g := g)
            (v₀ := v₀) (f₀ := f₀) (ℓ := ℓ) (J := J)
            hHa hτa hτ2H hj hi_le_a (hv₀g.trans le_rfl) hℓ_hi hJj u s hu_lt hs_le
            (by omega) h2v hvS hgS hgS0 hψ α hF₀m hF₀d Q.2.1 Q.2.2 U gpoly
            (fun ν => (hUp ν).1) (fun ν => (hUp ν).2.1) (fun ν => (hgp ν).1) (fun ν => (hgp ν).2.1)
            hGdeg hQndvd hF₀G hUcop hBα hCdiv hCρ hCr0 hε₁ hα hdiv hρ hr0
        have hsplit_s : ‖sliceSum u s F₀ U gpoly‖ ≤
            Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
              q ^ (13 * ε₁ * (a : ℝ) + 2 * ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) *
              q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀ : ℤ) - (ℓ : ℤ) - ((u 0 + u 1 + u 2 + u 3 : ℕ) : ℤ) - (τ : ℤ)) +
            Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
              q ^ (13 * ε₁ * (a : ℝ) + 2 * ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) *
              q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀ : ℤ) - (ℓ : ℤ) - ((u 0 + u 1 + u 2 + u 3 : ℕ) : ℤ) - (τ : ℤ)) := by
          dsimp only [sliceSum]
          rw [norm_mul]
          calc ‖(moebius F (F₀ * (U 0 * U 1 * U 2 * U 3)) : ℂ)‖ * ‖_‖
              ≤ 1 * ‖_‖ := mul_le_mul_of_nonneg_right (norm_moebius_le_one _) (norm_nonneg _)
            _ = ‖_‖ := one_mul _
            _ ≤ _ + _ := by
                have hrew_br : ∀ B ∈ ((((Finset.univ : Finset (M F (a - u 0 - s 0))).filter (fun B => IsCoprime B.val (U_other U 0 * lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3) * Q.val))) ×ˢ
                  (((Finset.univ : Finset (M F (a - u 1 - s 1))).filter (fun B => IsCoprime B.val (U_other U 1 * lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3) * Q.val))) ×ˢ
                   (((Finset.univ : Finset (M F (a - u 2 - s 2))).filter (fun B => IsCoprime B.val (U_other U 2 * lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3) * Q.val))) ×ˢ
                    ((Finset.univ : Finset (M F (a - u 3 - s 3))).filter (fun B => IsCoprime B.val (U_other U 3 * lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3) * Q.val)))))).filter
                    (fun B => IsCoprime B.1.val B.2.1.val ∧ IsCoprime B.1.val B.2.2.1.val ∧ IsCoprime B.1.val B.2.2.2.val ∧
                      IsCoprime B.2.1.val B.2.2.1.val ∧ IsCoprime B.2.1.val B.2.2.2.val ∧ IsCoprime B.2.2.1.val B.2.2.2.val)),
                    ∀ r ∈ (Finset.univ : Finset (V F (H - u 0) × V F (H - u 1) × V F (H - u 2) × V F (H - u 3))).filter
                      (fun r => r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0),
                    (if hU : (∀ ν, (U ν).Monic ∧ (U ν).natDegree = u ν) ∧ (∀ ν, (gpoly ν).Monic ∧ (gpoly ν).natDegree = s ν) ∧
                        (∀ ν, u ν < H) ∧ (∀ ν, s ν ≤ a - u ν) then
                      let mkA (ν : Fin 4) (Bv : F[X]) (hBm : Bv.Monic) (hBd : Bv.natDegree = a - u ν - s ν) : M F a :=
                        ⟨U ν * gpoly ν * Bv, ((hU.1 ν).1.mul (hU.2.1 ν).1).mul hBm, by
                          rw [((hU.1 ν).1.mul (hU.2.1 ν).1).natDegree_mul hBm, (hU.1 ν).1.natDegree_mul (hU.2.1 ν).1,
                            (hU.1 ν).2, (hU.2.1 ν).2, hBd]; have := hU.2.2.1 ν; have := hU.2.2.2 ν; omega⟩
                      let mkR (ν : Fin 4) (rv : V F (H - u ν)) : V F H :=
                        ⟨U ν * rv.val, Polynomial.mem_degreeLT.mpr (by
                          by_cases hz : rv.val = 0
                          · simp [hz]
                          · have hlt : rv.val.natDegree < H - u ν := by
                              have := Polynomial.mem_degreeLT.mp rv.2; rwa [degree_eq_natDegree hz, Nat.cast_lt] at this
                            rw [degree_eq_natDegree (mul_ne_zero (hU.1 ν).1.ne_zero hz), natDegree_mul (hU.1 ν).1.ne_zero hz,
                              (hU.1 ν).2, Nat.cast_lt]; have := hU.2.2.1 ν; omega)⟩
                      let X' := reducedNum (gpoly 0 * B.1.val) (gpoly 1 * B.2.1.val) (gpoly 2 * B.2.2.1.val) (gpoly 3 * B.2.2.2.val)
                        r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
                      if X' ∈ V F (dD' + H - a - j) ∧ X' ∉ V F (dD' + H - a - (j + 1)) ∧ F₀ ∣ X' then
                        refl4Coeff ψ α
                          (mkA 0 B.1.val B.1.2.1 B.1.2.2, mkR 0 r.1)
                          (mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2, mkR 1 r.2.1)
                          (mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2, mkR 2 r.2.2.1)
                          (mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2, mkR 3 r.2.2.2) *
                        (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                          ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ X' / F₀),
                            (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
                      else 0
                    else 0) =
                    (let mkA (ν : Fin 4) (Bv : F[X]) (hBm : Bv.Monic) (hBd : Bv.natDegree = a - u ν - s ν) : M F a :=
                        ⟨U ν * gpoly ν * Bv, ((hU_cond.1 ν).1.mul (hU_cond.2.1 ν).1).mul hBm, by
                          rw [((hU_cond.1 ν).1.mul (hU_cond.2.1 ν).1).natDegree_mul hBm, (hU_cond.1 ν).1.natDegree_mul (hU_cond.2.1 ν).1,
                            (hU_cond.1 ν).2, (hU_cond.2.1 ν).2, hBd]; have := hU_cond.2.2.1 ν; have := hU_cond.2.2.2 ν; omega⟩
                     let mkR (ν : Fin 4) (rv : V F (H - u ν)) : V F H :=
                        ⟨U ν * rv.val, Polynomial.mem_degreeLT.mpr (by
                          by_cases hz : rv.val = 0
                          · simp [hz]
                          · have hlt : rv.val.natDegree < H - u ν := by
                              have := Polynomial.mem_degreeLT.mp rv.2; rwa [degree_eq_natDegree hz, Nat.cast_lt] at this
                            rw [degree_eq_natDegree (mul_ne_zero (hU_cond.1 ν).1.ne_zero hz), natDegree_mul (hU_cond.1 ν).1.ne_zero hz,
                              (hU_cond.1 ν).2, Nat.cast_lt]; have := hU_cond.2.2.1 ν; omega)⟩
                     let X' := reducedNum (gpoly 0 * B.1.val) (gpoly 1 * B.2.1.val) (gpoly 2 * B.2.2.1.val) (gpoly 3 * B.2.2.2.val)
                       r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
                     let z := refl4Coeff ψ α
                        (mkA 0 B.1.val B.1.2.1 B.1.2.2, mkR 0 r.1)
                        (mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2, mkR 1 r.2.1)
                        (mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2, mkR 2 r.2.2.1)
                        (mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2, mkR 3 r.2.2.2) *
                      (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                        ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ X' / F₀),
                          (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
                     (if X' ∈ V F (dD' + H - a - j) ∧ F₀ ∣ X' then z else 0) -
                     (if X' ∈ V F (dD' + H - a - (j + 1)) ∧ F₀ ∣ X' then z else 0)) := fun B _ r _ => by
                  rw [dite_eq_left hU_cond, hsub_eq]
                rw [Finset.sum_congr rfl fun B hB => by
                  rw [Finset.sum_congr rfl (hrew_br B hB), Finset.sum_sub_distrib, mul_sub]]
                rw [Finset.sum_sub_distrib]
                exact (norm_sub_le _ _).trans (add_le_add (hbdJ j (by omega)) (hbdJ (j + 1) le_rfl))
        exact hsplit_s.trans_eq (by ring)
      · -- Empty slice: `V (dD' + H - a - j) ⊆ V 0 = {0}` and `0 ∈ V (dD' + H - a - (j + 1))`!
        have hzero : sliceSum u s F₀ U gpoly = 0 := by
          dsimp only [sliceSum]
          have hemp : ∀ X' : F[X], ¬ (X' ∈ V F (dD' + H - a - j) ∧ X' ∉ V F (dD' + H - a - (j + 1))) := fun X' ⟨h1, h2⟩ => by
            have h0 : dD' + H - a - j = 0 := by omega
            rw [h0] at h1
            have hz : X' = 0 := by
              have := Polynomial.mem_degreeLT.mp h1
              simpa [WithBot.coe_zero] using this
            exact h2 (hz ▸ (V F _).zero_mem)
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun B _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => ?_))
          by_cases hU : (∀ ν, (U ν).Monic ∧ (U ν).natDegree = u ν) ∧ (∀ ν, (gpoly ν).Monic ∧ (gpoly ν).natDegree = s ν) ∧
              (∀ ν, u ν < H) ∧ (∀ ν, s ν ≤ a - u ν)
          · exact (dite_eq_left hU).trans (ite_eq_right fun hc => absurd ⟨hc.1, hc.2.1⟩ (hemp _))
          · exact dite_eq_right hU
        rw [hzero, norm_zero]; positivity
    -- Partition `InnerQ Q` into `∑ v₀, ∑ f₀, ∑ u, ∑ s, ∑ R, ∑ F₀, ∑ U, ∑ gpoly, sliceSum` via bijection!
    -- For cleanliness, build the exact finite index set `Slices` of `(v₀, f₀, u, s, R, F₀, U, gpoly)`
    -- and verify the exact sum equality `InnerQ Q = ∑ sl ∈ Slices, sliceSum sl`.
    let Slices_deg (v₀ : Fin (a + 1)) (f₀ : Fin (a + 1)) (u : Fin 4 → Fin (a + 1)) (s : Fin 4 → Fin (a + 1)) : ℂ :=
      if v₀.val ≤ g ∧ f₀.val ≤ v₀.val ∧ f₀.val + (u 0).val + (u 1).val + (u 2).val + (u 3).val = e ∧
          (∀ ν, (u ν).val < H) ∧ (∀ ν, (s ν).val ≤ a - (u ν).val) then
        ∑ R ∈ (Finset.univ : Finset (M F v₀.val)).filter (fun R => Squarefree R.val),
          ∑ F₀ ∈ (monicDivisors R.val).filter (fun F₀ => F₀.natDegree = f₀.val),
            ∑ U ∈ ((Finset.univ : Finset (M F (u 0).val × M F (u 1).val × M F (u 2).val × M F (u 3).val))),
              ∑ gp ∈ ((Finset.univ : Finset (M F (s 0).val × M F (s 1).val × M F (s 2).val × M F (s 3).val)).filter
                  (fun gp =>
                    let Uf : Fin 4 → F[X] := ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val]
                    let gf : Fin 4 → F[X] := ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val]
                    validG v₀.val f₀.val (fun ν => (u ν).val) (fun ν => (s ν).val) R.val F₀ Uf gf)),
                let Uf : Fin 4 → F[X] := ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val]
                let gf : Fin 4 → F[X] := ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val]
                sliceSum (fun ν => (u ν).val) (fun ν => (s ν).val) F₀ Uf gf
      else 0
    have hnorm_Slices : ∀ (v₀ f₀ : Fin (a + 1)) (u s : Fin 4 → Fin (a + 1)),
        ‖Slices_deg v₀ f₀ u s‖ ≤
          2 * Cdiv * Csm ^ 4 * Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
            q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (i : ℤ) * q ^ (-(ℓ : ℤ)) * q ^ (-(τ : ℤ)) := by
      intro v₀ f₀ u s
      dsimp only [Slices_deg]
      split_ifs with hcond
      · obtain ⟨hv₀g, hf₀v, he_eq, hu_lt, hs_le⟩ := hcond
        set uStar := (u 0).val + (u 1).val + (u 2).val + (u 3).val
        -- Do the triangle inequality directly over `R, F₀, U, gp`:
        have hbd_each : ∀ (R : M F v₀.val) (F₀ : F[X])
            (U : M F (u 0).val × M F (u 1).val × M F (u 2).val × M F (u 3).val)
            (gp : M F (s 0).val × M F (s 1).val × M F (s 2).val × M F (s 3).val),
            let Uf : Fin 4 → F[X] := ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val]
            let gf : Fin 4 → F[X] := ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val]
            validG v₀.val f₀.val (fun ν => (u ν).val) (fun ν => (s ν).val) R.val F₀ Uf gf →
            ‖sliceSum (fun ν => (u ν).val) (fun ν => (s ν).val) F₀ Uf gf‖ ≤
            2 * Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
              q ^ (13 * ε₁ * (a : ℝ) + 2 * ε₁ * ((f₀.val + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀.val + ℓ : ℕ) : ℝ)) *
              q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀.val : ℤ) - (ℓ : ℤ) - (uStar : ℤ) - (τ : ℤ)) :=
          fun R F₀ U gp hvg =>
            hslice_le v₀.val f₀.val (fun ν => (u ν).val) (fun ν => (s ν).val) R.val F₀
              ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val]
              hv₀g hf₀v hu_lt hs_le hvg
        have hRQ_card : ∀ (R : M F v₀.val) (sν : ℕ), sν ≤ a →
            (((Finset.univ : Finset (M F sν)).filter
              (fun g => AsymmetricRough.factorSet g.val ⊆ AsymmetricRough.factorSet (R.val * Q.val))).card : ℝ) ≤
            Csm * q ^ (ε₁ * (a : ℝ)) := fun R sν hsν => by
          have hRQ_ne : R.val * Q.val ≠ 0 := (R.2.1.mul Q.2.1).ne_zero
          have hRQ_d : (R.val * Q.val).natDegree ≤ 4 * a := by
            rw [R.2.1.natDegree_mul Q.2.1, R.2.2, Q.2.2]; omega
          have hcard_le : ((Finset.univ : Finset (M F sν)).filter
              (fun g => AsymmetricRough.factorSet g.val ⊆ AsymmetricRough.factorSet (R.val * Q.val))).card ≤
              smoothCount (F := F) (R.val * Q.val) sν :=
            Finset.card_le_card fun g hg => Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, g.2.1, fun p hp =>
                ((AsymmetricRough.mem_factorSet hRQ_ne).mp ((Finset.mem_filter.mp hg).2 hp)).2.2⟩
          exact (Nat.cast_le (α := ℝ).mpr hcard_le).trans (hsm a (R.val * Q.val) sν hRQ_ne hsν hRQ_d)
        calc ‖∑ R ∈ _, ∑ F₀ ∈ _, ∑ U ∈ _, ∑ gp ∈ _, _‖
            ≤ ∑ R ∈ (Finset.univ : Finset (M F v₀.val)).filter (fun R => Squarefree R.val),
              ∑ F₀ ∈ (monicDivisors R.val).filter (fun F₀ => F₀.natDegree = f₀.val),
              ∑ U ∈ (Finset.univ : Finset (M F (u 0).val × M F (u 1).val × M F (u 2).val × M F (u 3).val)),
              ∑ gp ∈ (Finset.univ : Finset (M F (s 0).val × M F (s 1).val × M F (s 2).val × M F (s 3).val)).filter _,
                (2 * Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
                  q ^ (13 * ε₁ * (a : ℝ) + 2 * ε₁ * ((f₀.val + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀.val + ℓ : ℕ) : ℝ)) *
                  q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀.val : ℤ) - (ℓ : ℤ) - (uStar : ℤ) - (τ : ℤ))) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun R _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun F₀ _ =>
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun U _ =>
                    (norm_sum_le _ _).trans (Finset.sum_le_sum fun gp hgp =>
                      hbd_each R F₀ U gp (Finset.mem_filter.mp hgp).2))))
          _ ≤ q ^ v₀.val * (Cdiv * q ^ (ε₁ * (a : ℝ))) * q ^ uStar * (Csm * q ^ (ε₁ * (a : ℝ))) ^ 4 *
              (2 * Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
                q ^ (13 * ε₁ * (a : ℝ) + 2 * ε₁ * ((f₀.val + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀.val + ℓ : ℕ) : ℝ)) *
                q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀.val : ℤ) - (ℓ : ℤ) - (uStar : ℤ) - (τ : ℤ))) := by
              have hgp_le : ∀ (R : M F v₀.val) (F₀ : F[X])
                  (U : M F (u 0).val × M F (u 1).val × M F (u 2).val × M F (u 3).val),
                  (((Finset.univ : Finset (M F (s 0).val × M F (s 1).val × M F (s 2).val × M F (s 3).val)).filter
                    (fun gp => validG v₀.val f₀.val (fun ν => (u ν).val) (fun ν => (s ν).val) R.val F₀
                      ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val])).card : ℝ) ≤
                  (Csm * q ^ (ε₁ * (a : ℝ))) ^ 4 := fun R F₀ U => by
                let Sm (ν : Fin 4) := (Finset.univ : Finset (M F (s ν).val)).filter
                  (fun g => AsymmetricRough.factorSet g.val ⊆ AsymmetricRough.factorSet (R.val * Q.val))
                have hsub : ((Finset.univ : Finset (M F (s 0).val × M F (s 1).val × M F (s 2).val × M F (s 3).val)).filter
                    (fun gp => validG v₀.val f₀.val (fun ν => (u ν).val) (fun ν => (s ν).val) R.val F₀
                      ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val])) ⊆
                    Sm 0 ×ˢ (Sm 1 ×ˢ (Sm 2 ×ˢ Sm 3)) := fun gp hgp => by
                  have h := (Finset.mem_filter.mp hgp).2.2.2.2.2.2.2.2.2.1
                  exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h 0).2.2⟩,
                    Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h 1).2.2⟩,
                      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h 2).2.2⟩,
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h 3).2.2⟩⟩⟩⟩
                have hc : (((Finset.univ : Finset (M F (s 0).val × M F (s 1).val × M F (s 2).val × M F (s 3).val)).filter
                    (fun gp => validG v₀.val f₀.val (fun ν => (u ν).val) (fun ν => (s ν).val) R.val F₀
                      ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val])).card : ℝ) ≤
                    ((Sm 0).card : ℝ) * (((Sm 1).card : ℝ) * (((Sm 2).card : ℝ) * ((Sm 3).card : ℝ))) :=
                  (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)).trans_eq (by
                    simp only [Finset.card_product, Nat.cast_mul])
                have h0 := hRQ_card R (s 0).val (by have := hs_le 0; omega)
                have h1 := hRQ_card R (s 1).val (by have := hs_le 1; omega)
                have h2 := hRQ_card R (s 2).val (by have := hs_le 2; omega)
                have h3 := hRQ_card R (s 3).val (by have := hs_le 3; omega)
                have hM0nn : (0 : ℝ) ≤ Csm * q ^ (ε₁ * (a : ℝ)) := by positivity
                exact hc.trans ((mul_le_mul h0 (mul_le_mul h1 (mul_le_mul h2 h3 (Nat.cast_nonneg _) hM0nn)
                  (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hM0nn)
                  (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hM0nn).trans_eq (by ring))
              have hF0_le : ∀ R : M F v₀.val,
                  (((monicDivisors R.val).filter (fun F₀ => F₀.natDegree = f₀.val)).card : ℝ) ≤
                  Cdiv * q ^ (ε₁ * (a : ℝ)) := fun R =>
                (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans
                  ((hdiv R.val R.2.1.ne_zero).trans (mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le hq1 (by rw [R.2.2]; nlinarith [Nat.cast_le (α := ℝ).mpr (hv₀g.trans (by omega : g ≤ a))]))
                    (by linarith)))
              have hR_le : (((Finset.univ : Finset (M F v₀.val)).filter (fun R => Squarefree R.val)).card : ℝ) ≤ q ^ v₀.val :=
                (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans_eq
                  (by rw [Finset.card_univ, card_M, Nat.cast_pow])
              have hU_eq : ((Finset.univ : Finset (M F (u 0).val × M F (u 1).val × M F (u 2).val × M F (u 3).val)).card : ℝ) = q ^ uStar := by
                dsimp only [uStar, q]
                simp only [Finset.card_univ, Fintype.card_prod, card_M, Nat.cast_pow, ← pow_add]
                congr 1; omega
              simp only [Finset.sum_const, nsmul_eq_mul]
              let K : ℝ := 2 * Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
                q ^ (13 * ε₁ * (a : ℝ) + 2 * ε₁ * ((f₀.val + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀.val + ℓ : ℕ) : ℝ)) *
                q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀.val : ℤ) - (ℓ : ℤ) - (uStar : ℤ) - (τ : ℤ))
              have hKnn : 0 ≤ K := by dsimp only [K]; positivity
              have hM4nn : 0 ≤ (Csm * q ^ (ε₁ * (a : ℝ))) ^ 4 := by positivity
              have hqUnn : 0 ≤ q ^ uStar := pow_nonneg hq0.le uStar
              have hstep_sum :
                  (∑ R ∈ (Finset.univ : Finset (M F v₀.val)).filter (fun R => Squarefree R.val),
                    ∑ F₀ ∈ (monicDivisors R.val).filter (fun F₀ => F₀.natDegree = f₀.val),
                      ∑ U ∈ (Finset.univ : Finset (M F (u 0).val × M F (u 1).val × M F (u 2).val × M F (u 3).val)),
                        (((Finset.univ : Finset (M F (s 0).val × M F (s 1).val × M F (s 2).val × M F (s 3).val)).filter
                          (fun gp => validG v₀.val f₀.val (fun ν => (u ν).val) (fun ν => (s ν).val) R.val F₀
                            ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val])).card : ℝ) * K) ≤
                  q ^ v₀.val * (Cdiv * q ^ (ε₁ * (a : ℝ))) * q ^ uStar * (Csm * q ^ (ε₁ * (a : ℝ))) ^ 4 * K := by
                calc _ ≤ ∑ R ∈ (Finset.univ : Finset (M F v₀.val)).filter (fun R => Squarefree R.val),
                          ∑ _F₀ ∈ (monicDivisors R.val).filter (fun F₀ => F₀.natDegree = f₀.val),
                            (q ^ uStar * (Csm * q ^ (ε₁ * (a : ℝ))) ^ 4 * K) :=
                      Finset.sum_le_sum fun R _ => Finset.sum_le_sum fun F₀ _ =>
                        (Finset.sum_le_sum fun U _ => mul_le_mul_of_nonneg_right (hgp_le R F₀ U) hKnn).trans_eq
                          (by rw [Finset.sum_const, nsmul_eq_mul, hU_eq]; ring)
                  _ = ∑ R ∈ (Finset.univ : Finset (M F v₀.val)).filter (fun R => Squarefree R.val),
                          (((monicDivisors R.val).filter (fun F₀ => F₀.natDegree = f₀.val)).card : ℝ) *
                            (q ^ uStar * (Csm * q ^ (ε₁ * (a : ℝ))) ^ 4 * K) :=
                      Finset.sum_congr rfl fun R _ => by rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ ∑ _R ∈ (Finset.univ : Finset (M F v₀.val)).filter (fun R => Squarefree R.val),
                          (Cdiv * q ^ (ε₁ * (a : ℝ))) * (q ^ uStar * (Csm * q ^ (ε₁ * (a : ℝ))) ^ 4 * K) :=
                      Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_right (hF0_le R)
                        (mul_nonneg (mul_nonneg hqUnn hM4nn) hKnn)
                  _ = (((Finset.univ : Finset (M F v₀.val)).filter (fun R => Squarefree R.val)).card : ℝ) *
                        ((Cdiv * q ^ (ε₁ * (a : ℝ))) * (q ^ uStar * (Csm * q ^ (ε₁ * (a : ℝ))) ^ 4 * K)) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ q ^ v₀.val * (Cdiv * q ^ (ε₁ * (a : ℝ))) * q ^ uStar * (Csm * q ^ (ε₁ * (a : ℝ))) ^ 4 * K :=
                      (mul_le_mul_of_nonneg_right hR_le
                        (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hqUnn hM4nn) hKnn))).trans_eq (by ring)
              exact hstep_sum
          _ ≤ _ := by
              have hz_eq : q ^ v₀.val * q ^ uStar *
                  q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀.val : ℤ) - (ℓ : ℤ) - (uStar : ℤ) - (τ : ℤ)) =
                  q ^ (4 * (a + H)) * q ^ (i : ℤ) * q ^ (-(ℓ : ℤ)) * q ^ (-(τ : ℤ)) := by
                rw [← zpow_natCast q v₀.val, ← zpow_natCast q uStar, ← zpow_natCast q (4 * (a + H))]
                repeat rw [← zpow_add₀ hq0.ne']
                congr 1; push_cast; ring
              have heps_le : q ^ (ε₁ * (a : ℝ)) * (q ^ (ε₁ * (a : ℝ))) ^ 4 *
                  q ^ (13 * ε₁ * (a : ℝ) + 2 * ε₁ * ((f₀.val + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀.val + ℓ : ℕ) : ℝ)) ≤
                  q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) := by
                rw [← Real.rpow_natCast (q ^ (ε₁ * (a : ℝ))) 4, ← Real.rpow_mul hq0.le,
                  ← Real.rpow_add hq0, ← Real.rpow_add hq0]
                refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
                have hR1 : (f₀.val : ℝ) ≤ (a : ℝ) := by exact_mod_cast (hf₀v.trans (hv₀g.trans (by omega : g ≤ a)))
                have hR2 : (ℓ : ℝ) ≤ 3 * (a : ℝ) := by exact_mod_cast hℓ_le_3a
                have hR3 : ((a - H : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.sub_le a H
                have hR4 : (j : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : j ≤ a)
                have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
                push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
              calc _ = 2 * Cdiv * Csm ^ 4 * Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
                    (q ^ (ε₁ * (a : ℝ)) * (q ^ (ε₁ * (a : ℝ))) ^ 4 *
                      q ^ (13 * ε₁ * (a : ℝ) + 2 * ε₁ * ((f₀.val + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀.val + ℓ : ℕ) : ℝ))) *
                    (q ^ v₀.val * q ^ uStar *
                      q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀.val : ℤ) - (ℓ : ℤ) - (uStar : ℤ) - (τ : ℤ))) := by ring
                _ ≤ _ := by
                    rw [hz_eq]
                    have hnn : 0 ≤ 2 * Cdiv * Csm ^ 4 * Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) := by positivity
                    have hz_nn : 0 ≤ q ^ (4 * (a + H)) * q ^ (i : ℤ) * q ^ (-(ℓ : ℤ)) * q ^ (-(τ : ℤ)) := by positivity
                    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heps_le hnn) hz_nn).trans_eq (by ring)
      · rw [norm_zero]; positivity
    -- Connect `InnerQ Q` to `∑ v₀, ∑ f₀, ∑ u, ∑ s, Slices_deg v₀ f₀ u s` by exact canonical bijection!
    have hInner_eq : InnerQ Q =
        ∑ v₀ : Fin (a + 1), ∑ f₀ : Fin (a + 1), ∑ u : Fin 4 → Fin (a + 1), ∑ s : Fin 4 → Fin (a + 1),
          Slices_deg v₀ f₀ u s :=
      ndvd_inner_eq_slices hH hHa hτa hj hgi ψ α Q
    rw [hInner_eq]
    calc ‖∑ v₀ : Fin (a + 1), ∑ f₀ : Fin (a + 1), ∑ u : Fin 4 → Fin (a + 1), ∑ s : Fin 4 → Fin (a + 1),
            Slices_deg v₀ f₀ u s‖
        ≤ ∑ v₀ : Fin (a + 1), ∑ f₀ : Fin (a + 1), ∑ u : Fin 4 → Fin (a + 1), ∑ s : Fin 4 → Fin (a + 1),
            ‖Slices_deg v₀ f₀ u s‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)))
      _ ≤ ∑ _v₀ : Fin (a + 1), ∑ _f₀ : Fin (a + 1), ∑ _u : Fin 4 → Fin (a + 1), ∑ _s : Fin 4 → Fin (a + 1), _ :=
          Finset.sum_le_sum fun v₀ _ => Finset.sum_le_sum fun f₀ _ =>
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun s _ => hnorm_Slices v₀ f₀ u s
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]; ring
  rw [show (∑ A ∈ A_g,
        (smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
        ∑ r ∈ R_all,
          if reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ≠ 0 ∧
              reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F ((4 * a - g) + H - a - j) ∧
              reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∉ V F ((4 * a - g) + H - a - (j + 1)) then
            refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
            ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
                (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val))).filter
                (fun E => E.natDegree = e),
              (moebius F E : ℂ) *
                (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                  ∑ Q ∈ (Finset.univ : Finset (M F ℓ)).filter
                      (fun Q => ¬ Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
                    ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / E),
                      (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
          else 0) = ∑ Q : M F ℓ, InnerQ Q from hswapQ,
    norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  calc (q ^ i)⁻¹ * ‖∑ Q : M F ℓ, InnerQ Q‖
      ≤ (q ^ i)⁻¹ * ∑ Q : M F ℓ, ‖InnerQ Q‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (q ^ i)⁻¹ * ∑ _Q : M F ℓ, _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Q _ => hInnerQ_le Q) (by positivity)
    _ = ((q ^ i)⁻¹ * q ^ i) * (q ^ ℓ * q ^ (-(ℓ : ℤ))) *
        (2 * Cdiv * Csm ^ 4 * Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
          ((a + 1 : ℕ) : ℝ) ^ 10 * q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ))) := by
        rw [Finset.sum_const, Finset.card_univ, card_M, nsmul_eq_mul, Nat.cast_pow, zpow_natCast]; ring
    _ = _ := by
        rw [inv_mul_cancel₀ (pow_ne_zero i hq0.ne'), one_mul,
          ← zpow_natCast q ℓ, ← zpow_add₀ hq0.ne', add_neg_cancel, zpow_zero, one_mul]


end StrongDiffUnconditional
end
end OddTwin.Char3Prop26Final


end
