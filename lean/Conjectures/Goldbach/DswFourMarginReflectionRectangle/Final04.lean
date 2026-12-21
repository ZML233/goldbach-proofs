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

theorem q_dvd_Dprime_sum_bound [Fintype F] {a H g u₁ u₂ u₃ u₄ j ℓ k : ℕ}
    (_hH : 0 < H) (hHa : H ≤ a)
    (hu1 : u₁ ≤ H) (hu2 : u₂ ≤ H) (hu3 : u₃ ≤ H) (hu4 : u₄ ≤ H)
    (hj : j ≤ 2 * H) (hkℓ : k ≤ ℓ)
    (hdD_pos : a - H + j < 4 * a - g - (u₁ + u₂ + u₃ + u₄))
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {Cdiv ε₁ : ℝ} (hCdiv : 1 ≤ Cdiv) (hε₁ : 0 ≤ ε₁)
    (hdiv : ∀ f : F[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (f.natDegree : ℝ))) :
    let uStar := u₁ + u₂ + u₃ + u₄
    let dD := 4 * a - g - uStar
    let S_A := (Finset.univ : Finset (M F (a - u₁) × M F (a - u₂) × M F (a - u₃) × M F (a - u₄))).filter
      (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = dD)
    ((Fintype.card F : ℝ) ^ k / (Fintype.card F : ℝ) ^ ℓ) *
      (∑ A ∈ S_A,
        let D' := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
        ∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ D'),
          ∑ _Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ D'),
            (((Finset.univ : Finset (V F (H - u₁) × V F (H - u₂) × V F (H - u₃) × V F (H - u₄))).filter
              (fun r => G.val ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
                  r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∧
                reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
                  r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F (dD + H - a - j))).card : ℝ)) ≤
      Cdiv ^ 8 * (Fintype.card F : ℝ) ^ (4 * (a + H)) *
        (Fintype.card F : ℝ) ^ (24 * ε₁ * ((a + H : ℕ) : ℝ) + 4 * ε₁ * (ℓ : ℝ)) *
        ((Fintype.card F : ℝ) ^ (-(g : ℤ) - 2 * (uStar : ℤ) - (j : ℤ) - (ℓ : ℤ) +
            ((max (a - H) (k + uStar - 2 * H) : ℕ) : ℤ)) +
          (Fintype.card F : ℝ) ^ (-4 * (H : ℤ) - (uStar : ℤ))) := by
  classical
  dsimp only
  set uStar := u₁ + u₂ + u₃ + u₄
  set dD := 4 * a - g - uStar
  let a1 := a - u₁; let a2 := a - u₂; let a3 := a - u₃; let a4 := a - u₄
  let h1 := H - u₁; let h2 := H - u₂; let h3 := H - u₃; let h4 := H - u₄
  let S_A := (Finset.univ : Finset (M F a1 × M F a2 × M F a3 × M F a4)).filter
    (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = dD)
  let q : ℝ := Fintype.card F
  have hq1 : (1 : ℝ) < q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : 0 < q := by linarith
  have hQ_card : ∀ (D' : F[X]), D' ≠ 0 → D'.natDegree = dD → ∀ (G : F[X]),
      (((Finset.univ : Finset (M F ℓ)).filter (fun Q => G ∣ Q.val ∧ Q.val ∣ D')).card : ℝ) ≤
        Cdiv * q ^ (ε₁ * (dD : ℝ)) := fun D' hDne hDd G => by
    have hsub : ((Finset.univ : Finset (M F ℓ)).filter (fun Q => G ∣ Q.val ∧ Q.val ∣ D')).image Subtype.val ⊆
        monicDivisors D' := fun Qval hQ => by
      obtain ⟨Q, hQm, rfl⟩ := Finset.mem_image.mp hQ
      exact (mem_monicDivisors_iff hDne).mpr ⟨Q.2.1, (Finset.mem_filter.mp hQm).2.2⟩
    have hnat : ((Finset.univ : Finset (M F ℓ)).filter (fun Q => G ∣ Q.val ∧ Q.val ∣ D')).card ≤
        (monicDivisors D').card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact Finset.card_le_card hsub
    exact (by exact_mod_cast hnat : _ ≤ ((monicDivisors D').card : ℝ)).trans
      ((hdiv D' hDne).trans_eq (by rw [hDd]))
  have hQ_card_free : ∀ (G : M F k),
      (((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val)).card : ℝ) ≤ q ^ (ℓ - k) := fun G => by
    have hsub : ((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val)).card ≤
        (Finset.univ : Finset (M F (ℓ - k))).card := by
      refine Finset.card_le_card_of_injOn
        (fun Q => if hd : G.val ∣ Q.val then
          ⟨Q.val / G.val, by
            have hmul := EuclideanDomain.mul_div_cancel' G.2.1.ne_zero hd
            have hqm : (Q.val / G.val).Monic := G.2.1.of_mul_monic_left (hmul.symm ▸ Q.2.1)
            have hdeg := congrArg natDegree hmul
            rw [G.2.1.natDegree_mul hqm, G.2.2, Q.2.2] at hdeg
            exact ⟨hqm, by omega⟩⟩
          else ⟨X ^ (ℓ - k), monic_X_pow _, natDegree_X_pow _⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun Q₁ h1 Q₂ h2 hEq => by
          have d1 := (Finset.mem_filter.mp h1).2
          have d2 := (Finset.mem_filter.mp h2).2
          dsimp only at hEq; rw [dite_eq_left d1, dite_eq_left d2] at hEq
          have hv : Q₁.val / G.val = Q₂.val / G.val := congrArg Subtype.val hEq
          exact Subtype.ext (by
            rw [← EuclideanDomain.mul_div_cancel' G.2.1.ne_zero d1,
                ← EuclideanDomain.mul_div_cancel' G.2.1.ne_zero d2, hv]))
    exact (by exact_mod_cast hsub : _ ≤ (Fintype.card (M F (ℓ - k)) : ℝ)).trans_eq (by rw [card_M, Nat.cast_pow])
  let Z0 (A : M F a1 × M F a2 × M F a3 × M F a4) (G : M F k) : ℝ :=
    let D' := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
    ∑ w : V F k, if
      (qVpart D' A.1.val G.val * w.val) %ₘ (qGpart D' A.1.val G.val) ∈ V F ((qGpart D' A.1.val G.val).natDegree - h1) ∧
      (qVpart D' A.2.1.val G.val * w.val) %ₘ (qGpart D' A.2.1.val G.val) ∈ V F ((qGpart D' A.2.1.val G.val).natDegree - h2) ∧
      (qVpart D' A.2.2.1.val G.val * w.val) %ₘ (qGpart D' A.2.2.1.val G.val) ∈ V F ((qGpart D' A.2.2.1.val G.val).natDegree - h3) ∧
      (qVpart D' A.2.2.2.val G.val * w.val) %ₘ (qGpart D' A.2.2.2.val G.val) ∈ V F ((qGpart D' A.2.2.2.val G.val).natDegree - h4)
    then (1 : ℝ) else 0
  let Z1 (A : M F a1 × M F a2 × M F a3 × M F a4) (G : M F k) : ℝ :=
    let D' := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
    ∑ θ ∈ (Finset.univ : Finset (V F j)).filter (fun θ => θ.val ≠ 0),
      ∑ w : V F k, if
        ((qVpart D' A.1.val G.val * w.val) * qEpart A.1.val (qGpart D' A.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.1.val ∈ V F (a - H) ∧
        ((qVpart D' A.2.1.val G.val * w.val) * qEpart A.2.1.val (qGpart D' A.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.1.val ∈ V F (a - H) ∧
        ((qVpart D' A.2.2.1.val G.val * w.val) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.1.val ∈ V F (a - H) ∧
        ((qVpart D' A.2.2.2.val G.val * w.val) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.2.val ∈ V F (a - H)
      then (1 : ℝ) else 0
  have hθ0_total :
      (q ^ k / q ^ ℓ) *
        (∑ A ∈ S_A, ∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val),
          (((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)).card : ℝ) *
            (q ^ (4 * H - uStar) / q ^ (k + j) * Z0 A G)) ≤
      Cdiv ^ 8 * q ^ (4 * (a + H)) * q ^ (24 * ε₁ * ((a + H : ℕ) : ℝ) + 4 * ε₁ * (ℓ : ℝ)) *
        q ^ (-(g : ℤ) - 2 * (uStar : ℤ) - (j : ℤ) - (ℓ : ℤ) + ((max (a - H) (k + uStar - 2 * H) : ℕ) : ℤ)) := by
    have hA_card := card_A4_with_lcm_deg_eq (F := F) (a₁ := a1) (a₂ := a2) (a₃ := a3) (a₄ := a4) (d := dD)
      (by linarith) hε₁ hdiv
    have hinner : ∀ A ∈ S_A,
        (∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val),
          (((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)).card : ℝ) *
            (q ^ (4 * H - uStar) / q ^ (k + j) * Z0 A G)) ≤
        Cdiv ^ 2 * q ^ (2 * ε₁ * (dD : ℝ)) * (q ^ (4 * H - uStar) / q ^ (k + j)) *
          q ^ (max (a - H) (k + uStar - 2 * H)) := fun A hA => by
      set D' := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
      have hDm : D'.Monic := lcm4_monic A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
      have hDd : D'.natDegree = dD := (Finset.mem_filter.mp hA).2
      obtain ⟨d1D, d2D, d3D, d4D⟩ := dvd_lcm4_all A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
      have hG_cnt : (((Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ D')).card : ℝ) ≤
          Cdiv * q ^ (ε₁ * (dD : ℝ)) := by
        have hsub : ((Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ D')).image Subtype.val ⊆ monicDivisors D' := by
          intro Gv hG; obtain ⟨G, hGm, rfl⟩ := Finset.mem_image.mp hG
          exact (mem_monicDivisors_iff hDm.ne_zero).mpr ⟨G.2.1, (Finset.mem_filter.mp hGm).2⟩
        have hnat : ((Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ D')).card ≤ (monicDivisors D').card := by
          rw [← Finset.card_image_of_injective _ Subtype.val_injective]; exact Finset.card_le_card hsub
        exact (by exact_mod_cast hnat : _ ≤ ((monicDivisors D').card : ℝ)).trans ((hdiv D' hDm.ne_zero).trans_eq (by rw [hDd]))
      have hZ0_le : ∀ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ D'),
          Z0 A G ≤ q ^ (max (a - H) (k + uStar - 2 * H)) := fun G hGF => by
        have hGD : G.val ∣ D' := (Finset.mem_filter.mp hGF).2
        have hp1 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm A.1.2.1 G.2.1 A.1.2.2 d1D hGD
        have hp2 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm A.2.1.2.1 G.2.1 A.2.1.2.2 d2D hGD
        have hp3 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm A.2.2.1.2.1 G.2.1 A.2.2.1.2.2 d3D hGD
        have hp4 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm A.2.2.2.2.1 G.2.1 A.2.2.2.2.2 d4D hGD
        have hlcm := qdvd_lcm4_G_eq A.1.2.1 A.2.1.2.1 A.2.2.1.2.1 A.2.2.2.2.1 G.2.1 hGD
        have hbd := card_four_row_w_zero_le (F := F) hHa hu1 hu2 hu3 hu4 G.2.1 G.2.2
          hp1.1 hp2.1 hp3.1 hp4.1
          (show (qGpart D' A.1.val G.val).natDegree ≤ a - u₁ by
            have := natDegree_le_of_dvd hp1.2.1 A.1.2.1.ne_zero; rwa [A.1.2.2] at this)
          (show (qGpart D' A.2.1.val G.val).natDegree ≤ a - u₂ by
            have := natDegree_le_of_dvd hp2.2.1 A.2.1.2.1.ne_zero; rwa [A.2.1.2.2] at this)
          (show (qGpart D' A.2.2.1.val G.val).natDegree ≤ a - u₃ by
            have := natDegree_le_of_dvd hp3.2.1 A.2.2.1.2.1.ne_zero; rwa [A.2.2.1.2.2] at this)
          (show (qGpart D' A.2.2.2.val G.val).natDegree ≤ a - u₄ by
            have := natDegree_le_of_dvd hp4.2.1 A.2.2.2.2.1.ne_zero; rwa [A.2.2.2.2.2] at this)
          hlcm hp1.2.2.2.1 hp2.2.2.2.1 hp3.2.2.2.1 hp4.2.2.2.1
        dsimp only [Z0]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        dsimp only [q]; exact_mod_cast hbd
      calc _ ≤ ∑ _G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ D'),
              (Cdiv * q ^ (ε₁ * (dD : ℝ))) * (q ^ (4 * H - uStar) / q ^ (k + j) * q ^ (max (a - H) (k + uStar - 2 * H))) :=
            Finset.sum_le_sum fun G hG =>
              mul_le_mul (hQ_card D' hDm.ne_zero hDd G.val)
                (mul_le_mul_of_nonneg_left (hZ0_le G hG) (by positivity))
                (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
                (by positivity)
        _ ≤ (Cdiv * q ^ (ε₁ * (dD : ℝ))) *
              ((Cdiv * q ^ (ε₁ * (dD : ℝ))) * (q ^ (4 * H - uStar) / q ^ (k + j) * q ^ (max (a - H) (k + uStar - 2 * H)))) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hG_cnt (by positivity)
        _ = Cdiv ^ 2 * (q ^ (ε₁ * (dD : ℝ)) * q ^ (ε₁ * (dD : ℝ))) *
              (q ^ (4 * H - uStar) / q ^ (k + j)) * q ^ (max (a - H) (k + uStar - 2 * H)) := by ring
        _ = Cdiv ^ 2 * q ^ (2 * ε₁ * (dD : ℝ)) *
              (q ^ (4 * H - uStar) / q ^ (k + j)) * q ^ (max (a - H) (k + uStar - 2 * H)) := by
            rw [← Real.rpow_add hq0, show ε₁ * (dD : ℝ) + ε₁ * (dD : ℝ) = 2 * ε₁ * (dD : ℝ) by ring]
    calc _ ≤ (q ^ k / q ^ ℓ) * ((S_A.card : ℝ) * (Cdiv ^ 2 * q ^ (2 * ε₁ * (dD : ℝ)) *
              (q ^ (4 * H - uStar) / q ^ (k + j)) * q ^ (max (a - H) (k + uStar - 2 * H)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (Finset.sum_le_sum hinner).trans_eq (by simp)
      _ ≤ (q ^ k / q ^ ℓ) * ((Cdiv ^ 4 * q ^ (4 * ε₁ * (dD : ℝ)) * q ^ dD) *
              (Cdiv ^ 2 * q ^ (2 * ε₁ * (dD : ℝ)) * (q ^ (4 * H - uStar) / q ^ (k + j)) *
                q ^ (max (a - H) (k + uStar - 2 * H)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA_card (by positivity)) (by positivity)
      _ = Cdiv ^ 6 * q ^ (6 * ε₁ * (dD : ℝ)) *
            ((q ^ k / q ^ ℓ) * q ^ dD * (q ^ (4 * H - uStar) / q ^ (k + j)) *
              q ^ (max (a - H) (k + uStar - 2 * H))) := by
            have : q ^ (4 * ε₁ * (dD : ℝ)) * q ^ (2 * ε₁ * (dD : ℝ)) = q ^ (6 * ε₁ * (dD : ℝ)) := by
              rw [← Real.rpow_add hq0]; congr 1; ring
            rw [← this]; ring
      _ ≤ Cdiv ^ 8 * q ^ (4 * (a + H)) * q ^ (24 * ε₁ * ((a + H : ℕ) : ℝ) + 4 * ε₁ * (ℓ : ℝ)) *
            q ^ (-(g : ℤ) - 2 * (uStar : ℤ) - (j : ℤ) - (ℓ : ℤ) + ((max (a - H) (k + uStar - 2 * H) : ℕ) : ℤ)) := by
            have hc68 : Cdiv ^ 6 ≤ Cdiv ^ 8 := pow_le_pow_right₀ hCdiv (by norm_num)
            have heps : q ^ (6 * ε₁ * (dD : ℝ)) ≤ q ^ (24 * ε₁ * ((a + H : ℕ) : ℝ) + 4 * ε₁ * (ℓ : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
              have hdle : (dD : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast (by omega : dD ≤ 4 * a)
              have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
              have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
              have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
              push_cast; nlinarith
            have hmain : (q ^ k / q ^ ℓ) * q ^ dD * (q ^ (4 * H - uStar) / q ^ (k + j)) *
                q ^ (max (a - H) (k + uStar - 2 * H)) =
                q ^ (4 * (a + H)) * q ^ (-(g : ℤ) - 2 * (uStar : ℤ) - (j : ℤ) - (ℓ : ℤ) +
                  ((max (a - H) (k + uStar - 2 * H) : ℕ) : ℤ)) := by
              have hgu : g + uStar ≤ 4 * a := by omega
              have huH : uStar ≤ 4 * H := by omega
              have hdD_z : (dD : ℤ) = 4 * (a : ℤ) - (g : ℤ) - (uStar : ℤ) := by
                change ((4 * a - g - uStar : ℕ) : ℤ) = _; omega
              have h4H_z : ((4 * H - uStar : ℕ) : ℤ) = 4 * (H : ℤ) - (uStar : ℤ) := by omega
              have hz : ∀ n : ℕ, (q ^ n : ℝ) = q ^ (n : ℤ) := fun n => (zpow_natCast q n).symm
              rw [hz k, hz ℓ, hz dD, hz (4 * H - uStar), hz (k + j), hz (max (a - H) (k + uStar - 2 * H)), hz (4 * (a + H))]
              rw [div_eq_mul_inv, div_eq_mul_inv, ← zpow_neg, ← zpow_neg]
              simp only [← zpow_add₀ hq0.ne']
              congr 1; push_cast; rw [hdD_z, h4H_z]; ring
            rw [hmain]
            calc Cdiv ^ 6 * q ^ (6 * ε₁ * (dD : ℝ)) * _
                ≤ Cdiv ^ 8 * q ^ (24 * ε₁ * ((a + H : ℕ) : ℝ) + 4 * ε₁ * (ℓ : ℝ)) * _ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul hc68 heps (by positivity) (by positivity)) (by positivity)
              _ = _ := by ring
  have hθnz_total :
      (q ^ k / q ^ ℓ) *
        (∑ A ∈ S_A, ∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val),
          (((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)).card : ℝ) *
            (q ^ (4 * H - uStar) / q ^ (k + j) * Z1 A G)) ≤
      Cdiv ^ 8 * q ^ (4 * (a + H)) * q ^ (24 * ε₁ * ((a + H : ℕ) : ℝ) + 4 * ε₁ * (ℓ : ℝ)) *
        q ^ (-4 * (H : ℤ) - (uStar : ℤ)) := by
    have hdropQ : ∀ A ∈ S_A, ∀ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val),
        (((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)).card : ℝ) ≤ q ^ (ℓ - k) :=
      fun A _ G _ => by
        have hsub : (Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) ⊆
            (Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val) :=
          fun Q hQ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hQ).2.1⟩
        exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans (hQ_card_free G)
    let Good (G₁ G₂ G₃ G₄ : F[X]) (θ : V F j) : ℝ :=
      (((Finset.univ : Finset (M F (a1 - G₁.natDegree) × V F G₁.natDegree)).filter fun p =>
          (p.2.val * p.1.val + X ^ (a - H) * θ.val) %ₘ (G₁ * p.1.val) ∈ V F (a - H)).card : ℝ) *
      (((Finset.univ : Finset (M F (a2 - G₂.natDegree) × V F G₂.natDegree)).filter fun p =>
          (p.2.val * p.1.val + X ^ (a - H) * θ.val) %ₘ (G₂ * p.1.val) ∈ V F (a - H)).card : ℝ) *
      (((Finset.univ : Finset (M F (a3 - G₃.natDegree) × V F G₃.natDegree)).filter fun p =>
          (p.2.val * p.1.val + X ^ (a - H) * θ.val) %ₘ (G₃ * p.1.val) ∈ V F (a - H)).card : ℝ) *
      (((Finset.univ : Finset (M F (a4 - G₄.natDegree) × V F G₄.natDegree)).filter fun p =>
          (p.2.val * p.1.val + X ^ (a - H) * θ.val) %ₘ (G₄ * p.1.val) ∈ V F (a - H)).card : ℝ)
    let rowPred (A : M F a1 × M F a2 × M F a3 × M F a4) (G : M F k) (θ : V F j) (w : V F k) : Prop :=
      let D' := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
      ((qVpart D' A.1.val G.val * w.val) * qEpart A.1.val (qGpart D' A.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.1.val ∈ V F (a - H) ∧
      ((qVpart D' A.2.1.val G.val * w.val) * qEpart A.2.1.val (qGpart D' A.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.1.val ∈ V F (a - H) ∧
      ((qVpart D' A.2.2.1.val G.val * w.val) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.1.val ∈ V F (a - H) ∧
      ((qVpart D' A.2.2.2.val G.val * w.val) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.2.val ∈ V F (a - H)
    have hsum_Z1 : (∑ A ∈ S_A, ∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val), Z1 A G) ≤
        ∑ G : M F k, ∑ θ ∈ (Finset.univ : Finset (V F j)).filter (fun θ => θ.val ≠ 0),
          ∑ G₁ ∈ monicDivisors G.val, ∑ G₂ ∈ monicDivisors G.val, ∑ G₃ ∈ monicDivisors G.val, ∑ G₄ ∈ monicDivisors G.val,
            Good G₁ G₂ G₃ G₄ θ := by
      have hswap : (∑ A ∈ S_A, ∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val), Z1 A G) =
          ∑ G : M F k, ∑ θ ∈ (Finset.univ : Finset (V F j)).filter (fun θ => θ.val ≠ 0),
            ∑ A ∈ S_A.filter (fun A => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val),
              ∑ w : V F k, if rowPred A G θ w then (1 : ℝ) else 0 := by
        have hfl : ∀ A ∈ S_A, (∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val), Z1 A G) =
            ∑ G : M F k, if G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val then Z1 A G else 0 :=
          fun A _ => Finset.sum_filter _ _
        rw [Finset.sum_congr rfl hfl, Finset.sum_comm]
        refine Finset.sum_congr rfl fun G _ => ?_
        have hpush : ∀ A ∈ S_A, (if G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val then Z1 A G else 0) =
            ∑ θ ∈ (Finset.univ : Finset (V F j)).filter (fun θ => θ.val ≠ 0),
              if G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val then
                ∑ w : V F k, if rowPred A G θ w then (1 : ℝ) else 0 else 0 := fun A _ => by
          by_cases h : G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
          · simp only [h, ite_true, Z1, rowPred]
          · simp only [h, ite_false, Finset.sum_const_zero]
        rw [Finset.sum_congr rfl hpush, Finset.sum_comm]
        refine Finset.sum_congr rfl fun θ _ => (Finset.sum_filter _ _).symm
      rw [hswap]
      refine Finset.sum_le_sum fun G _ => Finset.sum_le_sum fun θ _ => ?_
      let SA_G := S_A.filter fun A => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
      let Fiber (G₁ G₂ G₃ G₄ : F[X]) := SA_G.filter fun A =>
        let D' := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
        qGpart D' A.1.val G.val = G₁ ∧ qGpart D' A.2.1.val G.val = G₂ ∧
        qGpart D' A.2.2.1.val G.val = G₃ ∧ qGpart D' A.2.2.2.val G.val = G₄
      have hpartG : (∑ A ∈ SA_G, ∑ w : V F k, if rowPred A G θ w then (1 : ℝ) else 0) ≤
          ∑ G₁ ∈ monicDivisors G.val, ∑ G₂ ∈ monicDivisors G.val, ∑ G₃ ∈ monicDivisors G.val, ∑ G₄ ∈ monicDivisors G.val,
            ∑ A ∈ Fiber G₁ G₂ G₃ G₄, ∑ w : V F k, if rowPred A G θ w then (1 : ℝ) else 0 := by
        let fG (A : M F a1 × M F a2 × M F a3 × M F a4) : ℝ := ∑ w : V F k, if rowPred A G θ w then (1 : ℝ) else 0
        have hf_eq : (∑ A ∈ SA_G, fG A) =
            ∑ x ∈ (monicDivisors G.val ×ˢ (monicDivisors G.val ×ˢ (monicDivisors G.val ×ˢ monicDivisors G.val))),
              ∑ A ∈ Fiber x.1 x.2.1 x.2.2.1 x.2.2.2, fG A := by
          rw [← Finset.sum_biUnion]
          · congr 1; ext A; simp only [Finset.mem_biUnion, Finset.mem_product, Fiber, Finset.mem_filter]
            constructor
            · intro hA
              have hGD : G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val := (Finset.mem_filter.mp hA).2
              have hDm := lcm4_monic A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
              obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
              have p1 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm A.1.2.1 G.2.1 A.1.2.2 d1 hGD
              have p2 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm A.2.1.2.1 G.2.1 A.2.1.2.2 d2 hGD
              have p3 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm A.2.2.1.2.1 G.2.1 A.2.2.1.2.2 d3 hGD
              have p4 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm A.2.2.2.2.1 G.2.1 A.2.2.2.2.2 d4 hGD
              exact ⟨(_, _, _, _),
                ⟨(mem_monicDivisors_iff G.2.1.ne_zero).mpr ⟨p1.1, p1.2.2.1⟩,
                 (mem_monicDivisors_iff G.2.1.ne_zero).mpr ⟨p2.1, p2.2.2.1⟩,
                 (mem_monicDivisors_iff G.2.1.ne_zero).mpr ⟨p3.1, p3.2.2.1⟩,
                 (mem_monicDivisors_iff G.2.1.ne_zero).mpr ⟨p4.1, p4.2.2.1⟩⟩,
                hA, rfl, rfl, rfl, rfl⟩
            · rintro ⟨_, _, hA, _⟩; exact hA
          · intro x₁ _ x₂ _ hne; exact Finset.disjoint_left.mpr fun A h1 h2 => by
              have e1 := (Finset.mem_filter.mp h1).2
              have e2 := (Finset.mem_filter.mp h2).2
              exact hne (Prod.ext (e1.1.symm.trans e2.1) (Prod.ext (e1.2.1.symm.trans e2.2.1)
                (Prod.ext (e1.2.2.1.symm.trans e2.2.2.1) (e1.2.2.2.symm.trans e2.2.2.2))))
        refine hf_eq.le.trans_eq ?_
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun G₁ _ => ?_
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun G₂ _ => ?_
        rw [Finset.sum_product]
      refine hpartG.trans (Finset.sum_le_sum fun G₁ hG₁ => Finset.sum_le_sum fun G₂ hG₂ =>
        Finset.sum_le_sum fun G₃ hG₃ => Finset.sum_le_sum fun G₄ hG₄ => ?_)
      let R1 := (Finset.univ : Finset (M F (a1 - G₁.natDegree) × V F G₁.natDegree)).filter fun p =>
        (p.2.val * p.1.val + X ^ (a - H) * θ.val) %ₘ (G₁ * p.1.val) ∈ V F (a - H)
      let R2 := (Finset.univ : Finset (M F (a2 - G₂.natDegree) × V F G₂.natDegree)).filter fun p =>
        (p.2.val * p.1.val + X ^ (a - H) * θ.val) %ₘ (G₂ * p.1.val) ∈ V F (a - H)
      let R3 := (Finset.univ : Finset (M F (a3 - G₃.natDegree) × V F G₃.natDegree)).filter fun p =>
        (p.2.val * p.1.val + X ^ (a - H) * θ.val) %ₘ (G₃ * p.1.val) ∈ V F (a - H)
      let R4 := (Finset.univ : Finset (M F (a4 - G₄.natDegree) × V F G₄.natDegree)).filter fun p =>
        (p.2.val * p.1.val + X ^ (a - H) * θ.val) %ₘ (G₄ * p.1.val) ∈ V F (a - H)
      have hGood_eq : Good G₁ G₂ G₃ G₄ θ = ((R1 ×ˢ (R2 ×ˢ (R3 ×ˢ R4))).card : ℝ) := by
        dsimp only [Good]
        rw [Finset.card_product, Finset.card_product, Finset.card_product]
        push_cast; ring
      rw [hGood_eq]
      let PairS := ((Fiber G₁ G₂ G₃ G₄) ×ˢ (Finset.univ : Finset (V F k))).filter fun x => rowPred x.1 G θ x.2
      have hLHS_eq : (∑ A ∈ Fiber G₁ G₂ G₃ G₄, ∑ w : V F k, if rowPred A G θ w then (1 : ℝ) else 0) = (PairS.card : ℝ) := by
        have hstep1 : (∑ A ∈ Fiber G₁ G₂ G₃ G₄, ∑ w : V F k, if rowPred A G θ w then (1 : ℝ) else 0) =
            ∑ x ∈ (Fiber G₁ G₂ G₃ G₄) ×ˢ (Finset.univ : Finset (V F k)),
              if rowPred x.1 G θ x.2 then (1 : ℝ) else 0 := by
          rw [Finset.sum_product]
        rw [hstep1, ← Finset.sum_filter]
        simp [PairS]
      rw [hLHS_eq]
      by_cases hG_lcm : lcm4 G₁ G₂ G₃ G₄ = G.val
      · obtain ⟨hG1m, _⟩ := (mem_monicDivisors_iff G.2.1.ne_zero).mp hG₁
        obtain ⟨hG2m, _⟩ := (mem_monicDivisors_iff G.2.1.ne_zero).mp hG₂
        obtain ⟨hG3m, _⟩ := (mem_monicDivisors_iff G.2.1.ne_zero).mp hG₃
        obtain ⟨hG4m, _⟩ := (mem_monicDivisors_iff G.2.1.ne_zero).mp hG₄
        let mkPair {aν : ℕ} (Gν : F[X]) (hGνm : Gν.Monic) (Aν : M F aν) (vν w : F[X]) :
            M F (aν - Gν.natDegree) × V F Gν.natDegree :=
          if h : Aν.val / Gν ∈ M F (aν - Gν.natDegree) then
            (⟨Aν.val / Gν, h⟩, ⟨(vν * w) %ₘ Gν, Polynomial.mem_degreeLT.mpr (by
              rw [← degree_eq_natDegree hGνm.ne_zero]; exact degree_modByMonic_lt _ hGνm)⟩)
          else (⟨X ^ (aν - Gν.natDegree), monic_X_pow _, natDegree_X_pow _⟩, 0)
        let φ (x : (M F a1 × M F a2 × M F a3 × M F a4) × V F k) :=
          let D' := lcm4 x.1.1.val x.1.2.1.val x.1.2.2.1.val x.1.2.2.2.val
          (mkPair G₁ hG1m x.1.1 (qVpart D' x.1.1.val G.val) x.2.val,
           mkPair G₂ hG2m x.1.2.1 (qVpart D' x.1.2.1.val G.val) x.2.val,
           mkPair G₃ hG3m x.1.2.2.1 (qVpart D' x.1.2.2.1.val G.val) x.2.val,
           mkPair G₄ hG4m x.1.2.2.2 (qVpart D' x.1.2.2.2.val G.val) x.2.val)
        have hnat : PairS.card ≤ (R1 ×ˢ (R2 ×ˢ (R3 ×ˢ R4))).card := by
          refine Finset.card_le_card_of_injOn φ ?_ ?_
          · intro x hx
            obtain ⟨hxP, hc1, hc2, hc3, hc4⟩ := Finset.mem_filter.mp hx
            have hxF := (Finset.mem_product.mp hxP).1
            obtain ⟨hxSA, hEq1, hEq2, hEq3, hEq4⟩ := Finset.mem_filter.mp hxF
            have hGD := (Finset.mem_filter.mp hxSA).2
            set D' := lcm4 x.1.1.val x.1.2.1.val x.1.2.2.1.val x.1.2.2.2.val
            have hDm := lcm4_monic x.1.1.2.1.ne_zero x.1.2.1.2.1.ne_zero x.1.2.2.1.2.1.ne_zero x.1.2.2.2.2.1.ne_zero
            obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all x.1.1.2.1.ne_zero x.1.2.1.2.1.ne_zero x.1.2.2.1.2.1.ne_zero x.1.2.2.2.2.1.ne_zero
            have p1 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm x.1.1.2.1 G.2.1 x.1.1.2.2 d1 hGD
            have p2 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm x.1.2.1.2.1 G.2.1 x.1.2.1.2.2 d2 hGD
            have p3 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm x.1.2.2.1.2.1 G.2.1 x.1.2.2.1.2.2 d3 hGD
            have p4 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm x.1.2.2.2.2.1 G.2.1 x.1.2.2.2.2.2 d4 hGD
            have hmk_mem : ∀ {aν : ℕ} {Gν : F[X]} (hGνm : Gν.Monic) (Aν : M F aν) (vν : F[X]),
                Aν.val / Gν ∈ M F (aν - Gν.natDegree) → Gν * (Aν.val / Gν) = Aν.val →
                ((vν * x.2.val) * (Aν.val / Gν) + X ^ (a - H) * θ.val) %ₘ Aν.val ∈ V F (a - H) →
                mkPair Gν hGνm Aν vν x.2.val ∈
                  (Finset.univ : Finset (M F (aν - Gν.natDegree) × V F Gν.natDegree)).filter fun p =>
                    (p.2.val * p.1.val + X ^ (a - H) * θ.val) %ₘ (Gν * p.1.val) ∈ V F (a - H) := by
              intro aν Gν hGνm Aν vν hEM hGE hmc
              dsimp only [mkPair]; rw [dite_eq_left hEM]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [hGE]
              have hEqm : (((vν * x.2.val) %ₘ Gν) * (Aν.val / Gν) + X ^ (a - H) * θ.val) %ₘ Aν.val =
                  ((vν * x.2.val) * (Aν.val / Gν) + X ^ (a - H) * θ.val) %ₘ Aν.val :=
                modByMonic_eq_of_dvd_sub Aν.2.1 (by
                  have hsub := dvd_modByMonic_sub (vν * x.2.val) Gν
                  have hmul : Gν * (Aν.val / Gν) ∣ ((vν * x.2.val) %ₘ Gν - vν * x.2.val) * (Aν.val / Gν) :=
                    mul_dvd_mul_right hsub _
                  rw [hGE] at hmul
                  convert hmul using 1; ring)
              rwa [hEqm]
            exact Finset.mem_product.mpr
              ⟨hmk_mem hG1m x.1.1 _ (hEq1 ▸ p1.2.2.2.2.1) (hEq1 ▸ p1.2.2.2.2.2.1) (hEq1 ▸ hc1),
               Finset.mem_product.mpr
                ⟨hmk_mem hG2m x.1.2.1 _ (hEq2 ▸ p2.2.2.2.2.1) (hEq2 ▸ p2.2.2.2.2.2.1) (hEq2 ▸ hc2),
                 Finset.mem_product.mpr
                  ⟨hmk_mem hG3m x.1.2.2.1 _ (hEq3 ▸ p3.2.2.2.2.1) (hEq3 ▸ p3.2.2.2.2.2.1) (hEq3 ▸ hc3),
                   hmk_mem hG4m x.1.2.2.2 _ (hEq4 ▸ p4.2.2.2.2.1) (hEq4 ▸ p4.2.2.2.2.2.1) (hEq4 ▸ hc4)⟩⟩⟩
          · intro x₁ hx₁ x₂ hx₂ hEq
            have hf1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx₁).1).1)
            have hf2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx₂).1).1)
            have hGD1 := (Finset.mem_filter.mp hf1.1).2
            have hGD2 := (Finset.mem_filter.mp hf2.1).2
            have hDm1 := lcm4_monic x₁.1.1.2.1.ne_zero x₁.1.2.1.2.1.ne_zero x₁.1.2.2.1.2.1.ne_zero x₁.1.2.2.2.2.1.ne_zero
            have hDm2 := lcm4_monic x₂.1.1.2.1.ne_zero x₂.1.2.1.2.1.ne_zero x₂.1.2.2.1.2.1.ne_zero x₂.1.2.2.2.2.1.ne_zero
            obtain ⟨d11, d12, d13, d14⟩ := dvd_lcm4_all x₁.1.1.2.1.ne_zero x₁.1.2.1.2.1.ne_zero x₁.1.2.2.1.2.1.ne_zero x₁.1.2.2.2.2.1.ne_zero
            obtain ⟨d21, d22, d23, d24⟩ := dvd_lcm4_all x₂.1.1.2.1.ne_zero x₂.1.2.1.2.1.ne_zero x₂.1.2.2.1.2.1.ne_zero x₂.1.2.2.2.2.1.ne_zero
            have p11 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm1 x₁.1.1.2.1 G.2.1 x₁.1.1.2.2 d11 hGD1
            have p12 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm1 x₁.1.2.1.2.1 G.2.1 x₁.1.2.1.2.2 d12 hGD1
            have p13 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm1 x₁.1.2.2.1.2.1 G.2.1 x₁.1.2.2.1.2.2 d13 hGD1
            have p14 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm1 x₁.1.2.2.2.2.1 G.2.1 x₁.1.2.2.2.2.2 d14 hGD1
            have p21 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm2 x₂.1.1.2.1 G.2.1 x₂.1.1.2.2 d21 hGD2
            have p22 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm2 x₂.1.2.1.2.1 G.2.1 x₂.1.2.1.2.2 d22 hGD2
            have p23 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm2 x₂.1.2.2.1.2.1 G.2.1 x₂.1.2.2.1.2.2 d23 hGD2
            have p24 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm2 x₂.1.2.2.2.2.1 G.2.1 x₂.1.2.2.2.2.2 d24 hGD2
            dsimp only [φ, mkPair] at hEq
            rw [dite_eq_left (hf1.2.1 ▸ p11.2.2.2.2.1), dite_eq_left (hf1.2.2.1 ▸ p12.2.2.2.2.1),
                dite_eq_left (hf1.2.2.2.1 ▸ p13.2.2.2.2.1), dite_eq_left (hf1.2.2.2.2 ▸ p14.2.2.2.2.1),
                dite_eq_left (hf2.2.1 ▸ p21.2.2.2.2.1), dite_eq_left (hf2.2.2.1 ▸ p22.2.2.2.2.1),
                dite_eq_left (hf2.2.2.2.1 ▸ p23.2.2.2.2.1), dite_eq_left (hf2.2.2.2.2 ▸ p24.2.2.2.2.1)] at hEq
            have hA1 : x₁.1.1 = x₂.1.1 := Subtype.ext (by
              have he : x₁.1.1.val / G₁ = x₂.1.1.val / G₁ := congrArg (fun z => z.1.1.val) hEq
              have e1 : G₁ * (x₁.1.1.val / G₁) = x₁.1.1.val := hf1.2.1 ▸ p11.2.2.2.2.2.1
              have e2 : G₁ * (x₂.1.1.val / G₁) = x₂.1.1.val := hf2.2.1 ▸ p21.2.2.2.2.2.1
              rw [← e1, ← e2, he])
            have hA2 : x₁.1.2.1 = x₂.1.2.1 := Subtype.ext (by
              have he : x₁.1.2.1.val / G₂ = x₂.1.2.1.val / G₂ := congrArg (fun z => z.2.1.1.val) hEq
              have e1 : G₂ * (x₁.1.2.1.val / G₂) = x₁.1.2.1.val := hf1.2.2.1 ▸ p12.2.2.2.2.2.1
              have e2 : G₂ * (x₂.1.2.1.val / G₂) = x₂.1.2.1.val := hf2.2.2.1 ▸ p22.2.2.2.2.2.1
              rw [← e1, ← e2, he])
            have hA3 : x₁.1.2.2.1 = x₂.1.2.2.1 := Subtype.ext (by
              have he : x₁.1.2.2.1.val / G₃ = x₂.1.2.2.1.val / G₃ := congrArg (fun z => z.2.2.1.1.val) hEq
              have e1 : G₃ * (x₁.1.2.2.1.val / G₃) = x₁.1.2.2.1.val := hf1.2.2.2.1 ▸ p13.2.2.2.2.2.1
              have e2 : G₃ * (x₂.1.2.2.1.val / G₃) = x₂.1.2.2.1.val := hf2.2.2.2.1 ▸ p23.2.2.2.2.2.1
              rw [← e1, ← e2, he])
            have hA4 : x₁.1.2.2.2 = x₂.1.2.2.2 := Subtype.ext (by
              have he : x₁.1.2.2.2.val / G₄ = x₂.1.2.2.2.val / G₄ := congrArg (fun z => z.2.2.2.1.val) hEq
              have e1 : G₄ * (x₁.1.2.2.2.val / G₄) = x₁.1.2.2.2.val := hf1.2.2.2.2 ▸ p14.2.2.2.2.2.1
              have e2 : G₄ * (x₂.1.2.2.2.val / G₄) = x₂.1.2.2.2.val := hf2.2.2.2.2 ▸ p24.2.2.2.2.2.1
              rw [← e1, ← e2, he])
            have hAeq : x₁.1 = x₂.1 := Prod.ext hA1 (Prod.ext hA2 (Prod.ext hA3 hA4))
            have hgd_row : ∀ {Gν vν : F[X]}, IsCoprime vν Gν →
                (vν * x₁.2.val) %ₘ Gν = (vν * x₂.2.val) %ₘ Gν → Gν ∣ x₁.2.val - x₂.2.val := fun {Gν vν} hcop he => by
              have h1 := dvd_modByMonic_sub (vν * x₁.2.val) Gν
              have h2 := dvd_modByMonic_sub (vν * x₂.2.val) Gν
              rw [he] at h1
              exact hcop.symm.dvd_of_dvd_mul_left (by convert dvd_sub h2 h1 using 1; ring)
            have hη1 : (qVpart (lcm4 x₁.1.1.val x₁.1.2.1.val x₁.1.2.2.1.val x₁.1.2.2.2.val) x₁.1.1.val G.val * x₁.2.val) %ₘ G₁ =
                (qVpart (lcm4 x₂.1.1.val x₂.1.2.1.val x₂.1.2.2.1.val x₂.1.2.2.2.val) x₂.1.1.val G.val * x₂.2.val) %ₘ G₁ :=
              congrArg (fun z => z.1.2.val) hEq
            have hη2 : (qVpart (lcm4 x₁.1.1.val x₁.1.2.1.val x₁.1.2.2.1.val x₁.1.2.2.2.val) x₁.1.2.1.val G.val * x₁.2.val) %ₘ G₂ =
                (qVpart (lcm4 x₂.1.1.val x₂.1.2.1.val x₂.1.2.2.1.val x₂.1.2.2.2.val) x₂.1.2.1.val G.val * x₂.2.val) %ₘ G₂ :=
              congrArg (fun z => z.2.1.2.val) hEq
            have hη3 : (qVpart (lcm4 x₁.1.1.val x₁.1.2.1.val x₁.1.2.2.1.val x₁.1.2.2.2.val) x₁.1.2.2.1.val G.val * x₁.2.val) %ₘ G₃ =
                (qVpart (lcm4 x₂.1.1.val x₂.1.2.1.val x₂.1.2.2.1.val x₂.1.2.2.2.val) x₂.1.2.2.1.val G.val * x₂.2.val) %ₘ G₃ :=
              congrArg (fun z => z.2.2.1.2.val) hEq
            have hη4 : (qVpart (lcm4 x₁.1.1.val x₁.1.2.1.val x₁.1.2.2.1.val x₁.1.2.2.2.val) x₁.1.2.2.2.val G.val * x₁.2.val) %ₘ G₄ =
                (qVpart (lcm4 x₂.1.1.val x₂.1.2.1.val x₂.1.2.2.1.val x₂.1.2.2.2.val) x₂.1.2.2.2.val G.val * x₂.2.val) %ₘ G₄ :=
              congrArg (fun z => z.2.2.2.2.val) hEq
            rw [← hAeq] at hη1 hη2 hη3 hη4
            have hG_dvd_diff : G.val ∣ x₁.2.val - x₂.2.val :=
              hG_lcm ▸ lcm4_dvd_of_dvd_all hG1m.ne_zero hG2m.ne_zero hG3m.ne_zero hG4m.ne_zero
                (hgd_row (hf1.2.1 ▸ p11.2.2.2.1) hη1) (hgd_row (hf1.2.2.1 ▸ p12.2.2.2.1) hη2)
                (hgd_row (hf1.2.2.2.1 ▸ p13.2.2.2.1) hη3) (hgd_row (hf1.2.2.2.2 ▸ p14.2.2.2.1) hη4)
            have hw_eq : x₁.2 = x₂.2 := Subtype.ext (sub_eq_zero.mp (by
              by_contra hne
              have h1 := natDegree_le_of_dvd hG_dvd_diff hne
              have h2 := Polynomial.mem_degreeLT.mp ((V F k).sub_mem x₁.2.2 x₂.2.2)
              rw [degree_eq_natDegree hne, Nat.cast_lt] at h2; rw [G.2.2] at h1; omega))
            exact Prod.ext hAeq hw_eq
        exact_mod_cast hnat
      · have hempty : Fiber G₁ G₂ G₃ G₄ = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro A hA ⟨e1, e2, e3, e4⟩
          have hGD := (Finset.mem_filter.mp hA).2
          have h := qdvd_lcm4_G_eq A.1.2.1 A.2.1.2.1 A.2.2.1.2.1 A.2.2.2.2.1 G.2.1 hGD
          dsimp only at h; rw [e1, e2, e3, e4] at h; exact hG_lcm h
        have hPempty : PairS = ∅ := by simp [PairS, hempty]
        rw [hPempty, Finset.card_empty, Nat.cast_zero]
        exact Nat.cast_nonneg _
    have hGood_le : ∀ (G : M F k) (θ : V F j), θ.val ≠ 0 →
        ∀ G₁ ∈ monicDivisors G.val, ∀ G₂ ∈ monicDivisors G.val,
        ∀ G₃ ∈ monicDivisors G.val, ∀ G₄ ∈ monicDivisors G.val,
        Good G₁ G₂ G₃ G₄ θ ≤ Cdiv ^ 4 * q ^ (4 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a - H)) :=
      fun G θ hθne G₁ hG1 G₂ hG2 G₃ hG3 G₄ hG4 => by
        have r1 := qdvd_row_theta_ne_zero_le hHa hj hCdiv hε₁ hdiv (by omega : h1 ≤ a1) (by omega) G.2.1.ne_zero hG1 θ.2 hθne
        have r2 := qdvd_row_theta_ne_zero_le hHa hj hCdiv hε₁ hdiv (by omega : h2 ≤ a2) (by omega) G.2.1.ne_zero hG2 θ.2 hθne
        have r3 := qdvd_row_theta_ne_zero_le hHa hj hCdiv hε₁ hdiv (by omega : h3 ≤ a3) (by omega) G.2.1.ne_zero hG3 θ.2 hθne
        have r4 := qdvd_row_theta_ne_zero_le hHa hj hCdiv hε₁ hdiv (by omega : h4 ≤ a4) (by omega) G.2.1.ne_zero hG4 θ.2 hθne
        have h12 := mul_le_mul r1 r2 (Nat.cast_nonneg _) (by positivity)
        have h34 := mul_le_mul r3 r4 (Nat.cast_nonneg _) (by positivity)
        have h1234 := mul_le_mul h12 h34 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
        have hGood_assoc : Good G₁ G₂ G₃ G₄ θ ≤
            Cdiv ^ 4 * (q ^ (ε₁ * ((a + H : ℕ) : ℝ))) ^ 4 * (q ^ (a - H)) ^ 4 := by
          dsimp only [Good]
          calc _ = (_ * _) * (_ * _) := by ring
            _ ≤ _ := h1234
            _ = Cdiv ^ 4 * (q ^ (ε₁ * ((a + H : ℕ) : ℝ))) ^ 4 * (q ^ (a - H)) ^ 4 := by ring
        refine hGood_assoc.trans_eq ?_
        have hpow : (q ^ (ε₁ * ((a + H : ℕ) : ℝ))) ^ 4 = q ^ (4 * ε₁ * ((a + H : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast (q ^ _) 4, ← Real.rpow_mul hq0.le]
          congr 1; push_cast; ring
        have hnatp : (q ^ (a - H)) ^ 4 = q ^ (4 * (a - H)) := by
          rw [← pow_mul, show (a - H) * 4 = 4 * (a - H) by ring]
        rw [hpow, hnatp]
    calc _ ≤ (q ^ k / q ^ ℓ) * (q ^ (ℓ - k) * (q ^ (4 * H - uStar) / q ^ (k + j)) *
              ∑ A ∈ S_A, ∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val), Z1 A G) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun A hA => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun G hG => ?_
            have h1 := hdropQ A hA G hG
            have hnn : 0 ≤ Z1 A G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            calc _ ≤ q ^ (ℓ - k) * (q ^ (4 * H - uStar) / q ^ (k + j) * Z1 A G) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = _ := by ring
      _ ≤ (q ^ k / q ^ ℓ) * (q ^ (ℓ - k) * (q ^ (4 * H - uStar) / q ^ (k + j)) *
              (q ^ k * q ^ j * (Cdiv ^ 4 * q ^ (4 * ε₁ * (k : ℝ))) *
                (Cdiv ^ 4 * q ^ (4 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a - H))))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
            refine hsum_Z1.trans ((?_ : _ ≤ q ^ k * (q ^ j * ((Cdiv ^ 4 * q ^ (4 * ε₁ * (k : ℝ))) *
              (Cdiv ^ 4 * q ^ (4 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a - H)))))).trans_eq (by ring))
            calc _ ≤ ∑ G : M F k, ∑ _θ ∈ (Finset.univ : Finset (V F j)).filter (fun θ => θ.val ≠ 0),
                      ((monicDivisors G.val).card : ℝ) ^ 4 *
                        (Cdiv ^ 4 * q ^ (4 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a - H))) := by
                    refine Finset.sum_le_sum fun G _ => Finset.sum_le_sum fun θ hθ => ?_
                    have hθne := (Finset.mem_filter.mp hθ).2
                    refine (Finset.sum_le_sum fun G₁ h1 => Finset.sum_le_sum fun G₂ h2 =>
                      Finset.sum_le_sum fun G₃ h3 => Finset.sum_le_sum fun G₄ h4 =>
                        hGood_le G θ hθne G₁ h1 G₂ h2 G₃ h3 G₄ h4).trans_eq ?_
                    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul,
                      Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]; ring
              _ ≤ ∑ _G : M F k, q ^ j * ((Cdiv ^ 4 * q ^ (4 * ε₁ * (k : ℝ))) *
                      (Cdiv ^ 4 * q ^ (4 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a - H)))) := by
                    refine Finset.sum_le_sum fun G _ => ?_
                    have hτ : ((monicDivisors G.val).card : ℝ) ^ 4 ≤ Cdiv ^ 4 * q ^ (4 * ε₁ * (k : ℝ)) := by
                      have hd := hdiv G.val G.2.1.ne_zero; rw [G.2.2] at hd
                      have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hd 4
                      rw [mul_pow, ← Real.rpow_natCast (q ^ _) 4, ← Real.rpow_mul hq0.le] at hp
                      exact hp.trans_eq (by congr 2; push_cast; ring)
                    have hθc_nat : ((Finset.univ : Finset (V F j)).filter (fun θ => θ.val ≠ 0)).card ≤ Fintype.card F ^ j :=
                      (Finset.card_le_univ _).trans_eq (card_V F j)
                    have hθc : (((Finset.univ : Finset (V F j)).filter (fun θ => θ.val ≠ 0)).card : ℝ) ≤ q ^ j := by
                      dsimp only [q]; exact_mod_cast hθc_nat
                    have hsum_eq : (∑ _θ ∈ (Finset.univ : Finset (V F j)).filter (fun θ => θ.val ≠ 0),
                          ((monicDivisors G.val).card : ℝ) ^ 4 *
                            (Cdiv ^ 4 * q ^ (4 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a - H)))) =
                        (((Finset.univ : Finset (V F j)).filter (fun θ => θ.val ≠ 0)).card : ℝ) *
                          (((monicDivisors G.val).card : ℝ) ^ 4 *
                            (Cdiv ^ 4 * q ^ (4 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a - H)))) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                    have hKnn : 0 ≤ Cdiv ^ 4 * q ^ (4 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a - H)) :=
                      mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg hq0.le _)) (pow_nonneg hq0.le _)
                    refine hsum_eq.le.trans ?_
                    exact mul_le_mul hθc (mul_le_mul_of_nonneg_right hτ hKnn)
                      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hKnn) (pow_nonneg hq0.le _)
              _ = q ^ k * (q ^ j * ((Cdiv ^ 4 * q ^ (4 * ε₁ * (k : ℝ))) *
                    (Cdiv ^ 4 * q ^ (4 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a - H))))) := by
                  rw [Finset.sum_const, Finset.card_univ, card_M, nsmul_eq_mul, Nat.cast_pow]
      _ ≤ Cdiv ^ 8 * q ^ (4 * (a + H)) * q ^ (24 * ε₁ * ((a + H : ℕ) : ℝ) + 4 * ε₁ * (ℓ : ℝ)) *
            q ^ (-4 * (H : ℤ) - (uStar : ℤ)) := by
            have heps : q ^ (4 * ε₁ * (k : ℝ)) * q ^ (4 * ε₁ * ((a + H : ℕ) : ℝ)) ≤
                q ^ (24 * ε₁ * ((a + H : ℕ) : ℝ) + 4 * ε₁ * (ℓ : ℝ)) := by
              rw [← Real.rpow_add hq0]
              refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
              have hkl : (k : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hkℓ
              have haH : (0 : ℝ) ≤ ((a + H : ℕ) : ℝ) := Nat.cast_nonneg _
              nlinarith
            have hmain : (q ^ k / q ^ ℓ) * (q ^ (ℓ - k) * (q ^ (4 * H - uStar) / q ^ (k + j)) *
                (q ^ k * q ^ j * q ^ (4 * (a - H)))) = q ^ (4 * (a + H)) * q ^ (-4 * (H : ℤ) - (uStar : ℤ)) := by
              have huH : uStar ≤ 4 * H := by omega
              have h4H_z : ((4 * H - uStar : ℕ) : ℤ) = 4 * (H : ℤ) - (uStar : ℤ) := by omega
              have hlk_z : ((ℓ - k : ℕ) : ℤ) = (ℓ : ℤ) - (k : ℤ) := by omega
              have haH_z : ((4 * (a - H) : ℕ) : ℤ) = 4 * (a : ℤ) - 4 * (H : ℤ) := by omega
              have hz : ∀ n : ℕ, (q ^ n : ℝ) = q ^ (n : ℤ) := fun n => (zpow_natCast q n).symm
              rw [hz k, hz ℓ, hz (ℓ - k), hz (4 * H - uStar), hz (k + j), hz j, hz (4 * (a - H)), hz (4 * (a + H))]
              rw [div_eq_mul_inv, div_eq_mul_inv, ← zpow_neg, ← zpow_neg]
              simp only [← zpow_add₀ hq0.ne']
              congr 1; rw [h4H_z, hlk_z, haH_z]; push_cast; ring
            calc _ = Cdiv ^ 8 * (q ^ (4 * ε₁ * (k : ℝ)) * q ^ (4 * ε₁ * ((a + H : ℕ) : ℝ))) *
                      ((q ^ k / q ^ ℓ) * (q ^ (ℓ - k) * (q ^ (4 * H - uStar) / q ^ (k + j)) *
                        (q ^ k * q ^ j * q ^ (4 * (a - H))))) := by ring
              _ = Cdiv ^ 8 * (q ^ (4 * ε₁ * (k : ℝ)) * q ^ (4 * ε₁ * ((a + H : ℕ) : ℝ))) *
                    (q ^ (4 * (a + H)) * q ^ (-4 * (H : ℤ) - (uStar : ℤ))) := by rw [hmain]
              _ ≤ Cdiv ^ 8 * q ^ (24 * ε₁ * ((a + H : ℕ) : ℝ) + 4 * ε₁ * (ℓ : ℝ)) *
                    (q ^ (4 * (a + H)) * q ^ (-4 * (H : ℤ) - (uStar : ℤ))) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heps (by positivity)) (by positivity)
              _ = _ := by ring
  calc (q ^ k / q ^ ℓ) *
          (∑ A ∈ S_A, ∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val),
            ∑ _Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val), _)
      ≤ (q ^ k / q ^ ℓ) *
          (∑ A ∈ S_A, ∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val),
            (((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)).card : ℝ) *
              (q ^ (4 * H - uStar) / q ^ (k + j) * (Z0 A G + Z1 A G))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun G hG => ?_) (by positivity)
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left
          (qdvd_dual_bound hHa hu1 hu2 hu3 hu4 hdD_pos hψ A (Finset.mem_filter.mp hA).2 G (Finset.mem_filter.mp hG).2)
          (Nat.cast_nonneg _)
    _ = ((q ^ k / q ^ ℓ) *
          ∑ A ∈ S_A, ∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val),
            (((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)).card : ℝ) *
              (q ^ (4 * H - uStar) / q ^ (k + j) * Z0 A G)) +
        ((q ^ k / q ^ ℓ) *
          ∑ A ∈ S_A, ∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val),
            (((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)).card : ℝ) *
              (q ^ (4 * H - uStar) / q ^ (k + j) * Z1 A G)) := by
        have hstep0 :
            (∑ A ∈ S_A, ∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val),
              (((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)).card : ℝ) *
                (q ^ (4 * H - uStar) / q ^ (k + j) * (Z0 A G + Z1 A G))) =
            (∑ A ∈ S_A, ∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val),
              (((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)).card : ℝ) *
                (q ^ (4 * H - uStar) / q ^ (k + j) * Z0 A G)) +
            (∑ A ∈ S_A, ∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val),
              (((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)).card : ℝ) *
                (q ^ (4 * H - uStar) / q ^ (k + j) * Z1 A G)) := by
          symm
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun G _ => by ring
        rw [hstep0, mul_add]
    _ ≤ _ + _ := add_le_add hθ0_total hθnz_total
    _ = _ := by ring


/-! ### Section 1.5 Part B: `q_ndvd_Dprime_sum_bound` and Unconditional `StrongReflectionDiffBound F` -/

/-- Leading coefficient preservation: for monic `U` of degree `u < H` and `r ∈ V F (H - u)`,
`(U * r).coeff (H - 1) = r.coeff (H - u - 1)`. -/
theorem coeff_mul_monic_top {U r : F[X]} {H u : ℕ}
    (hUm : U.Monic) (hUd : U.natDegree = u) (huH : u < H) (hr : r ∈ V F (H - u)) :
    (U * r).coeff (H - 1) = r.coeff (H - u - 1) := by
  by_cases hr0 : r = 0
  · simp [hr0]
  have hrlt : r.natDegree < H - u := by
    have := Polynomial.mem_degreeLT.mp hr
    rwa [degree_eq_natDegree hr0, Nat.cast_lt] at this
  have hsplit : U * r = r * X ^ u + (U - X ^ u) * r := by ring
  rw [hsplit, coeff_add, show H - 1 = (H - u - 1) + u by omega, coeff_mul_X_pow]
  have hzero : ((U - X ^ u) * r).coeff (H - u - 1 + u) = 0 := by
    refine coeff_eq_zero_of_degree_lt ?_
    have hUsub : (U - X ^ u).degree < (u : WithBot ℕ) := by
      have hM : U ∈ M F u := ⟨hUm, hUd⟩
      exact Polynomial.mem_degreeLT.mp ((mem_M_iff_sub_X_pow_mem_V (F := F)).mp hM)
    by_cases hU0 : U - X ^ u = 0
    · simp [hU0]
    · have hUlt : (U - X ^ u).natDegree < u := by
        rwa [degree_eq_natDegree hU0, Nat.cast_lt] at hUsub
      rw [degree_eq_natDegree (mul_ne_zero hU0 hr0), natDegree_mul hU0 hr0, Nat.cast_lt]; omega
  rw [hzero, add_zero]

/-- Elementary sorting of 4 naturals: returns a permutation `π : Equiv.Perm (Fin 4)`
with `s (π 0) ≥ s (π 1) ≥ s (π 2) ≥ s (π 3)`. -/
theorem exists_perm4_antitone (s : Fin 4 → ℕ) :
    ∃ π : Equiv.Perm (Fin 4),
      s (π 1) ≤ s (π 0) ∧ s (π 2) ≤ s (π 1) ∧ s (π 3) ≤ s (π 2) := by
  let σ : Equiv.Perm (Fin 4) := Tuple.sort (fun i => OrderDual.toDual (s i))
  have hm := Tuple.monotone_sort (fun i => OrderDual.toDual (s i))
  refine ⟨σ, ?_, ?_, ?_⟩
  · exact hm (by decide : (0 : Fin 4) ≤ 1)
  · exact hm (by decide : (1 : Fin 4) ≤ 2)
  · exact hm (by decide : (2 : Fin 4) ≤ 3)

/-- `L²`–`L²`–`L^∞`–`L^∞` Hölder inequality for four complex functions on a finite set. -/
theorem norm_sum_mul4_le_l2_l2_linf_linf {α : Type*} (S : Finset α)
    (f₀ f₁ f₂ f₃ : α → ℂ) {M₂ M₃ : ℝ} (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hb₂ : ∀ y ∈ S, ‖f₂ y‖ ≤ M₂) (hb₃ : ∀ y ∈ S, ‖f₃ y‖ ≤ M₃) :
    ‖∑ y ∈ S, f₀ y * f₁ y * f₂ y * f₃ y‖ ≤
      M₂ * M₃ * Real.sqrt (∑ y ∈ S, ‖f₀ y‖ ^ 2) * Real.sqrt (∑ y ∈ S, ‖f₁ y‖ ^ 2) := by
  have h1 : ‖∑ y ∈ S, f₀ y * f₁ y * f₂ y * f₃ y‖ ≤
      M₂ * M₃ * ∑ y ∈ S, ‖f₀ y‖ * ‖f₁ y‖ := by
    calc ‖∑ y ∈ S, f₀ y * f₁ y * f₂ y * f₃ y‖
        ≤ ∑ y ∈ S, ‖f₀ y * f₁ y * f₂ y * f₃ y‖ := norm_sum_le _ _
      _ = ∑ y ∈ S, ‖f₀ y‖ * ‖f₁ y‖ * (‖f₂ y‖ * ‖f₃ y‖) := by
          refine Finset.sum_congr rfl fun y _ => by simp only [norm_mul]; ring
      _ ≤ ∑ y ∈ S, ‖f₀ y‖ * ‖f₁ y‖ * (M₂ * M₃) :=
          Finset.sum_le_sum fun y hy =>
            mul_le_mul_of_nonneg_left (mul_le_mul (hb₂ y hy) (hb₃ y hy) (norm_nonneg _) hM₂)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = M₂ * M₃ * ∑ y ∈ S, ‖f₀ y‖ * ‖f₁ y‖ := by rw [← Finset.sum_mul]; ring
  have hcs : ∑ y ∈ S, ‖f₀ y‖ * ‖f₁ y‖ ≤
      Real.sqrt (∑ y ∈ S, ‖f₀ y‖ ^ 2) * Real.sqrt (∑ y ∈ S, ‖f₁ y‖ ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq S (fun y => ‖f₀ y‖) (fun y => ‖f₁ y‖)
    have hsum_nn : 0 ≤ ∑ y ∈ S, ‖f₀ y‖ * ‖f₁ y‖ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc ∑ y ∈ S, ‖f₀ y‖ * ‖f₁ y‖
        = Real.sqrt ((∑ y ∈ S, ‖f₀ y‖ * ‖f₁ y‖) ^ 2) := (Real.sqrt_sq hsum_nn).symm
      _ ≤ Real.sqrt ((∑ y ∈ S, ‖f₀ y‖ ^ 2) * (∑ y ∈ S, ‖f₁ y‖ ^ 2)) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (∑ y ∈ S, ‖f₀ y‖ ^ 2) * Real.sqrt (∑ y ∈ S, ‖f₁ y‖ ^ 2) :=
          Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  exact h1.trans ((mul_le_mul_of_nonneg_left hcs (mul_nonneg hM₂ hM₃)).trans_eq (by ring))

/-- **Radical of a monic polynomial**, normalized to be monic and squarefree. -/
noncomputable def polyRad (f : F[X]) : F[X] :=
  ∏ p ∈ AsymmetricRough.factorSet f, p

theorem polyRad_monic (f : F[X]) : (polyRad f).Monic :=
  monic_prod_of_monic _ _ fun p hp => by
    classical
    by_cases hf : f = 0
    · simp [AsymmetricRough.factorSet, hf] at hp
    · exact ((AsymmetricRough.mem_factorSet hf).mp hp).2.1

theorem polyRad_squarefree {f : F[X]} (hf : f ≠ 0) : Squarefree (polyRad f) := by
  classical
  unfold polyRad
  have hS : ∀ p ∈ AsymmetricRough.factorSet f, Irreducible p ∧ p.Monic := fun p hp =>
    let h := (AsymmetricRough.mem_factorSet hf).mp hp; ⟨h.1, h.2.1⟩
  have hrec : ∀ S : Finset F[X], (∀ p ∈ S, Irreducible p ∧ p.Monic) → Squarefree (∏ p ∈ S, p) := by
    intro S hS'
    induction S using Finset.cons_induction with
    | empty => simp
    | cons p s hp ih =>
      rw [Finset.prod_cons]
      have ⟨hpi, hpm⟩ := hS' p (Finset.mem_cons_self _ _)
      have hsr := ih (fun q hq => hS' q (Finset.mem_cons_of_mem hq))
      have hcop : IsCoprime p (∏ q ∈ s, q) := by
        refine IsCoprime.prod_right fun q hq => ?_
        have ⟨hqi, hqm⟩ := hS' q (Finset.mem_cons_of_mem hq)
        by_contra hnot
        obtain ⟨r, hri, hrp, hrq⟩ := exists_irred_dvd_of_not_coprime hnot hpm.ne_zero
        have heq1 : normalize r = p :=
          eq_of_monic_of_associated (Polynomial.monic_normalize hri.ne_zero) hpm
            ((normalize_associated r).trans (hri.associated_of_dvd hpi hrp))
        have heq2 : normalize r = q :=
          eq_of_monic_of_associated (Polynomial.monic_normalize hri.ne_zero) hqm
            ((normalize_associated r).trans (hri.associated_of_dvd hqi hrq))
        exact hp ((heq1.symm.trans heq2) ▸ hq)
      exact squarefree_mul_iff.mpr ⟨hcop.isRelPrime, hpi.squarefree, hsr⟩
  exact hrec _ hS

theorem polyRad_dvd {f : F[X]} (hf : f ≠ 0) : polyRad f ∣ f := by
  classical
  unfold polyRad
  have hsub : AsymmetricRough.factorSet f ⊆ AsymmetricRough.factorSet f := fun _ h => h
  have hfm : (normalize f).Monic := Polynomial.monic_normalize hf
  have hfs : AsymmetricRough.factorSet (normalize f) = AsymmetricRough.factorSet f := by
    unfold AsymmetricRough.factorSet
    rw [(nf_and_deg_normalize hf).1]
  have heq := eq_prod_prime_pow_of_subset (fun p hp => by
    obtain ⟨h1, h2, _⟩ := (AsymmetricRough.mem_factorSet hf).mp (hfs ▸ hp); exact ⟨h2, h1⟩) hfm (hfs ▸ hsub)
  have hdvd : (∏ p ∈ AsymmetricRough.factorSet f, p) ∣ normalize f := by
    rw [← heq, hfs]
    refine Finset.prod_dvd_prod_of_dvd (fun p => p)
      (fun p => p ^ (normalizedFactors (normalize f)).count p) fun p hp => ?_
    have hcnt : 1 ≤ (normalizedFactors (normalize f)).count p := by
      rw [(nf_and_deg_normalize hf).1]
      exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp)
    simpa only [pow_one] using pow_dvd_pow p hcnt
  exact hdvd.trans (normalize_associated f).dvd

theorem factorSet_polyRad {f : F[X]} (hf : f ≠ 0) :
    AsymmetricRough.factorSet (polyRad f) = AsymmetricRough.factorSet f := by
  classical
  ext p
  rw [AsymmetricRough.mem_factorSet (polyRad_monic f).ne_zero, AsymmetricRough.mem_factorSet hf]
  constructor
  · rintro ⟨hpi, hpm, hd⟩
    unfold polyRad at hd
    obtain ⟨q, hq, hpq⟩ := hpi.prime.exists_mem_finset_dvd hd
    have hq' := (AsymmetricRough.mem_factorSet hf).mp hq
    have heq : p = q := eq_of_monic_of_associated hpm hq'.2.1 (hpi.associated_of_dvd hq'.1 hpq)
    exact ⟨hpi, hpm, heq ▸ hq'.2.2⟩
  · rintro ⟨hpi, hpm, hd⟩
    have hmem : p ∈ AsymmetricRough.factorSet f := (AsymmetricRough.mem_factorSet hf).mpr ⟨hpi, hpm, hd⟩
    exact ⟨hpi, hpm, Finset.dvd_prod_of_mem _ hmem⟩

/-- Monic irreducible factorization split: for monic `A` and nonzero `M`,
`A = g * B` uniquely with `isSmooth M g` and `IsCoprime B M`. -/
theorem exists_smooth_coprime_split {A M : F[X]} (hAm : A.Monic) (_hM : M ≠ 0) :
    ∃ g B : F[X], g.Monic ∧ B.Monic ∧ g * B = A ∧
      isSmooth M g ∧ IsCoprime B M := by
  classical
  let Sg := (AsymmetricRough.factorSet A).filter (· ∣ M)
  let Sb := (AsymmetricRough.factorSet A).filter (fun p => ¬ p ∣ M)
  let g := ∏ p ∈ Sg, p ^ (normalizedFactors A).count p
  let B := ∏ p ∈ Sb, p ^ (normalizedFactors A).count p
  have hgm : g.Monic := monic_prod_of_monic _ _ fun p hp =>
    ((AsymmetricRough.mem_factorSet hAm.ne_zero).mp (Finset.mem_filter.mp hp).1).2.1.pow _
  have hBm : B.Monic := monic_prod_of_monic _ _ fun p hp =>
    ((AsymmetricRough.mem_factorSet hAm.ne_zero).mp (Finset.mem_filter.mp hp).1).2.1.pow _
  have hmul : g * B = A := by
    have hdisj : Disjoint Sg Sb := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : Sg ∪ Sb = AsymmetricRough.factorSet A := Finset.filter_union_filter_not_eq _ _
    have heq := eq_prod_prime_pow_of_subset (fun p hp => by
      obtain ⟨h1, h2, _⟩ := (AsymmetricRough.mem_factorSet hAm.ne_zero).mp hp; exact ⟨h2, h1⟩)
      hAm (subset_refl _)
    rw [show g * B = ∏ p ∈ Sg ∪ Sb, p ^ (normalizedFactors A).count p from (Finset.prod_union hdisj).symm,
      hunion, heq]
  have hsm : isSmooth M g := by
    refine ⟨hgm, fun p hp => ?_⟩
    obtain ⟨hpi, hpm, hpg⟩ := (AsymmetricRough.mem_factorSet hgm.ne_zero).mp hp
    obtain ⟨q, hq, hpq⟩ := hpi.prime.exists_mem_finset_dvd hpg
    have ⟨hqA, hqM⟩ := Finset.mem_filter.mp hq
    have hq' := (AsymmetricRough.mem_factorSet hAm.ne_zero).mp hqA
    have heq : p = q := eq_of_monic_of_associated hpm hq'.2.1 (hpi.associated_of_dvd hq'.1 (hpi.prime.dvd_of_dvd_pow hpq))
    exact heq ▸ hqM
  have hcop : IsCoprime B M := by
    by_contra hnot
    obtain ⟨p, hpi, hpB, hpM⟩ := exists_irred_dvd_of_not_coprime hnot hBm.ne_zero
    obtain ⟨q, hq, hpq⟩ := hpi.prime.exists_mem_finset_dvd hpB
    have ⟨hqA, hqnot⟩ := Finset.mem_filter.mp hq
    have hq' := (AsymmetricRough.mem_factorSet hAm.ne_zero).mp hqA
    have hpm : (normalize p).Monic := Polynomial.monic_normalize hpi.ne_zero
    have heq : normalize p = q := eq_of_monic_of_associated hpm hq'.2.1
      (((normalize_associated p).irreducible_iff.mpr hpi).associated_of_dvd hq'.1
        ((normalize_associated p).dvd_iff_dvd_left.mpr (hpi.prime.dvd_of_dvd_pow hpq)))
    exact hqnot (heq ▸ (normalize_associated p).dvd_iff_dvd_left.mpr hpM)
  exact ⟨g, B, hgm, hBm, hmul, hsm, hcop⟩

/-- **Exact `C`-radical degree inequalities**: for `g₁..g₄` monic, `G_lcm = lcm4 g₁..g₄`,
`C = (g₁ * g₂ * g₃ * g₄) / G_lcm`, `R_C = polyRad C`:
1. `(R_C).natDegree ≤ C.natDegree`
2. `2 * (R_C).natDegree ≤ s₁ + s₂ + s₃ + s₄`
3. For every `ν`, `(R_C).natDegree ≤ ∑_{μ ≠ ν} s_μ` and `C.natDegree ≤ ∑_{μ ≠ ν} s_μ`. -/
theorem radC_degree_ineqs {g₁ g₂ g₃ g₄ : F[X]}
    (h1 : g₁.Monic) (h2 : g₂.Monic) (h3 : g₃.Monic) (h4 : g₄.Monic) :
    let G := lcm4 g₁ g₂ g₃ g₄
    let C := (g₁ * g₂ * g₃ * g₄) / G
    let R := polyRad C
    R.natDegree ≤ C.natDegree ∧
    2 * R.natDegree ≤ g₁.natDegree + g₂.natDegree + g₃.natDegree + g₄.natDegree ∧
    R.natDegree ≤ g₂.natDegree + g₃.natDegree + g₄.natDegree ∧
    R.natDegree ≤ g₁.natDegree + g₃.natDegree + g₄.natDegree ∧
    R.natDegree ≤ g₁.natDegree + g₂.natDegree + g₄.natDegree ∧
    R.natDegree ≤ g₁.natDegree + g₂.natDegree + g₃.natDegree ∧
    C.natDegree ≤ g₂.natDegree + g₃.natDegree + g₄.natDegree ∧
    C.natDegree ≤ g₁.natDegree + g₃.natDegree + g₄.natDegree ∧
    C.natDegree ≤ g₁.natDegree + g₂.natDegree + g₄.natDegree ∧
    C.natDegree ≤ g₁.natDegree + g₂.natDegree + g₃.natDegree := by
  classical
  dsimp only
  set G := lcm4 g₁ g₂ g₃ g₄
  have hGm : G.Monic := lcm4_monic h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
  have hGdvd : G ∣ g₁ * g₂ * g₃ * g₄ := lcm4_dvd_prod4 h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
  set C := (g₁ * g₂ * g₃ * g₄) / G
  have hmul : G * C = g₁ * g₂ * g₃ * g₄ := EuclideanDomain.mul_div_cancel' hGm.ne_zero hGdvd
  have hCm : C.Monic := hGm.of_mul_monic_left (hmul.symm ▸ (((h1.mul h2).mul h3).mul h4))
  set R := polyRad C
  have hRC_dvd : R ∣ C := polyRad_dvd hCm.ne_zero
  have hRC_deg : R.natDegree ≤ C.natDegree := natDegree_le_of_dvd hRC_dvd hCm.ne_zero
  obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
  have hC_drop : ∀ {a b c d : F[X]}, a.Monic → b.Monic → c.Monic → d.Monic →
      a ∣ G → G * C = a * b * c * d → C.natDegree ≤ b.natDegree + c.natDegree + d.natDegree := by
    intro a b c d ha hb hc hd haG heq
    obtain ⟨k, hk⟩ := haG
    have hdvd : C ∣ b * c * d := ⟨k, mul_left_cancel₀ ha.ne_zero (by
      calc a * (b * c * d) = a * b * c * d := by ring
        _ = G * C := heq.symm
        _ = a * k * C := by rw [hk]
        _ = a * (C * k) := by ring)⟩
    have hle := natDegree_le_of_dvd hdvd (mul_ne_zero (mul_ne_zero hb.ne_zero hc.ne_zero) hd.ne_zero)
    rwa [natDegree_mul (mul_ne_zero hb.ne_zero hc.ne_zero) hd.ne_zero, natDegree_mul hb.ne_zero hc.ne_zero] at hle
  have hC1 := hC_drop h1 h2 h3 h4 d1 hmul
  have hC2 := hC_drop h2 h1 h3 h4 d2 (by rw [hmul]; ring)
  have hC3 := hC_drop h3 h1 h2 h4 d3 (by rw [hmul]; ring)
  have hC4 := hC_drop h4 h1 h2 h3 d4 (by rw [hmul]; ring)
  have hR1 : R.natDegree ≤ g₂.natDegree + g₃.natDegree + g₄.natDegree := hRC_deg.trans hC1
  have hR2 : R.natDegree ≤ g₁.natDegree + g₃.natDegree + g₄.natDegree := hRC_deg.trans hC2
  have hR3 : R.natDegree ≤ g₁.natDegree + g₂.natDegree + g₄.natDegree := hRC_deg.trans hC3
  have hR4 : R.natDegree ≤ g₁.natDegree + g₂.natDegree + g₃.natDegree := hRC_deg.trans hC4
  -- `2 * deg R ≤ deg g₁ + deg g₂ + deg g₃ + deg g₄`: every `p ∈ factorSet C` appears with count ≥ 2!
  have h2R : 2 * R.natDegree ≤ g₁.natDegree + g₂.natDegree + g₃.natDegree + g₄.natDegree := by
    have hRdeg_eq : R.natDegree = ∑ p ∈ AsymmetricRough.factorSet C, p.natDegree := by
      unfold R polyRad
      have hprod_deg : ∀ S : Finset F[X], (∀ p ∈ S, p.Monic) →
          (∏ p ∈ S, p).natDegree = ∑ p ∈ S, p.natDegree := by
        intro S hS; induction S using Finset.cons_induction with
        | empty => simp
        | cons p s hp ih =>
          rw [Finset.prod_cons, Finset.sum_cons,
            (hS p (Finset.mem_cons_self _ _)).natDegree_mul
              (monic_prod_of_monic _ _ fun q hq => hS q (Finset.mem_cons_of_mem hq)),
            ih (fun q hq => hS q (Finset.mem_cons_of_mem hq))]
      exact hprod_deg _ (fun p hp => ((AsymmetricRough.mem_factorSet hCm.ne_zero).mp hp).2.1)
    have hprod_deg : g₁.natDegree + g₂.natDegree + g₃.natDegree + g₄.natDegree =
        ((normalizedFactors (g₁ * g₂ * g₃ * g₄)).map Polynomial.natDegree).sum := by
      have hm := (((h1.mul h2).mul h3).mul h4)
      have hlist : (g₁ * g₂ * g₃ * g₄).natDegree = g₁.natDegree + g₂.natDegree + g₃.natDegree + g₄.natDegree := by
        rw [((h1.mul h2).mul h3).natDegree_mul h4, (h1.mul h2).natDegree_mul h3, h1.natDegree_mul h2]
      rw [← hlist]
      have hsum_nf : ∀ f : F[X], f.Monic → f.natDegree = ((normalizedFactors f).map Polynomial.natDegree).sum := fun f hfm => by
        have hms : ∀ s : Multiset F[X], (∀ p ∈ s, p.Monic) →
            s.prod.Monic ∧ s.prod.natDegree = (s.map Polynomial.natDegree).sum := fun s hs => by
          induction s using Multiset.induction_on with
          | empty => simp [monic_one]
          | cons a t ih =>
            have ht := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
            have ha := hs a (Multiset.mem_cons_self _ _)
            rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
            exact ⟨ha.mul ht.1, by rw [ha.natDegree_mul ht.1, ht.2]⟩
        have hsn := hms (normalizedFactors f) fun p hp =>
          ((AsymmetricRough.mem_factorSet hfm.ne_zero).mp (Multiset.mem_toFinset.mpr hp)).2.1
        have h : (normalizedFactors f).prod = f :=
          eq_of_monic_of_associated hsn.1 hfm (prod_normalizedFactors hfm.ne_zero)
        exact (congrArg Polynomial.natDegree h).symm.trans hsn.2
      exact hsum_nf _ hm
    have hcnt2 : ∀ p ∈ AsymmetricRough.factorSet C, 2 ≤ (normalizedFactors (g₁ * g₂ * g₃ * g₄)).count p := by
      intro p hp
      obtain ⟨hpi, hpm, hpC⟩ := (AsymmetricRough.mem_factorSet hCm.ne_zero).mp hp
      have hcp : 1 ≤ (normalizedFactors C).count p := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp)
      have hmul_c := congrArg (fun m => (normalizedFactors m).count p) hmul
      rw [normalizedFactors_mul hGm.ne_zero hCm.ne_zero, Multiset.count_add] at hmul_c
      have hcntG : 1 ≤ (normalizedFactors G).count p := by
        -- `p ∣ C → p ∣ g₁*g₂*g₃*g₄ → p ∣ g_ν → p ∣ G`!
        have hpprod : p ∣ g₁ * g₂ * g₃ * g₄ := hpC.trans (⟨G, by linear_combination -hmul⟩ : C ∣ g₁ * g₂ * g₃ * g₄)
        have hpdG : p ∣ G := by
          rcases hpi.prime.dvd_mul.mp hpprod with h123 | h4d
          · rcases hpi.prime.dvd_mul.mp h123 with h12 | h3d
            · rcases hpi.prime.dvd_mul.mp h12 with h1d | h2d
              · exact h1d.trans d1
              · exact h2d.trans d2
            · exact h3d.trans d3
          · exact h4d.trans d4
        have hle := Multiset.le_iff_count.mp
          ((dvd_iff_normalizedFactors_le_normalizedFactors hpm.ne_zero hGm.ne_zero).mp hpdG) p
        rw [normalizedFactors_irreducible hpi, hpm.normalize_eq_self, Multiset.count_singleton_self] at hle
        exact hle
      omega
    rw [hRdeg_eq, hprod_deg, show 2 * ∑ p ∈ AsymmetricRough.factorSet C, p.natDegree =
      ∑ p ∈ AsymmetricRough.factorSet C, 2 * p.natDegree from (Finset.mul_sum _ _ _)]
    have hsum_ge : ∀ (s : Multiset F[X]) (S : Finset F[X]),
        (∀ p ∈ S, 2 ≤ s.count p) → (∑ p ∈ S, 2 * p.natDegree) ≤ (s.map Polynomial.natDegree).sum := by
      intro s S hS
      have hcf : ∀ (q : F[X]) (T : Finset F[X]),
          (∑ p ∈ T, Multiset.replicate 2 p).count q = if q ∈ T then 2 else 0 := by
        intro q T
        induction T using Finset.cons_induction with
        | empty => simp
        | cons a t ha ih =>
          rw [Finset.sum_cons, Multiset.count_add, Multiset.count_replicate, ih]
          by_cases hqa : q = a
          · subst hqa; simp [ha]
          · simp [hqa, Ne.symm hqa]
      have hdisj : (∑ p ∈ S, Multiset.replicate 2 p) ≤ s := by
        rw [Multiset.le_iff_count]; intro q; rw [hcf q S]
        split_ifs with hq
        · exact hS q hq
        · exact Nat.zero_le _
      obtain ⟨rem, hrem⟩ := Multiset.le_iff_exists_add.mp (Multiset.map_le_map hdisj)
      have hlhs : ∀ T : Finset F[X],
          ((∑ p ∈ T, Multiset.replicate 2 p).map Polynomial.natDegree).sum =
            ∑ p ∈ T, 2 * p.natDegree := fun T => by
        induction T using Finset.cons_induction with
        | empty => simp
        | cons a t ha ih =>
          rw [Finset.sum_cons, Multiset.map_add, Multiset.sum_add, ih, Finset.sum_cons,
            Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul]
      rw [hrem, Multiset.sum_add, hlhs S]; exact Nat.le_add_right _ _
    exact hsum_ge _ _ hcnt2
  exact ⟨hRC_deg, h2R, hR1, hR2, hR3, hR4, hC1, hC2, hC3, hC4⟩


/-! ### Completed `lcm4_eq_of_dvd`, `sqfree_div_split_four`, and `q_ndvd_profile_bound` helpers -/

theorem lcm4_eq_of_dvd {F : Type*} [Field F] {a b c d a' b' c' d' : F[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (ha' : a' ≠ 0) (hb' : b' ≠ 0) (hc' : c' ≠ 0) (hd' : d' ≠ 0)
    (h1 : a ∣ lcm4 a' b' c' d') (h2 : b ∣ lcm4 a' b' c' d')
    (h3 : c ∣ lcm4 a' b' c' d') (h4 : d ∣ lcm4 a' b' c' d')
    (h1' : a' ∣ lcm4 a b c d) (h2' : b' ∣ lcm4 a b c d)
    (h3' : c' ∣ lcm4 a b c d) (h4' : d' ∣ lcm4 a b c d) :
    lcm4 a b c d = lcm4 a' b' c' d' :=
  eq_of_monic_of_associated (lcm4_monic ha hb hc hd) (lcm4_monic ha' hb' hc' hd')
    (associated_of_dvd_dvd
      (lcm4_dvd_of_dvd_all ha hb hc hd h1 h2 h3 h4)
      (lcm4_dvd_of_dvd_all ha' hb' hc' hd' h1' h2' h3' h4'))

theorem lcm4_swap23 {F : Type*} [Field F] {a b c d : F[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    lcm4 a c b d = lcm4 a b c d := by
  obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all ha hb hc hd
  obtain ⟨e1, e2, e3, e4⟩ := dvd_lcm4_all ha hc hb hd
  exact lcm4_eq_of_dvd ha hc hb hd ha hb hc hd d1 d3 d2 d4 e1 e3 e2 e4

theorem lcm4_swap24 {F : Type*} [Field F] {a b c d : F[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    lcm4 a d c b = lcm4 a b c d := by
  obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all ha hb hc hd
  obtain ⟨e1, e2, e3, e4⟩ := dvd_lcm4_all ha hd hc hb
  exact lcm4_eq_of_dvd ha hd hc hb ha hb hc hd d1 d4 d3 d2 e1 e4 e3 e2

theorem lcm4_rot12 {F : Type*} [Field F] {a b c d : F[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    lcm4 b c a d = lcm4 a b c d := by
  obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all ha hb hc hd
  obtain ⟨e1, e2, e3, e4⟩ := dvd_lcm4_all hb hc ha hd
  exact lcm4_eq_of_dvd hb hc ha hd ha hb hc hd d2 d3 d1 d4 e3 e1 e2 e4

theorem lcm4_rot34 {F : Type*} [Field F] {a b c d : F[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    lcm4 c d a b = lcm4 a b c d := by
  obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all ha hb hc hd
  obtain ⟨e1, e2, e3, e4⟩ := dvd_lcm4_all hc hd ha hb
  exact lcm4_eq_of_dvd hc hd ha hb ha hb hc hd d3 d4 d1 d2 e3 e4 e1 e2

theorem isCoprime_of_dvd_coprime {F : Type*} [Field F] {a b c : F[X]}
    (h : IsCoprime a c) (hb : b ∣ a) : IsCoprime b c := by
  obtain ⟨s, t, hst⟩ := h
  obtain ⟨k, hk⟩ := hb
  exact ⟨s * k, t, by rw [hk] at hst; linear_combination hst⟩

theorem lcm4_count_le_max {F : Type*} [Field F] {a b c d q : F[X]}
    (ha : a.Monic) (hb : b.Monic) (hc : c.Monic) (hd : d.Monic) :
    (normalizedFactors (lcm4 a b c d)).count q ≤
      max (max ((normalizedFactors a).count q) ((normalizedFactors b).count q))
        (max ((normalizedFactors c).count q) ((normalizedFactors d).count q)) := by
  classical
  let maxf (i : F[X]) := max (max ((normalizedFactors a).count i) ((normalizedFactors b).count i))
    (max ((normalizedFactors c).count i) ((normalizedFactors d).count i))
  have hmP := (((ha.mul hb).mul hc).mul hd)
  have hDm := lcm4_monic ha.ne_zero hb.ne_zero hc.ne_zero hd.ne_zero
  have hsubD : ∀ {x : F[X]}, x.Monic → x ∣ a * b * c * d →
      (∀ i, (normalizedFactors x).count i ≤ maxf i) →
      x ∣ ∏ i ∈ AsymmetricRough.factorSet (a * b * c * d), i ^ maxf i := fun {x} hxm hxP hle => by
    have hsub : AsymmetricRough.factorSet x ⊆ AsymmetricRough.factorSet (a * b * c * d) := fun i hi => by
      obtain ⟨i1, i2, i3⟩ := (AsymmetricRough.mem_factorSet hxm.ne_zero).mp hi
      exact (AsymmetricRough.mem_factorSet hmP.ne_zero).mpr ⟨i1, i2, i3.trans hxP⟩
    have hxeq := eq_prod_prime_pow_of_subset (fun i hi => by
      obtain ⟨i1, i2, _⟩ := (AsymmetricRough.mem_factorSet hmP.ne_zero).mp hi; exact ⟨i2, i1⟩) hxm hsub
    rw [← hxeq]
    exact Finset.prod_dvd_prod_of_dvd (f := fun i => i ^ (normalizedFactors x).count i)
      (g := fun i => i ^ maxf i) fun i _ => pow_dvd_pow i (hle i)
  have hDd : lcm4 a b c d ∣ ∏ i ∈ AsymmetricRough.factorSet (a * b * c * d), i ^ maxf i :=
    lcm4_dvd_of_dvd_all ha.ne_zero hb.ne_zero hc.ne_zero hd.ne_zero
      (hsubD ha ⟨b * c * d, by ring⟩ fun i => (le_max_left _ _).trans (le_max_left _ _))
      (hsubD hb ⟨a * c * d, by ring⟩ fun i => (le_max_right _ _).trans (le_max_left _ _))
      (hsubD hc ⟨a * b * d, by ring⟩ fun i => (le_max_left _ _).trans (le_max_right _ _))
      (hsubD hd ⟨a * b * c, by ring⟩ fun i => (le_max_right _ _).trans (le_max_right _ _))
  have hcntD := Multiset.le_iff_count.mp
    ((dvd_iff_normalizedFactors_le_normalizedFactors hDm.ne_zero
      (monic_prod_of_monic _ _ fun i hi => ((AsymmetricRough.mem_factorSet hmP.ne_zero).mp hi).2.1.pow _).ne_zero).mp hDd) q
  have hfp : ∀ S : Finset F[X], (∀ i ∈ S, Irreducible i ∧ i.Monic) →
      (normalizedFactors (∏ i ∈ S, i ^ maxf i)).count q = if q ∈ S then maxf q else 0 := by
    intro S hS; induction S using Finset.cons_induction with
    | empty => simp
    | cons x s hx ih =>
      have hms : (∏ i ∈ s, i ^ maxf i).Monic :=
        monic_prod_of_monic _ _ fun i hi => (hS i (Finset.mem_cons_of_mem hi)).2.pow _
      rw [Finset.prod_cons, normalizedFactors_mul (pow_ne_zero _ (hS x (Finset.mem_cons_self _ _)).2.ne_zero) hms.ne_zero,
        Multiset.count_add, ih (fun i hi => hS i (Finset.mem_cons_of_mem hi)),
        normalizedFactors_pow, normalizedFactors_irreducible (hS x (Finset.mem_cons_self _ _)).1,
        (hS x (Finset.mem_cons_self _ _)).2.normalize_eq_self, Multiset.count_nsmul, Multiset.count_singleton]
      by_cases hqx : q = x
      · subst hqx; simp [hx]
      · simp [hqx]
  rw [hfp _ (fun i hi => let h := (AsymmetricRough.mem_factorSet hmP.ne_zero).mp hi; ⟨h.1, h.2.1⟩)] at hcntD
  split_ifs at hcntD <;> omega

theorem isCoprime_U_quot_lcm4 {F : Type*} [Field F]
    {D Uν Aν b c d : F[X]} (hDm : D.Monic) (hUm' : Uν.Monic) (hAm' : Aν.Monic)
    (hbm : b.Monic) (hcm : c.Monic) (hdm : d.Monic)
    (hAD : Aν ∣ D) (hcb : IsCoprime Uν b) (hcc : IsCoprime Uν c) (hcd : IsCoprime Uν d)
    (hDeq : D = lcm4 Aν b c d) : IsCoprime Uν (D / Aν) := by
  classical
  by_contra hnot
  obtain ⟨p, hpi, hpU, hpQ⟩ := exists_irred_dvd_of_not_coprime hnot hUm'.ne_zero
  set q := normalize p
  have hqpi : Irreducible q := (normalize_associated p).irreducible_iff.mpr hpi
  have hqm : q.Monic := Polynomial.monic_normalize hpi.ne_zero
  have hqU : q ∣ Uν := (normalize_associated p).dvd_iff_dvd_left.mpr hpU
  have hqQ : q ∣ D / Aν := (normalize_associated p).dvd_iff_dvd_left.mpr hpQ
  have hq_not_bcd : ¬ q ∣ b ∧ ¬ q ∣ c ∧ ¬ q ∣ d := by
    refine ⟨fun h => hqpi.not_isUnit (isUnit_of_dvd_one ?_),
      fun h => hqpi.not_isUnit (isUnit_of_dvd_one ?_),
      fun h => hqpi.not_isUnit (isUnit_of_dvd_one ?_)⟩
    · obtain ⟨s, t, hst⟩ := hcb; rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hqU s) (dvd_mul_of_dvd_right h t)
    · obtain ⟨s, t, hst⟩ := hcc; rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hqU s) (dvd_mul_of_dvd_right h t)
    · obtain ⟨s, t, hst⟩ := hcd; rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hqU s) (dvd_mul_of_dvd_right h t)
  have hcnt_zero : ∀ {x : F[X]}, ¬ q ∣ x → (normalizedFactors x).count q = 0 := fun {x} hnd => by
    by_contra hne
    exact hnd (dvd_of_mem_normalizedFactors (Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)))
  have hle_max : (normalizedFactors D).count q ≤ (normalizedFactors Aν).count q := by
    have hcntD := hDeq ▸ lcm4_count_le_max hAm' hbm hcm hdm (q := q)
    rw [hcnt_zero hq_not_bcd.1, hcnt_zero hq_not_bcd.2.1, hcnt_zero hq_not_bcd.2.2] at hcntD
    omega
  have hmul := EuclideanDomain.mul_div_cancel' hAm'.ne_zero hAD
  have hQm : (D / Aν).Monic := hAm'.of_mul_monic_left (hmul.symm ▸ hDm)
  have hcnt_mul := congrArg (fun m => (normalizedFactors m).count q) hmul
  rw [normalizedFactors_mul hAm'.ne_zero hQm.ne_zero, Multiset.count_add] at hcnt_mul
  have hqQ_pos : 1 ≤ (normalizedFactors (D / Aν)).count q := by
    have h := Multiset.le_iff_count.mp ((dvd_iff_normalizedFactors_le_normalizedFactors hqm.ne_zero hQm.ne_zero).mp hqQ) q
    rwa [normalizedFactors_irreducible hqpi, hqm.normalize_eq_self, Multiset.count_singleton_self] at h
  omega

theorem lcm4_pair_dvd_C {F : Type*} [Field F]
    {D C p a b c d : F[X]} (hDm : D.Monic) (hCm : C.Monic)
    (hpi : Irreducible p) (ha : a.Monic) (hb : b.Monic) (hc : c.Monic) (hd : d.Monic)
    (hDeq : lcm4 a b c d = D) (hDCeq : D * C = a * b * c * d)
    (hpa : p ∣ a) (hpb : p ∣ b) : p ∣ C := by
  classical
  set q := normalize p
  have hqpi : Irreducible q := (normalize_associated p).irreducible_iff.mpr hpi
  have hqm : q.Monic := Polynomial.monic_normalize hpi.ne_zero
  have hqa : q ∣ a := (normalize_associated p).dvd_iff_dvd_left.mpr hpa
  have hqb : q ∣ b := (normalize_associated p).dvd_iff_dvd_left.mpr hpb
  have hv_pos : ∀ {x : F[X]}, x.Monic → q ∣ x → 1 ≤ (normalizedFactors x).count q := fun {x} hxm hqx => by
    have h := Multiset.le_iff_count.mp ((dvd_iff_normalizedFactors_le_normalizedFactors hqm.ne_zero hxm.ne_zero).mp hqx) q
    rwa [normalizedFactors_irreducible hqpi, hqm.normalize_eq_self, Multiset.count_singleton_self] at h
  have hva := hv_pos ha hqa
  have hvb := hv_pos hb hqb
  have hD_le_M : (normalizedFactors D).count q ≤
      max (max ((normalizedFactors a).count q) ((normalizedFactors b).count q))
        (max ((normalizedFactors c).count q) ((normalizedFactors d).count q)) :=
    hDeq ▸ lcm4_count_le_max ha hb hc hd
  have hcnt_mul := congrArg (fun m => (normalizedFactors m).count q) hDCeq
  rw [normalizedFactors_mul hDm.ne_zero hCm.ne_zero,
    normalizedFactors_mul ((ha.mul hb).mul hc).ne_zero hd.ne_zero,
    normalizedFactors_mul (ha.mul hb).ne_zero hc.ne_zero,
    normalizedFactors_mul ha.ne_zero hb.ne_zero] at hcnt_mul
  simp only [Multiset.count_add] at hcnt_mul
  have hqC : 1 ≤ (normalizedFactors C).count q := by omega
  have hqdC : q ∣ C := by
    have h1' : Multiset.replicate 1 q ≤ normalizedFactors C := by
      rw [Multiset.le_iff_count]; intro x; rw [Multiset.count_replicate]
      split_ifs with hx
      · subst hx; exact hqC
      · exact Nat.zero_le _
    simpa using (dvd_iff_normalizedFactors_le_normalizedFactors hqm.ne_zero hCm.ne_zero).mpr
      (by rwa [normalizedFactors_irreducible hqpi, hqm.normalize_eq_self])
  exact (normalize_associated p).symm.dvd.trans hqdC

theorem sqfree_div_split_U {F : Type*} [Field F]
    {A₁ A₂ A₃ A₄ E : F[X]}
    (h1 : A₁.Monic) (h2 : A₂.Monic) (h3 : A₃.Monic) (h4 : A₄.Monic)
    (hEm : E.Monic) (hEsq : Squarefree E)
    (hED : E ∣ lcm4 A₁ A₂ A₃ A₄) :
    let D := lcm4 A₁ A₂ A₃ A₄
    let C := (A₁ * A₂ * A₃ * A₄) / D
    ∃ (F₀ U₁ U₂ U₃ U₄ A'₁ A'₂ A'₃ A'₄ : F[X]),
      F₀.Monic ∧ U₁.Monic ∧ U₂.Monic ∧ U₃.Monic ∧ U₄.Monic ∧
      A'₁.Monic ∧ A'₂.Monic ∧ A'₃.Monic ∧ A'₄.Monic ∧
      F₀ ∣ polyRad C ∧ Squarefree F₀ ∧
      Squarefree U₁ ∧ Squarefree U₂ ∧ Squarefree U₃ ∧ Squarefree U₄ ∧
      E = F₀ * U₁ * U₂ * U₃ * U₄ ∧
      A₁ = U₁ * A'₁ ∧ A₂ = U₂ * A'₂ ∧ A₃ = U₃ * A'₃ ∧ A₄ = U₄ * A'₄ ∧
      D = U₁ * U₂ * U₃ * U₄ * lcm4 A'₁ A'₂ A'₃ A'₄ ∧
      (A'₁ * A'₂ * A'₃ * A'₄) / lcm4 A'₁ A'₂ A'₃ A'₄ = C ∧
      IsCoprime (U₁ * U₂ * U₃ * U₄) C ∧
      IsCoprime U₁ A₂ ∧ IsCoprime U₁ A₃ ∧ IsCoprime U₁ A₄ ∧
      IsCoprime U₂ A₁ ∧ IsCoprime U₂ A₃ ∧ IsCoprime U₂ A₄ ∧
      IsCoprime U₃ A₁ ∧ IsCoprime U₃ A₂ ∧ IsCoprime U₃ A₄ ∧
      IsCoprime U₄ A₁ ∧ IsCoprime U₄ A₂ ∧ IsCoprime U₄ A₃ := by
  classical
  dsimp only
  set D := lcm4 A₁ A₂ A₃ A₄
  have hDm : D.Monic := lcm4_monic h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
  have hDC : D ∣ A₁ * A₂ * A₃ * A₄ := lcm4_dvd_prod4 h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
  set C := (A₁ * A₂ * A₃ * A₄) / D
  have hmulDC : D * C = A₁ * A₂ * A₃ * A₄ := EuclideanDomain.mul_div_cancel' hDm.ne_zero hDC
  have hCm : C.Monic := hDm.of_mul_monic_left (hmulDC.symm ▸ (((h1.mul h2).mul h3).mul h4))
  let F₀ : F[X] := normalize (EuclideanDomain.gcd E (polyRad C))
  have hF₀raw : EuclideanDomain.gcd E (polyRad C) ≠ 0 :=
    fun hz => hEm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
  have hF₀m : F₀.Monic := Polynomial.monic_normalize hF₀raw
  have hF₀E : F₀ ∣ E := (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
  have hF₀R : F₀ ∣ polyRad C := (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
  have hF₀sq : Squarefree F₀ := hEsq.squarefree_of_dvd hF₀E
  let E' : F[X] := E / F₀
  have hmulE : F₀ * E' = E := EuclideanDomain.mul_div_cancel' hF₀m.ne_zero hF₀E
  have hE'm : E'.Monic := hF₀m.of_mul_monic_left (hmulE.symm ▸ hEm)
  have hE'sq : Squarefree E' := hEsq.squarefree_of_dvd ⟨F₀, by rw [mul_comm]; exact hmulE.symm⟩
  have hE'C : IsCoprime E' C := by
    by_contra hnot
    obtain ⟨p, hpi, hpE', hpC⟩ := exists_irred_dvd_of_not_coprime hnot hE'm.ne_zero
    have hpR : p ∣ polyRad C := by
          have hpi_n : Irreducible (normalize p) := (normalize_associated p).irreducible_iff.mpr hpi
          have hmem : normalize p ∈ AsymmetricRough.factorSet C :=
            (AsymmetricRough.mem_factorSet hCm.ne_zero).mpr
              ⟨hpi_n, Polynomial.monic_normalize hpi.ne_zero,
                (normalize_associated p).dvd_iff_dvd_left.mpr hpC⟩
          exact (normalize_associated p).symm.dvd.trans (Finset.dvd_prod_of_mem _ hmem)
    have hE'E : E' ∣ E := ⟨F₀, by rw [mul_comm]; exact hmulE.symm⟩
    have hpF₀ : p ∣ F₀ :=
      (EuclideanDomain.dvd_gcd (hpE'.trans hE'E) hpR).trans (normalize_associated _).symm.dvd
    have hpsq : p * p ∣ E := hmulE ▸ mul_dvd_mul hpF₀ hpE'
    exact hpi.not_isUnit (hEsq p hpsq)
  let U₁ := normalize (EuclideanDomain.gcd E' A₁)
  let U₂ := normalize (EuclideanDomain.gcd E' A₂)
  let U₃ := normalize (EuclideanDomain.gcd E' A₃)
  let U₄ := normalize (EuclideanDomain.gcd E' A₄)
  have hUprop : ∀ {A : F[X]}, A.Monic →
      let U := normalize (EuclideanDomain.gcd E' A)
      U.Monic ∧ U ∣ E' ∧ U ∣ A ∧ IsCoprime U C ∧ Squarefree U := fun {A} _ => by
    have hraw : EuclideanDomain.gcd E' A ≠ 0 :=
      fun hz => hE'm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
    have hUm : (normalize (EuclideanDomain.gcd E' A)).Monic := Polynomial.monic_normalize hraw
    have hUE : normalize (EuclideanDomain.gcd E' A) ∣ E' :=
      (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
    have hUA : normalize (EuclideanDomain.gcd E' A) ∣ A :=
      (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
    exact ⟨hUm, hUE, hUA, isCoprime_of_dvd_coprime hE'C hUE, hE'sq.squarefree_of_dvd hUE⟩
  obtain ⟨hU1m, hU1E, hU1A, hU1C, hU1sq⟩ := hUprop h1
  obtain ⟨hU2m, hU2E, hU2A, hU2C, hU2sq⟩ := hUprop h2
  obtain ⟨hU3m, hU3E, hU3A, hU3C, hU3sq⟩ := hUprop h3
  obtain ⟨hU4m, hU4E, hU4A, hU4C, hU4sq⟩ := hUprop h4
  have hpair_C : ∀ {p a b c d : F[X]}, Irreducible p → a.Monic → b.Monic → c.Monic → d.Monic →
      lcm4 a b c d = D → D * C = a * b * c * d → p ∣ a → p ∣ b → p ∣ C :=
    fun hpi ha hb hc hd hDeq hDCeq hpa hpb => lcm4_pair_dvd_C hDm hCm hpi ha hb hc hd hDeq hDCeq hpa hpb
  have hcop_UA : ∀ {U A : F[X]}, U.Monic → A.Monic → U ∣ E' →
      (∀ p, Irreducible p → p ∣ U → p ∣ A → p ∣ C) → IsCoprime U A := fun {U A} hUm _ hUE htoC => by
    by_contra hnot
    obtain ⟨p, hpi, hpU, hpA⟩ := exists_irred_dvd_of_not_coprime hnot hUm.ne_zero
    obtain ⟨s, t, hst⟩ := hE'C
    exact hpi.not_isUnit (isUnit_of_dvd_one (by
      rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right (hpU.trans hUE) s) (dvd_mul_of_dvd_right (htoC p hpi hpU hpA) t)))
  have h12 : IsCoprime U₁ A₂ := hcop_UA hU1m h2 hU1E fun p hpi hp1 hp2 => hpair_C hpi h1 h2 h3 h4 rfl hmulDC (hp1.trans hU1A) hp2
  have h13 : IsCoprime U₁ A₃ := hcop_UA hU1m h3 hU1E fun p hpi hp1 hp3 => hpair_C hpi h1 h3 h2 h4 (lcm4_swap23 h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero) (by rw [hmulDC]; ring) (hp1.trans hU1A) hp3
  have h14 : IsCoprime U₁ A₄ := hcop_UA hU1m h4 hU1E fun p hpi hp1 hp4 => hpair_C hpi h1 h4 h3 h2 (lcm4_swap24 h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero) (by rw [hmulDC]; ring) (hp1.trans hU1A) hp4
  have h21 : IsCoprime U₂ A₁ := hcop_UA hU2m h1 hU2E fun p hpi hp2 hp1 => hpair_C hpi h1 h2 h3 h4 rfl hmulDC hp1 (hp2.trans hU2A)
  have h23 : IsCoprime U₂ A₃ := hcop_UA hU2m h3 hU2E fun p hpi hp2 hp3 => hpair_C hpi h2 h3 h1 h4 (lcm4_rot12 h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero) (by rw [hmulDC]; ring) (hp2.trans hU2A) hp3
  have h24 : IsCoprime U₂ A₄ := hcop_UA hU2m h4 hU2E fun p hpi hp2 hp4 => hpair_C hpi h2 h4 h1 h3 (by
    obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
    obtain ⟨e1, e2, e3, e4⟩ := dvd_lcm4_all h2.ne_zero h4.ne_zero h1.ne_zero h3.ne_zero
    exact lcm4_eq_of_dvd h2.ne_zero h4.ne_zero h1.ne_zero h3.ne_zero h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero d2 d4 d1 d3 e3 e1 e4 e2) (by rw [hmulDC]; ring) (hp2.trans hU2A) hp4
  have h31 : IsCoprime U₃ A₁ := hcop_UA hU3m h1 hU3E fun p hpi hp3 hp1 => hpair_C hpi h1 h3 h2 h4 (lcm4_swap23 h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero) (by rw [hmulDC]; ring) hp1 (hp3.trans hU3A)
  have h32 : IsCoprime U₃ A₂ := hcop_UA hU3m h2 hU3E fun p hpi hp3 hp2 => hpair_C hpi h2 h3 h1 h4 (lcm4_rot12 h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero) (by rw [hmulDC]; ring) hp2 (hp3.trans hU3A)
  have h34 : IsCoprime U₃ A₄ := hcop_UA hU3m h4 hU3E fun p hpi hp3 hp4 => hpair_C hpi h3 h4 h1 h2 (lcm4_rot34 h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero) (by rw [hmulDC]; ring) (hp3.trans hU3A) hp4
  have h41 : IsCoprime U₄ A₁ := hcop_UA hU4m h1 hU4E fun p hpi hp4 hp1 => hpair_C hpi h1 h4 h3 h2 (lcm4_swap24 h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero) (by rw [hmulDC]; ring) hp1 (hp4.trans hU4A)
  have h42 : IsCoprime U₄ A₂ := hcop_UA hU4m h2 hU4E fun p hpi hp4 hp2 => hpair_C hpi h2 h4 h1 h3 (by
    obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
    obtain ⟨e1, e2, e3, e4⟩ := dvd_lcm4_all h2.ne_zero h4.ne_zero h1.ne_zero h3.ne_zero
    exact lcm4_eq_of_dvd h2.ne_zero h4.ne_zero h1.ne_zero h3.ne_zero h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero d2 d4 d1 d3 e3 e1 e4 e2) (by rw [hmulDC]; ring) hp2 (hp4.trans hU4A)
  have h43 : IsCoprime U₄ A₃ := hcop_UA hU4m h3 hU4E fun p hpi hp4 hp3 => hpair_C hpi h3 h4 h1 h2 (lcm4_rot34 h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero) (by rw [hmulDC]; ring) hp3 (hp4.trans hU4A)
  -- `U₁, U₂, U₃, U₄` are pairwise coprime and `U₁ * U₂ * U₃ * U₄ = E'`.
  have hu12 : IsCoprime U₁ U₂ := (isCoprime_of_dvd_coprime h12.symm hU2A).symm
  have hu13 : IsCoprime U₁ U₃ := (isCoprime_of_dvd_coprime h13.symm hU3A).symm
  have hu14 : IsCoprime U₁ U₄ := (isCoprime_of_dvd_coprime h14.symm hU4A).symm
  have hu23 : IsCoprime U₂ U₃ := (isCoprime_of_dvd_coprime h23.symm hU3A).symm
  have hu24 : IsCoprime U₂ U₄ := (isCoprime_of_dvd_coprime h24.symm hU4A).symm
  have hu34 : IsCoprime U₃ U₄ := (isCoprime_of_dvd_coprime h34.symm hU4A).symm
  set U := U₁ * U₂ * U₃ * U₄
  have hUm : U.Monic := ((hU1m.mul hU2m).mul hU3m).mul hU4m
  have hUE' : U ∣ E' := by
    have h12E : U₁ * U₂ ∣ E' := hu12.mul_dvd hU1E hU2E
    have h123E : U₁ * U₂ * U₃ ∣ E' := (hu13.mul_left hu23).mul_dvd h12E hU3E
    exact ((hu14.mul_left hu24).mul_left hu34).mul_dvd h123E hU4E
  have hE'U : E' ∣ U := by
    have hE'E : E' ∣ E := ⟨F₀, by rw [mul_comm]; exact hmulE.symm⟩
    have hE'prod : E' ∣ A₁ * A₂ * A₃ * A₄ := hE'E.trans (hED.trans hDC)
    have hsub : AsymmetricRough.factorSet E' ⊆ AsymmetricRough.factorSet U := fun p hp => by
      obtain ⟨hpi, hpm, hpE'⟩ := (AsymmetricRough.mem_factorSet hE'm.ne_zero).mp hp
      have hpP := hpE'.trans hE'prod
      have hpU : p ∣ U := by
        rcases hpi.prime.dvd_mul.mp hpP with h123 | h4d
        · rcases hpi.prime.dvd_mul.mp h123 with h12d | h3d
          · rcases hpi.prime.dvd_mul.mp h12d with h1d | h2d
            · exact (EuclideanDomain.dvd_gcd hpE' h1d).trans ((normalize_associated _).symm.dvd.trans (⟨U₂ * U₃ * U₄, by ring⟩ : U₁ ∣ U))
            · exact (EuclideanDomain.dvd_gcd hpE' h2d).trans ((normalize_associated _).symm.dvd.trans (⟨U₁ * U₃ * U₄, by ring⟩ : U₂ ∣ U))
          · exact (EuclideanDomain.dvd_gcd hpE' h3d).trans ((normalize_associated _).symm.dvd.trans (⟨U₁ * U₂ * U₄, by ring⟩ : U₃ ∣ U))
        · exact (EuclideanDomain.dvd_gcd hpE' h4d).trans ((normalize_associated _).symm.dvd.trans (⟨U₁ * U₂ * U₃, by ring⟩ : U₄ ∣ U))
      exact (AsymmetricRough.mem_factorSet hUm.ne_zero).mpr ⟨hpi, hpm, hpU⟩
    rw [← prod_factorSet_eq hE'm hE'sq]
    exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (polyRad_dvd hUm.ne_zero)
  have hU_eq_E' : E' = U := eq_of_monic_of_associated hE'm hUm (associated_of_dvd_dvd hE'U hUE')
  have hE_eq : E = F₀ * U₁ * U₂ * U₃ * U₄ := by rw [← hmulE, hU_eq_E']; dsimp only [U]; ring
  -- Define `A'_ν = A_ν / U_ν`.
  let A'₁ := A₁ / U₁; let A'₂ := A₂ / U₂; let A'₃ := A₃ / U₃; let A'₄ := A₄ / U₄
  have hA1 : A₁ = U₁ * A'₁ := (EuclideanDomain.mul_div_cancel' hU1m.ne_zero hU1A).symm
  have hA2 : A₂ = U₂ * A'₂ := (EuclideanDomain.mul_div_cancel' hU2m.ne_zero hU2A).symm
  have hA3 : A₃ = U₃ * A'₃ := (EuclideanDomain.mul_div_cancel' hU3m.ne_zero hU3A).symm
  have hA4 : A₄ = U₄ * A'₄ := (EuclideanDomain.mul_div_cancel' hU4m.ne_zero hU4A).symm
  have hA'1m : A'₁.Monic := hU1m.of_mul_monic_left (hA1 ▸ h1)
  have hA'2m : A'₂.Monic := hU2m.of_mul_monic_left (hA2 ▸ h2)
  have hA'3m : A'₃.Monic := hU3m.of_mul_monic_left (hA3 ▸ h3)
  have hA'4m : A'₄.Monic := hU4m.of_mul_monic_left (hA4 ▸ h4)
  -- Show `D = U * lcm4 A'₁..A'₄`.
  set D' := lcm4 A'₁ A'₂ A'₃ A'₄
  have hD'm : D'.Monic := lcm4_monic hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero hA'4m.ne_zero
  obtain ⟨d1D, d2D, d3D, d4D⟩ := dvd_lcm4_all h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
  obtain ⟨d1D', d2D', d3D', d4D'⟩ := dvd_lcm4_all hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero hA'4m.ne_zero
  have hD_dvd : D ∣ U * D' := lcm4_dvd_of_dvd_all h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
    (by rw [hA1]; exact mul_dvd_mul ⟨U₂ * U₃ * U₄, by dsimp only [U]; ring⟩ d1D')
    (by rw [hA2]; exact mul_dvd_mul ⟨U₁ * U₃ * U₄, by dsimp only [U]; ring⟩ d2D')
    (by rw [hA3]; exact mul_dvd_mul ⟨U₁ * U₂ * U₄, by dsimp only [U]; ring⟩ d3D')
    (by rw [hA4]; exact mul_dvd_mul ⟨U₁ * U₂ * U₃, by dsimp only [U]; ring⟩ d4D')
  have hE'E_all : E' ∣ E := ⟨F₀, by rw [mul_comm]; exact hmulE.symm⟩
  have hUD_dvd : U ∣ D := by rw [← hU_eq_E']; exact hE'E_all.trans hED
  have hD'_dvd : D' ∣ D / U := by
    have hmulUD := EuclideanDomain.mul_div_cancel' hUm.ne_zero hUD_dvd
    have hrow : ∀ {Ua Ub Uc U1 A1 A1' : F[X]}, Ua.Monic → Ub.Monic → Uc.Monic → U1.Monic →
        A1 = U1 * A1' → U = Ua * Ub * Uc * U1 →
        Ua ∣ D → Ub ∣ D → Uc ∣ D → A1 ∣ D →
        IsCoprime Ua Ub → IsCoprime Ua Uc → IsCoprime Ub Uc →
        IsCoprime Ua A1 → IsCoprime Ub A1 → IsCoprime Uc A1 → A1' ∣ D / U :=
      fun {Ua Ub Uc U1 A1 A1'} _ _ _ _ hAeq hUeq hDa hDb hDc hD1 hab hac hbc ha1 hb1 hc1 => by
        have hUab : Ua * Ub ∣ D := hab.mul_dvd hDa hDb
        have hUabc : Ua * Ub * Uc ∣ D := (hac.mul_left hbc).mul_dvd hUab hDc
        have hAll : (Ua * Ub * Uc) * A1 ∣ D := ((ha1.mul_left hb1).mul_left hc1).mul_dvd hUabc hD1
        have hEqUA : (Ua * Ub * Uc) * A1 = U * A1' := by rw [hAeq, hUeq]; ring
        rw [hEqUA, ← hmulUD] at hAll
        exact (mul_dvd_mul_iff_left hUm.ne_zero).mp hAll
    have hE'E : E' ∣ E := ⟨F₀, by rw [mul_comm]; exact hmulE.symm⟩
    have hE'D : E' ∣ D := hE'E.trans hED
    have hr1 : A'₁ ∣ D / U := hrow hU2m hU3m hU4m hU1m hA1 (by dsimp only [U]; ring)
      (hU2E.trans hE'D) (hU3E.trans hE'D) (hU4E.trans hE'D)
      d1D hu23 hu24 hu34 h21 h31 h41
    have hr2 : A'₂ ∣ D / U := hrow hU1m hU3m hU4m hU2m hA2 (by dsimp only [U]; ring)
      (hU1E.trans hE'D) (hU3E.trans hE'D) (hU4E.trans hE'D)
      d2D hu13 hu14 hu34 h12 h32 h42
    have hr3 : A'₃ ∣ D / U := hrow hU1m hU2m hU4m hU3m hA3 (by dsimp only [U]; ring)
      (hU1E.trans hE'D) (hU2E.trans hE'D) (hU4E.trans hE'D)
      d3D hu12 hu14 hu24 h13 h23 h43
    have hr4 : A'₄ ∣ D / U := hrow hU1m hU2m hU3m hU4m hA4 rfl
      (hU1E.trans hE'D) (hU2E.trans hE'D) (hU3E.trans hE'D)
      d4D hu12 hu13 hu23 h14 h24 h34
    exact lcm4_dvd_of_dvd_all hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero hA'4m.ne_zero hr1 hr2 hr3 hr4
  have hD_eq : D = U * D' := eq_of_monic_of_associated hDm (hUm.mul hD'm)
    (associated_of_dvd_dvd hD_dvd (by
      rw [← EuclideanDomain.mul_div_cancel' hUm.ne_zero hUD_dvd]
      exact mul_dvd_mul_left U hD'_dvd))
  -- Show `(A'₁ * A'₂ * A'₃ * A'₄) / D' = C`.
  have hDC'_eq : D' * C = A'₁ * A'₂ * A'₃ * A'₄ := mul_left_cancel₀ hUm.ne_zero (by
    calc U * (D' * C) = (U * D') * C := by ring
      _ = D * C := by rw [← hD_eq]
      _ = A₁ * A₂ * A₃ * A₄ := hmulDC
      _ = U * (A'₁ * A'₂ * A'₃ * A'₄) := by rw [hA1, hA2, hA3, hA4]; dsimp only [U]; ring)
  have hC_eq : (A'₁ * A'₂ * A'₃ * A'₄) / D' = C := mul_left_cancel₀ hD'm.ne_zero (by
    rw [EuclideanDomain.mul_div_cancel' hD'm.ne_zero ⟨C, hDC'_eq.symm⟩, hDC'_eq])
  have hUC : IsCoprime U C := ((hU1C.mul_left hU2C).mul_left hU3C).mul_left hU4C
  exact ⟨F₀, U₁, U₂, U₃, U₄, A'₁, A'₂, A'₃, A'₄,
    hF₀m, hU1m, hU2m, hU3m, hU4m, hA'1m, hA'2m, hA'3m, hA'4m,
    hF₀R, hF₀sq, hU1sq, hU2sq, hU3sq, hU4sq, hE_eq,
    hA1, hA2, hA3, hA4, hD_eq, hC_eq, hUC,
    h12, h13, h14, h21, h23, h24, h31, h32, h34, h41, h42, h43⟩

theorem dvd_r1_of_dvd_reducedNum {F : Type*} [Field F]
    {A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ U : F[X]}
    (h1 : A₁.Monic) (h2 : A₂.Monic) (h3 : A₃.Monic) (h4 : A₄.Monic)
    (hUm : U.Monic) (hUD : U ∣ lcm4 A₁ A₂ A₃ A₄)
    (hUX : U ∣ reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄)
    (h12 : IsCoprime U A₂) (h13 : IsCoprime U A₃) (h14 : IsCoprime U A₄)
    (hDeq : lcm4 A₁ A₂ A₃ A₄ = lcm4 A₁ A₂ A₃ A₄) : U ∣ r₁ := by
  have hDm : (lcm4 A₁ A₂ A₃ A₄).Monic := lcm4_monic h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
  obtain ⟨d1D, d2D, d3D, d4D⟩ := dvd_lcm4_all h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
  have hc := isCoprime_U_quot_lcm4 hDm hUm h1 h2 h3 h4 d1D h12 h13 h14 hDeq
  refine hc.dvd_of_dvd_mul_right ?_
  have hU_other : ∀ {Aμ : F[X]}, IsCoprime U Aμ → Aμ.Monic → Aμ ∣ lcm4 A₁ A₂ A₃ A₄ → U ∣ lcm4 A₁ A₂ A₃ A₄ / Aμ :=
    fun hcop hAm hAD => hcop.dvd_of_dvd_mul_left (by rwa [EuclideanDomain.mul_div_cancel' hAm.ne_zero hAD])
  have heq : r₁ * (lcm4 A₁ A₂ A₃ A₄ / A₁) = reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ -
      r₂ * (lcm4 A₁ A₂ A₃ A₄ / A₂) + r₃ * (lcm4 A₁ A₂ A₃ A₄ / A₃) + r₄ * (lcm4 A₁ A₂ A₃ A₄ / A₄) := by
    unfold reducedNum; ring
  rw [heq]
  exact dvd_add (dvd_add (dvd_sub hUX (dvd_mul_of_dvd_right (hU_other h12 h2 d2D) _))
    (dvd_mul_of_dvd_right (hU_other h13 h3 d3D) _))
    (dvd_mul_of_dvd_right (hU_other h14 h4 d4D) _)

set_option maxHeartbeats 400000 in
theorem sqfree_div_split_r {F : Type*} [Field F]
    {A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ U₁ U₂ U₃ U₄ A'₁ A'₂ A'₃ A'₄ : F[X]}
    (h1 : A₁.Monic) (h2 : A₂.Monic) (h3 : A₃.Monic) (h4 : A₄.Monic)
    (hU1m : U₁.Monic) (hU2m : U₂.Monic) (hU3m : U₃.Monic) (hU4m : U₄.Monic)
    (hA'1m : A'₁.Monic) (hA'2m : A'₂.Monic) (hA'3m : A'₃.Monic) (hA'4m : A'₄.Monic)
    (hA1 : A₁ = U₁ * A'₁) (hA2 : A₂ = U₂ * A'₂) (hA3 : A₃ = U₃ * A'₃) (hA4 : A₄ = U₄ * A'₄)
    (hD_eq : lcm4 A₁ A₂ A₃ A₄ = U₁ * U₂ * U₃ * U₄ * lcm4 A'₁ A'₂ A'₃ A'₄)
    (hU1D : U₁ ∣ lcm4 A₁ A₂ A₃ A₄) (hU2D : U₂ ∣ lcm4 A₁ A₂ A₃ A₄)
    (hU3D : U₃ ∣ lcm4 A₁ A₂ A₃ A₄) (hU4D : U₄ ∣ lcm4 A₁ A₂ A₃ A₄)
    (hU1X : U₁ ∣ reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄)
    (hU2X : U₂ ∣ reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄)
    (hU3X : U₃ ∣ reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄)
    (hU4X : U₄ ∣ reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄)
    (h12 : IsCoprime U₁ A₂) (h13 : IsCoprime U₁ A₃) (h14 : IsCoprime U₁ A₄)
    (h21 : IsCoprime U₂ A₁) (h23 : IsCoprime U₂ A₃) (h24 : IsCoprime U₂ A₄)
    (h31 : IsCoprime U₃ A₁) (h32 : IsCoprime U₃ A₂) (h34 : IsCoprime U₃ A₄)
    (h41 : IsCoprime U₄ A₁) (h42 : IsCoprime U₄ A₂) (h43 : IsCoprime U₄ A₃) :
    U₁ ∣ r₁ ∧ U₂ ∣ r₂ ∧ U₃ ∣ r₃ ∧ U₄ ∣ r₄ ∧
    reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ =
      (U₁ * U₂ * U₃ * U₄) * reducedNum A'₁ A'₂ A'₃ A'₄ (r₁ / U₁) (r₂ / U₂) (r₃ / U₃) (r₄ / U₄) := by
  have hrot12 : lcm4 A₁ A₂ A₃ A₄ = lcm4 A₂ A₁ A₃ A₄ := by
    obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
    obtain ⟨e2, e1, e3, e4⟩ := dvd_lcm4_all h2.ne_zero h1.ne_zero h3.ne_zero h4.ne_zero
    exact lcm4_eq_of_dvd h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero h2.ne_zero h1.ne_zero h3.ne_zero h4.ne_zero
      e1 e2 e3 e4 d2 d1 d3 d4
  have hswap23 : lcm4 A₁ A₂ A₃ A₄ = lcm4 A₃ A₁ A₂ A₄ := by
    obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
    obtain ⟨e3, e1, e2, e4⟩ := dvd_lcm4_all h3.ne_zero h1.ne_zero h2.ne_zero h4.ne_zero
    exact lcm4_eq_of_dvd h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero h3.ne_zero h1.ne_zero h2.ne_zero h4.ne_zero
      e1 e2 e3 e4 d3 d1 d2 d4
  have hswap24 : lcm4 A₁ A₂ A₃ A₄ = lcm4 A₄ A₁ A₂ A₃ := by
    obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
    obtain ⟨e4, e1, e2, e3⟩ := dvd_lcm4_all h4.ne_zero h1.ne_zero h2.ne_zero h3.ne_zero
    exact lcm4_eq_of_dvd h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero h4.ne_zero h1.ne_zero h2.ne_zero h3.ne_zero
      e1 e2 e3 e4 d4 d1 d2 d3
  have hU1r : U₁ ∣ r₁ := dvd_r1_of_dvd_reducedNum h1 h2 h3 h4 hU1m hU1D hU1X h12 h13 h14 rfl
  have hU2r : U₂ ∣ r₂ := dvd_r1_of_dvd_reducedNum h2 h1 h3 h4 hU2m
    (hrot12 ▸ hU2D)
    (by
      have heq : reducedNum A₂ A₁ A₃ A₄ r₂ r₁ r₃ r₄ = reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ := by
        dsimp only [reducedNum]; rw [← hrot12]; ring
      rwa [heq]) h21 h23 h24 rfl
  have hU3r : U₃ ∣ r₃ := dvd_r1_of_dvd_reducedNum h3 h1 h2 h4 hU3m
    (hswap23 ▸ hU3D)
    (by
      have heq : reducedNum A₃ A₁ A₂ A₄ (-r₃) r₁ (-r₂) r₄ = reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ := by
        dsimp only [reducedNum]; rw [← hswap23]; ring
      rwa [heq]) h31 h32 h34 rfl |> fun h => dvd_neg.mp h
  have hU4r : U₄ ∣ r₄ := dvd_r1_of_dvd_reducedNum h4 h1 h2 h3 hU4m
    (hswap24 ▸ hU4D)
    (by
      have heq : reducedNum A₄ A₁ A₂ A₃ (-r₄) r₁ (-r₂) r₃ = reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ := by
        dsimp only [reducedNum]; rw [← hswap24]; ring
      rwa [heq]) h41 h42 h43 rfl |> fun h => dvd_neg.mp h
  obtain ⟨d1D, d2D, d3D, d4D⟩ := dvd_lcm4_all h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
  obtain ⟨d1D', d2D', d3D', d4D'⟩ := dvd_lcm4_all hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero hA'4m.ne_zero
  have hq : ∀ {A A' Uv Ur : F[X]}, A ≠ 0 → A' ≠ 0 → A = Uv * A' →
      A ∣ lcm4 A₁ A₂ A₃ A₄ → A' ∣ lcm4 A'₁ A'₂ A'₃ A'₄ →
      lcm4 A₁ A₂ A₃ A₄ = Uv * Ur * lcm4 A'₁ A'₂ A'₃ A'₄ →
      lcm4 A₁ A₂ A₃ A₄ / A = Ur * (lcm4 A'₁ A'₂ A'₃ A'₄ / A') :=
    fun {A A' Uv Ur} hAne hA'ne hAeq hAD hA'D' hDeq => mul_left_cancel₀ hAne (by
      calc A * (lcm4 A₁ A₂ A₃ A₄ / A) = lcm4 A₁ A₂ A₃ A₄ := EuclideanDomain.mul_div_cancel' hAne hAD
        _ = Uv * Ur * lcm4 A'₁ A'₂ A'₃ A'₄ := hDeq
        _ = Uv * Ur * (A' * (lcm4 A'₁ A'₂ A'₃ A'₄ / A')) := by rw [EuclideanDomain.mul_div_cancel' hA'ne hA'D']
        _ = (Uv * A') * (Ur * (lcm4 A'₁ A'₂ A'₃ A'₄ / A')) := by ring
        _ = A * (Ur * (lcm4 A'₁ A'₂ A'₃ A'₄ / A')) := by rw [← hAeq])
  have hq1 := hq (Uv := U₁) (Ur := U₂ * U₃ * U₄) h1.ne_zero hA'1m.ne_zero hA1 d1D d1D' (by rw [hD_eq]; ring)
  have hq2 := hq (Uv := U₂) (Ur := U₁ * U₃ * U₄) h2.ne_zero hA'2m.ne_zero hA2 d2D d2D' (by rw [hD_eq]; ring)
  have hq3 := hq (Uv := U₃) (Ur := U₁ * U₂ * U₄) h3.ne_zero hA'3m.ne_zero hA3 d3D d3D' (by rw [hD_eq]; ring)
  have hq4 := hq (Uv := U₄) (Ur := U₁ * U₂ * U₃) h4.ne_zero hA'4m.ne_zero hA4 d4D d4D' (by rw [hD_eq]; ring)
  refine ⟨hU1r, hU2r, hU3r, hU4r, ?_⟩
  have hr1 : r₁ = U₁ * (r₁ / U₁) := (EuclideanDomain.mul_div_cancel' hU1m.ne_zero hU1r).symm
  have hr2 : r₂ = U₂ * (r₂ / U₂) := (EuclideanDomain.mul_div_cancel' hU2m.ne_zero hU2r).symm
  have hr3 : r₃ = U₃ * (r₃ / U₃) := (EuclideanDomain.mul_div_cancel' hU3m.ne_zero hU3r).symm
  have hr4 : r₄ = U₄ * (r₄ / U₄) := (EuclideanDomain.mul_div_cancel' hU4m.ne_zero hU4r).symm
  dsimp only [reducedNum]
  conv_lhs => rw [hq1, hq2, hq3, hq4, hr1, hr2, hr3, hr4]
  ring

theorem sqfree_div_split_four {F : Type*} [Field F]
    {A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ E : F[X]}
    (h1 : A₁.Monic) (h2 : A₂.Monic) (h3 : A₃.Monic) (h4 : A₄.Monic)
    (hEm : E.Monic) (hEsq : Squarefree E)
    (hED : E ∣ lcm4 A₁ A₂ A₃ A₄)
    (hEX : E ∣ reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄) :
    let D := lcm4 A₁ A₂ A₃ A₄
    let C := (A₁ * A₂ * A₃ * A₄) / D
    ∃ (F₀ U₁ U₂ U₃ U₄ A'₁ A'₂ A'₃ A'₄ r'₁ r'₂ r'₃ r'₄ : F[X]),
      F₀.Monic ∧ U₁.Monic ∧ U₂.Monic ∧ U₃.Monic ∧ U₄.Monic ∧
      A'₁.Monic ∧ A'₂.Monic ∧ A'₃.Monic ∧ A'₄.Monic ∧
      F₀ ∣ polyRad C ∧ Squarefree F₀ ∧
      Squarefree U₁ ∧ Squarefree U₂ ∧ Squarefree U₃ ∧ Squarefree U₄ ∧
      E = F₀ * U₁ * U₂ * U₃ * U₄ ∧
      A₁ = U₁ * A'₁ ∧ A₂ = U₂ * A'₂ ∧ A₃ = U₃ * A'₃ ∧ A₄ = U₄ * A'₄ ∧
      r₁ = U₁ * r'₁ ∧ r₂ = U₂ * r'₂ ∧ r₃ = U₃ * r'₃ ∧ r₄ = U₄ * r'₄ ∧
      D = U₁ * U₂ * U₃ * U₄ * lcm4 A'₁ A'₂ A'₃ A'₄ ∧
      (A'₁ * A'₂ * A'₃ * A'₄) / lcm4 A'₁ A'₂ A'₃ A'₄ = C ∧
      F₀ ∣ reducedNum A'₁ A'₂ A'₃ A'₄ r'₁ r'₂ r'₃ r'₄ ∧
      reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ / E =
        reducedNum A'₁ A'₂ A'₃ A'₄ r'₁ r'₂ r'₃ r'₄ / F₀ ∧
      IsCoprime (U₁ * U₂ * U₃ * U₄) C ∧
      IsCoprime U₁ A₂ ∧ IsCoprime U₁ A₃ ∧ IsCoprime U₁ A₄ ∧
      IsCoprime U₂ A₁ ∧ IsCoprime U₂ A₃ ∧ IsCoprime U₂ A₄ ∧
      IsCoprime U₃ A₁ ∧ IsCoprime U₃ A₂ ∧ IsCoprime U₃ A₄ ∧
      IsCoprime U₄ A₁ ∧ IsCoprime U₄ A₂ ∧ IsCoprime U₄ A₃ := by
  dsimp only
  obtain ⟨F₀, U₁, U₂, U₃, U₄, A'₁, A'₂, A'₃, A'₄,
    hF₀m, hU1m, hU2m, hU3m, hU4m, hA'1m, hA'2m, hA'3m, hA'4m,
    hF₀R, hF₀sq, hU1sq, hU2sq, hU3sq, hU4sq, hE_eq,
    hA1, hA2, hA3, hA4, hD_eq, hC_eq, hUC,
    h12, h13, h14, h21, h23, h24, h31, h32, h34, h41, h42, h43⟩ :=
    sqfree_div_split_U h1 h2 h3 h4 hEm hEsq hED
  have hUm : (U₁ * U₂ * U₃ * U₄).Monic := ((hU1m.mul hU2m).mul hU3m).mul hU4m
  obtain ⟨hU1r, hU2r, hU3r, hU4r, hX_eq⟩ := sqfree_div_split_r h1 h2 h3 h4 hU1m hU2m hU3m hU4m
    hA'1m hA'2m hA'3m hA'4m hA1 hA2 hA3 hA4 hD_eq
    (dvd_trans (hE_eq ▸ ⟨F₀ * U₂ * U₃ * U₄, by ring⟩) hED)
    (dvd_trans (hE_eq ▸ ⟨F₀ * U₁ * U₃ * U₄, by ring⟩) hED)
    (dvd_trans (hE_eq ▸ ⟨F₀ * U₁ * U₂ * U₄, by ring⟩) hED)
    (dvd_trans (hE_eq ▸ ⟨F₀ * U₁ * U₂ * U₃, by ring⟩) hED)
    (dvd_trans (hE_eq ▸ ⟨F₀ * U₂ * U₃ * U₄, by ring⟩) hEX)
    (dvd_trans (hE_eq ▸ ⟨F₀ * U₁ * U₃ * U₄, by ring⟩) hEX)
    (dvd_trans (hE_eq ▸ ⟨F₀ * U₁ * U₂ * U₄, by ring⟩) hEX)
    (dvd_trans (hE_eq ▸ ⟨F₀ * U₁ * U₂ * U₃, by ring⟩) hEX)
    h12 h13 h14 h21 h23 h24 h31 h32 h34 h41 h42 h43
  have hF0X' : F₀ ∣ reducedNum A'₁ A'₂ A'₃ A'₄ (r₁ / U₁) (r₂ / U₂) (r₃ / U₃) (r₄ / U₄) :=
    (mul_dvd_mul_iff_left hUm.ne_zero).mp (by
      rw [← hX_eq, show (U₁ * U₂ * U₃ * U₄) * F₀ = E by rw [hE_eq]; ring]; exact hEX)
  have hXdiv : reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ / E =
      reducedNum A'₁ A'₂ A'₃ A'₄ (r₁ / U₁) (r₂ / U₂) (r₃ / U₃) (r₄ / U₄) / F₀ :=
    mul_left_cancel₀ hEm.ne_zero (by
      rw [EuclideanDomain.mul_div_cancel' hEm.ne_zero hEX, hX_eq,
        show E = (U₁ * U₂ * U₃ * U₄) * F₀ by rw [hE_eq]; ring,
        show (U₁ * U₂ * U₃ * U₄) * F₀ * (reducedNum A'₁ A'₂ A'₃ A'₄ (r₁ / U₁) (r₂ / U₂) (r₃ / U₃) (r₄ / U₄) / F₀) =
          (U₁ * U₂ * U₃ * U₄) * (F₀ * (reducedNum A'₁ A'₂ A'₃ A'₄ (r₁ / U₁) (r₂ / U₂) (r₃ / U₃) (r₄ / U₄) / F₀)) by ring,
        EuclideanDomain.mul_div_cancel' hF₀m.ne_zero hF0X'])
  exact ⟨F₀, U₁, U₂, U₃, U₄, A'₁, A'₂, A'₃, A'₄, r₁ / U₁, r₂ / U₂, r₃ / U₃, r₄ / U₄,
    hF₀m, hU1m, hU2m, hU3m, hU4m, hA'1m, hA'2m, hA'3m, hA'4m,
    hF₀R, hF₀sq, hU1sq, hU2sq, hU3sq, hU4sq, hE_eq,
    hA1, hA2, hA3, hA4,
    (EuclideanDomain.mul_div_cancel' hU1m.ne_zero hU1r).symm,
    (EuclideanDomain.mul_div_cancel' hU2m.ne_zero hU2r).symm,
    (EuclideanDomain.mul_div_cancel' hU3m.ne_zero hU3r).symm,
    (EuclideanDomain.mul_div_cancel' hU4m.ne_zero hU4r).symm,
    hD_eq, hC_eq, hF0X', hXdiv, hUC,
    h12, h13, h14, h21, h23, h24, h31, h32, h34, h41, h42, h43⟩


end StrongDiffUnconditional

end
end OddTwin.Char3Prop26Final


end
