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
theorem q_ndvd_fixed_g_bound [Fintype F]
    {a H τ j i g v₀ f₀ ℓ J : ℕ}
    (hHa : H ≤ a) (hτa : τ ≤ a) (hτ2H : τ ≤ 2 * H)
    (hj : j < τ) (_hi_le_a : i ≤ a) (hvg : v₀ ≤ g) (hℓ_hi : ℓ ≤ a + H + i)
    (hJj : J ≤ j + 1)
    (u s : Fin 4 → ℕ)
    (hu_le : ∀ ν, u ν < H) (hs_le : ∀ ν, s ν ≤ a - u ν)
    (hdD_pos : J ≤ (4 * a - g - (u 0 + u 1 + u 2 + u 3)) + H - a)
    (h2v : 2 * v₀ ≤ s 0 + s 1 + s 2 + s 3)
    (hvS : ∀ ν : Fin 4, v₀ ≤ (s 0 + s 1 + s 2 + s 3) - s ν)
    (hgS : ∀ ν : Fin 4, g ≤ (s 0 + s 1 + s 2 + s 3) - s ν)
    (hg_le_S0 : g ≤ s 0 + s 1 + s 2 + s 3)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (α : M F a → ℂ)
    {F₀ Q : F[X]} (hF₀m : F₀.Monic) (hF₀d : F₀.natDegree = f₀)
    (hQm : Q.Monic) (hQd : Q.natDegree = ℓ)
    (U gpoly : Fin 4 → F[X])
    (hUm : ∀ ν, (U ν).Monic) (hUd : ∀ ν, (U ν).natDegree = u ν)
    (hgm : ∀ ν, (gpoly ν).Monic) (hgd : ∀ ν, (gpoly ν).natDegree = s ν)
    (hGlcm_deg : (lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3)).natDegree = (s 0 + s 1 + s 2 + s 3) - g)
    (hQndvd : ¬ Q ∣ lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3))
    (hF₀_dvd_G : F₀ ∣ lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3))
    (_hU_cop : ∀ ν μ : Fin 4, ν ≠ μ → IsCoprime (U ν) (U μ))
    {B_α Cdiv Cρ Cr0 ε₁ : ℝ}
    (hBα : 0 ≤ B_α) (hCdiv : 1 ≤ Cdiv) (hCρ : 0 < Cρ) (hCr0 : 0 < Cr0) (hε₁ : 0 ≤ ε₁)
    (hα : ∀ A : M F a, ‖α A‖ ≤ B_α)
    (hdiv : ∀ f : F[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (f.natDegree : ℝ)))
    (hρ : (reflRho a)⁻¹ ^ i ≤ Cρ * (Fintype.card F : ℝ) ^ (ε₁ * (a : ℝ)))
    (hr0 : ∀ f : F[X], f ≠ 0 → f.natDegree ≤ a →
      (reflR0 a) ^ (AsymmetricRough.factorSet f).card ≤ Cr0 * (Fintype.card F : ℝ) ^ (ε₁ * (a : ℝ))) :
    let uStar := u 0 + u 1 + u 2 + u 3
    let dD' := 4 * a - g - uStar
    let U_all := U 0 * U 1 * U 2 * U 3
    let G_lcm := lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3)
    let U_other (ν : Fin 4) : F[X] := ∏ μ ∈ (Finset.univ : Finset (Fin 4)).filter (· ≠ ν), U μ
    let AllB4 :=
      ((Finset.univ : Finset (M F (a - u 0 - s 0))).filter (fun B => IsCoprime B.val (U_other 0 * G_lcm * Q))) ×ˢ
      (((Finset.univ : Finset (M F (a - u 1 - s 1))).filter (fun B => IsCoprime B.val (U_other 1 * G_lcm * Q))) ×ˢ
       (((Finset.univ : Finset (M F (a - u 2 - s 2))).filter (fun B => IsCoprime B.val (U_other 2 * G_lcm * Q))) ×ˢ
        ((Finset.univ : Finset (M F (a - u 3 - s 3))).filter (fun B => IsCoprime B.val (U_other 3 * G_lcm * Q)))))
    let GoodB4 := AllB4.filter fun B =>
      IsCoprime B.1.val B.2.1.val ∧ IsCoprime B.1.val B.2.2.1.val ∧ IsCoprime B.1.val B.2.2.2.val ∧
      IsCoprime B.2.1.val B.2.2.1.val ∧ IsCoprime B.2.1.val B.2.2.2.val ∧ IsCoprime B.2.2.1.val B.2.2.2.val
    let GoodR4 := (Finset.univ : Finset (V F (H - u 0) × V F (H - u 1) × V F (H - u 2) × V F (H - u 3))).filter fun r =>
      r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0
    let mkA (ν : Fin 4) (B : F[X]) (hBm : B.Monic) (hBd : B.natDegree = a - u ν - s ν) : M F a :=
      ⟨U ν * gpoly ν * B, ((hUm ν).mul (hgm ν)).mul hBm, by
        rw [((hUm ν).mul (hgm ν)).natDegree_mul hBm, (hUm ν).natDegree_mul (hgm ν), hUd ν, hgd ν, hBd]
        have := hu_le ν; have := hs_le ν; omega⟩
    let mkR (ν : Fin 4) (r : V F (H - u ν)) : V F H :=
      ⟨U ν * r.val, Polynomial.mem_degreeLT.mpr (by
        by_cases hz : r.val = 0
        · simp [hz]
        · have hlt : r.val.natDegree < H - u ν := by
            have := Polynomial.mem_degreeLT.mp r.2; rwa [degree_eq_natDegree hz, Nat.cast_lt] at this
          rw [degree_eq_natDegree (mul_ne_zero (hUm ν).ne_zero hz), natDegree_mul (hUm ν).ne_zero hz, hUd ν, Nat.cast_lt]
          have := hu_le ν; omega)⟩
    let q : ℝ := Fintype.card F
    ‖∑ B ∈ GoodB4,
        (smoothCount (F := F) (U_all * G_lcm * B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) i : ℂ) *
        ∑ r ∈ GoodR4,
          let X' := reducedNum (gpoly 0 * B.1.val) (gpoly 1 * B.2.1.val) (gpoly 2 * B.2.2.1.val) (gpoly 3 * B.2.2.2.val)
            r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
          if X' ∈ V F (dD' + H - a - J) ∧ F₀ ∣ X' then
            refl4Coeff ψ α
              (mkA 0 B.1.val B.1.2.1 B.1.2.2, mkR 0 r.1)
              (mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2, mkR 1 r.2.1)
              (mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2, mkR 2 r.2.2.1)
              (mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2, mkR 3 r.2.2.2) *
            (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
              ∑ d ∈ (monicDivisors Q).filter (fun d => d ∣ X' / F₀),
                (moebius F (Q / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
          else 0‖ ≤
      Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
        q ^ (13 * ε₁ * (a : ℝ) + 2 * ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) *
        q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀ : ℤ) - (ℓ : ℤ) - (uStar : ℤ) - (τ : ℤ)) := by
  classical
  dsimp only
  set uStar := u 0 + u 1 + u 2 + u 3
  set dD' := 4 * a - g - uStar
  set U_all := U 0 * U 1 * U 2 * U 3
  set G_lcm := lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3)
  set L := F₀ * Q
  let U_other (ν : Fin 4) : F[X] := ∏ μ ∈ (Finset.univ : Finset (Fin 4)).filter (· ≠ ν), U μ
  let AllB4 :=
    ((Finset.univ : Finset (M F (a - u 0 - s 0))).filter (fun B => IsCoprime B.val (U_other 0 * G_lcm * Q))) ×ˢ
    (((Finset.univ : Finset (M F (a - u 1 - s 1))).filter (fun B => IsCoprime B.val (U_other 1 * G_lcm * Q))) ×ˢ
     (((Finset.univ : Finset (M F (a - u 2 - s 2))).filter (fun B => IsCoprime B.val (U_other 2 * G_lcm * Q))) ×ˢ
      ((Finset.univ : Finset (M F (a - u 3 - s 3))).filter (fun B => IsCoprime B.val (U_other 3 * G_lcm * Q)))))
  let GoodB4 := AllB4.filter fun B =>
    IsCoprime B.1.val B.2.1.val ∧ IsCoprime B.1.val B.2.2.1.val ∧ IsCoprime B.1.val B.2.2.2.val ∧
    IsCoprime B.2.1.val B.2.2.1.val ∧ IsCoprime B.2.1.val B.2.2.2.val ∧ IsCoprime B.2.2.1.val B.2.2.2.val
  let GoodR4 := (Finset.univ : Finset (V F (H - u 0) × V F (H - u 1) × V F (H - u 2) × V F (H - u 3))).filter fun r =>
    r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0
  let mkA (ν : Fin 4) (B : F[X]) (hBm : B.Monic) (hBd : B.natDegree = a - u ν - s ν) : M F a :=
    ⟨U ν * gpoly ν * B, ((hUm ν).mul (hgm ν)).mul hBm, by
      rw [((hUm ν).mul (hgm ν)).natDegree_mul hBm, (hUm ν).natDegree_mul (hgm ν), hUd ν, hgd ν, hBd]
      have := hu_le ν; have := hs_le ν; omega⟩
  let mkR (ν : Fin 4) (r : V F (H - u ν)) : V F H :=
    ⟨U ν * r.val, Polynomial.mem_degreeLT.mpr (by
      by_cases hz : r.val = 0
      · simp [hz]
      · have hlt : r.val.natDegree < H - u ν := by
          have := Polynomial.mem_degreeLT.mp r.2; rwa [degree_eq_natDegree hz, Nat.cast_lt] at this
        rw [degree_eq_natDegree (mul_ne_zero (hUm ν).ne_zero hz), natDegree_mul (hUm ν).ne_zero hz, hUd ν, Nat.cast_lt]
        have := hu_le ν; omega)⟩
  let q : ℝ := Fintype.card F
  have hq0 : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hqC_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hUall_m : U_all.Monic := (((hUm 0).mul (hUm 1)).mul (hUm 2)).mul (hUm 3)
  have hGm : G_lcm.Monic := lcm4_monic (hgm 0).ne_zero (hgm 1).ne_zero (hgm 2).ne_zero (hgm 3).ne_zero
  have hLm : L.Monic := hF₀m.mul hQm
  have hLd : L.natDegree = f₀ + ℓ := by rw [hF₀m.natDegree_mul hQm, hF₀d, hQd]
  have hUG_m : (U_all * G_lcm).Monic := hUall_m.mul hGm
  have hUG_d : (U_all * G_lcm).natDegree = 4 * a - g - (4 * a - uStar - (s 0 + s 1 + s 2 + s 3)) := by
    rw [hUall_m.natDegree_mul hGm, hGlcm_deg,
      (((hUm 0).mul (hUm 1)).mul (hUm 2)).natDegree_mul (hUm 3),
      ((hUm 0).mul (hUm 1)).natDegree_mul (hUm 2),
      (hUm 0).natDegree_mul (hUm 1), hUd 0, hUd 1, hUd 2, hUd 3]
    have h0 := hs_le 0; have h1 := hs_le 1; have h2 := hs_le 2; have h3 := hs_le 3
    have hu0 := hu_le 0; have hu1 := hu_le 1; have hu2 := hu_le 2; have hu3 := hu_le 3
    omega
  -- Fixed primes `P_fix := factorSet (U_all * G_lcm * Q)` and free primes `P_all`.
  let P_fix : Finset F[X] := AsymmetricRough.factorSet (U_all * G_lcm * Q)
  let P_all : Finset F[X] := monicIrredsUpTo F a \ P_fix
  let M_F : ℕ := i * (4 * a - g + 1) + 1
  have hMF_pos : (0 : ℝ) < (M_F : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hρb := reflRho_bounds a
  have hρpos : 0 < reflRho a := by linarith [hρb.1]
  let r₀ : ℝ := reflR0 a
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀, reflR0]; have := le_max_left (2 : ℝ) (Real.log ((a : ℝ) + 2)); linarith
  let z (m : Fin M_F) : ℂ :=
    (reflRho a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (M_F : ℂ))
  let w (m : Fin M_F) (π : F[X]) : ℂ :=
    ∑ e ∈ range (i + 1), (z m) ^ (e * π.natDegree)
  have hzm_norm : ∀ m : Fin M_F, ‖z m‖ = reflRho a := fun m => by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρpos.le]
    have he : ‖Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (M_F : ℂ))‖ = 1 := by
      rw [show (2 * Real.pi * Complex.I * (m.val : ℂ) / (M_F : ℂ) : ℂ) =
        ((2 * Real.pi * (m.val : ℝ) / (M_F : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [he, mul_one]
  have hw_le_r10 : ∀ (m : Fin M_F) (π : F[X]), Irreducible π → ‖w m π‖ ≤ r₀ / 10 := fun m π hpi =>
    norm_geom_trunc_reflRho_le (a := a) (i := i) hpi.natDegree_pos (hzm_norm m).le
  have hP_all_irred : ∀ π : ↥P_all, Irreducible π.1 := fun π => by
    have hmem := (Finset.mem_sdiff.mp π.2).1
    unfold monicIrredsUpTo at hmem
    obtain ⟨_, _, hmem'⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hmem'
    rw [← hpeq]; exact (Finset.mem_filter.mp hp).2
  have hw_le_half : ∀ (m : Fin M_F) (π : ↥P_all), ‖w m π.1‖ ≤ r₀ / 2 := fun m π =>
    (hw_le_r10 m π.1 (hP_all_irred π)).trans (by linarith)
  -- `S_of B` maps `B : F[X]` to its free prime factors inside `↥P_all`.
  let S_of (B : F[X]) : Finset ↥P_all :=
    P_all.attach.filter fun π => π.1 ∈ AsymmetricRough.factorSet B
  let P_prob (m : Fin M_F) (ms : ↥P_all → Fin 6) : ℝ :=
    ∏ π : ↥P_all, sixthProb r₀ (w m π.1) (ms π)
  let ξ_prod (ms : ↥P_all → Fin 6) (B : F[X]) : ℂ :=
    ∏ π ∈ S_of B, ((r₀ : ℂ) * sixthRoot (ms π))
  let ξ_root (ms : ↥P_all → Fin 6) (B : F[X]) : ℂ :=
    ∏ π ∈ S_of B, sixthRoot (ms π)
  -- Helper: coprimality to `gpoly 0 * gpoly 1 * gpoly 2 * gpoly 3` and `F₀ * Q` from `IsCoprime B (U_other ν * G_lcm * Q)`.
  have hB_cop_g : ∀ {ν : Fin 4} {B : F[X]}, IsCoprime B (U_other ν * G_lcm * Q) →
      IsCoprime B (gpoly 0 * gpoly 1 * gpoly 2 * gpoly 3) := fun {ν B} hcop => by
    have hG : IsCoprime B G_lcm := hcop.of_mul_right_left.of_mul_right_right
    obtain ⟨dg0, dg1, dg2, dg3⟩ := dvd_lcm4_all (hgm 0).ne_zero (hgm 1).ne_zero (hgm 2).ne_zero (hgm 3).ne_zero
    have hc : ∀ {x : F[X]}, x ∣ G_lcm → IsCoprime B x := fun hd => (isCoprime_of_dvd_coprime hG.symm hd).symm
    exact (((hc dg0).mul_right (hc dg1)).mul_right (hc dg2)).mul_right (hc dg3)
  have hB_cop_L : ∀ {ν : Fin 4} {B : F[X]}, IsCoprime B (U_other ν * G_lcm * Q) →
      IsCoprime B L := fun {ν B} hcop => by
    have hG : IsCoprime B G_lcm := hcop.of_mul_right_left.of_mul_right_right
    have hQ : IsCoprime B Q := hcop.of_mul_right_right
    have hF₀ : IsCoprime B F₀ := (isCoprime_of_dvd_coprime hG.symm hF₀_dvd_G).symm
    exact hF₀.mul_right hQ
  have hB_cop_Q : ∀ {ν : Fin 4} {B : F[X]}, IsCoprime B (U_other ν * G_lcm * Q) →
      IsCoprime B Q := fun hcop => hcop.of_mul_right_right
  have hB_cop_U : ∀ {ν μ : Fin 4} {B : F[X]}, ν ≠ μ → IsCoprime B (U_other ν * G_lcm * Q) →
      IsCoprime B (U μ) := fun {ν μ B} hne hcop => by
    have hU : IsCoprime B (U_other ν) := hcop.of_mul_right_left.of_mul_right_left
    have hd : U μ ∣ U_other ν := Finset.dvd_prod_of_mem U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩)
    exact (isCoprime_of_dvd_coprime hU.symm hd).symm
  -- Inner sum for a fixed `B ∈ GoodB4` expressed via `q_ndvd_B_term_eq`.
  let R_set (ν : Fin 4) := (Finset.univ : Finset (V F (H - u ν))).filter (fun r => r.val ≠ 0)
  let innerSum (θ : V F J) (Y : V F L.natDegree) (B0 : M F (a - u 0 - s 0)) (B1 : M F (a - u 1 - s 1))
      (B2 : M F (a - u 2 - s 2)) (B3 : M F (a - u 3 - s 3)) : ℂ :=
    (α (mkA 0 B0.val B0.2.1 B0.2.2) * ∑ r ∈ R_set 0,
      ψ (-(r.val.coeff (H - u 0 - 1))) *
      residueChar F ψ L ((G_lcm / gpoly 0) * Y.val * r.val * modInv B0.val L) *
      residueChar F ψ (gpoly 0 * B0.val) (X ^ (a - H) * θ.val * r.val)) *
    (α (mkA 1 B1.val B1.2.1 B1.2.2) * ∑ r ∈ R_set 1,
      ψ (-(r.val.coeff (H - u 1 - 1))) *
      residueChar F ψ L ((G_lcm / gpoly 1) * Y.val * r.val * modInv B1.val L) *
      residueChar F ψ (gpoly 1 * B1.val) (X ^ (a - H) * θ.val * r.val)) *
    (conj (α (mkA 2 B2.val B2.2.1 B2.2.2)) * ∑ r ∈ R_set 2,
      ψ (-(r.val.coeff (H - u 2 - 1))) *
      residueChar F ψ L ((G_lcm / gpoly 2) * Y.val * r.val * modInv B2.val L) *
      residueChar F ψ (gpoly 2 * B2.val) (X ^ (a - H) * θ.val * r.val)) *
    (conj (α (mkA 3 B3.val B3.2.1 B3.2.2)) * ∑ r ∈ R_set 3,
      ψ (-(r.val.coeff (H - u 3 - 1))) *
      residueChar F ψ L ((G_lcm / gpoly 3) * Y.val * r.val * modInv B3.val L) *
      residueChar F ψ (gpoly 3 * B3.val) (X ^ (a - H) * θ.val * r.val))
  let S_Y := (Finset.univ : Finset (V F L.natDegree)).filter (fun Y => IsCoprime Y.val Q)
  -- Express `smoothCount` for every `B ∈ GoodB4` via discrete Fourier + sixth-root decoupling.
  have hexpand_B : ∀ B ∈ GoodB4,
      (smoothCount (F := F) (U_all * G_lcm * B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) i : ℂ) =
        (M_F : ℂ)⁻¹ * ∑ m : Fin M_F,
          ((z m)⁻¹ ^ i * ∏ π ∈ AsymmetricRough.factorSet (U_all * G_lcm), w m π) *
          ∑ ms : ↥P_all → Fin 6, (P_prob m ms : ℂ) *
            (ξ_prod ms B.1.val * ξ_prod ms B.2.1.val * ξ_prod ms B.2.2.1.val * ξ_prod ms B.2.2.2.val) := by
    intro B hB
    obtain ⟨hBall, hc12, hc13, hc14, hc23, hc24, hc34⟩ := Finset.mem_filter.mp hB
    obtain ⟨hb0, hb123⟩ := Finset.mem_product.mp hBall
    obtain ⟨hb1, hb23⟩ := Finset.mem_product.mp hb123
    obtain ⟨hb2, hb3⟩ := Finset.mem_product.mp hb23
    have hcQ0 := hB_cop_Q (Finset.mem_filter.mp hb0).2
    have hcQ1 := hB_cop_Q (Finset.mem_filter.mp hb1).2
    have hcQ2 := hB_cop_Q (Finset.mem_filter.mp hb2).2
    have hcQ3 := hB_cop_Q (Finset.mem_filter.mp hb3).2
    set Dtot := U_all * G_lcm * B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val
    have hDtot_m : Dtot.Monic := (((hUG_m.mul B.1.2.1).mul B.2.1.2.1).mul B.2.2.1.2.1).mul B.2.2.2.2.1
    have hDtot_deg : Dtot.natDegree = 4 * a - g := by
      dsimp only [Dtot]
      rw [((((hUG_m.mul B.1.2.1).mul B.2.1.2.1).mul B.2.2.1.2.1).natDegree_mul B.2.2.2.2.1),
        (((hUG_m.mul B.1.2.1).mul B.2.1.2.1).natDegree_mul B.2.2.1.2.1),
        ((hUG_m.mul B.1.2.1).natDegree_mul B.2.1.2.1),
        hUG_m.natDegree_mul B.1.2.1, hUG_d, B.1.2.2, B.2.1.2.2, B.2.2.1.2.2, B.2.2.2.2.2]
      have h0 := hs_le 0; have h1 := hs_le 1; have h2 := hs_le 2; have h3 := hs_le 3
      have hu0 := hu_le 0; have hu1 := hu_le 1; have hu2 := hu_le 2; have hu3 := hu_le 3
      omega
    have hF := smoothCount_eq_discrete_fourier (F := F) hDtot_m.ne_zero i hρpos
    dsimp only at hF
    rw [hDtot_deg] at hF
    rw [hF]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    have hdisj_S : Disjoint (S_of B.1.val) (S_of B.2.1.val) ∧ Disjoint (S_of B.1.val) (S_of B.2.2.1.val) ∧
        Disjoint (S_of B.1.val) (S_of B.2.2.2.val) ∧ Disjoint (S_of B.2.1.val) (S_of B.2.2.1.val) ∧
        Disjoint (S_of B.2.1.val) (S_of B.2.2.2.val) ∧ Disjoint (S_of B.2.2.1.val) (S_of B.2.2.2.val) := by
      have hd : ∀ {x y : F[X]}, x ≠ 0 → y ≠ 0 → IsCoprime x y → Disjoint (S_of x) (S_of y) :=
        fun hx hy hc => Finset.disjoint_left.mpr fun π h1 h2 =>
          Finset.disjoint_left.mp (disjoint_factorSet_of_isCoprime hx hy hc)
            (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      exact ⟨hd B.1.2.1.ne_zero B.2.1.2.1.ne_zero hc12, hd B.1.2.1.ne_zero B.2.2.1.2.1.ne_zero hc13,
        hd B.1.2.1.ne_zero B.2.2.2.2.1.ne_zero hc14, hd B.2.1.2.1.ne_zero B.2.2.1.2.1.ne_zero hc23,
        hd B.2.1.2.1.ne_zero B.2.2.2.2.1.ne_zero hc24, hd B.2.2.1.2.1.ne_zero B.2.2.2.2.1.ne_zero hc34⟩
    have hexp6 := expect_prod_sixth_four hr₀_pos (fun π : ↥P_all => w m π.1)
      (S_of B.1.val) (S_of B.2.1.val) (S_of B.2.2.1.val) (S_of B.2.2.2.val)
    rw [ite_eq_left hdisj_S] at hexp6
    rw [show (∑ ms : ↥P_all → Fin 6, (P_prob m ms : ℂ) * _) =
        ∏ π ∈ S_of B.1.val ∪ S_of B.2.1.val ∪ S_of B.2.2.1.val ∪ S_of B.2.2.2.val, w m π.1 from hexp6]
    have hprod_eq : (∏ π ∈ AsymmetricRough.factorSet Dtot, w m π) =
        (∏ π ∈ AsymmetricRough.factorSet (U_all * G_lcm), w m π) *
        ∏ π ∈ S_of B.1.val ∪ S_of B.2.1.val ∪ S_of B.2.2.1.val ∪ S_of B.2.2.2.val, w m π.1 := by
      have hU_eq : (∏ π ∈ S_of B.1.val ∪ S_of B.2.1.val ∪ S_of B.2.2.1.val ∪ S_of B.2.2.2.val, w m π.1) =
          ∏ π ∈ (AsymmetricRough.factorSet (B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) \ P_fix), w m π := by
        let T := AsymmetricRough.factorSet (B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) \ P_fix
        refine Finset.prod_bij (fun π _ => π.1) ?_ ?_ ?_ ?_
        · intro π hπ
          have hmem : π.1 ∈ AsymmetricRough.factorSet B.1.val ∨ π.1 ∈ AsymmetricRough.factorSet B.2.1.val ∨
              π.1 ∈ AsymmetricRough.factorSet B.2.2.1.val ∨ π.1 ∈ AsymmetricRough.factorSet B.2.2.2.val := by
            simp only [Finset.mem_union] at hπ
            rcases hπ with ((h | h) | h) | h
            · exact Or.inl (Finset.mem_filter.mp h).2
            · exact Or.inr (Or.inl (Finset.mem_filter.mp h).2)
            · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mp h).2))
            · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mp h).2))
          refine Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp π.2).2⟩
          rw [factorSet_mul_eq (((B.1.2.1.mul B.2.1.2.1).mul B.2.2.1.2.1).ne_zero) B.2.2.2.2.1.ne_zero,
            factorSet_mul_eq ((B.1.2.1.mul B.2.1.2.1).ne_zero) B.2.2.1.2.1.ne_zero,
            factorSet_mul_eq B.1.2.1.ne_zero B.2.1.2.1.ne_zero]
          rcases hmem with h | h | h | h
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
          · exact Finset.mem_union_right _ h
        · intro π₁ _ π₂ _ h; exact Subtype.ext h
        · intro p hp
          obtain ⟨hpB, hpnot⟩ := Finset.mem_sdiff.mp hp
          rw [factorSet_mul_eq (((B.1.2.1.mul B.2.1.2.1).mul B.2.2.1.2.1).ne_zero) B.2.2.2.2.1.ne_zero,
            factorSet_mul_eq ((B.1.2.1.mul B.2.1.2.1).ne_zero) B.2.2.1.2.1.ne_zero,
            factorSet_mul_eq B.1.2.1.ne_zero B.2.1.2.1.ne_zero] at hpB
          have hpin : p ∈ P_all := by
            refine Finset.mem_sdiff.mpr ⟨?_, hpnot⟩
            simp only [Finset.mem_union] at hpB
            rcases hpB with ((h | h) | h) | h
            · exact factorSet_subset_monicIrredsUpTo B.1.2.1 (by rw [B.1.2.2]; omega) h
            · exact factorSet_subset_monicIrredsUpTo B.2.1.2.1 (by rw [B.2.1.2.2]; omega) h
            · exact factorSet_subset_monicIrredsUpTo B.2.2.1.2.1 (by rw [B.2.2.1.2.2]; omega) h
            · exact factorSet_subset_monicIrredsUpTo B.2.2.2.2.1 (by rw [B.2.2.2.2.2]; omega) h
          refine ⟨⟨p, hpin⟩, ?_, rfl⟩
          simp only [Finset.mem_union, S_of, Finset.mem_filter, Finset.mem_attach, true_and] at hpB ⊢
          exact hpB
        · intro _ _; rfl
      rw [hU_eq, ← Finset.prod_union (by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact (Finset.mem_sdiff.mp hp2).2 (by
          dsimp only [P_fix]
          rw [factorSet_mul_eq hUG_m.ne_zero hQm.ne_zero]
          exact Finset.mem_union_left _ hp1))]
      congr 1
      ext p
      have hfd : AsymmetricRough.factorSet Dtot =
          AsymmetricRough.factorSet (U_all * G_lcm) ∪
          AsymmetricRough.factorSet (B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) := by
        dsimp only [Dtot]
        rw [show U_all * G_lcm * B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val =
            (U_all * G_lcm) * (B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) by ring]
        exact factorSet_mul_eq hUG_m.ne_zero ((((B.1.2.1.mul B.2.1.2.1).mul B.2.2.1.2.1).mul B.2.2.2.2.1).ne_zero)
      rw [hfd, Finset.mem_union, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · by_cases hpf : p ∈ P_fix
          · have hnotQ : p ∉ AsymmetricRough.factorSet Q := by
              intro hpQ
              have hcB := ((hcQ0.mul_left hcQ1).mul_left hcQ2).mul_left hcQ3
              exact Finset.disjoint_left.mp (disjoint_factorSet_of_isCoprime
                ((((B.1.2.1.mul B.2.1.2.1).mul B.2.2.1.2.1).mul B.2.2.2.2.1).ne_zero) hQm.ne_zero hcB) h hpQ
            dsimp only [P_fix] at hpf
            rw [factorSet_mul_eq hUG_m.ne_zero hQm.ne_zero, Finset.mem_union] at hpf
            exact Or.inl (hpf.resolve_right hnotQ)
          · exact Or.inr ⟨h, hpf⟩
      · rintro (h | ⟨h, _⟩); exact Or.inl h; exact Or.inr h
    rw [hprod_eq]; ring
  -- Also prove that for `B ∈ AllB4 \ GoodB4`, the sixth-root expectation is `0`!
  have hvanish_bad : ∀ B ∈ AllB4, B ∉ GoodB4 → ∀ m : Fin M_F,
      (∑ ms : ↥P_all → Fin 6, (P_prob m ms : ℂ) *
        (ξ_prod ms B.1.val * ξ_prod ms B.2.1.val * ξ_prod ms B.2.2.1.val * ξ_prod ms B.2.2.2.val)) = 0 := by
    intro B hBall hBnot m
    have hexp6 := expect_prod_sixth_four hr₀_pos (fun π : ↥P_all => w m π.1)
      (S_of B.1.val) (S_of B.2.1.val) (S_of B.2.2.1.val) (S_of B.2.2.2.val)
    rw [show (∑ ms : ↥P_all → Fin 6, (P_prob m ms : ℂ) * _) = _ from hexp6]
    refine ite_eq_right ?_
    intro ⟨h12, h13, h14, h23, h24, h34⟩
    obtain ⟨hb0, hb123⟩ := Finset.mem_product.mp hBall
    obtain ⟨hb1, hb23⟩ := Finset.mem_product.mp hb123
    obtain ⟨hb2, hb3⟩ := Finset.mem_product.mp hb23
    have hcop_pair : ∀ {ν μ : Fin 4} {x : M F (a - u ν - s ν)} {z : M F (a - u μ - s μ)},
        ν ≠ μ →
        IsCoprime x.val (U_other ν * G_lcm * Q) →
        IsCoprime z.val (U_other μ * G_lcm * Q) →
        Disjoint (S_of x.val) (S_of z.val) → IsCoprime x.val z.val :=
      fun {ν μ x z} hne hcx hcz hdisj => by
        refine isCoprime_of_disjoint_factorSet x.2.1.ne_zero z.2.1.ne_zero ?_
        rw [Finset.disjoint_left]
        intro p hpx hpz
        have hnot_GQ : p ∉ AsymmetricRough.factorSet (G_lcm * Q) := by
          intro hpgq
          have hc : IsCoprime x.val (G_lcm * Q) := by
            rw [show U_other ν * G_lcm * Q = U_other ν * (G_lcm * Q) by ring] at hcx
            exact hcx.of_mul_right_right
          exact Finset.disjoint_left.mp (disjoint_factorSet_of_isCoprime x.2.1.ne_zero (hGm.mul hQm).ne_zero hc) hpx hpgq
        have hnot_U : p ∉ AsymmetricRough.factorSet U_all := by
          intro hpu
          have hmem : p ∈ AsymmetricRough.factorSet (U 0) ∨ p ∈ AsymmetricRough.factorSet (U 1) ∨
              p ∈ AsymmetricRough.factorSet (U 2) ∨ p ∈ AsymmetricRough.factorSet (U 3) := by
            dsimp only [U_all] at hpu
            rw [factorSet_mul_eq (((hUm 0).mul (hUm 1)).mul (hUm 2)).ne_zero (hUm 3).ne_zero,
              factorSet_mul_eq ((hUm 0).mul (hUm 1)).ne_zero (hUm 2).ne_zero,
              factorSet_mul_eq (hUm 0).ne_zero (hUm 1).ne_zero] at hpu
            simp only [Finset.mem_union] at hpu
            rcases hpu with ((h | h) | h) | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
          have hcontra : ∀ idx : Fin 4, p ∈ AsymmetricRough.factorSet (U idx) → False := fun idx hpi => by
            by_cases hidx : idx = ν
            · have hne' : μ ≠ idx := hidx ▸ hne.symm
              exact Finset.disjoint_left.mp (disjoint_factorSet_of_isCoprime z.2.1.ne_zero (hUm idx).ne_zero
                (hB_cop_U hne' hcz)) hpz hpi
            · exact Finset.disjoint_left.mp (disjoint_factorSet_of_isCoprime x.2.1.ne_zero (hUm idx).ne_zero
                (hB_cop_U (Ne.symm hidx) hcx)) hpx hpi
          rcases hmem with h | h | h | h
          · exact hcontra 0 h
          · exact hcontra 1 h
          · exact hcontra 2 h
          · exact hcontra 3 h
        have hp_not_fix : p ∉ P_fix := by
          dsimp only [P_fix]
          rw [show U_all * G_lcm * Q = U_all * (G_lcm * Q) by ring,
            factorSet_mul_eq hUall_m.ne_zero (hGm.mul hQm).ne_zero, Finset.mem_union]
          rintro (h | h); exact hnot_U h; exact hnot_GQ h
        have hp_in : p ∈ P_all := Finset.mem_sdiff.mpr
          ⟨factorSet_subset_monicIrredsUpTo x.2.1 (by rw [x.2.2]; omega) hpx, hp_not_fix⟩
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_filter.mpr ⟨Finset.mem_attach _ ⟨p, hp_in⟩, hpx⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_attach _ ⟨p, hp_in⟩, hpz⟩)
    exact hBnot (Finset.mem_filter.mpr ⟨hBall,
      hcop_pair (by decide) (Finset.mem_filter.mp hb0).2 (Finset.mem_filter.mp hb1).2 h12,
      hcop_pair (by decide) (Finset.mem_filter.mp hb0).2 (Finset.mem_filter.mp hb2).2 h13,
      hcop_pair (by decide) (Finset.mem_filter.mp hb0).2 (Finset.mem_filter.mp hb3).2 h14,
      hcop_pair (by decide) (Finset.mem_filter.mp hb1).2 (Finset.mem_filter.mp hb2).2 h23,
      hcop_pair (by decide) (Finset.mem_filter.mp hb1).2 (Finset.mem_filter.mp hb3).2 h24,
      hcop_pair (by decide) (Finset.mem_filter.mp hb2).2 (Finset.mem_filter.mp hb3).2 h34⟩)
  have hnorm_ξ : ∀ (ms : ↥P_all → Fin 6) (B : F[X]), B ≠ 0 → B.natDegree ≤ a →
      ‖ξ_prod ms B‖ ≤ Cr0 * q ^ (ε₁ * (a : ℝ)) := fun ms B hBne hBd => by
    dsimp only [ξ_prod]
    rw [norm_prod]
    have h1 : (∏ π ∈ S_of B, ‖(r₀ : ℂ) * sixthRoot (ms π)‖) = r₀ ^ (S_of B).card := by
      have hterm : ∀ π ∈ S_of B, ‖(r₀ : ℂ) * sixthRoot (ms π)‖ = r₀ := fun π _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
        have hs6 : ‖sixthRoot (ms π)‖ = 1 := by
          unfold sixthRoot
          rw [show (2 * Real.pi * Complex.I * ((ms π).val : ℂ) / 6 : ℂ) =
            ((2 * Real.pi * ((ms π).val : ℝ) / 6 : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [hs6, mul_one]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const]
    have hcard : (S_of B).card ≤ (AsymmetricRough.factorSet B).card := by
      have hsub : (S_of B).image Subtype.val ⊆ AsymmetricRough.factorSet B := fun p hp => by
        obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hp; exact (Finset.mem_filter.mp hπ).2
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact Finset.card_le_card hsub
    have hr0_ge1 : 1 ≤ r₀ := by
      dsimp only [r₀, reflR0]; have := le_max_left (2 : ℝ) (Real.log ((a : ℝ) + 2)); linarith
    rw [h1]
    exact (pow_le_pow_right₀ hr0_ge1 hcard).trans (hr0 B hBne hBd)
  -- Define row coefficients `β ν ms B` folding in the single-row coprimality filter and `ξ_prod`.
  let β_row (ms : ↥P_all → Fin 6) (ν : Fin 4) (B : M F (a - u ν - s ν)) : ℂ :=
    (if ν.val < 2 then α (mkA ν B.val B.2.1 B.2.2) else conj (α (mkA ν B.val B.2.1 B.2.2))) *
    (if IsCoprime B.val (U_other ν * G_lcm * Q) then ξ_prod ms B.val else 0)
  have hβ_le : ∀ (ms : ↥P_all → Fin 6) (ν : Fin 4) (B : M F (a - u ν - s ν)),
      ‖β_row ms ν B‖ ≤ B_α * Cr0 * q ^ (ε₁ * (a : ℝ)) := fun ms ν B => by
    dsimp only [β_row]
    rw [norm_mul]
    have h1 : ‖if ν.val < 2 then α (mkA ν B.val B.2.1 B.2.2) else conj (α (mkA ν B.val B.2.1 B.2.2))‖ ≤ B_α := by
      split_ifs
      · exact hα _
      · rw [Complex.norm_conj]; exact hα _
    have h2 : ‖if IsCoprime B.val (U_other ν * G_lcm * Q) then ξ_prod ms B.val else 0‖ ≤ Cr0 * q ^ (ε₁ * (a : ℝ)) := by
      split_ifs
      · exact hnorm_ξ ms B.val B.2.1.ne_zero (by rw [B.2.2]; omega)
      · rw [norm_zero]; positivity
    exact (mul_le_mul h1 h2 (norm_nonneg _) hBα).trans_eq (by ring)
  -- Factor `∑ B ∈ AllB4, (∏ ξ_prod ms B) * innerSum θ Y B` into `∏ ν, rowZ ... (β_row ms ν) Y.val`.
  have hfactor_B : ∀ (ms : ↥P_all → Fin 6) (θ : V F J) (Y : V F L.natDegree),
      (∑ B ∈ AllB4,
        (ξ_prod ms B.1.val * ξ_prod ms B.2.1.val * ξ_prod ms B.2.2.1.val * ξ_prod ms B.2.2.2.val) *
          innerSum θ Y B.1 B.2.1 B.2.2.1 B.2.2.2) =
      ∏ ν : Fin 4, rowZ (b := a - u ν - s ν) (h := H - u ν) ψ (gpoly ν) L (G_lcm / gpoly ν) θ.val a H (β_row ms ν) Y.val := by
    intro ms θ Y
    have hrow_eq : ∀ ν : Fin 4,
        rowZ (b := a - u ν - s ν) (h := H - u ν) ψ (gpoly ν) L (G_lcm / gpoly ν) θ.val a H (β_row ms ν) Y.val =
          ∑ B ∈ (Finset.univ : Finset (M F (a - u ν - s ν))).filter (fun B => IsCoprime B.val (U_other ν * G_lcm * Q)),
            ξ_prod ms B.val *
              ((if ν.val < 2 then α (mkA ν B.val B.2.1 B.2.2) else conj (α (mkA ν B.val B.2.1 B.2.2))) *
                ∑ r ∈ R_set ν,
                  ψ (-(r.val.coeff (H - u ν - 1))) *
                  residueChar F ψ L ((G_lcm / gpoly ν) * Y.val * r.val * modInv B.val L) *
                  residueChar F ψ (gpoly ν * B.val) (X ^ (a - H) * θ.val * r.val)) := fun ν => by
      unfold rowZ
      rw [← Finset.sum_filter_add_sum_filter_not
        ((Finset.univ : Finset (M F (a - u ν - s ν))).filter (fun B => IsCoprime B.val L))
        (fun B => IsCoprime B.val (U_other ν * G_lcm * Q))]
      have hzero : (∑ B ∈ ((Finset.univ : Finset (M F (a - u ν - s ν))).filter (fun B => IsCoprime B.val L)).filter
          (fun B => ¬ IsCoprime B.val (U_other ν * G_lcm * Q)),
          β_row ms ν B * ∑ r ∈ R_set ν,
            ψ (-(r.val.coeff (H - u ν - 1))) *
            residueChar F ψ L ((G_lcm / gpoly ν) * Y.val * r.val * modInv B.val L) *
            residueChar F ψ (gpoly ν * B.val) (X ^ (a - H) * θ.val * r.val)) = 0 :=
        Finset.sum_eq_zero fun B hB => by
          have hn := (Finset.mem_filter.mp hB).2; dsimp only [β_row]; rw [ite_eq_right hn, mul_zero, zero_mul]
      rw [hzero, add_zero]
      have hfilt : ((Finset.univ : Finset (M F (a - u ν - s ν))).filter (fun B => IsCoprime B.val L)).filter
          (fun B => IsCoprime B.val (U_other ν * G_lcm * Q)) =
          (Finset.univ : Finset (M F (a - u ν - s ν))).filter (fun B => IsCoprime B.val (U_other ν * G_lcm * Q)) := by
        ext B; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨hB_cop_L h, h⟩⟩
      rw [hfilt]
      refine Finset.sum_congr rfl fun B hB => ?_
      have hc := (Finset.mem_filter.mp hB).2
      dsimp only [β_row]; rw [ite_eq_left hc]; ring
    rw [Fin.prod_univ_four, hrow_eq 0, hrow_eq 1, hrow_eq 2, hrow_eq 3]
    dsimp only [AllB4]
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product]
    have hfac4B : ∀ (s₀ : Finset (M F (a - u 0 - s 0))) (s₁ : Finset (M F (a - u 1 - s 1)))
        (s₂ : Finset (M F (a - u 2 - s 2))) (s₃ : Finset (M F (a - u 3 - s 3)))
        (f₀ : M F (a - u 0 - s 0) → ℂ) (f₁ : M F (a - u 1 - s 1) → ℂ)
        (f₂ : M F (a - u 2 - s 2) → ℂ) (f₃ : M F (a - u 3 - s 3) → ℂ),
        (∑ x₀ ∈ s₀, f₀ x₀) * (∑ x₁ ∈ s₁, f₁ x₁) * (∑ x₂ ∈ s₂, f₂ x₂) * (∑ x₃ ∈ s₃, f₃ x₃) =
          ∑ x₀ ∈ s₀, ∑ x₁ ∈ s₁, ∑ x₂ ∈ s₂, ∑ x₃ ∈ s₃, f₀ x₀ * f₁ x₁ * f₂ x₂ * f₃ x₃ :=
      fun s₀ s₁ s₂ s₃ f₀ f₁ f₂ f₃ => by
        symm
        have h1 : ∀ x₀ x₁ x₂, (∑ x₃ ∈ s₃, f₀ x₀ * f₁ x₁ * f₂ x₂ * f₃ x₃) =
            f₀ x₀ * f₁ x₁ * f₂ x₂ * ∑ x₃ ∈ s₃, f₃ x₃ := fun _ _ _ => (Finset.mul_sum _ _ _).symm
        simp_rw [h1]
        have h2 : ∀ x₀ x₁, (∑ x₂ ∈ s₂, f₀ x₀ * f₁ x₁ * f₂ x₂ * ∑ x₃ ∈ s₃, f₃ x₃) =
            f₀ x₀ * f₁ x₁ * (∑ x₂ ∈ s₂, f₂ x₂) * ∑ x₃ ∈ s₃, f₃ x₃ := fun x₀ x₁ => by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
        simp_rw [h2]
        have h3 : ∀ x₀, (∑ x₁ ∈ s₁, f₀ x₀ * f₁ x₁ * (∑ x₂ ∈ s₂, f₂ x₂) * ∑ x₃ ∈ s₃, f₃ x₃) =
            f₀ x₀ * (∑ x₁ ∈ s₁, f₁ x₁) * (∑ x₂ ∈ s₂, f₂ x₂) * ∑ x₃ ∈ s₃, f₃ x₃ := fun x₀ => by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        simp_rw [h3, ← Finset.sum_mul]
    rw [hfac4B]
    refine Finset.sum_congr rfl fun B0 _ => Finset.sum_congr rfl fun B1 _ =>
      Finset.sum_congr rfl fun B2 _ => Finset.sum_congr rfl fun B3 _ => ?_
    dsimp only [innerSum]
    simp only [show (0 : Fin 4).val < 2 by decide, show (1 : Fin 4).val < 2 by decide,
      show ¬ (2 : Fin 4).val < 2 by decide, show ¬ (3 : Fin 4).val < 2 by decide,
      ite_true, ite_false]
    ring
  -- Put everything together: apply `hexpand_B` and `q_ndvd_B_term_eq` on `GoodB4`, extend to `AllB4`
  -- BEFORE swapping `∑ ms` outside `∑ B`, then swap `∑ B` inside and apply `hfactor_B`!
  have hLHS_rew :
      (∑ B ∈ GoodB4,
        (smoothCount (F := F) (U_all * G_lcm * B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) i : ℂ) *
        ∑ r ∈ GoodR4,
          let X' := reducedNum (gpoly 0 * B.1.val) (gpoly 1 * B.2.1.val) (gpoly 2 * B.2.2.1.val) (gpoly 3 * B.2.2.2.val)
            r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
          if X' ∈ V F (dD' + H - a - J) ∧ F₀ ∣ X' then
            refl4Coeff ψ α
              (mkA 0 B.1.val B.1.2.1 B.1.2.2, mkR 0 r.1)
              (mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2, mkR 1 r.2.1)
              (mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2, mkR 2 r.2.2.1)
              (mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2, mkR 3 r.2.2.2) *
            (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
              ∑ d ∈ (monicDivisors Q).filter (fun d => d ∣ X' / F₀),
                (moebius F (Q / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
          else 0) =
      (M_F : ℂ)⁻¹ * (((Fintype.card F : ℂ) ^ (f₀ + ℓ))⁻¹ * ((Fintype.card F : ℂ) ^ J)⁻¹) *
        ∑ m : Fin M_F,
          ((z m)⁻¹ ^ i * ∏ π ∈ AsymmetricRough.factorSet (U_all * G_lcm), w m π) *
          ∑ ms : ↥P_all → Fin 6, (P_prob m ms : ℂ) *
            ∑ θ : V F J, ∑ Y ∈ S_Y,
              ∏ ν : Fin 4, rowZ (b := a - u ν - s ν) (h := H - u ν) ψ (gpoly ν) L (G_lcm / gpoly ν) θ.val a H (β_row ms ν) Y.val := by
    let tailB (B : M F (a - u 0 - s 0) × M F (a - u 1 - s 1) × M F (a - u 2 - s 2) × M F (a - u 3 - s 3)) : ℂ :=
      ∑ θ : V F J, ∑ Y ∈ S_Y, innerSum θ Y B.1 B.2.1 B.2.2.1 B.2.2.2
    have hgood_eq : ∀ B ∈ GoodB4,
        (smoothCount (F := F) (U_all * G_lcm * B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) i : ℂ) *
          (∑ r ∈ GoodR4,
            let X' := reducedNum (gpoly 0 * B.1.val) (gpoly 1 * B.2.1.val) (gpoly 2 * B.2.2.1.val) (gpoly 3 * B.2.2.2.val)
              r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
            if X' ∈ V F (dD' + H - a - J) ∧ F₀ ∣ X' then
              refl4Coeff ψ α
                (mkA 0 B.1.val B.1.2.1 B.1.2.2, mkR 0 r.1)
                (mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2, mkR 1 r.2.1)
                (mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2, mkR 2 r.2.2.1)
                (mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2, mkR 3 r.2.2.2) *
              (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                ∑ d ∈ (monicDivisors Q).filter (fun d => d ∣ X' / F₀),
                  (moebius F (Q / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
            else 0) =
        (M_F : ℂ)⁻¹ * (((Fintype.card F : ℂ) ^ (f₀ + ℓ))⁻¹ * ((Fintype.card F : ℂ) ^ J)⁻¹) *
          ∑ m : Fin M_F,
            ((z m)⁻¹ ^ i * ∏ π ∈ AsymmetricRough.factorSet (U_all * G_lcm), w m π) *
            ((∑ ms : ↥P_all → Fin 6, (P_prob m ms : ℂ) *
              (ξ_prod ms B.1.val * ξ_prod ms B.2.1.val * ξ_prod ms B.2.2.1.val * ξ_prod ms B.2.2.2.val)) *
              tailB B) := by
      intro B hB
      obtain ⟨hBall, hc12, hc13, hc14, hc23, hc24, hc34⟩ := Finset.mem_filter.mp hB
      obtain ⟨hb0, hb123⟩ := Finset.mem_product.mp hBall
      obtain ⟨hb1, hb23⟩ := Finset.mem_product.mp hb123
      obtain ⟨hb2, hb3⟩ := Finset.mem_product.mp hb23
      have hterm := q_ndvd_B_term_eq hHa (hu_le 0) (hu_le 1) (hu_le 2) (hu_le 3)
        (hs_le 0) (hs_le 1) (hs_le 2) (hs_le 3) hdD_pos hψ α hF₀m hF₀d hQm hQd
        (hUm 0) (hUm 1) (hUm 2) (hUm 3) (hUd 0) (hUd 1) (hUd 2) (hUd 3)
        (hgm 0) (hgm 1) (hgm 2) (hgm 3) (hgd 0) (hgd 1) (hgd 2) (hgd 3)
        hGlcm_deg hg_le_S0 hc12 hc13 hc14 hc23 hc24 hc34
        (hB_cop_g (Finset.mem_filter.mp hb0).2) (hB_cop_g (Finset.mem_filter.mp hb1).2)
        (hB_cop_g (Finset.mem_filter.mp hb2).2) (hB_cop_g (Finset.mem_filter.mp hb3).2)
        (hB_cop_L (Finset.mem_filter.mp hb0).2) (hB_cop_L (Finset.mem_filter.mp hb1).2)
        (hB_cop_L (Finset.mem_filter.mp hb2).2) (hB_cop_L (Finset.mem_filter.mp hb3).2)
      dsimp only at hterm
      rw [hexpand_B B hB, hterm]
      have : ∀ x y z : ℂ, (M_F : ℂ)⁻¹ * x * (y * z) = (M_F : ℂ)⁻¹ * y * (x * z) := fun x y z => by ring
      rw [this]; congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [Finset.sum_congr rfl hgood_eq, ← Finset.mul_sum]
    congr 1
    have hext : (∑ B ∈ GoodB4,
        ∑ m : Fin M_F,
          ((z m)⁻¹ ^ i * ∏ π ∈ AsymmetricRough.factorSet (U_all * G_lcm), w m π) *
          ((∑ ms : ↥P_all → Fin 6, (P_prob m ms : ℂ) *
            (ξ_prod ms B.1.val * ξ_prod ms B.2.1.val * ξ_prod ms B.2.2.1.val * ξ_prod ms B.2.2.2.val)) *
            tailB B)) =
      ∑ B ∈ AllB4,
        ∑ m : Fin M_F,
          ((z m)⁻¹ ^ i * ∏ π ∈ AsymmetricRough.factorSet (U_all * G_lcm), w m π) *
          ((∑ ms : ↥P_all → Fin 6, (P_prob m ms : ℂ) *
            (ξ_prod ms B.1.val * ξ_prod ms B.2.1.val * ξ_prod ms B.2.2.1.val * ξ_prod ms B.2.2.2.val)) *
            tailB B) :=
      Finset.sum_subset (Finset.filter_subset _ _) fun B hBall hBnot =>
        Finset.sum_eq_zero fun m _ => by rw [hvanish_bad B hBall hBnot m, zero_mul, mul_zero]
    rw [hext, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum]; congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ms _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
    simp_rw [tailB, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ => by
      simp_rw [← mul_assoc]; exact hfactor_B ms θ Y
  -- Now bound `‖hLHS_rew‖` by triangle inequality + `q_ndvd_inner_Y_bound`!
  rw [hLHS_rew, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_inv,
    Complex.norm_natCast, norm_pow, norm_pow, Complex.norm_natCast]
  have hpref_bound : ∀ m : Fin M_F,
      ‖(z m)⁻¹ ^ i * ∏ π ∈ AsymmetricRough.factorSet (U_all * G_lcm), w m π‖ ≤
        Cρ * Cr0 ^ 8 * q ^ (9 * ε₁ * (a : ℝ)) := fun m => by
    rw [norm_mul, norm_pow, norm_inv, hzm_norm m, norm_prod]
    have hw_f : ∀ f : F[X], f ≠ 0 → f.natDegree ≤ a →
        (∏ π ∈ AsymmetricRough.factorSet f, ‖w m π‖) ≤ Cr0 * q ^ (ε₁ * (a : ℝ)) := fun f hf hfd => by
      have h1 : (∏ π ∈ AsymmetricRough.factorSet f, ‖w m π‖) ≤ r₀ ^ (AsymmetricRough.factorSet f).card := by
        calc _ ≤ ∏ _π ∈ AsymmetricRough.factorSet f, r₀ := by
              gcongr with π hπ
              exact (hw_le_r10 m π ((AsymmetricRough.mem_factorSet hf).mp hπ).1).trans (by linarith)
          _ = r₀ ^ (AsymmetricRough.factorSet f).card := Finset.prod_const _
      exact h1.trans (hr0 f hf hfd)
    have hsub_G : AsymmetricRough.factorSet G_lcm ⊆
        AsymmetricRough.factorSet (gpoly 0) ∪ AsymmetricRough.factorSet (gpoly 1) ∪
        AsymmetricRough.factorSet (gpoly 2) ∪ AsymmetricRough.factorSet (gpoly 3) := by
      have hdvd : G_lcm ∣ gpoly 0 * gpoly 1 * gpoly 2 * gpoly 3 :=
        lcm4_dvd_prod4 (hgm 0).ne_zero (hgm 1).ne_zero (hgm 2).ne_zero (hgm 3).ne_zero
      intro p hp
      obtain ⟨hpi, hpm, hpd⟩ := (AsymmetricRough.mem_factorSet hGm.ne_zero).mp hp
      have hp' := (AsymmetricRough.mem_factorSet ((((hgm 0).mul (hgm 1)).mul (hgm 2)).mul (hgm 3)).ne_zero).mpr ⟨hpi, hpm, hpd.trans hdvd⟩
      rw [factorSet_mul_eq (((hgm 0).mul (hgm 1)).mul (hgm 2)).ne_zero (hgm 3).ne_zero,
        factorSet_mul_eq ((hgm 0).mul (hgm 1)).ne_zero (hgm 2).ne_zero,
        factorSet_mul_eq (hgm 0).ne_zero (hgm 1).ne_zero] at hp'
      exact hp'
    have hsub_UG : AsymmetricRough.factorSet (U_all * G_lcm) ⊆
        AsymmetricRough.factorSet (U 0) ∪ AsymmetricRough.factorSet (U 1) ∪
        AsymmetricRough.factorSet (U 2) ∪ AsymmetricRough.factorSet (U 3) ∪
        AsymmetricRough.factorSet (gpoly 0) ∪ AsymmetricRough.factorSet (gpoly 1) ∪
        AsymmetricRough.factorSet (gpoly 2) ∪ AsymmetricRough.factorSet (gpoly 3) := by
      rw [factorSet_mul_eq hUall_m.ne_zero hGm.ne_zero]
      dsimp only [U_all]
      rw [factorSet_mul_eq (((hUm 0).mul (hUm 1)).mul (hUm 2)).ne_zero (hUm 3).ne_zero,
        factorSet_mul_eq ((hUm 0).mul (hUm 1)).ne_zero (hUm 2).ne_zero,
        factorSet_mul_eq (hUm 0).ne_zero (hUm 1).ne_zero]
      intro p hp
      simp only [Finset.mem_union] at hp ⊢
      rcases hp with h | h
      · tauto
      · have := hsub_G h; simp only [Finset.mem_union] at this; tauto
    have hr0_ge1 : 1 ≤ r₀ := by
      dsimp only [r₀, reflR0]; have := le_max_left (2 : ℝ) (Real.log ((a : ℝ) + 2)); linarith
    have hcard_le : (AsymmetricRough.factorSet (U_all * G_lcm)).card ≤
        (AsymmetricRough.factorSet (U 0)).card + (AsymmetricRough.factorSet (U 1)).card +
        (AsymmetricRough.factorSet (U 2)).card + (AsymmetricRough.factorSet (U 3)).card +
        (AsymmetricRough.factorSet (gpoly 0)).card + (AsymmetricRough.factorSet (gpoly 1)).card +
        (AsymmetricRough.factorSet (gpoly 2)).card + (AsymmetricRough.factorSet (gpoly 3)).card := by
      refine (Finset.card_le_card hsub_UG).trans ?_
      have c1 := Finset.card_union_le (AsymmetricRough.factorSet (U 0) ∪ AsymmetricRough.factorSet (U 1) ∪
        AsymmetricRough.factorSet (U 2) ∪ AsymmetricRough.factorSet (U 3) ∪
        AsymmetricRough.factorSet (gpoly 0) ∪ AsymmetricRough.factorSet (gpoly 1) ∪
        AsymmetricRough.factorSet (gpoly 2)) (AsymmetricRough.factorSet (gpoly 3))
      have c2 := Finset.card_union_le (AsymmetricRough.factorSet (U 0) ∪ AsymmetricRough.factorSet (U 1) ∪
        AsymmetricRough.factorSet (U 2) ∪ AsymmetricRough.factorSet (U 3) ∪
        AsymmetricRough.factorSet (gpoly 0) ∪ AsymmetricRough.factorSet (gpoly 1)) (AsymmetricRough.factorSet (gpoly 2))
      have c3 := Finset.card_union_le (AsymmetricRough.factorSet (U 0) ∪ AsymmetricRough.factorSet (U 1) ∪
        AsymmetricRough.factorSet (U 2) ∪ AsymmetricRough.factorSet (U 3) ∪
        AsymmetricRough.factorSet (gpoly 0)) (AsymmetricRough.factorSet (gpoly 1))
      have c4 := Finset.card_union_le (AsymmetricRough.factorSet (U 0) ∪ AsymmetricRough.factorSet (U 1) ∪
        AsymmetricRough.factorSet (U 2) ∪ AsymmetricRough.factorSet (U 3)) (AsymmetricRough.factorSet (gpoly 0))
      have c5 := Finset.card_union_le (AsymmetricRough.factorSet (U 0) ∪ AsymmetricRough.factorSet (U 1) ∪
        AsymmetricRough.factorSet (U 2)) (AsymmetricRough.factorSet (U 3))
      have c6 := Finset.card_union_le (AsymmetricRough.factorSet (U 0) ∪ AsymmetricRough.factorSet (U 1))
        (AsymmetricRough.factorSet (U 2))
      have c7 := Finset.card_union_le (AsymmetricRough.factorSet (U 0)) (AsymmetricRough.factorSet (U 1))
      omega
    have hprod_UG : (∏ π ∈ AsymmetricRough.factorSet (U_all * G_lcm), ‖w m π‖) ≤
        Cr0 ^ 8 * q ^ (8 * ε₁ * (a : ℝ)) := by
      have h1 : (∏ π ∈ AsymmetricRough.factorSet (U_all * G_lcm), ‖w m π‖) ≤
          r₀ ^ (AsymmetricRough.factorSet (U_all * G_lcm)).card := by
        calc _ ≤ ∏ _π ∈ AsymmetricRough.factorSet (U_all * G_lcm), r₀ := by
              gcongr with π hπ
              exact (hw_le_r10 m π ((AsymmetricRough.mem_factorSet hUG_m.ne_zero).mp hπ).1).trans (by linarith)
          _ = r₀ ^ (AsymmetricRough.factorSet (U_all * G_lcm)).card := Finset.prod_const _
      have h2 := pow_le_pow_right₀ hr0_ge1 hcard_le
      simp only [pow_add] at h2
      have hU0 := hr0 (U 0) (hUm 0).ne_zero (by rw [hUd 0]; have := hu_le 0; omega)
      have hU1 := hr0 (U 1) (hUm 1).ne_zero (by rw [hUd 1]; have := hu_le 1; omega)
      have hU2 := hr0 (U 2) (hUm 2).ne_zero (by rw [hUd 2]; have := hu_le 2; omega)
      have hU3 := hr0 (U 3) (hUm 3).ne_zero (by rw [hUd 3]; have := hu_le 3; omega)
      have hg0 := hr0 (gpoly 0) (hgm 0).ne_zero (by rw [hgd 0]; have := hs_le 0; omega)
      have hg1 := hr0 (gpoly 1) (hgm 1).ne_zero (by rw [hgd 1]; have := hs_le 1; omega)
      have hg2 := hr0 (gpoly 2) (hgm 2).ne_zero (by rw [hgd 2]; have := hs_le 2; omega)
      have hg3 := hr0 (gpoly 3) (hgm 3).ne_zero (by rw [hgd 3]; have := hs_le 3; omega)
      refine (h1.trans h2).trans ?_
      calc _ ≤ (Cr0 * q ^ (ε₁ * (a : ℝ))) ^ 8 := by
            have := mul_le_mul (mul_le_mul (mul_le_mul hU0 hU1 (by positivity) (by positivity))
              (mul_le_mul hU2 hU3 (by positivity) (by positivity)) (by positivity) (by positivity))
              (mul_le_mul (mul_le_mul hg0 hg1 (by positivity) (by positivity))
                (mul_le_mul hg2 hg3 (by positivity) (by positivity)) (by positivity) (by positivity))
              (by positivity) (by positivity)
            linarith [show r₀ ^ (AsymmetricRough.factorSet (U 0)).card * r₀ ^ (AsymmetricRough.factorSet (U 1)).card *
              r₀ ^ (AsymmetricRough.factorSet (U 2)).card * r₀ ^ (AsymmetricRough.factorSet (U 3)).card *
              r₀ ^ (AsymmetricRough.factorSet (gpoly 0)).card * r₀ ^ (AsymmetricRough.factorSet (gpoly 1)).card *
              r₀ ^ (AsymmetricRough.factorSet (gpoly 2)).card * r₀ ^ (AsymmetricRough.factorSet (gpoly 3)).card =
              (r₀ ^ (AsymmetricRough.factorSet (U 0)).card * r₀ ^ (AsymmetricRough.factorSet (U 1)).card *
                (r₀ ^ (AsymmetricRough.factorSet (U 2)).card * r₀ ^ (AsymmetricRough.factorSet (U 3)).card)) *
              (r₀ ^ (AsymmetricRough.factorSet (gpoly 0)).card * r₀ ^ (AsymmetricRough.factorSet (gpoly 1)).card *
                (r₀ ^ (AsymmetricRough.factorSet (gpoly 2)).card * r₀ ^ (AsymmetricRough.factorSet (gpoly 3)).card)) by ring,
              show (Cr0 * q ^ (ε₁ * (a : ℝ))) * (Cr0 * q ^ (ε₁ * (a : ℝ))) *
                ((Cr0 * q ^ (ε₁ * (a : ℝ))) * (Cr0 * q ^ (ε₁ * (a : ℝ)))) *
                ((Cr0 * q ^ (ε₁ * (a : ℝ))) * (Cr0 * q ^ (ε₁ * (a : ℝ))) *
                ((Cr0 * q ^ (ε₁ * (a : ℝ))) * (Cr0 * q ^ (ε₁ * (a : ℝ))))) =
                (Cr0 * q ^ (ε₁ * (a : ℝ))) ^ 8 by ring]
        _ = Cr0 ^ 8 * q ^ (8 * ε₁ * (a : ℝ)) := by
            rw [mul_pow, ← Real.rpow_natCast (q ^ _) 8, ← Real.rpow_mul hq0.le]
            congr 2; push_cast; ring
    refine (mul_le_mul hρ hprod_UG (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)).trans_eq ?_
    calc (Cρ * q ^ (ε₁ * (a : ℝ))) * (Cr0 ^ 8 * q ^ (8 * ε₁ * (a : ℝ)))
        = Cρ * Cr0 ^ 8 * (q ^ (ε₁ * (a : ℝ)) * q ^ (8 * ε₁ * (a : ℝ))) := by ring
      _ = Cρ * Cr0 ^ 8 * q ^ (9 * ε₁ * (a : ℝ)) := by rw [← Real.rpow_add hq0]; congr 2; ring
  let Y_bd : ℝ := (B_α * Cr0 * q ^ (ε₁ * (a : ℝ))) ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
    q ^ (2 * ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) *
    q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀ : ℤ) - (ℓ : ℤ) - (uStar : ℤ) - (τ : ℤ)) *
    q ^ (f₀ + ℓ)
  have hY_bd : ∀ (ms : ↥P_all → Fin 6) (θ : V F J),
      ‖∑ Y ∈ S_Y, ∏ ν : Fin 4, rowZ (b := a - u ν - s ν) (h := H - u ν) ψ (gpoly ν) L (G_lcm / gpoly ν) θ.val a H (β_row ms ν) Y.val‖ ≤ Y_bd :=
    fun ms θ => q_ndvd_inner_Y_bound hHa hτa hτ2H hj hvg hℓ_hi u s hu_le hs_le h2v hvS hgS hψ
      hF₀m hF₀d hQm hQd gpoly hgm hgd hGlcm_deg hQndvd hJj θ (β_row ms)
      (by positivity) hCdiv hε₁ (hβ_le ms) hdiv
  have hθ_bd : ∀ ms : ↥P_all → Fin 6,
      ‖∑ θ : V F J, ∑ Y ∈ S_Y, ∏ ν : Fin 4, rowZ (b := a - u ν - s ν) (h := H - u ν) ψ (gpoly ν) L (G_lcm / gpoly ν) θ.val a H (β_row ms ν) Y.val‖ ≤
        q ^ J * Y_bd := fun ms => by
    calc _ ≤ ∑ θ : V F J, ‖∑ Y ∈ S_Y, _‖ := norm_sum_le _ _
      _ ≤ ∑ _θ : V F J, Y_bd := Finset.sum_le_sum fun θ _ => hY_bd ms θ
      _ = q ^ J * Y_bd := by rw [Finset.sum_const, Finset.card_univ, card_V, nsmul_eq_mul, Nat.cast_pow]
  have hms_bd : ∀ m : Fin M_F,
      ‖∑ ms : ↥P_all → Fin 6, (P_prob m ms : ℂ) * ∑ θ : V F J, ∑ Y ∈ S_Y, _‖ ≤ q ^ J * Y_bd := fun m => by
    calc _ ≤ ∑ ms : ↥P_all → Fin 6, ‖(P_prob m ms : ℂ) * _‖ := norm_sum_le _ _
      _ = ∑ ms : ↥P_all → Fin 6, P_prob m ms * ‖_‖ := Finset.sum_congr rfl fun ms _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (prod_sixthProb_nonneg hr₀_pos (hw_le_half m) ms)]
      _ ≤ ∑ ms : ↥P_all → Fin 6, P_prob m ms * (q ^ J * Y_bd) :=
          Finset.sum_le_sum fun ms _ => mul_le_mul_of_nonneg_left (hθ_bd ms)
            (prod_sixthProb_nonneg hr₀_pos (hw_le_half m) ms)
      _ = (∑ ms : ↥P_all → Fin 6, P_prob m ms) * (q ^ J * Y_bd) := (Finset.sum_mul _ _ _).symm
      _ = q ^ J * Y_bd := by
          have hone : (∑ ms : ↥P_all → Fin 6, P_prob m ms) = 1 := by
            dsimp only [P_prob]
            convert prod_sixthProb_eq_one r₀ (fun π : ↥P_all => w m π.1)
          rw [hone, one_mul]
  have hm_bd : ‖∑ m : Fin M_F, ((z m)⁻¹ ^ i * ∏ π ∈ AsymmetricRough.factorSet (U_all * G_lcm), w m π) *
        ∑ ms : ↥P_all → Fin 6, (P_prob m ms : ℂ) * ∑ θ : V F J, ∑ Y ∈ S_Y,
          ∏ ν : Fin 4, rowZ (b := a - u ν - s ν) (h := H - u ν) ψ (gpoly ν) L (G_lcm / gpoly ν) θ.val a H (β_row ms ν) Y.val‖ ≤
      (M_F : ℝ) * (Cρ * Cr0 ^ 8 * q ^ (9 * ε₁ * (a : ℝ)) * (q ^ J * Y_bd)) := by
    calc _ ≤ ∑ m : Fin M_F, ‖_ * _‖ := norm_sum_le _ _
      _ ≤ ∑ _m : Fin M_F, (Cρ * Cr0 ^ 8 * q ^ (9 * ε₁ * (a : ℝ)) * (q ^ J * Y_bd)) :=
          Finset.sum_le_sum fun m _ => by
            rw [norm_mul]
            exact mul_le_mul (hpref_bound m) (hms_bd m) (norm_nonneg _) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfin := mul_le_mul_of_nonneg_left hm_bd (show 0 ≤ (M_F : ℝ)⁻¹ * ((q ^ (f₀ + ℓ))⁻¹ * (q ^ J)⁻¹) by positivity)
  refine hfin.trans_eq ?_
  dsimp only [Y_bd]
  have hMF_ne : (M_F : ℝ) ≠ 0 := hMF_pos.ne'
  have hqL_ne : q ^ (f₀ + ℓ) ≠ 0 := pow_ne_zero _ hq0.ne'
  have hqJ_ne : q ^ J ≠ 0 := pow_ne_zero _ hq0.ne'
  have hexp_q : q ^ (9 * ε₁ * (a : ℝ)) * (q ^ (ε₁ * (a : ℝ))) ^ 4 *
      q ^ (2 * ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) =
      q ^ (13 * ε₁ * (a : ℝ) + 2 * ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast (q ^ (ε₁ * (a : ℝ))) 4, ← Real.rpow_mul hq0.le,
      ← Real.rpow_add hq0, ← Real.rpow_add hq0]
    congr 1; push_cast; ring
  calc (M_F : ℝ)⁻¹ * ((q ^ (f₀ + ℓ))⁻¹ * (q ^ J)⁻¹) *
        ((M_F : ℝ) * (Cρ * Cr0 ^ 8 * q ^ (9 * ε₁ * (a : ℝ)) *
          (q ^ J * ((B_α * Cr0 * q ^ (ε₁ * (a : ℝ))) ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
            q ^ (2 * ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) *
            q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀ : ℤ) - (ℓ : ℤ) - (uStar : ℤ) - (τ : ℤ)) *
            q ^ (f₀ + ℓ)))))
      = ((M_F : ℝ)⁻¹ * (M_F : ℝ)) * ((q ^ (f₀ + ℓ))⁻¹ * q ^ (f₀ + ℓ)) * ((q ^ J)⁻¹ * q ^ J) *
        (Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
          (q ^ (9 * ε₁ * (a : ℝ)) * (q ^ (ε₁ * (a : ℝ))) ^ 4 *
            q ^ (2 * ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀ + ℓ : ℕ) : ℝ))) *
          q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀ : ℤ) - (ℓ : ℤ) - (uStar : ℤ) - (τ : ℤ))) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hMF_ne, inv_mul_cancel₀ hqL_ne, inv_mul_cancel₀ hqJ_ne, hexp_q]; ring


/-! ### Low-branch `Q ∣ D'` bound (`strong_diff_low_dvd`) -/

noncomputable def canonF0 {F : Type*} [Field F]
    (A : F[X] × F[X] × F[X] × F[X]) (E : F[X]) : F[X] :=
  let D := lcm4 A.1 A.2.1 A.2.2.1 A.2.2.2
  let C := (A.1 * A.2.1 * A.2.2.1 * A.2.2.2) / D
  normalize (EuclideanDomain.gcd E (polyRad C))

noncomputable def canonU {F : Type*} [Field F]
    (A : F[X] × F[X] × F[X] × F[X]) (E : F[X]) (ν : Fin 4) : F[X] :=
  let E' := E / canonF0 A E
  match ν with
  | 0 => normalize (EuclideanDomain.gcd E' A.1)
  | 1 => normalize (EuclideanDomain.gcd E' A.2.1)
  | 2 => normalize (EuclideanDomain.gcd E' A.2.2.1)
  | 3 => normalize (EuclideanDomain.gcd E' A.2.2.2)

noncomputable def canonD' {F : Type*} [Field F]
    (A : F[X] × F[X] × F[X] × F[X]) (E : F[X]) : F[X] :=
  lcm4 (A.1 / canonU A E 0) (A.2.1 / canonU A E 1)
       (A.2.2.1 / canonU A E 2) (A.2.2.2 / canonU A E 3)

theorem canon_split_spec {F : Type*} [Field F] [Fintype F]
    {A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ E : F[X]}
    (h1 : A₁.Monic) (h2 : A₂.Monic) (h3 : A₃.Monic) (h4 : A₄.Monic)
    (hEm : E.Monic) (hEsq : Squarefree E)
    (hED : E ∣ lcm4 A₁ A₂ A₃ A₄)
    (hEX : E ∣ reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄) :
    let Ap := (A₁, A₂, A₃, A₄)
    let F₀ := canonF0 Ap E
    let U₁ := canonU Ap E 0; let U₂ := canonU Ap E 1
    let U₃ := canonU Ap E 2; let U₄ := canonU Ap E 3
    let A'₁ := A₁ / U₁; let A'₂ := A₂ / U₂; let A'₃ := A₃ / U₃; let A'₄ := A₄ / U₄
    let r'₁ := r₁ / U₁; let r'₂ := r₂ / U₂; let r'₃ := r₃ / U₃; let r'₄ := r₄ / U₄
    let D' := canonD' Ap E
    let C := (A₁ * A₂ * A₃ * A₄) / lcm4 A₁ A₂ A₃ A₄
    F₀.Monic ∧ U₁.Monic ∧ U₂.Monic ∧ U₃.Monic ∧ U₄.Monic ∧
    A'₁.Monic ∧ A'₂.Monic ∧ A'₃.Monic ∧ A'₄.Monic ∧
    F₀ ∣ polyRad C ∧ Squarefree F₀ ∧
    Squarefree U₁ ∧ Squarefree U₂ ∧ Squarefree U₃ ∧ Squarefree U₄ ∧
    E = F₀ * U₁ * U₂ * U₃ * U₄ ∧
    A₁ = U₁ * A'₁ ∧ A₂ = U₂ * A'₂ ∧ A₃ = U₃ * A'₃ ∧ A₄ = U₄ * A'₄ ∧
    r₁ = U₁ * r'₁ ∧ r₂ = U₂ * r'₂ ∧ r₃ = U₃ * r'₃ ∧ r₄ = U₄ * r'₄ ∧
    lcm4 A₁ A₂ A₃ A₄ = U₁ * U₂ * U₃ * U₄ * D' ∧
    (A'₁ * A'₂ * A'₃ * A'₄) / D' = C ∧
    F₀ ∣ reducedNum A'₁ A'₂ A'₃ A'₄ r'₁ r'₂ r'₃ r'₄ ∧
    reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ / E =
      reducedNum A'₁ A'₂ A'₃ A'₄ r'₁ r'₂ r'₃ r'₄ / F₀ ∧
    IsCoprime (U₁ * U₂ * U₃ * U₄) C ∧
    IsCoprime U₁ A₂ ∧ IsCoprime U₁ A₃ ∧ IsCoprime U₁ A₄ ∧
    IsCoprime U₂ A₁ ∧ IsCoprime U₂ A₃ ∧ IsCoprime U₂ A₄ ∧
    IsCoprime U₃ A₁ ∧ IsCoprime U₃ A₂ ∧ IsCoprime U₃ A₄ ∧
    IsCoprime U₄ A₁ ∧ IsCoprime U₄ A₂ ∧ IsCoprime U₄ A₃ := by
  dsimp only
  obtain ⟨F₀, U₁, U₂, U₃, U₄, A'₁, A'₂, A'₃, A'₄, r'₁, r'₂, r'₃, r'₄,
    hF₀m, hU1m, hU2m, hU3m, hU4m, hA'1m, hA'2m, hA'3m, hA'4m,
    hF₀R, hF₀sq, hU1sq, hU2sq, hU3sq, hU4sq, hE_eq,
    hA1, hA2, hA3, hA4, hr1, hr2, hr3, hr4,
    hD_eq, hC_eq, hF0X', hXdiv, hUC,
    h12, h13, h14, h21, h23, h24, h31, h32, h34, h41, h42, h43⟩ :=
    sqfree_div_split_four h1 h2 h3 h4 hEm hEsq hED hEX
  set D := lcm4 A₁ A₂ A₃ A₄
  have hDm : D.Monic := lcm4_monic h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
  set C := (A₁ * A₂ * A₃ * A₄) / D
  have hCm : C.Monic := hDm.of_mul_monic_left
    ((EuclideanDomain.mul_div_cancel' hDm.ne_zero (lcm4_dvd_prod4 h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero)).symm ▸
      (((h1.mul h2).mul h3).mul h4))
  have hE'C : IsCoprime (U₁ * U₂ * U₃ * U₄) (polyRad C) := by
    by_contra hnot
    obtain ⟨p, hpi, hpU, hpR⟩ := exists_irred_dvd_of_not_coprime hnot (((hU1m.mul hU2m).mul hU3m).mul hU4m).ne_zero
    have hpC : p ∣ C := hpR.trans (polyRad_dvd hCm.ne_zero)
    obtain ⟨s, t, hst⟩ := hUC
    exact hpi.not_isUnit (isUnit_of_dvd_one (by
      rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hpU s) (dvd_mul_of_dvd_right hpC t)))
  have hF₀_eq : canonF0 (A₁, A₂, A₃, A₄) E = F₀ := by
    unfold canonF0; dsimp only
    have hraw : EuclideanDomain.gcd E (polyRad C) ≠ 0 :=
      fun hz => hEm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
    refine eq_of_monic_of_associated (Polynomial.monic_normalize hraw) hF₀m (associated_of_dvd_dvd ?_ ?_)
    · have hdE : normalize (EuclideanDomain.gcd E (polyRad C)) ∣ E :=
        (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
      have hdR : normalize (EuclideanDomain.gcd E (polyRad C)) ∣ polyRad C :=
        (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
      have hdE' : normalize (EuclideanDomain.gcd E (polyRad C)) ∣ F₀ * (U₁ * U₂ * U₃ * U₄) := by
        refine hdE.trans ?_; rw [hE_eq]; exact ⟨1, by ring⟩
      exact (isCoprime_of_dvd_coprime hE'C.symm hdR).dvd_of_dvd_mul_right hdE'
    · exact (EuclideanDomain.dvd_gcd (hE_eq ▸ ⟨U₁ * U₂ * U₃ * U₄, by ring⟩) hF₀R).trans (normalize_associated _).symm.dvd
  have hEdiv : E / F₀ = U₁ * U₂ * U₃ * U₄ := mul_left_cancel₀ hF₀m.ne_zero (by
    rw [EuclideanDomain.mul_div_cancel' hF₀m.ne_zero (hE_eq ▸ ⟨U₁ * U₂ * U₃ * U₄, by ring⟩), hE_eq]; ring)
  have hU_eq : ∀ {Uν Aν Ub Uc Ud : F[X]}, Uν.Monic → Aν.Monic →
      U₁ * U₂ * U₃ * U₄ = Uν * (Ub * Uc * Ud) →
      Uν ∣ Aν → IsCoprime Ub Aν → IsCoprime Uc Aν → IsCoprime Ud Aν →
      normalize (EuclideanDomain.gcd (E / F₀) Aν) = Uν :=
    fun {Uν Aν Ub Uc Ud} hUm _ hUfac hUA hcb hcc hcd => by
      have hEFne : E / F₀ ≠ 0 := by rw [hEdiv]; exact (((hU1m.mul hU2m).mul hU3m).mul hU4m).ne_zero
      have hraw : EuclideanDomain.gcd (E / F₀) Aν ≠ 0 :=
        fun hz => hEFne (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
      refine eq_of_monic_of_associated (Polynomial.monic_normalize hraw) hUm (associated_of_dvd_dvd ?_ ?_)
      · have hdE : normalize (EuclideanDomain.gcd (E / F₀) Aν) ∣ Uν * (Ub * Uc * Ud) := by
          rw [← hUfac, ← hEdiv]
          exact (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
        have hdA : normalize (EuclideanDomain.gcd (E / F₀) Aν) ∣ Aν :=
          (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
        exact (isCoprime_of_dvd_coprime ((hcb.mul_left hcc).mul_left hcd).symm hdA).dvd_of_dvd_mul_right hdE
      · exact (EuclideanDomain.dvd_gcd (by rw [hEdiv, hUfac]; exact dvd_mul_right _ _) hUA).trans (normalize_associated _).symm.dvd
  have hU1_eq : canonU (A₁, A₂, A₃, A₄) E 0 = U₁ := by
    unfold canonU; dsimp only; rw [hF₀_eq]
    exact hU_eq hU1m h1 (by ring) ⟨A'₁, hA1⟩ h21 h31 h41
  have hU2_eq : canonU (A₁, A₂, A₃, A₄) E 1 = U₂ := by
    unfold canonU; dsimp only; rw [hF₀_eq]
    exact hU_eq hU2m h2 (by ring) ⟨A'₂, hA2⟩ h12 h32 h42
  have hU3_eq : canonU (A₁, A₂, A₃, A₄) E 2 = U₃ := by
    unfold canonU; dsimp only; rw [hF₀_eq]
    exact hU_eq hU3m h3 (by ring) ⟨A'₃, hA3⟩ h13 h23 h43
  have hU4_eq : canonU (A₁, A₂, A₃, A₄) E 3 = U₄ := by
    unfold canonU; dsimp only; rw [hF₀_eq]
    exact hU_eq hU4m h4 (by ring) ⟨A'₄, hA4⟩ h14 h24 h34
  have hA'1_eq : A₁ / U₁ = A'₁ := mul_left_cancel₀ hU1m.ne_zero (by rw [EuclideanDomain.mul_div_cancel' hU1m.ne_zero ⟨A'₁, hA1⟩, hA1])
  have hA'2_eq : A₂ / U₂ = A'₂ := mul_left_cancel₀ hU2m.ne_zero (by rw [EuclideanDomain.mul_div_cancel' hU2m.ne_zero ⟨A'₂, hA2⟩, hA2])
  have hA'3_eq : A₃ / U₃ = A'₃ := mul_left_cancel₀ hU3m.ne_zero (by rw [EuclideanDomain.mul_div_cancel' hU3m.ne_zero ⟨A'₃, hA3⟩, hA3])
  have hA'4_eq : A₄ / U₄ = A'₄ := mul_left_cancel₀ hU4m.ne_zero (by rw [EuclideanDomain.mul_div_cancel' hU4m.ne_zero ⟨A'₄, hA4⟩, hA4])
  have hr'1_eq : r₁ / U₁ = r'₁ := mul_left_cancel₀ hU1m.ne_zero (by rw [EuclideanDomain.mul_div_cancel' hU1m.ne_zero ⟨r'₁, hr1⟩, hr1])
  have hr'2_eq : r₂ / U₂ = r'₂ := mul_left_cancel₀ hU2m.ne_zero (by rw [EuclideanDomain.mul_div_cancel' hU2m.ne_zero ⟨r'₂, hr2⟩, hr2])
  have hr'3_eq : r₃ / U₃ = r'₃ := mul_left_cancel₀ hU3m.ne_zero (by rw [EuclideanDomain.mul_div_cancel' hU3m.ne_zero ⟨r'₃, hr3⟩, hr3])
  have hr'4_eq : r₄ / U₄ = r'₄ := mul_left_cancel₀ hU4m.ne_zero (by rw [EuclideanDomain.mul_div_cancel' hU4m.ne_zero ⟨r'₄, hr4⟩, hr4])
  rw [hF₀_eq, hU1_eq, hU2_eq, hU3_eq, hU4_eq]
  unfold canonD'
  rw [hU1_eq, hU2_eq, hU3_eq, hU4_eq, hA'1_eq, hA'2_eq, hA'3_eq, hA'4_eq, hr'1_eq, hr'2_eq, hr'3_eq, hr'4_eq]
  exact ⟨hF₀m, hU1m, hU2m, hU3m, hU4m, hA'1m, hA'2m, hA'3m, hA'4m,
    hF₀R, hF₀sq, hU1sq, hU2sq, hU3sq, hU4sq, hE_eq,
    hA1, hA2, hA3, hA4, hr1, hr2, hr3, hr4,
    hD_eq, hC_eq, hF0X', hXdiv, hUC,
    h12, h13, h14, h21, h23, h24, h31, h32, h34, h41, h42, h43⟩

theorem polyRad_dvd_of_dvd {a b : F[X]} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p, Irreducible p → p ∣ a → p ∣ b) : polyRad a ∣ b := by
  classical
  have hsub : AsymmetricRough.factorSet a ⊆ AsymmetricRough.factorSet b := fun p hp => by
    obtain ⟨hpi, hpm, hpa⟩ := (AsymmetricRough.mem_factorSet ha).mp hp
    exact (AsymmetricRough.mem_factorSet hb).mpr ⟨hpi, hpm, h p hpi hpa⟩
  unfold polyRad
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (polyRad_dvd hb)

theorem addChar_norm_eq_one [Fintype F] (ψ : AddChar F ℂ) (x : F) : ‖ψ x‖ = 1 := by
  have hnsmul : (Fintype.card F) • x = 0 := by
    have h1 : (∑ y : F, (y + x)) = ∑ y : F, y :=
      Fintype.sum_equiv (Equiv.addRight x) _ _ fun _ => rfl
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ] at h1
    exact add_left_cancel (h1.trans (add_zero _).symm)
  have hpow : ψ x ^ Fintype.card F = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, hnsmul]
    exact AddChar.map_zero_eq_one ψ
  have hn : ‖ψ x‖ ^ Fintype.card F = 1 := by rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hn

theorem refl4Coeff_norm_le [Fintype F] {a H : ℕ} (ψ : AddChar F ℂ) (α : M F a → ℂ)
    {B_α : ℝ} (hBα : 0 ≤ B_α) (hα : ∀ A : M F a, ‖α A‖ ≤ B_α)
    (x₁ x₂ x₃ x₄ : M F a × V F H) :
    ‖refl4Coeff ψ α x₁ x₂ x₃ x₄‖ ≤ B_α ^ 4 := by
  have hrow : ∀ x : M F a × V F H, ‖reflCoeff ψ α x.1 x.2‖ ≤ B_α := fun x => by
    unfold reflCoeff
    split_ifs
    · rw [norm_zero]; exact hBα
    · rw [norm_mul, addChar_norm_eq_one, mul_one]; exact hα x.1
  unfold refl4Coeff
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  have h12 : ‖reflCoeff ψ α x₁.1 x₁.2‖ * ‖reflCoeff ψ α x₂.1 x₂.2‖ ≤ B_α * B_α :=
    mul_le_mul (hrow x₁) (hrow x₂) (norm_nonneg _) hBα
  have h34 : ‖reflCoeff ψ α x₃.1 x₃.2‖ * ‖reflCoeff ψ α x₄.1 x₄.2‖ ≤ B_α * B_α :=
    mul_le_mul (hrow x₃) (hrow x₄) (norm_nonneg _) hBα
  calc ‖reflCoeff ψ α x₁.1 x₁.2‖ * ‖reflCoeff ψ α x₂.1 x₂.2‖ * ‖reflCoeff ψ α x₃.1 x₃.2‖ * ‖reflCoeff ψ α x₄.1 x₄.2‖
      = (‖reflCoeff ψ α x₁.1 x₁.2‖ * ‖reflCoeff ψ α x₂.1 x₂.2‖) * (‖reflCoeff ψ α x₃.1 x₃.2‖ * ‖reflCoeff ψ α x₄.1 x₄.2‖) := by ring
    _ ≤ (B_α * B_α) * (B_α * B_α) := mul_le_mul h12 h34 (by positivity) (by positivity)
    _ = B_α ^ 4 := by ring

theorem abs_moebius_le_one (p : F[X]) : |(moebius F p : ℝ)| ≤ 1 := by
  unfold moebius
  by_cases hsq : Squarefree p
  · rw [hsq.moebius_eq]; push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [UniqueFactorizationMonoid.moebius_of_not_squarefree hsq]; simp

theorem norm_moebius_le_one (p : F[X]) : ‖(moebius F p : ℂ)‖ ≤ 1 := by
  have : ‖(moebius F p : ℂ)‖ = |(moebius F p : ℝ)| := by simp
  rw [this]; exact abs_moebius_le_one p

end StrongDiffUnconditional

end
end OddTwin.Char3Prop26Final


end
