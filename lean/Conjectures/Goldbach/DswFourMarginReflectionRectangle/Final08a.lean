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

theorem ndvd_inner_eq_slices [Fintype F]
    {a H τ j i g e ℓ : ℕ}
    (hH : 0 < H) (hHa : H ≤ a) (hτa : τ ≤ a) (hj : j < τ) (hgi : g + i < τ)
    (ψ : AddChar F ℂ) (α : M F a → ℂ) (Q : M F ℓ) :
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
    InnerQ Q =
      ∑ v₀ : Fin (a + 1), ∑ f₀ : Fin (a + 1), ∑ u : Fin 4 → Fin (a + 1), ∑ s : Fin 4 → Fin (a + 1),
        Slices_deg v₀ f₀ u s := by
  intro A_g R_all InnerQ validG U_other sliceSum Slices_deg
  -- Flatten LHS to a sum over `LHS_set` of `(A, r, E)` and RHS to `RHS_set` of `(v₀, f₀, u, s, R, F₀, U, gp, B, r')`,
  -- then prove `Finset.sum_bij` between them!
  let LHS_set := A_g.biUnion fun A => R_all.biUnion fun r =>
    let D := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
    let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
    if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧ X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
      ((squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter
        (fun E => E.natDegree = e ∧ ¬ Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E)).image
        fun E => (A, r, E)
    else ∅
  let termL (t : (M F a × M F a × M F a × M F a) × (V F H × V F H × V F H × V F H) × F[X]) : ℂ :=
    let A := t.1; let r := t.2.1; let E := t.2.2
    let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
    (smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
    refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
    (moebius F E : ℂ) *
    (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
      ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ X / E),
        (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
  have hLHS_flat : InnerQ Q = ∑ t ∈ LHS_set, termL t := by
    dsimp only [InnerQ, LHS_set]
    rw [Finset.sum_biUnion (fun A₁ _ A₂ _ hne => Finset.disjoint_left.mpr fun t h1 h2 => by
      simp only [Finset.mem_biUnion] at h1 h2
      obtain ⟨_, _, h1'⟩ := h1; obtain ⟨_, _, h2'⟩ := h2
      split_ifs at h1' with c1 <;> split_ifs at h2' with c2
      · simp only [Finset.mem_image] at h1' h2'
        obtain ⟨_, _, rfl⟩ := h1'; obtain ⟨_, _, hEq⟩ := h2'
        exact hne (congrArg Prod.fst hEq).symm
      · simp at h2'
      · simp at h1'
      · simp at h1')]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum, Finset.sum_biUnion (fun r₁ _ r₂ _ hne => Finset.disjoint_left.mpr fun t h1 h2 => by
      split_ifs at h1 with c1 <;> split_ifs at h2 with c2
      · simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, hEq⟩ := h2
        exact hne (congrArg (fun z => z.2.1) hEq).symm
      · simp at h2
      · simp at h1
      · simp at h1)]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with hc
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_image (fun E₁ _ E₂ _ hEq => congrArg (fun z => z.2.2) hEq)]
      refine Finset.sum_congr rfl fun E _ => by dsimp only [termL]; ring
    · simp
  -- Flatten RHS using `LHS_set` directly as the bijection image of valid tuples!
  -- Even simpler: prove `LHS_set = RHS_set_img` by exact forward & backward membership,
  -- then each `sliceSum` equals `∑ t ∈ LHS_set.filter (mapsTo sl), termL t`!
  let mkKey (t : (M F a × M F a × M F a × M F a) × (V F H × V F H × V F H × V F H) × F[X]) :
      F[X] × F[X] × (F[X] × F[X] × F[X] × F[X]) × (F[X] × F[X] × F[X] × F[X]) :=
    let Ap := (t.1.1.val, t.1.2.1.val, t.1.2.2.1.val, t.1.2.2.2.val)
    let D := lcm4 t.1.1.val t.1.2.1.val t.1.2.2.1.val t.1.2.2.2.val
    let C := (t.1.1.val * t.1.2.1.val * t.1.2.2.1.val * t.1.2.2.2.val) / D
    let U0 := canonU Ap t.2.2 0; let U1 := canonU Ap t.2.2 1
    let U2 := canonU Ap t.2.2 2; let U3 := canonU Ap t.2.2 3
    let M_cq := C * Q.val
    (polyRad C, canonF0 Ap t.2.2, (U0, U1, U2, U3),
      (canonSmoothPart M_cq (t.1.1.val / U0), canonSmoothPart M_cq (t.1.2.1.val / U1),
       canonSmoothPart M_cq (t.1.2.2.1.val / U2), canonSmoothPart M_cq (t.1.2.2.2.val / U3)))
  let keyMatch (v₀ f₀ : ℕ) (u s : Fin 4 → ℕ) (R F₀ : F[X]) (U gp : Fin 4 → F[X])
      (t : (M F a × M F a × M F a × M F a) × (V F H × V F H × V F H × V F H) × F[X]) : Prop :=
    t ∈ LHS_set ∧ mkKey t = (R, F₀, (U 0, U 1, U 2, U 3), (gp 0, gp 1, gp 2, gp 3))
  have hpart : ∀ (v₀ f₀ : Fin (a + 1)) (u s : Fin 4 → Fin (a + 1))
      (R : M F v₀.val) (F₀ : F[X])
      (U : M F (u 0).val × M F (u 1).val × M F (u 2).val × M F (u 3).val)
      (gp : M F (s 0).val × M F (s 1).val × M F (s 2).val × M F (s 3).val),
      v₀.val ≤ g → f₀.val ≤ v₀.val →
      f₀.val + (u 0).val + (u 1).val + (u 2).val + (u 3).val = e →
      (∀ ν, (u ν).val < H) → (∀ ν, (s ν).val ≤ a - (u ν).val) →
      validG v₀.val f₀.val (fun ν => (u ν).val) (fun ν => (s ν).val) R.val F₀
        ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val] →
      sliceSum (fun ν => (u ν).val) (fun ν => (s ν).val) F₀
        ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val] =
      ∑ t ∈ LHS_set.filter (fun t =>
        mkKey t = (R.val, F₀, (U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val),
          (gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val))), termL t := by
    intro v₀ f₀ u s R F₀ U gp hv₀g hf₀v he_eq hu_lt hs_le hvg
    obtain ⟨hRm, hRd, hRsq, hF₀R, hF₀d, hF₀sq, hUp, hUcop, hgp, hUg_cop,
      hGdeg, hradC, hU_C_cop, hQndvd, hF₀G, h2v, hvS, hgS, hgS0⟩ := hvg
    set Uf : Fin 4 → F[X] := ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val]
    set gf : Fin 4 → F[X] := ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val]
    set U_all := Uf 0 * Uf 1 * Uf 2 * Uf 3
    set G_lcm := lcm4 (gf 0) (gf 1) (gf 2) (gf 3)
    set C := (gf 0 * gf 1 * gf 2 * gf 3) / G_lcm
    have hGm : G_lcm.Monic := lcm4_monic (hgp 0).1.ne_zero (hgp 1).1.ne_zero (hgp 2).1.ne_zero (hgp 3).1.ne_zero
    have hDC_g : G_lcm * C = gf 0 * gf 1 * gf 2 * gf 3 :=
      EuclideanDomain.mul_div_cancel' hGm.ne_zero
        (lcm4_dvd_prod4 (hgp 0).1.ne_zero (hgp 1).1.ne_zero (hgp 2).1.ne_zero (hgp 3).1.ne_zero)
    have hCm : C.Monic := hGm.of_mul_monic_left (hDC_g.symm ▸ ((((hgp 0).1.mul (hgp 1).1).mul (hgp 2).1).mul (hgp 3).1))
    have hF₀m : F₀.Monic := ((mem_monicDivisors_iff hRm.ne_zero).mp hF₀R).1
    have hF₀dvdR : F₀ ∣ R.val := ((mem_monicDivisors_iff hRm.ne_zero).mp hF₀R).2
    have hUall_m : U_all.Monic := (((hUp 0).1.mul (hUp 1).1).mul (hUp 2).1).mul (hUp 3).1
    have hU_cond : (∀ ν, (Uf ν).Monic ∧ (Uf ν).natDegree = (u ν).val) ∧
        (∀ ν, (gf ν).Monic ∧ (gf ν).natDegree = (s ν).val) ∧
        (∀ ν, (u ν).val < H) ∧ (∀ ν, (s ν).val ≤ a - (u ν).val) :=
      ⟨fun ν => ⟨(hUp ν).1, (hUp ν).2.1⟩, fun ν => ⟨(hgp ν).1, (hgp ν).2.1⟩, hu_lt, hs_le⟩
    have hfs_CQ : AsymmetricRough.factorSet (C * Q.val) = AsymmetricRough.factorSet (R.val * Q.val) := by
      rw [factorSet_mul_eq hCm.ne_zero Q.2.1.ne_zero, factorSet_mul_eq hRm.ne_zero Q.2.1.ne_zero,
        ← hradC, factorSet_polyRad hCm.ne_zero]
    have hU_cop_g : ∀ ν μ : Fin 4, ν ≠ μ → IsCoprime (Uf ν) (gf μ) := hUg_cop
    have hU_cop_U : ∀ ν μ : Fin 4, ν ≠ μ → IsCoprime (Uf ν) (Uf μ) := hUcop
    have hE_m : (F₀ * U_all).Monic := hF₀m.mul hUall_m
    have hUpd : ∀ ν : Fin 4, (Uf ν).natDegree = (u ν).val := fun ν => (hUp ν).2.1
    have hgpd : ∀ ν : Fin 4, (gf ν).natDegree = (s ν).val := fun ν => (hgp ν).2.1
    have hE_sq : Squarefree (F₀ * U_all) := by
      have hFU : IsCoprime F₀ U_all :=
        isCoprime_of_dvd_coprime hU_C_cop.symm (hF₀dvdR.trans (hradC ▸ polyRad_dvd hCm.ne_zero))
      have hU012_3 : IsCoprime (Uf 0 * Uf 1 * Uf 2) (Uf 3) :=
        (((hUcop 0 3 (by decide)).mul_left (hUcop 1 3 (by decide))).mul_left (hUcop 2 3 (by decide)))
      have hU01_2 : IsCoprime (Uf 0 * Uf 1) (Uf 2) :=
        (hUcop 0 2 (by decide)).mul_left (hUcop 1 2 (by decide))
      have hUall_sq : Squarefree U_all :=
        (squarefree_mul_iff.mpr ⟨hU012_3.isRelPrime,
          squarefree_mul_iff.mpr ⟨hU01_2.isRelPrime,
            squarefree_mul_iff.mpr ⟨(hUcop 0 1 (by decide)).isRelPrime, (hUp 0).2.2, (hUp 1).2.2⟩,
            (hUp 2).2.2⟩,
          (hUp 3).2.2⟩)
      exact squarefree_mul_iff.mpr ⟨hFU.isRelPrime, hF₀sq, hUall_sq⟩
    have hE_d : (F₀ * U_all).natDegree = e := by
      rw [hF₀m.natDegree_mul hUall_m, hF₀d,
        (((hUp 0).1.mul (hUp 1).1).mul (hUp 2).1).natDegree_mul (hUp 3).1,
        ((hUp 0).1.mul (hUp 1).1).natDegree_mul (hUp 2).1,
        (hUp 0).1.natDegree_mul (hUp 1).1, hUpd 0, hUpd 1, hUpd 2, hUpd 3]
      rw [← he_eq]; ring
    -- Biject `(B, r')` satisfying `X' ∈ V_j \ V_{j+1} ∧ F₀ ∣ X'` with `LHS_set.filter (mkKey t = ...)`!
    set uStar := (u 0).val + (u 1).val + (u 2).val + (u 3).val
    set dD' := 4 * a - g - uStar
    let GoodB4 :=
      (((Finset.univ : Finset (M F (a - (u 0).val - (s 0).val))).filter (fun B => IsCoprime B.val (U_other Uf 0 * G_lcm * Q.val))) ×ˢ
       (((Finset.univ : Finset (M F (a - (u 1).val - (s 1).val))).filter (fun B => IsCoprime B.val (U_other Uf 1 * G_lcm * Q.val))) ×ˢ
        (((Finset.univ : Finset (M F (a - (u 2).val - (s 2).val))).filter (fun B => IsCoprime B.val (U_other Uf 2 * G_lcm * Q.val))) ×ˢ
         ((Finset.univ : Finset (M F (a - (u 3).val - (s 3).val))).filter (fun B => IsCoprime B.val (U_other Uf 3 * G_lcm * Q.val)))))).filter fun B =>
        IsCoprime B.1.val B.2.1.val ∧ IsCoprime B.1.val B.2.2.1.val ∧ IsCoprime B.1.val B.2.2.2.val ∧
        IsCoprime B.2.1.val B.2.2.1.val ∧ IsCoprime B.2.1.val B.2.2.2.val ∧ IsCoprime B.2.2.1.val B.2.2.2.val
    let GoodR4 := (Finset.univ : Finset (V F (H - (u 0).val) × V F (H - (u 1).val) × V F (H - (u 2).val) × V F (H - (u 3).val))).filter fun r =>
      r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0
    let mkA (ν : Fin 4) (Bv : F[X]) (hBm : Bv.Monic) (hBd : Bv.natDegree = a - (u ν).val - (s ν).val) : M F a :=
      ⟨Uf ν * gf ν * Bv, ((hUp ν).1.mul (hgp ν).1).mul hBm, by
        rw [((hUp ν).1.mul (hgp ν).1).natDegree_mul hBm, (hUp ν).1.natDegree_mul (hgp ν).1,
          hUpd ν, hgpd ν, hBd]; have := hu_lt ν; have := hs_le ν; omega⟩
    let mkR (ν : Fin 4) (rv : V F (H - (u ν).val)) : V F H :=
      ⟨Uf ν * rv.val, Polynomial.mem_degreeLT.mpr (by
        by_cases hz : rv.val = 0
        · simp [hz]
        · have hlt : rv.val.natDegree < H - (u ν).val := by
            have := Polynomial.mem_degreeLT.mp rv.2; rwa [degree_eq_natDegree hz, Nat.cast_lt] at this
          rw [degree_eq_natDegree (mul_ne_zero (hUp ν).1.ne_zero hz), natDegree_mul (hUp ν).1.ne_zero hz,
            hUpd ν, Nat.cast_lt]; have := hu_lt ν; omega)⟩
    let dom := (GoodB4 ×ˢ GoodR4).filter fun br =>
      let X' := reducedNum (gf 0 * br.1.1.val) (gf 1 * br.1.2.1.val) (gf 2 * br.1.2.2.1.val) (gf 3 * br.1.2.2.2.val)
        br.2.1.val br.2.2.1.val br.2.2.2.1.val br.2.2.2.2.val
      X' ∈ V F (dD' + H - a - j) ∧ X' ∉ V F (dD' + H - a - (j + 1)) ∧ F₀ ∣ X'
    have hD_big_of : ∀ B ∈ GoodB4,
        let D' := G_lcm * B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val
        lcm4 (gf 0 * B.1.val) (gf 1 * B.2.1.val) (gf 2 * B.2.2.1.val) (gf 3 * B.2.2.2.val) = D' ∧
        lcm4 (Uf 0 * gf 0 * B.1.val) (Uf 1 * gf 1 * B.2.1.val) (Uf 2 * gf 2 * B.2.2.1.val) (Uf 3 * gf 3 * B.2.2.2.val) =
          U_all * D' := fun B hB => by
      obtain ⟨hBall, hc12, hc13, hc14, hc23, hc24, hc34⟩ := Finset.mem_filter.mp hB
      obtain ⟨hb0, hb123⟩ := Finset.mem_product.mp hBall
      obtain ⟨hb1, hb23⟩ := Finset.mem_product.mp hb123
      obtain ⟨hb2, hb3⟩ := Finset.mem_product.mp hb23
      have hBc : ∀ {ν : Fin 4} {Bv : F[X]}, IsCoprime Bv (U_other Uf ν * G_lcm * Q.val) →
          IsCoprime Bv (gf 0 * gf 1 * gf 2 * gf 3) := fun hcop => by
        have hG : IsCoprime _ G_lcm := hcop.of_mul_right_left.of_mul_right_right
        obtain ⟨d0, d1, d2, d3⟩ := dvd_lcm4_all (hgp 0).1.ne_zero (hgp 1).1.ne_zero (hgp 2).1.ne_zero (hgp 3).1.ne_zero
        have hc' : ∀ {x : F[X]}, x ∣ G_lcm → IsCoprime _ x := fun hd => (isCoprime_of_dvd_coprime hG.symm hd).symm
        exact (((hc' d0).mul_right (hc' d1)).mul_right (hc' d2)).mul_right (hc' d3)
      have hBU : ∀ {ν μ : Fin 4} {Bv : F[X]}, ν ≠ μ → IsCoprime Bv (U_other Uf ν * G_lcm * Q.val) →
          IsCoprime (Uf μ) Bv := fun {ν μ Bv} hne hcop => by
        have hU : IsCoprime Bv (U_other Uf ν) := hcop.of_mul_right_left.of_mul_right_left
        have hd : Uf μ ∣ U_other Uf ν := Finset.dvd_prod_of_mem Uf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩)
        exact isCoprime_of_dvd_coprime hU.symm hd
      have hD'eq := lcm4_smooth_coprime_eq (hgp 0).1 (hgp 1).1 (hgp 2).1 (hgp 3).1 B.1.2.1 B.2.1.2.1 B.2.2.1.2.1 B.2.2.2.2.1
        hc12 hc13 hc14 hc23 hc24 hc34
        (hBc (Finset.mem_filter.mp hb0).2) (hBc (Finset.mem_filter.mp hb1).2)
        (hBc (Finset.mem_filter.mp hb2).2) (hBc (Finset.mem_filter.mp hb3).2)
      refine ⟨hD'eq, ?_⟩
      have hcopUA : ∀ {ν μ : Fin 4} {Bμ : F[X]}, ν ≠ μ → IsCoprime (Uf ν) Bμ → IsCoprime (Uf ν) (gf μ * Bμ) :=
        fun hne hcb => (hU_cop_g _ _ hne).mul_right hcb
      have hc12' := hcopUA (ν := 0) (μ := 1) (by decide) (hBU (by decide) (Finset.mem_filter.mp hb1).2)
      have hc13' := hcopUA (ν := 0) (μ := 2) (by decide) (hBU (by decide) (Finset.mem_filter.mp hb2).2)
      have hc14' := hcopUA (ν := 0) (μ := 3) (by decide) (hBU (by decide) (Finset.mem_filter.mp hb3).2)
      have hc21' := hcopUA (ν := 1) (μ := 0) (by decide) (hBU (by decide) (Finset.mem_filter.mp hb0).2)
      have hc23' := hcopUA (ν := 1) (μ := 2) (by decide) (hBU (by decide) (Finset.mem_filter.mp hb2).2)
      have hc24' := hcopUA (ν := 1) (μ := 3) (by decide) (hBU (by decide) (Finset.mem_filter.mp hb3).2)
      have hc31' := hcopUA (ν := 2) (μ := 0) (by decide) (hBU (by decide) (Finset.mem_filter.mp hb0).2)
      have hc32' := hcopUA (ν := 2) (μ := 1) (by decide) (hBU (by decide) (Finset.mem_filter.mp hb1).2)
      have hc34' := hcopUA (ν := 2) (μ := 3) (by decide) (hBU (by decide) (Finset.mem_filter.mp hb3).2)
      have hc41' := hcopUA (ν := 3) (μ := 0) (by decide) (hBU (by decide) (Finset.mem_filter.mp hb0).2)
      have hc42' := hcopUA (ν := 3) (μ := 1) (by decide) (hBU (by decide) (Finset.mem_filter.mp hb1).2)
      have hc43' := hcopUA (ν := 3) (μ := 2) (by decide) (hBU (by decide) (Finset.mem_filter.mp hb2).2)
      have hAm0 := (hUp 0).1.mul ((hgp 0).1.mul B.1.2.1)
      have hAm1 := (hUp 1).1.mul ((hgp 1).1.mul B.2.1.2.1)
      have hAm2 := (hUp 2).1.mul ((hgp 2).1.mul B.2.2.1.2.1)
      have hAm3 := (hUp 3).1.mul ((hgp 3).1.mul B.2.2.2.2.1)
      set D' := lcm4 (gf 0 * B.1.val) (gf 1 * B.2.1.val) (gf 2 * B.2.2.1.val) (gf 3 * B.2.2.2.val)
      have hD'm := lcm4_monic ((hgp 0).1.mul B.1.2.1).ne_zero ((hgp 1).1.mul B.2.1.2.1).ne_zero
        ((hgp 2).1.mul B.2.2.1.2.1).ne_zero ((hgp 3).1.mul B.2.2.2.2.1).ne_zero
      obtain ⟨d0, d1, d2, d3⟩ := dvd_lcm4_all hAm0.ne_zero hAm1.ne_zero hAm2.ne_zero hAm3.ne_zero
      obtain ⟨e0, e1, e2, e3⟩ := dvd_lcm4_all ((hgp 0).1.mul B.1.2.1).ne_zero ((hgp 1).1.mul B.2.1.2.1).ne_zero
        ((hgp 2).1.mul B.2.2.1.2.1).ne_zero ((hgp 3).1.mul B.2.2.2.2.1).ne_zero
      have hDm' := lcm4_monic hAm0.ne_zero hAm1.ne_zero hAm2.ne_zero hAm3.ne_zero
      let D_big := lcm4 (Uf 0 * (gf 0 * B.1.val)) (Uf 1 * (gf 1 * B.2.1.val)) (Uf 2 * (gf 2 * B.2.2.1.val)) (Uf 3 * (gf 3 * B.2.2.2.val))
      have hUD_dvd : U_all ∣ D_big :=
        (((hU_cop_U 0 3 (by decide)).mul_left (hU_cop_U 1 3 (by decide))).mul_left (hU_cop_U 2 3 (by decide))).mul_dvd
          (((hU_cop_U 0 2 (by decide)).mul_left (hU_cop_U 1 2 (by decide))).mul_dvd
            ((hU_cop_U 0 1 (by decide)).mul_dvd ((dvd_mul_right _ _).trans d0) ((dvd_mul_right _ _).trans d1))
            ((dvd_mul_right _ _).trans d2))
          ((dvd_mul_right _ _).trans d3)
      have hD_dvd_UD' : D_big ∣ U_all * D' :=
        lcm4_dvd_of_dvd_all hAm0.ne_zero hAm1.ne_zero hAm2.ne_zero hAm3.ne_zero
          (mul_dvd_mul ⟨Uf 1 * Uf 2 * Uf 3, by dsimp only [U_all]; ring⟩ e0)
          (mul_dvd_mul ⟨Uf 0 * Uf 2 * Uf 3, by dsimp only [U_all]; ring⟩ e1)
          (mul_dvd_mul ⟨Uf 0 * Uf 1 * Uf 3, by dsimp only [U_all]; ring⟩ e2)
          (mul_dvd_mul ⟨Uf 0 * Uf 1 * Uf 2, by dsimp only [U_all]; ring⟩ e3)
      have hD'_dvd_quot : D' ∣ D_big / U_all := by
        have hmulU := EuclideanDomain.mul_div_cancel' hUall_m.ne_zero hUD_dvd
        have hrow : ∀ {Ua Ub Uc U1 A1' : F[X]}, Ua.Monic → Ub.Monic → Uc.Monic → U1.Monic → A1'.Monic →
            U_all = Ua * Ub * Uc * U1 → Ua ∣ D_big → Ub ∣ D_big → Uc ∣ D_big → U1 * A1' ∣ D_big →
            IsCoprime Ua Ub → IsCoprime Ua Uc → IsCoprime Ub Uc →
            IsCoprime Ua (U1 * A1') → IsCoprime Ub (U1 * A1') → IsCoprime Uc (U1 * A1') → A1' ∣ D_big / U_all :=
          fun {Ua Ub Uc U1 A1'} _ _ _ _ _ hUeq ha hb hc h1 hab hac hbc ha1 hb1 hc1 => by
            have hAll := ((ha1.mul_left hb1).mul_left hc1).mul_dvd
              ((hac.mul_left hbc).mul_dvd (hab.mul_dvd ha hb) hc) h1
            rw [show Ua * Ub * Uc * (U1 * A1') = U_all * A1' by rw [hUeq]; ring, ← hmulU] at hAll
            exact (mul_dvd_mul_iff_left hUall_m.ne_zero).mp hAll
        exact lcm4_dvd_of_dvd_all ((hgp 0).1.mul B.1.2.1).ne_zero ((hgp 1).1.mul B.2.1.2.1).ne_zero
          ((hgp 2).1.mul B.2.2.1.2.1).ne_zero ((hgp 3).1.mul B.2.2.2.2.1).ne_zero
          (hrow (hUp 1).1 (hUp 2).1 (hUp 3).1 (hUp 0).1 ((hgp 0).1.mul B.1.2.1) (by dsimp only [U_all]; ring)
            ((dvd_mul_right _ _).trans d1) ((dvd_mul_right _ _).trans d2) ((dvd_mul_right _ _).trans d3) d0
            (hU_cop_U 1 2 (by decide)) (hU_cop_U 1 3 (by decide)) (hU_cop_U 2 3 (by decide))
            ((hU_cop_U 1 0 (by decide)).mul_right hc21') ((hU_cop_U 2 0 (by decide)).mul_right hc31') ((hU_cop_U 3 0 (by decide)).mul_right hc41'))
          (hrow (hUp 0).1 (hUp 2).1 (hUp 3).1 (hUp 1).1 ((hgp 1).1.mul B.2.1.2.1) (by dsimp only [U_all]; ring)
            ((dvd_mul_right _ _).trans d0) ((dvd_mul_right _ _).trans d2) ((dvd_mul_right _ _).trans d3) d1
            (hU_cop_U 0 2 (by decide)) (hU_cop_U 0 3 (by decide)) (hU_cop_U 2 3 (by decide))
            ((hU_cop_U 0 1 (by decide)).mul_right hc12') ((hU_cop_U 2 1 (by decide)).mul_right hc32') ((hU_cop_U 3 1 (by decide)).mul_right hc42'))
          (hrow (hUp 0).1 (hUp 1).1 (hUp 3).1 (hUp 2).1 ((hgp 2).1.mul B.2.2.1.2.1) (by dsimp only [U_all]; ring)
            ((dvd_mul_right _ _).trans d0) ((dvd_mul_right _ _).trans d1) ((dvd_mul_right _ _).trans d3) d2
            (hU_cop_U 0 1 (by decide)) (hU_cop_U 0 3 (by decide)) (hU_cop_U 1 3 (by decide))
            ((hU_cop_U 0 2 (by decide)).mul_right hc13') ((hU_cop_U 1 2 (by decide)).mul_right hc23') ((hU_cop_U 3 2 (by decide)).mul_right hc43'))
          (hrow (hUp 0).1 (hUp 1).1 (hUp 2).1 (hUp 3).1 ((hgp 3).1.mul B.2.2.2.2.1) rfl
            ((dvd_mul_right _ _).trans d0) ((dvd_mul_right _ _).trans d1) ((dvd_mul_right _ _).trans d2) d3
            (hU_cop_U 0 1 (by decide)) (hU_cop_U 0 2 (by decide)) (hU_cop_U 1 2 (by decide))
            ((hU_cop_U 0 3 (by decide)).mul_right hc14') ((hU_cop_U 1 3 (by decide)).mul_right hc24') ((hU_cop_U 2 3 (by decide)).mul_right hc34'))
      rw [show Uf 0 * gf 0 * B.1.val = Uf 0 * (gf 0 * B.1.val) by ring,
        show Uf 1 * gf 1 * B.2.1.val = Uf 1 * (gf 1 * B.2.1.val) by ring,
        show Uf 2 * gf 2 * B.2.2.1.val = Uf 2 * (gf 2 * B.2.2.1.val) by ring,
        show Uf 3 * gf 3 * B.2.2.2.val = Uf 3 * (gf 3 * B.2.2.2.val) by ring]
      have hEqU : D_big = U_all * D' := eq_of_monic_of_associated hDm' (hUall_m.mul hD'm) (associated_of_dvd_dvd hD_dvd_UD' (by
        rw [← EuclideanDomain.mul_div_cancel' hUall_m.ne_zero hUD_dvd]; exact mul_dvd_mul_left U_all hD'_dvd_quot))
      dsimp only [D_big, D'] at hEqU
      exact hEqU.trans (congrArg (U_all * ·) hD'eq)
    have hLHS_dom : sliceSum (fun ν => (u ν).val) (fun ν => (s ν).val) F₀ Uf gf =
        ∑ br ∈ dom, termL ((mkA 0 br.1.1.val br.1.1.2.1 br.1.1.2.2,
          mkA 1 br.1.2.1.val br.1.2.1.2.1 br.1.2.1.2.2,
          mkA 2 br.1.2.2.1.val br.1.2.2.1.2.1 br.1.2.2.1.2.2,
          mkA 3 br.1.2.2.2.val br.1.2.2.2.2.1 br.1.2.2.2.2.2),
          (mkR 0 br.2.1, mkR 1 br.2.2.1, mkR 2 br.2.2.2.1, mkR 3 br.2.2.2.2), F₀ * U_all) := by
      dsimp only [sliceSum, dom]
      conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [dite_eq_left hU_cond]
      dsimp only
      by_cases hc :
          let X' := reducedNum (gf 0 * B.1.val) (gf 1 * B.2.1.val) (gf 2 * B.2.2.1.val) (gf 3 * B.2.2.2.val)
            r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
          X' ∈ V F (dD' + H - a - j) ∧ X' ∉ V F (dD' + H - a - (j + 1)) ∧ F₀ ∣ X'
      · rw [ite_eq_left hc, ite_eq_left hc]
        obtain ⟨hD'eq, hD_big⟩ := hD_big_of B hB
        have hX_div_eq : reducedNum (Uf 0 * gf 0 * B.1.val) (Uf 1 * gf 1 * B.2.1.val)
            (Uf 2 * gf 2 * B.2.2.1.val) (Uf 3 * gf 3 * B.2.2.2.val)
            (Uf 0 * r.1.val) (Uf 1 * r.2.1.val) (Uf 2 * r.2.2.1.val) (Uf 3 * r.2.2.2.val) / (F₀ * U_all) =
          reducedNum (gf 0 * B.1.val) (gf 1 * B.2.1.val) (gf 2 * B.2.2.1.val) (gf 3 * B.2.2.2.val)
            r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / F₀ := by
          set A'0 := gf 0 * B.1.val; set A'1 := gf 1 * B.2.1.val
          set A'2 := gf 2 * B.2.2.1.val; set A'3 := gf 3 * B.2.2.2.val
          set D' := lcm4 A'0 A'1 A'2 A'3
          have hA'm0 : A'0.Monic := (hgp 0).1.mul B.1.2.1
          have hA'm1 : A'1.Monic := (hgp 1).1.mul B.2.1.2.1
          have hA'm2 : A'2.Monic := (hgp 2).1.mul B.2.2.1.2.1
          have hA'm3 : A'3.Monic := (hgp 3).1.mul B.2.2.2.2.1
          have hDeq : lcm4 (Uf 0 * gf 0 * B.1.val) (Uf 1 * gf 1 * B.2.1.val)
              (Uf 2 * gf 2 * B.2.2.1.val) (Uf 3 * gf 3 * B.2.2.2.val) = U_all * D' := by
            rw [hD_big, hD'eq]
          obtain ⟨d0, d1, d2, d3⟩ := dvd_lcm4_all hA'm0.ne_zero hA'm1.ne_zero hA'm2.ne_zero hA'm3.ne_zero
          obtain ⟨e0, e1, e2, e3⟩ := dvd_lcm4_all ((hUp 0).1.mul hA'm0).ne_zero ((hUp 1).1.mul hA'm1).ne_zero
            ((hUp 2).1.mul hA'm2).ne_zero ((hUp 3).1.mul hA'm3).ne_zero
          have hq : ∀ {Uν A'ν Urest : F[X]}, Uν.Monic → A'ν.Monic → A'ν ∣ D' →
              Uν * A'ν ∣ U_all * D' → Uν * Urest = U_all →
              (U_all * D') / (Uν * A'ν) = Urest * (D' / A'ν) :=
            fun {Uν A'ν Urest} hUm hAm hAD hUAD hUr => mul_left_cancel₀ (hUm.mul hAm).ne_zero (by
              rw [EuclideanDomain.mul_div_cancel' (hUm.mul hAm).ne_zero hUAD]
              have := EuclideanDomain.mul_div_cancel' hAm.ne_zero hAD
              calc U_all * D' = (Uν * Urest) * (A'ν * (D' / A'ν)) := by rw [hUr, this]
                _ = Uν * A'ν * (Urest * (D' / A'ν)) := by ring)
          have hq0 := hq (Urest := Uf 1 * Uf 2 * Uf 3) (hUp 0).1 hA'm0 d0 (by rw [← hDeq]; simpa only [mul_assoc] using e0) (by dsimp only [U_all]; ring)
          have hq1 := hq (Urest := Uf 0 * Uf 2 * Uf 3) (hUp 1).1 hA'm1 d1 (by rw [← hDeq]; simpa only [mul_assoc] using e1) (by dsimp only [U_all]; ring)
          have hq2 := hq (Urest := Uf 0 * Uf 1 * Uf 3) (hUp 2).1 hA'm2 d2 (by rw [← hDeq]; simpa only [mul_assoc] using e2) (by dsimp only [U_all]; ring)
          have hq3 := hq (Urest := Uf 0 * Uf 1 * Uf 2) (hUp 3).1 hA'm3 d3 (by rw [← hDeq]; simpa only [mul_assoc] using e3) (by dsimp only [U_all]; ring)
          have hXeq : reducedNum (Uf 0 * gf 0 * B.1.val) (Uf 1 * gf 1 * B.2.1.val)
              (Uf 2 * gf 2 * B.2.2.1.val) (Uf 3 * gf 3 * B.2.2.2.val)
              (Uf 0 * r.1.val) (Uf 1 * r.2.1.val) (Uf 2 * r.2.2.1.val) (Uf 3 * r.2.2.2.val) =
            U_all * reducedNum A'0 A'1 A'2 A'3 r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val := by
            dsimp only [reducedNum]
            conv_lhs =>
              rw [hDeq, show Uf 0 * gf 0 * B.1.val = Uf 0 * A'0 by ring,
                show Uf 1 * gf 1 * B.2.1.val = Uf 1 * A'1 by ring,
                show Uf 2 * gf 2 * B.2.2.1.val = Uf 2 * A'2 by ring,
                show Uf 3 * gf 3 * B.2.2.2.val = Uf 3 * A'3 by ring,
                hq0, hq1, hq2, hq3]
            dsimp only [U_all]; ring
          rw [hXeq]
          exact mul_left_cancel₀ hE_m.ne_zero (by
            have hFX' : F₀ ∣ reducedNum A'0 A'1 A'2 A'3 r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val := hc.2.2
            have hdE : F₀ * U_all ∣ U_all * reducedNum A'0 A'1 A'2 A'3 r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val := by
              rw [mul_comm F₀ U_all]; exact mul_dvd_mul_left U_all hFX'
            rw [EuclideanDomain.mul_div_cancel' hE_m.ne_zero hdE,
              show F₀ * U_all * (reducedNum A'0 A'1 A'2 A'3 r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / F₀) =
                U_all * (F₀ * (reducedNum A'0 A'1 A'2 A'3 r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / F₀)) by ring,
              EuclideanDomain.mul_div_cancel' hF₀m.ne_zero hFX'])
        dsimp only [termL, mkA, mkR]
        rw [hD_big, hX_div_eq,
          show U_all * (G_lcm * B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) =
            U_all * G_lcm * B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val by ring]
        dsimp only [U_all, G_lcm]
        ring
      · rw [ite_eq_right hc, ite_eq_right hc]; ring
    rw [hLHS_dom]
    refine Finset.sum_bij (fun br _ =>
      ((mkA 0 br.1.1.val br.1.1.2.1 br.1.1.2.2,
        mkA 1 br.1.2.1.val br.1.2.1.2.1 br.1.2.1.2.2,
        mkA 2 br.1.2.2.1.val br.1.2.2.1.2.1 br.1.2.2.1.2.2,
        mkA 3 br.1.2.2.2.val br.1.2.2.2.2.1 br.1.2.2.2.2.2),
       (mkR 0 br.2.1, mkR 1 br.2.2.1, mkR 2 br.2.2.2.1, mkR 3 br.2.2.2.2), F₀ * U_all))
      ?_ ?_ ?_ (fun _ _ => rfl)
    · -- `mapsTo`
      intro ⟨B, r⟩ hbr
      obtain ⟨hBR, hX'in, hX'out, hF₀X'⟩ := Finset.mem_filter.mp hbr
      obtain ⟨hB, hr⟩ := Finset.mem_product.mp hBR
      obtain ⟨hBall, hc12, hc13, hc14, hc23, hc24, hc34⟩ := Finset.mem_filter.mp hB
      obtain ⟨hb0, hb123⟩ := Finset.mem_product.mp hBall
      obtain ⟨hb1, hb23⟩ := Finset.mem_product.mp hb123
      obtain ⟨hb2, hb3⟩ := Finset.mem_product.mp hb23
      obtain ⟨hr0, hr1, hr2, hr3⟩ := (Finset.mem_filter.mp hr).2
      obtain ⟨hD'eq, hD_big⟩ := hD_big_of B hB
      have hBc : ∀ {ν : Fin 4} {Bv : F[X]}, IsCoprime Bv (U_other Uf ν * G_lcm * Q.val) →
          IsCoprime Bv (gf 0 * gf 1 * gf 2 * gf 3) ∧ IsCoprime Bv C ∧ IsCoprime Bv Q.val := fun hcop => by
        have hG : IsCoprime _ G_lcm := hcop.of_mul_right_left.of_mul_right_right
        have hQ : IsCoprime _ Q.val := hcop.of_mul_right_right
        obtain ⟨d0, d1, d2, d3⟩ := dvd_lcm4_all (hgp 0).1.ne_zero (hgp 1).1.ne_zero (hgp 2).1.ne_zero (hgp 3).1.ne_zero
        have hc' : ∀ {x : F[X]}, x ∣ G_lcm → IsCoprime _ x := fun hd => (isCoprime_of_dvd_coprime hG.symm hd).symm
        have hcg := (((hc' d0).mul_right (hc' d1)).mul_right (hc' d2)).mul_right (hc' d3)
        have hC_dvd : C ∣ gf 0 * gf 1 * gf 2 * gf 3 := ⟨G_lcm, hDC_g.symm.trans (mul_comm _ _)⟩
        exact ⟨hcg, (isCoprime_of_dvd_coprime hcg.symm hC_dvd).symm, hQ⟩
      have hb0c := hBc (Finset.mem_filter.mp hb0).2
      have hb1c := hBc (Finset.mem_filter.mp hb1).2
      have hb2c := hBc (Finset.mem_filter.mp hb2).2
      have hb3c := hBc (Finset.mem_filter.mp hb3).2
      set A'0 := gf 0 * B.1.val; set A'1 := gf 1 * B.2.1.val
      set A'2 := gf 2 * B.2.2.1.val; set A'3 := gf 3 * B.2.2.2.val
      set D' := G_lcm * B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val
      set X' := reducedNum A'0 A'1 A'2 A'3 r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
      have hX'ne : X' ≠ 0 := fun hz => hX'out (hz ▸ (V F _).zero_mem)
      have hD'd : D'.natDegree = dD' := by
        dsimp only [D']
        rw [(((hGm.mul B.1.2.1).mul B.2.1.2.1).mul B.2.2.1.2.1).natDegree_mul B.2.2.2.2.1,
          ((hGm.mul B.1.2.1).mul B.2.1.2.1).natDegree_mul B.2.2.1.2.1,
          (hGm.mul B.1.2.1).natDegree_mul B.2.1.2.1, hGm.natDegree_mul B.1.2.1,
          hGdeg, B.1.2.2, B.2.1.2.2, B.2.2.1.2.2, B.2.2.2.2.2]
        have := hu_lt 0; have := hu_lt 1; have := hu_lt 2; have := hu_lt 3
        have := hs_le 0; have := hs_le 1; have := hs_le 2; have := hs_le 3
        have := hgS0; have := hHa; have := hgi; have := hτa
        dsimp only [dD', uStar] at hGdeg ⊢; dsimp only at hgS0 hGdeg; omega
      have hDd : (U_all * D').natDegree = 4 * a - g := by
        have hD'm := (((hGm.mul B.1.2.1).mul B.2.1.2.1).mul B.2.2.1.2.1).mul B.2.2.2.2.1
        rw [hUall_m.natDegree_mul hD'm, hD'd,
          (((hUp 0).1.mul (hUp 1).1).mul (hUp 2).1).natDegree_mul (hUp 3).1,
          ((hUp 0).1.mul (hUp 1).1).natDegree_mul (hUp 2).1,
          (hUp 0).1.natDegree_mul (hUp 1).1, hUpd 0, hUpd 1, hUpd 2, hUpd 3]
        have := hu_lt 0; have := hu_lt 1; have := hu_lt 2; have := hu_lt 3
        have := hs_le 0; have := hs_le 1; have := hs_le 2; have := hs_le 3
        have := hgS0; have := hHa; have := hgi; have := hτa
        dsimp only [dD', uStar] at hGdeg ⊢; dsimp only at hgS0 hGdeg; omega
      have hXeq : reducedNum (Uf 0 * A'0) (Uf 1 * A'1) (Uf 2 * A'2) (Uf 3 * A'3)
          (Uf 0 * r.1.val) (Uf 1 * r.2.1.val) (Uf 2 * r.2.2.1.val) (Uf 3 * r.2.2.2.val) = U_all * X' := by
        have hA'm0 : A'0.Monic := (hgp 0).1.mul B.1.2.1
        have hA'm1 : A'1.Monic := (hgp 1).1.mul B.2.1.2.1
        have hA'm2 : A'2.Monic := (hgp 2).1.mul B.2.2.1.2.1
        have hA'm3 : A'3.Monic := (hgp 3).1.mul B.2.2.2.2.1
        have hDeq : lcm4 (Uf 0 * A'0) (Uf 1 * A'1) (Uf 2 * A'2) (Uf 3 * A'3) = U_all * D' := by
          have := hD_big; simpa only [mul_assoc] using this
        obtain ⟨d0, d1, d2, d3⟩ := dvd_lcm4_all hA'm0.ne_zero hA'm1.ne_zero hA'm2.ne_zero hA'm3.ne_zero
        obtain ⟨e0, e1, e2, e3⟩ := dvd_lcm4_all ((hUp 0).1.mul hA'm0).ne_zero ((hUp 1).1.mul hA'm1).ne_zero
          ((hUp 2).1.mul hA'm2).ne_zero ((hUp 3).1.mul hA'm3).ne_zero
        have hq : ∀ {Uν A'ν Urest : F[X]}, Uν.Monic → A'ν.Monic → A'ν ∣ D' →
            Uν * A'ν ∣ U_all * D' → Uν * Urest = U_all →
            (U_all * D') / (Uν * A'ν) = Urest * (D' / A'ν) :=
          fun {Uν A'ν Urest} hUm hAm hAD hUAD hUr => mul_left_cancel₀ (hUm.mul hAm).ne_zero (by
            rw [EuclideanDomain.mul_div_cancel' (hUm.mul hAm).ne_zero hUAD]
            have := EuclideanDomain.mul_div_cancel' hAm.ne_zero hAD
            calc U_all * D' = (Uν * Urest) * (A'ν * (D' / A'ν)) := by rw [hUr, this]
              _ = Uν * A'ν * (Urest * (D' / A'ν)) := by ring)
        dsimp only [reducedNum]
        conv_lhs =>
          rw [hDeq,
            hq (Urest := Uf 1 * Uf 2 * Uf 3) (hUp 0).1 hA'm0 (hD'eq ▸ d0) (hDeq ▸ e0) (by dsimp only [U_all]; ring),
            hq (Urest := Uf 0 * Uf 2 * Uf 3) (hUp 1).1 hA'm1 (hD'eq ▸ d1) (hDeq ▸ e1) (by dsimp only [U_all]; ring),
            hq (Urest := Uf 0 * Uf 1 * Uf 3) (hUp 2).1 hA'm2 (hD'eq ▸ d2) (hDeq ▸ e2) (by dsimp only [U_all]; ring),
            hq (Urest := Uf 0 * Uf 1 * Uf 2) (hUp 3).1 hA'm3 (hD'eq ▸ d3) (hDeq ▸ e3) (by dsimp only [U_all]; ring)]
        dsimp only [X', reducedNum]; rw [hD'eq]; dsimp only [U_all]; ring
      have hXne : U_all * X' ≠ 0 := mul_ne_zero hUall_m.ne_zero hX'ne
      have hX_in : U_all * X' ∈ V F ((4 * a - g) + H - a - j) := by
        have hlt := Polynomial.mem_degreeLT.mp hX'in
        rw [degree_eq_natDegree hX'ne, Nat.cast_lt] at hlt
        refine Polynomial.mem_degreeLT.mpr ?_
        rw [degree_eq_natDegree hXne, natDegree_mul hUall_m.ne_zero hX'ne,
          (((hUp 0).1.mul (hUp 1).1).mul (hUp 2).1).natDegree_mul (hUp 3).1,
          ((hUp 0).1.mul (hUp 1).1).natDegree_mul (hUp 2).1,
          (hUp 0).1.natDegree_mul (hUp 1).1, hUpd 0, hUpd 1, hUpd 2, hUpd 3, Nat.cast_lt]
        have := hu_lt 0; have := hu_lt 1; have := hu_lt 2; have := hu_lt 3
        have := hgS0; dsimp only [dD', uStar] at hlt; omega
      have hX_out : U_all * X' ∉ V F ((4 * a - g) + H - a - (j + 1)) := fun hin => by
        have hlt := Polynomial.mem_degreeLT.mp hin
        rw [degree_eq_natDegree hXne, natDegree_mul hUall_m.ne_zero hX'ne,
          (((hUp 0).1.mul (hUp 1).1).mul (hUp 2).1).natDegree_mul (hUp 3).1,
          ((hUp 0).1.mul (hUp 1).1).natDegree_mul (hUp 2).1,
          (hUp 0).1.natDegree_mul (hUp 1).1, hUpd 0, hUpd 1, hUpd 2, hUpd 3, Nat.cast_lt] at hlt
        exact hX'out (Polynomial.mem_degreeLT.mpr (by
          rw [degree_eq_natDegree hX'ne, Nat.cast_lt]
          have := hu_lt 0; have := hu_lt 1; have := hu_lt 2; have := hu_lt 3
          have := hgS0; dsimp only [dD', uStar]; omega))
      have hC_big : (Uf 0 * A'0 * (Uf 1 * A'1) * (Uf 2 * A'2) * (Uf 3 * A'3)) / (U_all * D') = C := by
        have hD'm := (((hGm.mul B.1.2.1).mul B.2.1.2.1).mul B.2.2.1.2.1).mul B.2.2.2.2.1
        exact mul_left_cancel₀ (hUall_m.mul hD'm).ne_zero (by
          have hd : U_all * D' ∣ _ := ⟨C, by
            calc Uf 0 * A'0 * (Uf 1 * A'1) * (Uf 2 * A'2) * (Uf 3 * A'3)
                = U_all * (gf 0 * gf 1 * gf 2 * gf 3) * (B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) := by
                    dsimp only [U_all, A'0, A'1, A'2, A'3]; ring
              _ = U_all * (G_lcm * C) * (B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) := by rw [← hDC_g]
              _ = U_all * D' * C := by dsimp only [D']; ring⟩
          rw [EuclideanDomain.mul_div_cancel' (hUall_m.mul hD'm).ne_zero hd]
          calc Uf 0 * A'0 * (Uf 1 * A'1) * (Uf 2 * A'2) * (Uf 3 * A'3)
              = U_all * (gf 0 * gf 1 * gf 2 * gf 3) * (B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) := by
                  dsimp only [U_all, A'0, A'1, A'2, A'3]; ring
            _ = U_all * (G_lcm * C) * (B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) := by rw [← hDC_g]
            _ = U_all * D' * C := by dsimp only [D']; ring)
      -- Verify `mkKey` matches `(R.val, F₀, U, gp)` and `¬ Q.val ∣ canonD'`.
      have hE_D : F₀ * U_all ∣ U_all * D' := by
        have hFD' : F₀ ∣ D' := hF₀G.trans (⟨B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val, by dsimp only [D']; ring⟩)
        rw [mul_comm F₀ U_all]; exact mul_dvd_mul_left U_all hFD'
      have hE_X : F₀ * U_all ∣ U_all * X' := by
        rw [mul_comm F₀ U_all]; exact mul_dvd_mul_left U_all hF₀X'
      have hsp := canon_split_spec (mkA 0 B.1.val B.1.2.1 B.1.2.2).2.1 (mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2).2.1
        (mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2).2.1 (mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2).2.1
        hE_m hE_sq (by simpa only [mkA, hD_big] using hE_D)
        (by dsimp only [mkA, mkR]; rw [show Uf 0 * gf 0 * B.1.val = Uf 0 * A'0 by dsimp only [A'0]; ring,
          show Uf 1 * gf 1 * B.2.1.val = Uf 1 * A'1 by dsimp only [A'1]; ring,
          show Uf 2 * gf 2 * B.2.2.1.val = Uf 2 * A'2 by dsimp only [A'2]; ring,
          show Uf 3 * gf 3 * B.2.2.2.val = Uf 3 * A'3 by dsimp only [A'3]; ring, hXeq]; exact hE_X)
      have hF0_eq : canonF0 ((mkA 0 B.1.val B.1.2.1 B.1.2.2).val, (mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2).val,
          (mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2).val, (mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2).val) (F₀ * U_all) = F₀ := by
        unfold canonF0; dsimp only [mkA]
        rw [show lcm4 (Uf 0 * gf 0 * B.1.val) (Uf 1 * gf 1 * B.2.1.val) (Uf 2 * gf 2 * B.2.2.1.val) (Uf 3 * gf 3 * B.2.2.2.val) = U_all * D' from hD_big,
          show Uf 0 * gf 0 * B.1.val * (Uf 1 * gf 1 * B.2.1.val) * (Uf 2 * gf 2 * B.2.2.1.val) * (Uf 3 * gf 3 * B.2.2.2.val) =
            Uf 0 * A'0 * (Uf 1 * A'1) * (Uf 2 * A'2) * (Uf 3 * A'3) by dsimp only [A'0, A'1, A'2, A'3]; ring,
          hC_big, hradC]
        have hFU : IsCoprime U_all R.val := by
          rw [← hradC]
          by_contra hnot
          obtain ⟨p, hpi, hpU, hpR⟩ := exists_irred_dvd_of_not_coprime hnot hUall_m.ne_zero
          obtain ⟨s1, t1, hst⟩ := hU_C_cop
          exact hpi.not_isUnit (isUnit_of_dvd_one (by
            rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hpU s1) (dvd_mul_of_dvd_right (hpR.trans (polyRad_dvd hCm.ne_zero)) t1)))
        have hraw : EuclideanDomain.gcd (F₀ * U_all) R.val ≠ 0 :=
          fun hz => hE_m.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
        refine eq_of_monic_of_associated (Polynomial.monic_normalize hraw) hF₀m (associated_of_dvd_dvd ?_ ?_)
        · have hd1 := (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left (F₀ * U_all) R.val)
          have hd2 := (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right (F₀ * U_all) R.val)
          exact (isCoprime_of_dvd_coprime hFU.symm hd2).dvd_of_dvd_mul_right hd1
        · exact (EuclideanDomain.dvd_gcd (dvd_mul_right _ _) hF₀dvdR).trans (normalize_associated _).symm.dvd
      have hEdiv : (F₀ * U_all) / F₀ = U_all :=
        mul_left_cancel₀ hF₀m.ne_zero (EuclideanDomain.mul_div_cancel' hF₀m.ne_zero (dvd_mul_right F₀ U_all))
      have hU_eq : ∀ {ν : Fin 4} {Bv : F[X]} {Urest : F[X]}, Uf ν * Urest = U_all →
          IsCoprime Urest (Uf ν * gf ν * Bv) →
          normalize (EuclideanDomain.gcd U_all (Uf ν * gf ν * Bv)) = Uf ν := fun {ν Bv Urest} hUr hcr => by
        have hraw : EuclideanDomain.gcd U_all (Uf ν * gf ν * Bv) ≠ 0 :=
          fun hz => hUall_m.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
        refine eq_of_monic_of_associated (Polynomial.monic_normalize hraw) (hUp ν).1 (associated_of_dvd_dvd ?_ ?_)
        · have hd1 := (normalize_associated (EuclideanDomain.gcd U_all (Uf ν * gf ν * Bv))).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left U_all (Uf ν * gf ν * Bv))
          have hd2 := (normalize_associated (EuclideanDomain.gcd U_all (Uf ν * gf ν * Bv))).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right U_all (Uf ν * gf ν * Bv))
          exact (isCoprime_of_dvd_coprime hcr.symm hd2).dvd_of_dvd_mul_right (hd1.trans (dvd_of_eq hUr.symm))
        · exact (EuclideanDomain.dvd_gcd (hUr ▸ dvd_mul_right _ _) (by rw [mul_assoc]; exact dvd_mul_right _ _)).trans
            (normalize_associated _).symm.dvd
      have hBU' : ∀ {ν μ : Fin 4} {Bv : F[X]}, ν ≠ μ → IsCoprime Bv (U_other Uf ν * G_lcm * Q.val) →
          IsCoprime (Uf μ) Bv := fun {ν μ Bv} hne hcop => by
        have hU : IsCoprime Bv (U_other Uf ν) := hcop.of_mul_right_left.of_mul_right_left
        exact isCoprime_of_dvd_coprime hU.symm (Finset.dvd_prod_of_mem Uf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩))
      have hU0e : canonU ((mkA 0 B.1.val B.1.2.1 B.1.2.2).val, (mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2).val,
          (mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2).val, (mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2).val) (F₀ * U_all) 0 = Uf 0 := by
        unfold canonU; dsimp only; rw [hF0_eq, hEdiv]
        exact hU_eq (Urest := Uf 1 * Uf 2 * Uf 3) (by dsimp only [U_all]; ring) (by
          simpa only [mul_assoc] using ((((hU_cop_U 1 0 (by decide)).mul_left (hU_cop_U 2 0 (by decide))).mul_left (hU_cop_U 3 0 (by decide))).mul_right
            ((((hU_cop_g 1 0 (by decide)).mul_left (hU_cop_g 2 0 (by decide))).mul_left (hU_cop_g 3 0 (by decide))).mul_right
              (((hBU' (ν := 0) (μ := 1) (by decide) (Finset.mem_filter.mp hb0).2).mul_left
                  (hBU' (ν := 0) (μ := 2) (by decide) (Finset.mem_filter.mp hb0).2)).mul_left
                (hBU' (ν := 0) (μ := 3) (by decide) (Finset.mem_filter.mp hb0).2)))))
      have hU1e : canonU ((mkA 0 B.1.val B.1.2.1 B.1.2.2).val, (mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2).val,
          (mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2).val, (mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2).val) (F₀ * U_all) 1 = Uf 1 := by
        unfold canonU; dsimp only; rw [hF0_eq, hEdiv]
        exact hU_eq (Urest := Uf 0 * Uf 2 * Uf 3) (by dsimp only [U_all]; ring) (by
          simpa only [mul_assoc] using ((((hU_cop_U 0 1 (by decide)).mul_left (hU_cop_U 2 1 (by decide))).mul_left (hU_cop_U 3 1 (by decide))).mul_right
            ((((hU_cop_g 0 1 (by decide)).mul_left (hU_cop_g 2 1 (by decide))).mul_left (hU_cop_g 3 1 (by decide))).mul_right
              (((hBU' (ν := 1) (μ := 0) (by decide) (Finset.mem_filter.mp hb1).2).mul_left
                  (hBU' (ν := 1) (μ := 2) (by decide) (Finset.mem_filter.mp hb1).2)).mul_left
                (hBU' (ν := 1) (μ := 3) (by decide) (Finset.mem_filter.mp hb1).2)))))
      have hU2e : canonU ((mkA 0 B.1.val B.1.2.1 B.1.2.2).val, (mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2).val,
          (mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2).val, (mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2).val) (F₀ * U_all) 2 = Uf 2 := by
        unfold canonU; dsimp only; rw [hF0_eq, hEdiv]
        exact hU_eq (Urest := Uf 0 * Uf 1 * Uf 3) (by dsimp only [U_all]; ring) (by
          simpa only [mul_assoc] using ((((hU_cop_U 0 2 (by decide)).mul_left (hU_cop_U 1 2 (by decide))).mul_left (hU_cop_U 3 2 (by decide))).mul_right
            ((((hU_cop_g 0 2 (by decide)).mul_left (hU_cop_g 1 2 (by decide))).mul_left (hU_cop_g 3 2 (by decide))).mul_right
              (((hBU' (ν := 2) (μ := 0) (by decide) (Finset.mem_filter.mp hb2).2).mul_left
                  (hBU' (ν := 2) (μ := 1) (by decide) (Finset.mem_filter.mp hb2).2)).mul_left
                (hBU' (ν := 2) (μ := 3) (by decide) (Finset.mem_filter.mp hb2).2)))))
      have hU3e : canonU ((mkA 0 B.1.val B.1.2.1 B.1.2.2).val, (mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2).val,
          (mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2).val, (mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2).val) (F₀ * U_all) 3 = Uf 3 := by
        unfold canonU; dsimp only; rw [hF0_eq, hEdiv]
        exact hU_eq (Urest := Uf 0 * Uf 1 * Uf 2) (by dsimp only [U_all]; ring) (by
          simpa only [mul_assoc] using ((((hU_cop_U 0 3 (by decide)).mul_left (hU_cop_U 1 3 (by decide))).mul_left (hU_cop_U 2 3 (by decide))).mul_right
            ((((hU_cop_g 0 3 (by decide)).mul_left (hU_cop_g 1 3 (by decide))).mul_left (hU_cop_g 2 3 (by decide))).mul_right
              (((hBU' (ν := 3) (μ := 0) (by decide) (Finset.mem_filter.mp hb3).2).mul_left
                  (hBU' (ν := 3) (μ := 1) (by decide) (Finset.mem_filter.mp hb3).2)).mul_left
                (hBU' (ν := 3) (μ := 2) (by decide) (Finset.mem_filter.mp hb3).2)))))
      have hdivU : ∀ (ν : Fin 4) (Bv : F[X]), (Uf ν * gf ν * Bv) / Uf ν = gf ν * Bv := fun ν Bv =>
        mul_left_cancel₀ (hUp ν).1.ne_zero (by rw [EuclideanDomain.mul_div_cancel' (hUp ν).1.ne_zero (by rw [mul_assoc]; exact dvd_mul_right _ _)]; ring)
      have hQ_ndvd_D' : ¬ Q.val ∣ D' := fun hQD' => by
        have hQB := ((hb0c.2.2.mul_left hb1c.2.2).mul_left hb2c.2.2).mul_left hb3c.2.2
        exact hQndvd (hQB.symm.dvd_of_dvd_mul_right (by convert hQD' using 1; dsimp only [D']; ring))
      have hkey : mkKey ((mkA 0 B.1.val B.1.2.1 B.1.2.2, mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2,
          mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2, mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2),
          (mkR 0 r.1, mkR 1 r.2.1, mkR 2 r.2.2.1, mkR 3 r.2.2.2), F₀ * U_all) =
          (R.val, F₀, (U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val), (gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val)) := by
        unfold mkKey; dsimp only
        rw [hU0e, hU1e, hU2e, hU3e, hF0_eq]
        have hCQ_eq : (Uf 0 * gf 0 * B.1.val * (Uf 1 * gf 1 * B.2.1.val) * (Uf 2 * gf 2 * B.2.2.1.val) *
            (Uf 3 * gf 3 * B.2.2.2.val)) / lcm4 (Uf 0 * gf 0 * B.1.val) (Uf 1 * gf 1 * B.2.1.val)
              (Uf 2 * gf 2 * B.2.2.1.val) (Uf 3 * gf 3 * B.2.2.2.val) = C := by
          rw [hD_big, show Uf 0 * gf 0 * B.1.val * (Uf 1 * gf 1 * B.2.1.val) * (Uf 2 * gf 2 * B.2.2.1.val) * (Uf 3 * gf 3 * B.2.2.2.val) =
            Uf 0 * A'0 * (Uf 1 * A'1) * (Uf 2 * A'2) * (Uf 3 * A'3) by dsimp only [A'0, A'1, A'2, A'3]; ring]
          exact hC_big
        rw [hCQ_eq, hradC]
        have hg_eq : ∀ (ν : Fin 4) (Bv : F[X]), Bv.Monic → IsCoprime Bv C → IsCoprime Bv Q.val →
            canonSmoothPart (C * Q.val) (gf ν * Bv) = gf ν := fun ν Bv hBm hBC hBQ =>
          ((canonSmoothPart_spec (hCm.mul Q.2.1).ne_zero ((hgp ν).1.mul hBm)).2.2.2.2.2
            (gf ν) Bv (hgp ν).1 hBm rfl (hfs_CQ ▸ (hgp ν).2.2) (hBC.mul_right hBQ)).1.symm
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
        dsimp only [mkA]
        rw [hdivU 0, hdivU 1, hdivU 2, hdivU 3,
          hg_eq 0 B.1.val B.1.2.1 hb0c.2.1 hb0c.2.2,
          hg_eq 1 B.2.1.val B.2.1.2.1 hb1c.2.1 hb1c.2.2,
          hg_eq 2 B.2.2.1.val B.2.2.1.2.1 hb2c.2.1 hb2c.2.2,
          hg_eq 3 B.2.2.2.val B.2.2.2.2.1 hb3c.2.1 hb3c.2.2]
        rfl
      refine Finset.mem_filter.mpr ⟨?_, hkey⟩
      dsimp only [LHS_set]
      refine Finset.mem_biUnion.mpr ⟨(mkA 0 B.1.val B.1.2.1 B.1.2.2, mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2,
          mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2, mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hD_big, hDd]⟩,
        Finset.mem_biUnion.mpr ⟨(mkR 0 r.1, mkR 1 r.2.1, mkR 2 r.2.2.1, mkR 3 r.2.2.2),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨mul_ne_zero (hUp 0).1.ne_zero hr0, mul_ne_zero (hUp 1).1.ne_zero hr1,
             mul_ne_zero (hUp 2).1.ne_zero hr2, mul_ne_zero (hUp 3).1.ne_zero hr3⟩⟩, ?_⟩⟩
      have hcond_L : reducedNum (Uf 0 * A'0) (Uf 1 * A'1) (Uf 2 * A'2) (Uf 3 * A'3)
          (Uf 0 * r.1.val) (Uf 1 * r.2.1.val) (Uf 2 * r.2.2.1.val) (Uf 3 * r.2.2.2.val) ≠ 0 ∧
          reducedNum (Uf 0 * A'0) (Uf 1 * A'1) (Uf 2 * A'2) (Uf 3 * A'3)
            (Uf 0 * r.1.val) (Uf 1 * r.2.1.val) (Uf 2 * r.2.2.1.val) (Uf 3 * r.2.2.2.val) ∈ V F ((4 * a - g) + H - a - j) ∧
          reducedNum (Uf 0 * A'0) (Uf 1 * A'1) (Uf 2 * A'2) (Uf 3 * A'3)
            (Uf 0 * r.1.val) (Uf 1 * r.2.1.val) (Uf 2 * r.2.2.1.val) (Uf 3 * r.2.2.2.val) ∉ V F ((4 * a - g) + H - a - (j + 1)) := by
        rw [hXeq]; exact ⟨hXne, hX_in, hX_out⟩
      rw [ite_eq_left (by simpa only [mkA, mkR, mul_assoc] using hcond_L)]
      have hDm' := hUall_m.mul ((((hGm.mul B.1.2.1).mul B.2.1.2.1).mul B.2.2.1.2.1).mul B.2.2.2.2.1)
      have hgne : EuclideanDomain.gcd (U_all * D') (U_all * X') ≠ 0 :=
        fun hz => hDm'.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
      refine Finset.mem_image.mpr ⟨F₀ * U_all, Finset.mem_filter.mpr ⟨?_, hE_d, ?_⟩, rfl⟩
      · rw [show lcm4 _ _ _ _ = U_all * D' from hD_big, show reducedNum _ _ _ _ _ _ _ _ = U_all * X' by simpa only [mkA, mkR, mul_assoc] using hXeq]
        exact (mem_sqfreeMonicDiv_iff hgne).mpr ⟨hE_m, hE_sq, EuclideanDomain.dvd_gcd hE_D hE_X⟩
      · unfold canonD'; dsimp only [mkA]
        rw [hU0e, hU1e, hU2e, hU3e, hdivU 0, hdivU 1, hdivU 2, hdivU 3, hD'eq]
        exact hQ_ndvd_D'
    · -- `injOn`
      intro ⟨B₁, r₁⟩ _ ⟨B₂, r₂⟩ _ hEq
      have hmul_inj : ∀ {c x y : F[X]}, c ≠ 0 → c * x = c * y → x = y := fun hc h => mul_left_cancel₀ hc h
      have hB1 := hmul_inj ((hUp 0).1.mul (hgp 0).1).ne_zero (congrArg (fun z => z.1.1.val) hEq)
      have hB2 := hmul_inj ((hUp 1).1.mul (hgp 1).1).ne_zero (congrArg (fun z => z.1.2.1.val) hEq)
      have hB3 := hmul_inj ((hUp 2).1.mul (hgp 2).1).ne_zero (congrArg (fun z => z.1.2.2.1.val) hEq)
      have hB4 := hmul_inj ((hUp 3).1.mul (hgp 3).1).ne_zero (congrArg (fun z => z.1.2.2.2.val) hEq)
      have hr1 := hmul_inj (hUp 0).1.ne_zero (congrArg (fun z => z.2.1.1.val) hEq)
      have hr2 := hmul_inj (hUp 1).1.ne_zero (congrArg (fun z => z.2.1.2.1.val) hEq)
      have hr3 := hmul_inj (hUp 2).1.ne_zero (congrArg (fun z => z.2.1.2.2.1.val) hEq)
      have hr4 := hmul_inj (hUp 3).1.ne_zero (congrArg (fun z => z.2.1.2.2.2.val) hEq)
      exact Prod.ext (Prod.ext (Subtype.ext hB1) (Prod.ext (Subtype.ext hB2) (Prod.ext (Subtype.ext hB3) (Subtype.ext hB4))))
        (Prod.ext (Subtype.ext hr1) (Prod.ext (Subtype.ext hr2) (Prod.ext (Subtype.ext hr3) (Subtype.ext hr4))))
    · -- `surjOn`
      intro ⟨A, r, E⟩ ht
      obtain ⟨htL, hkey⟩ := Finset.mem_filter.mp ht
      simp only [LHS_set, Finset.mem_biUnion] at htL
      obtain ⟨A0, hA0, r0, hr0, hif⟩ := htL
      split_ifs at hif with hc
      · simp only [Finset.mem_image] at hif
        obtain ⟨E0, hE0, hEq0⟩ := hif
        rcases Prod.mk.inj hEq0.symm with ⟨rfl, hEq1⟩
        rcases Prod.mk.inj hEq1 with ⟨rfl, rfl⟩
        have hDm := lcm4_monic A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
        have hgne : EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
            (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val) ≠ 0 :=
          fun hz => hDm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
        have hE1 := (mem_sqfreeMonicDiv_iff hgne).mp (Finset.mem_filter.mp hE0).1
        have hED := hE1.2.2.trans (EuclideanDomain.gcd_dvd_left _ _)
        have hEX := hE1.2.2.trans (EuclideanDomain.gcd_dvd_right _ _)
        have hsp := canon_split_spec A.1.2.1 A.2.1.2.1 A.2.2.1.2.1 A.2.2.2.2.1 hE1.1 hE1.2.1 hED hEX
        obtain ⟨_, _, _, _, _, hA'0m, hA'1m, hA'2m, hA'3m, _, _, _, _, _, _, hE_eq_s,
          hA0_s, hA1_s, hA2_s, hA3_s, hr0_s, hr1_s, hr2_s, hr3_s,
          hD_eq_s, hC_eq_s, hF0X'_s, hXdiv_s, _,
          h12s, h13s, h14s, h21s, h23s, h24s, h31s, h32s, h34s, h41s, h42s, h43s⟩ := hsp
        unfold mkKey at hkey; dsimp only at hkey
        have hF0e : canonF0 (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E = F₀ := congrArg (fun z => z.2.1) hkey
        have hU0e : canonU (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E 0 = Uf 0 := congrArg (fun z => z.2.2.1.1) hkey
        have hU1e : canonU (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E 1 = Uf 1 := congrArg (fun z => z.2.2.1.2.1) hkey
        have hU2e : canonU (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E 2 = Uf 2 := congrArg (fun z => z.2.2.1.2.2.1) hkey
        have hU3e : canonU (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E 3 = Uf 3 := congrArg (fun z => z.2.2.1.2.2.2) hkey
        rw [hF0e, hU0e, hU1e, hU2e, hU3e] at hE_eq_s hF0X'_s hXdiv_s
        rw [hU0e, hU1e, hU2e, hU3e] at hC_eq_s
        rw [hU0e] at hA'0m hA0_s hr0_s h12s h13s h14s
        rw [hU1e] at hA'1m hA1_s hr1_s h21s h23s h24s
        rw [hU2e] at hA'2m hA2_s hr2_s h31s h32s h34s
        rw [hU3e] at hA'3m hA3_s hr3_s h41s h42s h43s
        set Cbig := (A.1.val * A.2.1.val * A.2.2.1.val * A.2.2.2.val) / lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
        have hCbig_m : Cbig.Monic := hDm.of_mul_monic_left
          ((EuclideanDomain.mul_div_cancel' hDm.ne_zero (lcm4_dvd_prod4 A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero)).symm ▸
            (((A.1.2.1.mul A.2.1.2.1).mul A.2.2.1.2.1).mul A.2.2.2.2.1))
        have hge0 : canonSmoothPart (Cbig * Q.val) (A.1.val / Uf 0) = gf 0 := hU0e ▸ congrArg (fun z => z.2.2.2.1) hkey
        have hge1 : canonSmoothPart (Cbig * Q.val) (A.2.1.val / Uf 1) = gf 1 := hU1e ▸ congrArg (fun z => z.2.2.2.2.1) hkey
        have hge2 : canonSmoothPart (Cbig * Q.val) (A.2.2.1.val / Uf 2) = gf 2 := hU2e ▸ congrArg (fun z => z.2.2.2.2.2.1) hkey
        have hge3 : canonSmoothPart (Cbig * Q.val) (A.2.2.2.val / Uf 3) = gf 3 := hU3e ▸ congrArg (fun z => z.2.2.2.2.2.2) hkey
        have hsp0 := canonSmoothPart_spec (hCbig_m.mul Q.2.1).ne_zero hA'0m
        have hsp1 := canonSmoothPart_spec (hCbig_m.mul Q.2.1).ne_zero hA'1m
        have hsp2 := canonSmoothPart_spec (hCbig_m.mul Q.2.1).ne_zero hA'2m
        have hsp3 := canonSmoothPart_spec (hCbig_m.mul Q.2.1).ne_zero hA'3m
        set B0 := (A.1.val / Uf 0) / gf 0; set B1 := (A.2.1.val / Uf 1) / gf 1
        set B2 := (A.2.2.1.val / Uf 2) / gf 2; set B3 := (A.2.2.2.val / Uf 3) / gf 3
        have hB0p : B0 ∈ M F (a - (u 0).val - (s 0).val) := ⟨by dsimp only [B0]; rw [← hge0]; exact hsp0.2.1, by
          have h1 := congrArg natDegree hA0_s
          have h2 := congrArg natDegree (by simpa only [B0, hge0] using hsp0.2.2.1 : A.1.val / Uf 0 = gf 0 * B0)
          rw [(hUp 0).1.natDegree_mul hA'0m, hUpd 0, A.1.2.2] at h1
          rw [(hgp 0).1.natDegree_mul (by dsimp only [B0]; rw [← hge0]; exact hsp0.2.1), hgpd 0] at h2
          have := hu_lt 0; have := hs_le 0; have := hHa; omega⟩
        have hB1p : B1 ∈ M F (a - (u 1).val - (s 1).val) := ⟨by dsimp only [B1]; rw [← hge1]; exact hsp1.2.1, by
          have h1 := congrArg natDegree hA1_s
          have h2 := congrArg natDegree (by simpa only [B1, hge1] using hsp1.2.2.1 : A.2.1.val / Uf 1 = gf 1 * B1)
          rw [(hUp 1).1.natDegree_mul hA'1m, hUpd 1, A.2.1.2.2] at h1
          rw [(hgp 1).1.natDegree_mul (by dsimp only [B1]; rw [← hge1]; exact hsp1.2.1), hgpd 1] at h2
          have := hu_lt 1; have := hs_le 1; have := hHa; omega⟩
        have hB2p : B2 ∈ M F (a - (u 2).val - (s 2).val) := ⟨by dsimp only [B2]; rw [← hge2]; exact hsp2.2.1, by
          have h1 := congrArg natDegree hA2_s
          have h2 := congrArg natDegree (by simpa only [B2, hge2] using hsp2.2.2.1 : A.2.2.1.val / Uf 2 = gf 2 * B2)
          rw [(hUp 2).1.natDegree_mul hA'2m, hUpd 2, A.2.2.1.2.2] at h1
          rw [(hgp 2).1.natDegree_mul (by dsimp only [B2]; rw [← hge2]; exact hsp2.2.1), hgpd 2] at h2
          have := hu_lt 2; have := hs_le 2; have := hHa; omega⟩
        have hB3p : B3 ∈ M F (a - (u 3).val - (s 3).val) := ⟨by dsimp only [B3]; rw [← hge3]; exact hsp3.2.1, by
          have h1 := congrArg natDegree hA3_s
          have h2 := congrArg natDegree (by simpa only [B3, hge3] using hsp3.2.2.1 : A.2.2.2.val / Uf 3 = gf 3 * B3)
          rw [(hUp 3).1.natDegree_mul hA'3m, hUpd 3, A.2.2.2.2.2] at h1
          rw [(hgp 3).1.natDegree_mul (by dsimp only [B3]; rw [← hge3]; exact hsp3.2.1), hgpd 3] at h2
          have := hu_lt 3; have := hs_le 3; have := hHa; omega⟩
        have hr'm : ∀ {Uν rν : F[X]} {uν : ℕ}, Uν.Monic → Uν.natDegree = uν →
            rν ≠ 0 → rν ∈ V F H → rν = Uν * (rν / Uν) → rν / Uν ∈ V F (H - uν) ∧ rν / Uν ≠ 0 :=
          fun {Uν rν uν} hUm hUd hrne hrV hreq => by
            have hqne : rν / Uν ≠ 0 := fun hz => by rw [hz, mul_zero] at hreq; exact hrne hreq
            have hlt := Polynomial.mem_degreeLT.mp hrV
            rw [hreq, degree_eq_natDegree (mul_ne_zero hUm.ne_zero hqne), natDegree_mul hUm.ne_zero hqne, hUd, Nat.cast_lt] at hlt
            exact ⟨Polynomial.mem_degreeLT.mpr (by rw [degree_eq_natDegree hqne, Nat.cast_lt]; omega), hqne⟩
        have hrnz := (Finset.mem_filter.mp hr0).2
        have hr0p := hr'm (hUp 0).1 (hUp 0).2.1 hrnz.1 r.1.2 hr0_s
        have hr1p := hr'm (hUp 1).1 (hUp 1).2.1 hrnz.2.1 r.2.1.2 hr1_s
        have hr2p := hr'm (hUp 2).1 (hUp 2).2.1 hrnz.2.2.1 r.2.2.1.2 hr2_s
        have hr3p := hr'm (hUp 3).1 (hUp 3).2.1 hrnz.2.2.2 r.2.2.2.2 hr3_s
        -- Show `B ∈ GoodB4` using `Cbig = (A'0*A'1*A'2*A'3)/D'` and `lcm4_pair_dvd_C`!
        have hCbig_eq : (A.1.val / Uf 0 * (A.2.1.val / Uf 1) * (A.2.2.1.val / Uf 2) * (A.2.2.2.val / Uf 3)) /
            lcm4 (A.1.val / Uf 0) (A.2.1.val / Uf 1) (A.2.2.1.val / Uf 2) (A.2.2.2.val / Uf 3) = Cbig := by
          simpa only [canonD', hU0e, hU1e, hU2e, hU3e] using hC_eq_s
        have hBm_all : B0.Monic ∧ B1.Monic ∧ B2.Monic ∧ B3.Monic := ⟨hB0p.1, hB1p.1, hB2p.1, hB3p.1⟩
        have hB_cop_CQ : IsCoprime B0 (Cbig * Q.val) ∧ IsCoprime B1 (Cbig * Q.val) ∧
            IsCoprime B2 (Cbig * Q.val) ∧ IsCoprime B3 (Cbig * Q.val) :=
          ⟨by dsimp only [B0]; rw [← hge0]; exact hsp0.2.2.2.2.1,
           by dsimp only [B1]; rw [← hge1]; exact hsp1.2.2.2.2.1,
           by dsimp only [B2]; rw [← hge2]; exact hsp2.2.2.2.2.1,
           by dsimp only [B3]; rw [← hge3]; exact hsp3.2.2.2.2.1⟩
        have hD'm := lcm4_monic hA'0m.ne_zero hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero
        have hDC' := EuclideanDomain.mul_div_cancel' hD'm.ne_zero
          (lcm4_dvd_prod4 hA'0m.ne_zero hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero)
        rw [hCbig_eq] at hDC'
        have hpair : ∀ {a b c d x y : F[X]}, a.Monic → b.Monic → c.Monic → d.Monic →
            lcm4 a b c d = lcm4 (A.1.val / Uf 0) (A.2.1.val / Uf 1) (A.2.2.1.val / Uf 2) (A.2.2.2.val / Uf 3) →
            lcm4 (A.1.val / Uf 0) (A.2.1.val / Uf 1) (A.2.2.1.val / Uf 2) (A.2.2.2.val / Uf 3) * Cbig = a * b * c * d →
            x.Monic → x ∣ a → y ∣ b → IsCoprime x (Cbig * Q.val) → IsCoprime x y :=
          fun ha hb hc hd hL hDC hxm hxa hyb hxCQ => by
            by_contra hnot
            obtain ⟨p, hpi, hpx, hpy⟩ := exists_irred_dvd_of_not_coprime hnot hxm.ne_zero
            have hpC := lcm4_pair_dvd_C hD'm hCbig_m hpi ha hb hc hd hL hDC (hpx.trans hxa) (hpy.trans hyb)
            obtain ⟨s1, t1, hst⟩ := hxCQ.of_mul_right_left
            exact hpi.not_isUnit (isUnit_of_dvd_one (by
              rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hpx s1) (dvd_mul_of_dvd_right hpC t1)))
        have hA'm0 := hA'0m; have hA'm1 := hA'1m; have hA'm2 := hA'2m; have hA'm3 := hA'3m
        have hdB0 : B0 ∣ A.1.val / Uf 0 := ⟨gf 0, by rw [mul_comm]; dsimp only [B0]; rw [← hge0]; exact hsp0.2.2.1⟩
        have hdB1 : B1 ∣ A.2.1.val / Uf 1 := ⟨gf 1, by rw [mul_comm]; dsimp only [B1]; rw [← hge1]; exact hsp1.2.2.1⟩
        have hdB2 : B2 ∣ A.2.2.1.val / Uf 2 := ⟨gf 2, by rw [mul_comm]; dsimp only [B2]; rw [← hge2]; exact hsp2.2.2.1⟩
        have hdB3 : B3 ∣ A.2.2.2.val / Uf 3 := ⟨gf 3, by rw [mul_comm]; dsimp only [B3]; rw [← hge3]; exact hsp3.2.2.1⟩
        have hB12 := hpair hA'm0 hA'm1 hA'm2 hA'm3 rfl hDC' hB0p.1 hdB0 hdB1 hB_cop_CQ.1
        have hB13 := hpair hA'm0 hA'm2 hA'm1 hA'm3 (lcm4_swap23 hA'm0.ne_zero hA'm1.ne_zero hA'm2.ne_zero hA'm3.ne_zero)
          (by rw [hDC']; ring) hB0p.1 hdB0 hdB2 hB_cop_CQ.1
        have hB14 := hpair hA'm0 hA'm3 hA'm2 hA'm1 (lcm4_swap24 hA'm0.ne_zero hA'm1.ne_zero hA'm2.ne_zero hA'm3.ne_zero)
          (by rw [hDC']; ring) hB0p.1 hdB0 hdB3 hB_cop_CQ.1
        have hB23 := hpair hA'm1 hA'm2 hA'm0 hA'm3 (lcm4_rot12 hA'm0.ne_zero hA'm1.ne_zero hA'm2.ne_zero hA'm3.ne_zero)
          (by rw [hDC']; ring) hB1p.1 hdB1 hdB2 hB_cop_CQ.2.1
        have hB24 := hpair hA'm1 hA'm3 hA'm0 hA'm2 (by
          obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all hA'm0.ne_zero hA'm1.ne_zero hA'm2.ne_zero hA'm3.ne_zero
          obtain ⟨e1, e2, e3, e4⟩ := dvd_lcm4_all hA'm1.ne_zero hA'm3.ne_zero hA'm0.ne_zero hA'm2.ne_zero
          exact lcm4_eq_of_dvd hA'm1.ne_zero hA'm3.ne_zero hA'm0.ne_zero hA'm2.ne_zero
            hA'm0.ne_zero hA'm1.ne_zero hA'm2.ne_zero hA'm3.ne_zero d2 d4 d1 d3 e3 e1 e4 e2)
          (by rw [hDC']; ring) hB1p.1 hdB1 hdB3 hB_cop_CQ.2.1
        have hB34 := hpair hA'm2 hA'm3 hA'm0 hA'm1 (lcm4_rot34 hA'm0.ne_zero hA'm1.ne_zero hA'm2.ne_zero hA'm3.ne_zero)
          (by rw [hDC']; ring) hB2p.1 hdB2 hdB3 hB_cop_CQ.2.2.1
        have hB_filt : ∀ {ν : Fin 4} {Bv : F[X]} {Av : F[X]}, Bv.Monic → Bv ∣ Av →
            IsCoprime Bv (Cbig * Q.val) →
            (∀ μ : Fin 4, μ ≠ ν → IsCoprime (Uf μ) Av) →
            IsCoprime Bv (U_other Uf ν * G_lcm * Q.val) := fun {ν Bv Av} hBm hdBA hBCQ hUAv => by
          have hBU : IsCoprime Bv (U_other Uf ν) := by
            dsimp only [U_other]
            exact IsCoprime.prod_right fun μ hμ =>
              isCoprime_of_dvd_coprime (hUAv μ (Finset.mem_filter.mp hμ).2).symm hdBA
          have hBG : IsCoprime Bv G_lcm := by
            refine isCoprime_of_disjoint_factorSet hBm.ne_zero hGm.ne_zero ?_
            have hdG : AsymmetricRough.factorSet G_lcm ⊆ AsymmetricRough.factorSet (Cbig * Q.val) := by
              intro p hp
              obtain ⟨hpi, hpm, hpd⟩ := (AsymmetricRough.mem_factorSet hGm.ne_zero).mp hp
              have hp4 : p ∣ gf 0 * gf 1 * gf 2 * gf 3 := hpd.trans (lcm4_dvd_prod4 (hgp 0).1.ne_zero (hgp 1).1.ne_zero (hgp 2).1.ne_zero (hgp 3).1.ne_zero)
              have hsub : polyRad Cbig = R.val := congrArg Prod.fst hkey
              have hfs_eq : AsymmetricRough.factorSet (Cbig * Q.val) = AsymmetricRough.factorSet (R.val * Q.val) := by
                rw [factorSet_mul_eq hCbig_m.ne_zero Q.2.1.ne_zero, factorSet_mul_eq hRm.ne_zero Q.2.1.ne_zero,
                  ← hsub, factorSet_polyRad hCbig_m.ne_zero]
              rw [hfs_eq]
              rcases hpi.prime.dvd_mul.mp hp4 with h123 | h4d
              · rcases hpi.prime.dvd_mul.mp h123 with h12d | h3d
                · rcases hpi.prime.dvd_mul.mp h12d with h1d | h2d
                  · exact (hgp 0).2.2 ((AsymmetricRough.mem_factorSet (hgp 0).1.ne_zero).mpr ⟨hpi, hpm, h1d⟩)
                  · exact (hgp 1).2.2 ((AsymmetricRough.mem_factorSet (hgp 1).1.ne_zero).mpr ⟨hpi, hpm, h2d⟩)
                · exact (hgp 2).2.2 ((AsymmetricRough.mem_factorSet (hgp 2).1.ne_zero).mpr ⟨hpi, hpm, h3d⟩)
              · exact (hgp 3).2.2 ((AsymmetricRough.mem_factorSet (hgp 3).1.ne_zero).mpr ⟨hpi, hpm, h4d⟩)
            exact Finset.disjoint_of_subset_right hdG (disjoint_factorSet_of_isCoprime hBm.ne_zero (hCbig_m.mul Q.2.1).ne_zero hBCQ)
          exact (hBU.mul_right hBG).mul_right hBCQ.of_mul_right_right
        have hdB0A : B0 ∣ A.1.val := hdB0.trans ⟨Uf 0, hA0_s.trans (mul_comm _ _)⟩
        have hdB1A : B1 ∣ A.2.1.val := hdB1.trans ⟨Uf 1, hA1_s.trans (mul_comm _ _)⟩
        have hdB2A : B2 ∣ A.2.2.1.val := hdB2.trans ⟨Uf 2, hA2_s.trans (mul_comm _ _)⟩
        have hdB3A : B3 ∣ A.2.2.2.val := hdB3.trans ⟨Uf 3, hA3_s.trans (mul_comm _ _)⟩
        have hB0f := hB_filt (ν := 0) hB0p.1 hdB0A hB_cop_CQ.1
          (fun μ hμ => by fin_cases μ; exact absurd rfl hμ; exact h21s; exact h31s; exact h41s)
        have hB1f := hB_filt (ν := 1) hB1p.1 hdB1A hB_cop_CQ.2.1
          (fun μ hμ => by fin_cases μ; exact h12s; exact absurd rfl hμ; exact h32s; exact h42s)
        have hB2f := hB_filt (ν := 2) hB2p.1 hdB2A hB_cop_CQ.2.2.1
          (fun μ hμ => by fin_cases μ; exact h13s; exact h23s; exact absurd rfl hμ; exact h43s)
        have hB3f := hB_filt (ν := 3) hB3p.1 hdB3A hB_cop_CQ.2.2.2
          (fun μ hμ => by fin_cases μ; exact h14s; exact h24s; exact h34s; exact absurd rfl hμ)
        let Btup := ((⟨B0, hB0p⟩ : M F (a - (u 0).val - (s 0).val)),
          (⟨B1, hB1p⟩ : M F (a - (u 1).val - (s 1).val)),
          (⟨B2, hB2p⟩ : M F (a - (u 2).val - (s 2).val)),
          (⟨B3, hB3p⟩ : M F (a - (u 3).val - (s 3).val)))
        let rtup := ((⟨r.1.val / Uf 0, hr0p.1⟩ : V F (H - (u 0).val)),
          (⟨r.2.1.val / Uf 1, hr1p.1⟩ : V F (H - (u 1).val)),
          (⟨r.2.2.1.val / Uf 2, hr2p.1⟩ : V F (H - (u 2).val)),
          (⟨r.2.2.2.val / Uf 3, hr3p.1⟩ : V F (H - (u 3).val)))
        have hBtup_mem : Btup ∈ GoodB4 :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB0f⟩,
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB1f⟩,
              Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB2f⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB3f⟩⟩⟩⟩,
            hB12, hB13, hB14, hB23, hB24, hB34⟩
        have hrtup_mem : rtup ∈ GoodR4 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0p.2, hr1p.2, hr2p.2, hr3p.2⟩
        have hX'in_out :
            reducedNum (gf 0 * B0) (gf 1 * B1) (gf 2 * B2) (gf 3 * B3)
              (r.1.val / Uf 0) (r.2.1.val / Uf 1) (r.2.2.1.val / Uf 2) (r.2.2.2.val / Uf 3) ∈ V F (dD' + H - a - j) ∧
            reducedNum (gf 0 * B0) (gf 1 * B1) (gf 2 * B2) (gf 3 * B3)
              (r.1.val / Uf 0) (r.2.1.val / Uf 1) (r.2.2.1.val / Uf 2) (r.2.2.2.val / Uf 3) ∉ V F (dD' + H - a - (j + 1)) := by
          have hA0eq : gf 0 * B0 = A.1.val / Uf 0 := (hge0 ▸ hsp0.2.2.1).symm
          have hA1eq : gf 1 * B1 = A.2.1.val / Uf 1 := (hge1 ▸ hsp1.2.2.1).symm
          have hA2eq : gf 2 * B2 = A.2.2.1.val / Uf 2 := (hge2 ▸ hsp2.2.2.1).symm
          have hA3eq : gf 3 * B3 = A.2.2.2.val / Uf 3 := (hge3 ▸ hsp3.2.2.1).symm
          have hXdiv_eq : reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val =
              U_all * reducedNum (gf 0 * B0) (gf 1 * B1) (gf 2 * B2) (gf 3 * B3)
                (r.1.val / Uf 0) (r.2.1.val / Uf 1) (r.2.2.1.val / Uf 2) (r.2.2.2.val / Uf 3) := by
            rw [hA0eq, hA1eq, hA2eq, hA3eq, ← EuclideanDomain.mul_div_cancel' hE1.1.ne_zero hEX, hXdiv_s, hE_eq_s]
            calc F₀ * Uf 0 * Uf 1 * Uf 2 * Uf 3 *
                  (reducedNum (A.1.val / Uf 0) (A.2.1.val / Uf 1) (A.2.2.1.val / Uf 2) (A.2.2.2.val / Uf 3)
                    (r.1.val / Uf 0) (r.2.1.val / Uf 1) (r.2.2.1.val / Uf 2) (r.2.2.2.val / Uf 3) / F₀)
                = U_all * (F₀ * (reducedNum (A.1.val / Uf 0) (A.2.1.val / Uf 1) (A.2.2.1.val / Uf 2) (A.2.2.2.val / Uf 3)
                    (r.1.val / Uf 0) (r.2.1.val / Uf 1) (r.2.2.1.val / Uf 2) (r.2.2.2.val / Uf 3) / F₀)) := by
                      dsimp only [U_all]; ring
              _ = U_all * reducedNum (A.1.val / Uf 0) (A.2.1.val / Uf 1) (A.2.2.1.val / Uf 2) (A.2.2.2.val / Uf 3)
                    (r.1.val / Uf 0) (r.2.1.val / Uf 1) (r.2.2.1.val / Uf 2) (r.2.2.2.val / Uf 3) := by
                      rw [EuclideanDomain.mul_div_cancel' hF₀m.ne_zero hF0X'_s]
          have hX'ne : reducedNum (gf 0 * B0) (gf 1 * B1) (gf 2 * B2) (gf 3 * B3)
              (r.1.val / Uf 0) (r.2.1.val / Uf 1) (r.2.2.1.val / Uf 2) (r.2.2.2.val / Uf 3) ≠ 0 :=
            fun hz => hc.1 (by rw [hXdiv_eq, hz, mul_zero])
          have hUd : U_all.natDegree = uStar := by
            rw [(((hUp 0).1.mul (hUp 1).1).mul (hUp 2).1).natDegree_mul (hUp 3).1,
              ((hUp 0).1.mul (hUp 1).1).natDegree_mul (hUp 2).1,
              (hUp 0).1.natDegree_mul (hUp 1).1, (hUp 0).2.1, (hUp 1).2.1, (hUp 2).2.1, (hUp 3).2.1]
          constructor
          · have hlt := Polynomial.mem_degreeLT.mp hc.2.1
            rw [hXdiv_eq, degree_eq_natDegree (mul_ne_zero hUall_m.ne_zero hX'ne),
              natDegree_mul hUall_m.ne_zero hX'ne, hUd, Nat.cast_lt] at hlt
            exact Polynomial.mem_degreeLT.mpr (by rw [degree_eq_natDegree hX'ne, Nat.cast_lt]; dsimp only [dD']; omega)
          · intro hin
            have hlt := Polynomial.mem_degreeLT.mp hin
            rw [degree_eq_natDegree hX'ne, Nat.cast_lt] at hlt
            exact hc.2.2 (Polynomial.mem_degreeLT.mpr (by
              rw [hXdiv_eq, degree_eq_natDegree (mul_ne_zero hUall_m.ne_zero hX'ne),
                natDegree_mul hUall_m.ne_zero hX'ne, hUd, Nat.cast_lt]; dsimp only [dD'] at hlt; omega))
        have hF0X' : F₀ ∣ reducedNum (gf 0 * B0) (gf 1 * B1) (gf 2 * B2) (gf 3 * B3)
            (r.1.val / Uf 0) (r.2.1.val / Uf 1) (r.2.2.1.val / Uf 2) (r.2.2.2.val / Uf 3) := by
          rw [show gf 0 * B0 = A.1.val / Uf 0 from (hge0 ▸ hsp0.2.2.1).symm,
            show gf 1 * B1 = A.2.1.val / Uf 1 from (hge1 ▸ hsp1.2.2.1).symm,
            show gf 2 * B2 = A.2.2.1.val / Uf 2 from (hge2 ▸ hsp2.2.2.1).symm,
            show gf 3 * B3 = A.2.2.2.val / Uf 3 from (hge3 ▸ hsp3.2.2.1).symm]
          exact hF0X'_s
        refine ⟨(Btup, rtup), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hBtup_mem, hrtup_mem⟩, hX'in_out.1, hX'in_out.2, hF0X'⟩, ?_⟩
        have hAe : (mkA 0 B0 hB0p.1 hB0p.2, mkA 1 B1 hB1p.1 hB1p.2, mkA 2 B2 hB2p.1 hB2p.2, mkA 3 B3 hB3p.1 hB3p.2) = A :=
          Prod.ext (Subtype.ext (by dsimp only [mkA]; rw [mul_assoc, (by simpa only [B0, hge0] using hsp0.2.2.1 : A.1.val / Uf 0 = gf 0 * B0).symm]; exact hA0_s.symm))
            (Prod.ext (Subtype.ext (by dsimp only [mkA]; rw [mul_assoc, (by simpa only [B1, hge1] using hsp1.2.2.1 : A.2.1.val / Uf 1 = gf 1 * B1).symm]; exact hA1_s.symm))
              (Prod.ext (Subtype.ext (by dsimp only [mkA]; rw [mul_assoc, (by simpa only [B2, hge2] using hsp2.2.2.1 : A.2.2.1.val / Uf 2 = gf 2 * B2).symm]; exact hA2_s.symm))
                (Subtype.ext (by dsimp only [mkA]; rw [mul_assoc, (by simpa only [B3, hge3] using hsp3.2.2.1 : A.2.2.2.val / Uf 3 = gf 3 * B3).symm]; exact hA3_s.symm))))
        have hre : (mkR 0 rtup.1, mkR 1 rtup.2.1, mkR 2 rtup.2.2.1, mkR 3 rtup.2.2.2) = r :=
          Prod.ext (Subtype.ext hr0_s.symm)
            (Prod.ext (Subtype.ext hr1_s.symm)
              (Prod.ext (Subtype.ext hr2_s.symm) (Subtype.ext hr3_s.symm)))
        have hEe : F₀ * U_all = E := by
          rw [hE_eq_s]; dsimp only [U_all]; ring
        exact Prod.ext hAe (Prod.ext hre hEe)
      · simp at hif
  -- Combine `hpart` across all `(v₀, f₀, u, s, R, F₀, U, gp)`!
  rw [hLHS_flat]
  have hterm_eq : ∀ t ∈ LHS_set, termL t =
      ∑ v₀ : Fin (a + 1), ∑ f₀ : Fin (a + 1), ∑ u : Fin 4 → Fin (a + 1), ∑ s : Fin 4 → Fin (a + 1),
        if v₀.val ≤ g ∧ f₀.val ≤ v₀.val ∧ f₀.val + (u 0).val + (u 1).val + (u 2).val + (u 3).val = e ∧
            (∀ ν, (u ν).val < H) ∧ (∀ ν, (s ν).val ≤ a - (u ν).val) then
          ∑ R ∈ (Finset.univ : Finset (M F v₀.val)).filter (fun R => Squarefree R.val),
            ∑ F₀ ∈ (monicDivisors R.val).filter (fun F₀ => F₀.natDegree = f₀.val),
              ∑ U ∈ (Finset.univ : Finset (M F (u 0).val × M F (u 1).val × M F (u 2).val × M F (u 3).val)),
                ∑ gp ∈ (Finset.univ : Finset (M F (s 0).val × M F (s 1).val × M F (s 2).val × M F (s 3).val)).filter
                    (fun gp => validG v₀.val f₀.val (fun ν => (u ν).val) (fun ν => (s ν).val) R.val F₀
                      ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val]),
                  if mkKey t = (R.val, F₀, (U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val),
                      (gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val)) then termL t else 0
        else 0 := by
    intro ⟨A, r, E⟩ ht
    have ht0 := ht
    simp only [LHS_set, Finset.mem_biUnion] at ht
    obtain ⟨A0, hA0, r0, hr0, hif⟩ := ht
    split_ifs at hif with hc
    · simp only [Finset.mem_image] at hif
      obtain ⟨E0, hE0, hEq0⟩ := hif
      rcases Prod.mk.inj hEq0.symm with ⟨rfl, hEq1⟩
      rcases Prod.mk.inj hEq1 with ⟨rfl, rfl⟩
      have hDm := lcm4_monic A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
      have hgne : EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
          (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val) ≠ 0 :=
        fun hz => hDm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
      have hE1 := (mem_sqfreeMonicDiv_iff hgne).mp (Finset.mem_filter.mp hE0).1
      have hEd := (Finset.mem_filter.mp hE0).2.1
      have hQndvd := (Finset.mem_filter.mp hE0).2.2
      have hED := hE1.2.2.trans (EuclideanDomain.gcd_dvd_left _ _)
      have hEX := hE1.2.2.trans (EuclideanDomain.gcd_dvd_right _ _)
      have hsp := canon_split_spec A.1.2.1 A.2.1.2.1 A.2.2.1.2.1 A.2.2.2.2.1 hE1.1 hE1.2.1 hED hEX
      obtain ⟨hF0m_s, hU0m_s, hU1m_s, hU2m_s, hU3m_s, hA'0_s, hA'1_s, hA'2_s, hA'3_s,
        hF0R_s, hF0sq_s, hU0sq_s, hU1sq_s, hU2sq_s, hU3sq_s, hEeq_s,
        hA0eq_s, hA1eq_s, hA2eq_s, hA3eq_s, hr0eq_s, hr1eq_s, hr2eq_s, hr3eq_s,
        _, hCeq_s, _, _, hUC_s,
        h12_s, h13_s, h14_s, h21_s, h23_s, h24_s, h31_s, h32_s, h34_s, h41_s, h42_s, h43_s⟩ := hsp
      set Ap := (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val)
      set Cbig := (A.1.val * A.2.1.val * A.2.2.1.val * A.2.2.2.val) / lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
      have hCbig_m : Cbig.Monic := hDm.of_mul_monic_left
        ((EuclideanDomain.mul_div_cancel' hDm.ne_zero (lcm4_dvd_prod4 A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero)).symm ▸
          (((A.1.2.1.mul A.2.1.2.1).mul A.2.2.1.2.1).mul A.2.2.2.2.1))
      have hCbig_d : Cbig.natDegree = g := by
        have hm := EuclideanDomain.mul_div_cancel' hDm.ne_zero
          (lcm4_dvd_prod4 A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero)
        have hd := congrArg natDegree hm
        rw [hDm.natDegree_mul hCbig_m, (Finset.mem_filter.mp hA0).2,
          ((A.1.2.1.mul A.2.1.2.1).mul A.2.2.1.2.1).natDegree_mul A.2.2.2.2.1,
          (A.1.2.1.mul A.2.1.2.1).natDegree_mul A.2.2.1.2.1,
          A.1.2.1.natDegree_mul A.2.1.2.1, A.1.2.2, A.2.1.2.2, A.2.2.1.2.2, A.2.2.2.2.2] at hd
        omega
      let R0 := polyRad Cbig
      let F00 := canonF0 Ap E
      let U00 := canonU Ap E 0; let U01 := canonU Ap E 1
      let U02 := canonU Ap E 2; let U03 := canonU Ap E 3
      let g00 := canonSmoothPart (Cbig * Q.val) (A.1.val / U00)
      let g01 := canonSmoothPart (Cbig * Q.val) (A.2.1.val / U01)
      let g02 := canonSmoothPart (Cbig * Q.val) (A.2.2.1.val / U02)
      let g03 := canonSmoothPart (Cbig * Q.val) (A.2.2.2.val / U03)
      have hR0m : R0.Monic := polyRad_monic Cbig
      have hR0sq : Squarefree R0 := polyRad_squarefree hCbig_m.ne_zero
      have hR0_le : R0.natDegree ≤ g :=
        (natDegree_le_of_dvd (polyRad_dvd hCbig_m.ne_zero) hCbig_m.ne_zero).trans_eq hCbig_d
      have hF0_le : F00.natDegree ≤ R0.natDegree := natDegree_le_of_dvd hF0R_s hR0m.ne_zero
      have hrnz := (Finset.mem_filter.mp hr0).2
      have hu_lt_f : ∀ ν : Fin 4, (canonU Ap E ν).natDegree < H := fun ν => by
        have hr' : ∀ {Uν rν r'ν : F[X]}, Uν.Monic → rν ≠ 0 → rν ∈ V F H → rν = Uν * r'ν → Uν.natDegree < H :=
          fun {Uν rν r'ν} _ hrne hrV hreq => by
            have hlt := Polynomial.mem_degreeLT.mp hrV; rw [degree_eq_natDegree hrne, Nat.cast_lt] at hlt
            exact lt_of_le_of_lt (natDegree_le_of_dvd ⟨r'ν, hreq⟩ hrne) hlt
        fin_cases ν
        · exact hr' hU0m_s hrnz.1 r.1.2 hr0eq_s
        · exact hr' hU1m_s hrnz.2.1 r.2.1.2 hr1eq_s
        · exact hr' hU2m_s hrnz.2.2.1 r.2.2.1.2 hr2eq_s
        · exact hr' hU3m_s hrnz.2.2.2 r.2.2.2.2 hr3eq_s
      have hsp0 := canonSmoothPart_spec (hCbig_m.mul Q.2.1).ne_zero hA'0_s
      have hsp1 := canonSmoothPart_spec (hCbig_m.mul Q.2.1).ne_zero hA'1_s
      have hsp2 := canonSmoothPart_spec (hCbig_m.mul Q.2.1).ne_zero hA'2_s
      have hsp3 := canonSmoothPart_spec (hCbig_m.mul Q.2.1).ne_zero hA'3_s
      have hA'd0 : (A.1.val / U00).natDegree = a - U00.natDegree := by
        have h := congrArg natDegree hA0eq_s
        rw [hU0m_s.natDegree_mul hA'0_s, A.1.2.2] at h; dsimp only [U00, Ap] at h ⊢; omega
      have hA'd1 : (A.2.1.val / U01).natDegree = a - U01.natDegree := by
        have h := congrArg natDegree hA1eq_s
        rw [hU1m_s.natDegree_mul hA'1_s, A.2.1.2.2] at h; dsimp only [U01, Ap] at h ⊢; omega
      have hA'd2 : (A.2.2.1.val / U02).natDegree = a - U02.natDegree := by
        have h := congrArg natDegree hA2eq_s
        rw [hU2m_s.natDegree_mul hA'2_s, A.2.2.1.2.2] at h; dsimp only [U02, Ap] at h ⊢; omega
      have hA'd3 : (A.2.2.2.val / U03).natDegree = a - U03.natDegree := by
        have h := congrArg natDegree hA3eq_s
        rw [hU3m_s.natDegree_mul hA'3_s, A.2.2.2.2.2] at h; dsimp only [U03, Ap] at h ⊢; omega
      have hs0_le : g00.natDegree ≤ a - U00.natDegree :=
        (natDegree_le_of_dvd ⟨_, hsp0.2.2.1⟩ hA'0_s.ne_zero).trans_eq hA'd0
      have hs1_le : g01.natDegree ≤ a - U01.natDegree :=
        (natDegree_le_of_dvd ⟨_, hsp1.2.2.1⟩ hA'1_s.ne_zero).trans_eq hA'd1
      have hs2_le : g02.natDegree ≤ a - U02.natDegree :=
        (natDegree_le_of_dvd ⟨_, hsp2.2.2.1⟩ hA'2_s.ne_zero).trans_eq hA'd2
      have hs3_le : g03.natDegree ≤ a - U03.natDegree :=
        (natDegree_le_of_dvd ⟨_, hsp3.2.2.1⟩ hA'3_s.ne_zero).trans_eq hA'd3
      let v₀t : Fin (a + 1) := ⟨R0.natDegree, by omega⟩
      let f₀t : Fin (a + 1) := ⟨F00.natDegree, by omega⟩
      let ut : Fin 4 → Fin (a + 1) := fun ν => ⟨(canonU Ap E ν).natDegree, by have := hu_lt_f ν; omega⟩
      let st : Fin 4 → Fin (a + 1) := ![⟨g00.natDegree, by omega⟩, ⟨g01.natDegree, by omega⟩,
        ⟨g02.natDegree, by omega⟩, ⟨g03.natDegree, by omega⟩]
      have hkey_self : mkKey (A, r, E) = (R0, F00, (U00, U01, U02, U03), (g00, g01, g02, g03)) := rfl
      have hvalid_self : validG v₀t.val f₀t.val (fun ν => (ut ν).val) (fun ν => (st ν).val)
          R0 F00 ![U00, U01, U02, U03] ![g00, g01, g02, g03] := by
        have hraw := canon_validG_helper hF0m_s hF0R_s hF0sq_s
          hU0m_s hU1m_s hU2m_s hU3m_s hU0sq_s hU1sq_s hU2sq_s hU3sq_s
          hA'0_s hA'1_s hA'2_s hA'3_s hA0eq_s hA1eq_s hA2eq_s hA3eq_s
          hCeq_s rfl hUC_s
          h12_s h13_s h14_s h21_s h23_s h24_s h31_s h32_s h34_s h41_s h42_s h43_s
          hCbig_m hCbig_d rfl hR0m hR0sq Q.2.1 hQndvd
          hsp0.1 hsp1.1 hsp2.1 hsp3.1 hsp0.2.1 hsp1.2.1 hsp2.2.1 hsp3.2.1
          hsp0.2.2.1 hsp1.2.2.1 hsp2.2.2.1 hsp3.2.2.1
          hsp0.2.2.2.1 hsp1.2.2.2.1 hsp2.2.2.2.1 hsp3.2.2.2.1
          hsp0.2.2.2.2.1 hsp1.2.2.2.2.1 hsp2.2.2.2.2.1 hsp3.2.2.2.2.1
        have hu_eq : (fun ν : Fin 4 => (ut ν).val) = (fun ν : Fin 4 => (![U00, U01, U02, U03] ν).natDegree) := by
          funext ν; fin_cases ν <;> rfl
        have hs_eq : (fun ν : Fin 4 => (st ν).val) = (fun ν : Fin 4 => (![g00, g01, g02, g03] ν).natDegree) := by
          funext ν; fin_cases ν <;> rfl
        rw [hu_eq, hs_eq]
        exact hraw
      have he_sum : f₀t.val + (ut 0).val + (ut 1).val + (ut 2).val + (ut 3).val = e := by
        have hd := congrArg natDegree hEeq_s
        rw [(((hF0m_s.mul hU0m_s).mul hU1m_s).mul hU2m_s).natDegree_mul hU3m_s,
          ((hF0m_s.mul hU0m_s).mul hU1m_s).natDegree_mul hU2m_s,
          (hF0m_s.mul hU0m_s).natDegree_mul hU1m_s, hF0m_s.natDegree_mul hU0m_s, hEd] at hd
        exact hd.symm
      let Rt : M F v₀t.val := ⟨R0, hR0m, rfl⟩
      let Ut : M F (ut 0).val × M F (ut 1).val × M F (ut 2).val × M F (ut 3).val :=
        (⟨U00, hU0m_s, rfl⟩, ⟨U01, hU1m_s, rfl⟩, ⟨U02, hU2m_s, rfl⟩, ⟨U03, hU3m_s, rfl⟩)
      let gpt : M F (st 0).val × M F (st 1).val × M F (st 2).val × M F (st 3).val :=
        (⟨g00, hsp0.1, rfl⟩, ⟨g01, hsp1.1, rfl⟩, ⟨g02, hsp2.1, rfl⟩, ⟨g03, hsp3.1, rfl⟩)
      have hRt_mem : Rt ∈ (Finset.univ : Finset (M F v₀t.val)).filter (fun R => Squarefree R.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR0sq⟩
      have hF00_mem : F00 ∈ (monicDivisors Rt.val).filter (fun F₀ => F₀.natDegree = f₀t.val) :=
        Finset.mem_filter.mpr ⟨(mem_monicDivisors_iff hR0m.ne_zero).mpr ⟨hF0m_s, hF0R_s⟩, rfl⟩
      have hgpt_mem : gpt ∈ (Finset.univ : Finset (M F (st 0).val × M F (st 1).val × M F (st 2).val × M F (st 3).val)).filter
          (fun gp => validG v₀t.val f₀t.val (fun ν => (ut ν).val) (fun ν => (st ν).val) Rt.val F00
            ![Ut.1.val, Ut.2.1.val, Ut.2.2.1.val, Ut.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val]) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid_self⟩
      let termInner (R : F[X]) (F₀ : F[X]) (U : F[X] × F[X] × F[X] × F[X]) (gp : F[X] × F[X] × F[X] × F[X]) : ℂ :=
        if mkKey (A, r, E) = (R, F₀, U, gp) then termL (A, r, E) else 0
      have h_gp :
          (∑ gp ∈ (Finset.univ : Finset (M F (st 0).val × M F (st 1).val × M F (st 2).val × M F (st 3).val)).filter
              (fun gp => validG v₀t.val f₀t.val (fun ν => (ut ν).val) (fun ν => (st ν).val) Rt.val F00
                ![Ut.1.val, Ut.2.1.val, Ut.2.2.1.val, Ut.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val]),
            if mkKey (A, r, E) = (Rt.val, F00, (Ut.1.val, Ut.2.1.val, Ut.2.2.1.val, Ut.2.2.2.val),
                (gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val)) then termL (A, r, E) else 0) =
          termL (A, r, E) := by
        rw [Finset.sum_eq_single_of_mem gpt hgpt_mem]
        · exact ite_eq_left hkey_self
        · intro gp _ hne
          refine ite_eq_right fun h => hne ?_
          have h := hkey_self.symm.trans h
          exact Prod.ext (Subtype.ext (congrArg (fun z => z.2.2.2.1) h).symm)
            (Prod.ext (Subtype.ext (congrArg (fun z => z.2.2.2.2.1) h).symm)
              (Prod.ext (Subtype.ext (congrArg (fun z => z.2.2.2.2.2.1) h).symm)
                (Subtype.ext (congrArg (fun z => z.2.2.2.2.2.2) h).symm)))
      have h_U :
          (∑ U ∈ (Finset.univ : Finset (M F (ut 0).val × M F (ut 1).val × M F (ut 2).val × M F (ut 3).val)),
            ∑ gp ∈ (Finset.univ : Finset (M F (st 0).val × M F (st 1).val × M F (st 2).val × M F (st 3).val)).filter
                (fun gp => validG v₀t.val f₀t.val (fun ν => (ut ν).val) (fun ν => (st ν).val) Rt.val F00
                  ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val]),
              if mkKey (A, r, E) = (Rt.val, F00, (U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val),
                  (gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val)) then termL (A, r, E) else 0) =
          termL (A, r, E) := by
        rw [Finset.sum_eq_single_of_mem Ut (Finset.mem_univ _)]
        · exact h_gp
        · intro U _ hne
          refine Finset.sum_eq_zero fun gp _ => ite_eq_right fun h => hne ?_
          have h := hkey_self.symm.trans h
          exact Prod.ext (Subtype.ext (congrArg (fun z => z.2.2.1.1) h).symm)
            (Prod.ext (Subtype.ext (congrArg (fun z => z.2.2.1.2.1) h).symm)
              (Prod.ext (Subtype.ext (congrArg (fun z => z.2.2.1.2.2.1) h).symm)
                (Subtype.ext (congrArg (fun z => z.2.2.1.2.2.2) h).symm)))
      have h_F0 :
          (∑ F₀ ∈ (monicDivisors Rt.val).filter (fun F₀ => F₀.natDegree = f₀t.val),
            ∑ U ∈ (Finset.univ : Finset (M F (ut 0).val × M F (ut 1).val × M F (ut 2).val × M F (ut 3).val)),
              ∑ gp ∈ (Finset.univ : Finset (M F (st 0).val × M F (st 1).val × M F (st 2).val × M F (st 3).val)).filter
                  (fun gp => validG v₀t.val f₀t.val (fun ν => (ut ν).val) (fun ν => (st ν).val) Rt.val F₀
                    ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val]),
                if mkKey (A, r, E) = (Rt.val, F₀, (U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val),
                    (gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val)) then termL (A, r, E) else 0) =
          termL (A, r, E) := by
        rw [Finset.sum_eq_single_of_mem F00 hF00_mem]
        · exact h_U
        · intro F₀ _ hne
          refine Finset.sum_eq_zero fun U _ => Finset.sum_eq_zero fun gp _ => ite_eq_right fun h => hne ?_
          exact (congrArg (fun z => z.2.1) (hkey_self.symm.trans h)).symm
      have hinner_single :
          (∑ R ∈ (Finset.univ : Finset (M F v₀t.val)).filter (fun R => Squarefree R.val),
            ∑ F₀ ∈ (monicDivisors R.val).filter (fun F₀ => F₀.natDegree = f₀t.val),
              ∑ U ∈ (Finset.univ : Finset (M F (ut 0).val × M F (ut 1).val × M F (ut 2).val × M F (ut 3).val)),
                ∑ gp ∈ (Finset.univ : Finset (M F (st 0).val × M F (st 1).val × M F (st 2).val × M F (st 3).val)).filter
                    (fun gp => validG v₀t.val f₀t.val (fun ν => (ut ν).val) (fun ν => (st ν).val) R.val F₀
                      ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val]),
                  if mkKey (A, r, E) = (R.val, F₀, (U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val),
                      (gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val)) then termL (A, r, E) else 0) =
          termL (A, r, E) := by
        rw [Finset.sum_eq_single_of_mem Rt hRt_mem]
        · exact h_F0
        · intro R _ hne
          refine Finset.sum_eq_zero fun F₀ _ => Finset.sum_eq_zero fun U _ => Finset.sum_eq_zero fun gp _ =>
            ite_eq_right fun h => hne (Subtype.ext (congrArg Prod.fst (hkey_self.symm.trans h)).symm)
      let S_s (v₀ f₀ : Fin (a + 1)) (u s : Fin 4 → Fin (a + 1)) : ℂ :=
        if v₀.val ≤ g ∧ f₀.val ≤ v₀.val ∧ f₀.val + (u 0).val + (u 1).val + (u 2).val + (u 3).val = e ∧
            (∀ ν, (u ν).val < H) ∧ (∀ ν, (s ν).val ≤ a - (u ν).val) then
          ∑ R ∈ (Finset.univ : Finset (M F v₀.val)).filter (fun R => Squarefree R.val),
            ∑ F₀ ∈ (monicDivisors R.val).filter (fun F₀ => F₀.natDegree = f₀.val),
              ∑ U ∈ (Finset.univ : Finset (M F (u 0).val × M F (u 1).val × M F (u 2).val × M F (u 3).val)),
                ∑ gp ∈ (Finset.univ : Finset (M F (s 0).val × M F (s 1).val × M F (s 2).val × M F (s 3).val)).filter
                    (fun gp => validG v₀.val f₀.val (fun ν => (u ν).val) (fun ν => (s ν).val) R.val F₀
                      ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val]),
                  if mkKey (A, r, E) = (R.val, F₀, (U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val),
                      (gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val)) then termL (A, r, E) else 0
        else 0
      have h_s : ∑ s : Fin 4 → Fin (a + 1), S_s v₀t f₀t ut s = termL (A, r, E) := by
        rw [Finset.sum_eq_single_of_mem st (Finset.mem_univ _)]
        · dsimp only [S_s]
          rw [ite_eq_left ⟨hR0_le, hF0_le, he_sum, hu_lt_f, fun ν => by fin_cases ν <;> assumption⟩]
          exact hinner_single
        · intro s _ hne
          dsimp only [S_s]
          by_cases hc_s : v₀t.val ≤ g ∧ f₀t.val ≤ v₀t.val ∧ f₀t.val + (ut 0).val + (ut 1).val + (ut 2).val + (ut 3).val = e ∧
              (∀ ν, (ut ν).val < H) ∧ (∀ ν, (s ν).val ≤ a - (ut ν).val)
          · rw [ite_eq_left hc_s]
            refine Finset.sum_eq_zero fun R _ => Finset.sum_eq_zero fun F₀ _ => Finset.sum_eq_zero fun U _ => Finset.sum_eq_zero fun gp _ =>
              ite_eq_right fun h => hne ?_
            have h := hkey_self.symm.trans h
            have h0 : g00 = gp.1.val := congrArg (fun z => z.2.2.2.1) h
            have h1 : g01 = gp.2.1.val := congrArg (fun z => z.2.2.2.2.1) h
            have h2 : g02 = gp.2.2.1.val := congrArg (fun z => z.2.2.2.2.2.1) h
            have h3 : g03 = gp.2.2.2.val := congrArg (fun z => z.2.2.2.2.2.2) h
            funext ν; fin_cases ν
            · exact Fin.ext (by change (s 0).val = g00.natDegree; rw [← gp.1.2.2, ← h0])
            · exact Fin.ext (by change (s 1).val = g01.natDegree; rw [← gp.2.1.2.2, ← h1])
            · exact Fin.ext (by change (s 2).val = g02.natDegree; rw [← gp.2.2.1.2.2, ← h2])
            · exact Fin.ext (by change (s 3).val = g03.natDegree; rw [← gp.2.2.2.2.2, ← h3])
          · rw [ite_eq_right hc_s]
      have h_u : ∑ u : Fin 4 → Fin (a + 1), ∑ s : Fin 4 → Fin (a + 1), S_s v₀t f₀t u s = termL (A, r, E) := by
        rw [Finset.sum_eq_single_of_mem ut (Finset.mem_univ _)]
        · exact h_s
        · intro u _ hne
          refine Finset.sum_eq_zero fun s _ => ?_
          dsimp only [S_s]
          by_cases hc_u : v₀t.val ≤ g ∧ f₀t.val ≤ v₀t.val ∧ f₀t.val + (u 0).val + (u 1).val + (u 2).val + (u 3).val = e ∧
              (∀ ν, (u ν).val < H) ∧ (∀ ν, (s ν).val ≤ a - (u ν).val)
          · rw [ite_eq_left hc_u]
            refine Finset.sum_eq_zero fun R _ => Finset.sum_eq_zero fun F₀ _ => Finset.sum_eq_zero fun U _ => Finset.sum_eq_zero fun gp _ =>
              ite_eq_right fun h => hne ?_
            have h := hkey_self.symm.trans h
            have h0 : U00 = U.1.val := congrArg (fun z => z.2.2.1.1) h
            have h1 : U01 = U.2.1.val := congrArg (fun z => z.2.2.1.2.1) h
            have h2 : U02 = U.2.2.1.val := congrArg (fun z => z.2.2.1.2.2.1) h
            have h3 : U03 = U.2.2.2.val := congrArg (fun z => z.2.2.1.2.2.2) h
            funext ν; fin_cases ν
            · exact Fin.ext (by change (u 0).val = U00.natDegree; rw [← U.1.2.2, ← h0])
            · exact Fin.ext (by change (u 1).val = U01.natDegree; rw [← U.2.1.2.2, ← h1])
            · exact Fin.ext (by change (u 2).val = U02.natDegree; rw [← U.2.2.1.2.2, ← h2])
            · exact Fin.ext (by change (u 3).val = U03.natDegree; rw [← U.2.2.2.2.2, ← h3])
          · rw [ite_eq_right hc_u]
      have h_f0 : ∑ f₀ : Fin (a + 1), ∑ u : Fin 4 → Fin (a + 1), ∑ s : Fin 4 → Fin (a + 1), S_s v₀t f₀ u s = termL (A, r, E) := by
        rw [Finset.sum_eq_single_of_mem f₀t (Finset.mem_univ _)]
        · exact h_u
        · intro f₀ _ hne
          refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun s _ => ?_
          dsimp only [S_s]
          by_cases hc_f : v₀t.val ≤ g ∧ f₀.val ≤ v₀t.val ∧ f₀.val + (u 0).val + (u 1).val + (u 2).val + (u 3).val = e ∧
              (∀ ν, (u ν).val < H) ∧ (∀ ν, (s ν).val ≤ a - (u ν).val)
          · rw [ite_eq_left hc_f]
            exact Finset.sum_eq_zero fun R _ => Finset.sum_eq_zero fun F₀ hF₀ => Finset.sum_eq_zero fun U _ => Finset.sum_eq_zero fun gp _ =>
              ite_eq_right fun h => hne (Fin.ext (by rw [← (Finset.mem_filter.mp hF₀).2]; exact (congrArg (fun z => z.2.1.natDegree) (hkey_self.symm.trans h)).symm))
          · rw [ite_eq_right hc_f]
      have h_v0 : ∑ v₀ : Fin (a + 1), ∑ f₀ : Fin (a + 1), ∑ u : Fin 4 → Fin (a + 1), ∑ s : Fin 4 → Fin (a + 1), S_s v₀ f₀ u s = termL (A, r, E) := by
        rw [Finset.sum_eq_single_of_mem v₀t (Finset.mem_univ _)]
        · exact h_f0
        · intro v₀ _ hne
          refine Finset.sum_eq_zero fun f₀ _ => Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun s _ => ?_
          dsimp only [S_s]
          by_cases hc_v : v₀.val ≤ g ∧ f₀.val ≤ v₀.val ∧ f₀.val + (u 0).val + (u 1).val + (u 2).val + (u 3).val = e ∧
              (∀ ν, (u ν).val < H) ∧ (∀ ν, (s ν).val ≤ a - (u ν).val)
          · rw [ite_eq_left hc_v]
            exact Finset.sum_eq_zero fun R _ => Finset.sum_eq_zero fun F₀ _ => Finset.sum_eq_zero fun U _ => Finset.sum_eq_zero fun gp _ =>
              ite_eq_right fun h => hne (Fin.ext (by rw [← R.2.2]; exact (congrArg (fun z => z.1.natDegree) (hkey_self.symm.trans h)).symm))
          · rw [ite_eq_right hc_v]
      exact h_v0.symm
    · simp at hif
  rw [Finset.sum_congr rfl hterm_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v₀ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f₀ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  dsimp only [Slices_deg]
  split_ifs with hcond
  · obtain ⟨hv₀g, hf₀v, he_eq, hu_lt, hs_le⟩ := hcond
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F₀ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun gp hgp => ?_
    rw [← Finset.sum_filter]
    exact (hpart v₀ f₀ u s R F₀ U gp hv₀g hf₀v he_eq hu_lt hs_le (Finset.mem_filter.mp hgp).2).symm
  · simp

end StrongDiffUnconditional
end
end OddTwin.Char3Prop26Final


end
