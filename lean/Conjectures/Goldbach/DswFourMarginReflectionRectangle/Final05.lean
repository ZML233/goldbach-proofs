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
/-! ### `q_ndvd_profile_bound` exact building blocks -/

/-- Exact `V F J` residue-character orthogonality for `X₁ ∈ V F (dD + H - a)`. -/
theorem sum_V_theta_eq_ite [Fintype F] {a H dD J : ℕ}
    (hHa : H ≤ a) (hJ : J ≤ dD + H - a)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {D' X₁ : F[X]}
    (hDm : D'.Monic) (hDd : D'.natDegree = dD) (hX₁ : X₁ ∈ V F (dD + H - a)) :
    (∑ θ : V F J, residueChar F ψ D' (X ^ (a - H) * θ.val * X₁)) =
      if X₁ ∈ V F (dD + H - a - J) then (Fintype.card F : ℂ) ^ J else 0 := by
  let χ : AddChar (V F J) ℂ :=
    ψ.compAddMonoidHom
      { toFun := fun θ => residueCoeff F D' (X ^ (a - H) * θ.val * X₁)
        map_zero' := by simp [residueCoeff_zero]
        map_add' := fun θ₁ θ₂ => by
          change residueCoeff F D' (X ^ (a - H) * (θ₁.val + θ₂.val) * X₁) = _
          rw [mul_add, add_mul, residueCoeff_add] }
  have hsum : (∑ θ : V F J, residueChar F ψ D' (X ^ (a - H) * θ.val * X₁)) = ∑ θ : V F J, χ θ := rfl
  rw [hsum, AddChar.sum_eq_ite]
  have hiff : χ = 0 ↔ X₁ ∈ V F (dD + H - a - J) := by
    constructor
    · intro h1
      have hrcC : ∀ (c : F) (P : F[X]), residueCoeff F D' (C c * P) = c * residueCoeff F D' P := fun c P => by
        unfold residueCoeff
        have hd : D' ∣ C c * P - C c * (P %ₘ D') := by
          have := dvd_mul_of_dvd_right (dvd_modByMonic_sub P D') (C c)
          exact by convert dvd_neg.mpr this using 1; ring
        have hlt : (C c * (P %ₘ D')).degree < D'.degree := by
          by_cases hc : c = 0
          · simp only [hc, map_zero, zero_mul, degree_zero]
            exact bot_lt_iff_ne_bot.mpr (mt degree_eq_bot.mp hDm.ne_zero)
          · rw [degree_C_mul hc]; exact degree_modByMonic_lt P hDm
        rw [modByMonic_eq_of_dvd_sub hDm hd, (modByMonic_eq_self_iff hDm).mpr hlt, coeff_C_mul]
      have hrc0 : ∀ k < J, residueCoeff F D' (X₁ * X ^ (a - H + k)) = 0 := fun k hk => by
        have hψ0 : ∀ m : ℕ, m < J → ∀ c : F,
            ψ (c * residueCoeff F D' (X₁ * X ^ (a - H + m))) = 1 := fun m hm c => by
          let θc : V F J := ⟨C c * X ^ m, Polynomial.mem_degreeLT.mpr (by
            by_cases hc : c = 0
            · simp [hc]
            · rw [degree_C_mul_X_pow m hc]; exact_mod_cast hm)⟩
          have h := congrFun (congrArg DFunLike.coe h1) θc
          change ψ (residueCoeff F D' (X ^ (a - H) * (C c * X ^ m) * X₁)) = 1 at h
          have heq : X ^ (a - H) * (C c * X ^ m) * X₁ = C c * (X₁ * X ^ (a - H + m)) := by
            rw [pow_add]; ring
          rw [heq, hrcC] at h; exact h
        by_contra hne
        obtain ⟨x, hx⟩ : ∃ x : F, ψ x ≠ 1 := by
          by_contra hall; push Not at hall; exact hψ (DFunLike.ext _ _ hall)
        have h2 := hψ0 k hk (x * (residueCoeff F D' (X₁ * X ^ (a - H + k)))⁻¹)
        rw [mul_assoc, inv_mul_cancel₀ hne, mul_one] at h2; exact hx h2
      have hsub : X ^ (a - H) * X₁ ∈ V F (dD - J) := by
        rw [← hDd]
        refine mem_V_sub_of_residueCoeff_X_pow_eq_zero hDm ?_ (by omega) ?_
        · rw [hDd]
          by_cases hz : X₁ = 0
          · simp [hz]
          · have hlt : X₁.natDegree < dD + H - a := by
              have := Polynomial.mem_degreeLT.mp hX₁; rwa [degree_eq_natDegree hz, Nat.cast_lt] at this
            refine Polynomial.mem_degreeLT.mpr ?_
            rw [degree_eq_natDegree (mul_ne_zero (monic_X_pow _).ne_zero hz),
              natDegree_mul (monic_X_pow _).ne_zero hz, natDegree_X_pow, Nat.cast_lt]; omega
        · intro k hk
          have heq : X ^ (a - H) * X₁ * X ^ k = X₁ * X ^ (a - H + k) := by rw [pow_add]; ring
          rw [heq]; exact hrc0 k hk
      by_cases hz : X₁ = 0
      · simp [hz]
      · refine Polynomial.mem_degreeLT.mpr ?_
        have hlt := Polynomial.mem_degreeLT.mp hsub
        rw [degree_eq_natDegree (mul_ne_zero (monic_X_pow _).ne_zero hz),
          natDegree_mul (monic_X_pow _).ne_zero hz, natDegree_X_pow, Nat.cast_lt] at hlt
        rw [degree_eq_natDegree hz, Nat.cast_lt]; omega
    · intro hmem
      ext θ
      change ψ (residueCoeff F D' (X ^ (a - H) * θ.val * X₁)) = 1
      have hdeg : (X ^ (a - H) * θ.val * X₁).degree < ((dD - 1 : ℕ) : WithBot ℕ) := by
        by_cases h0 : X ^ (a - H) * θ.val * X₁ = 0
        · simp [h0]
        · have hθ0 : θ.val ≠ 0 := fun h => h0 (by simp [h])
          have hX0 : X₁ ≠ 0 := fun h => h0 (by simp [h])
          have hθlt : θ.val.natDegree < J := by
            have := Polynomial.mem_degreeLT.mp θ.2; rwa [degree_eq_natDegree hθ0, Nat.cast_lt] at this
          have hXlt : X₁.natDegree < dD + H - a - J := by
            have := Polynomial.mem_degreeLT.mp hmem; rwa [degree_eq_natDegree hX0, Nat.cast_lt] at this
          rw [degree_eq_natDegree h0,
            natDegree_mul (mul_ne_zero (monic_X_pow _).ne_zero hθ0) hX0,
            natDegree_mul (monic_X_pow _).ne_zero hθ0, natDegree_X_pow, Nat.cast_lt]; omega
      have hDlt : (X ^ (a - H) * θ.val * X₁).degree < D'.degree :=
        hdeg.trans_le (by rw [degree_eq_natDegree hDm.ne_zero, hDd]; exact_mod_cast Nat.sub_le dD 1)
      have hrc : residueCoeff F D' (X ^ (a - H) * θ.val * X₁) = 0 := by
        unfold residueCoeff
        rw [(modByMonic_eq_self_iff hDm).mpr hDlt, hDd]
        exact coeff_eq_zero_of_degree_lt hdeg
      rw [hrc, ψ.map_zero_eq_one]
  by_cases hm : X₁ ∈ V F (dD + H - a - J)
  · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm, card_V, Nat.cast_pow]
  · rw [ite_eq_right (mt hiff.mp hm), ite_eq_right hm]

/-- Bijection `W ↦ (W * Bprod) %ₘ L` on `{W ∈ V F (deg L) : IsCoprime W Q}` when `Q ∣ L` and
`IsCoprime Bprod L`. -/
theorem sum_V_coprime_mul_bij [Fintype F] {L Q Bprod : F[X]}
    (hLm : L.Monic) (hQL : Q ∣ L) (hBL : IsCoprime Bprod L) (f : V F L.natDegree → ℂ) :
    (∑ W ∈ (Finset.univ : Finset (V F L.natDegree)).filter (fun W => IsCoprime W.val Q),
        f ⟨(W.val * Bprod) %ₘ L, Polynomial.mem_degreeLT.mpr (by
          rw [← degree_eq_natDegree hLm.ne_zero]; exact degree_modByMonic_lt _ hLm)⟩) =
      ∑ Y ∈ (Finset.univ : Finset (V F L.natDegree)).filter (fun Y => IsCoprime Y.val Q), f Y := by
  let S := (Finset.univ : Finset (V F L.natDegree)).filter (fun W => IsCoprime W.val Q)
  have hBQ : IsCoprime Bprod Q := isCoprime_of_dvd_coprime hBL.symm hQL |>.symm
  have hinv_eq : L ∣ Bprod * modInv Bprod L - 1 := by
    have h1 := modInv_mul_sub_one_dvd hBL
    simpa only [mul_comm] using h1
  have hcop_mod : ∀ {P : F[X]}, IsCoprime P Q → IsCoprime (P %ₘ L) Q := fun {P} hPQ => by
    obtain ⟨k, hk⟩ := hQL
    obtain ⟨s, t, hst⟩ := hPQ
    have hsub := dvd_modByMonic_sub P L
    obtain ⟨m, hm⟩ := hsub
    exact ⟨s, t - s * k * m, by
      have hPm : P %ₘ L - P = Q * (k * m) := by rw [← mul_assoc, ← hk]; exact hm
      have hP : P = P %ₘ L - Q * (k * m) := by linear_combination -hPm
      rw [hP] at hst; linear_combination hst⟩
  refine Finset.sum_nbij'
    (fun W => ⟨(W.val * Bprod) %ₘ L, Polynomial.mem_degreeLT.mpr (by
      rw [← degree_eq_natDegree hLm.ne_zero]; exact degree_modByMonic_lt _ hLm)⟩)
    (fun Y => ⟨(Y.val * modInv Bprod L) %ₘ L, Polynomial.mem_degreeLT.mpr (by
      rw [← degree_eq_natDegree hLm.ne_zero]; exact degree_modByMonic_lt _ hLm)⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro W hW; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcop_mod ((Finset.mem_filter.mp hW).2.mul_left hBQ)⟩
  · intro Y hY
    have hIQ : IsCoprime (modInv Bprod L) Q := by
      obtain ⟨m, hm⟩ := hinv_eq; obtain ⟨k, hk⟩ := hQL
      have hm' : Bprod * modInv Bprod L - 1 = Q * (k * m) := by rw [← mul_assoc, ← hk]; exact hm
      exact ⟨Bprod, -k * m, by linear_combination hm'⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcop_mod ((Finset.mem_filter.mp hY).2.mul_left hIQ)⟩
  · intro W _
    apply Subtype.ext
    have h1 : L ∣ (W.val * Bprod) %ₘ L * modInv Bprod L - W.val := by
      have hs := dvd_modByMonic_sub (W.val * Bprod) L
      calc L ∣ ((W.val * Bprod) %ₘ L - W.val * Bprod) * modInv Bprod L + W.val * (Bprod * modInv Bprod L - 1) :=
            dvd_add (dvd_mul_of_dvd_left hs _) (dvd_mul_of_dvd_right hinv_eq _)
        _ = (W.val * Bprod) %ₘ L * modInv Bprod L - W.val := by ring
    exact (modByMonic_eq_of_dvd_sub hLm h1).trans
      ((modByMonic_eq_self_iff hLm).mpr (by rw [degree_eq_natDegree hLm.ne_zero]; exact Polynomial.mem_degreeLT.mp W.2))
  · intro Y _
    apply Subtype.ext
    have h1 : L ∣ (Y.val * modInv Bprod L) %ₘ L * Bprod - Y.val := by
      have hs := dvd_modByMonic_sub (Y.val * modInv Bprod L) L
      calc L ∣ ((Y.val * modInv Bprod L) %ₘ L - Y.val * modInv Bprod L) * Bprod + Y.val * (Bprod * modInv Bprod L - 1) :=
            dvd_add (dvd_mul_of_dvd_left hs _) (dvd_mul_of_dvd_right hinv_eq _)
        _ = (Y.val * modInv Bprod L) %ₘ L * Bprod - Y.val := by ring
    exact (modByMonic_eq_of_dvd_sub hLm h1).trans
      ((modByMonic_eq_self_iff hLm).mpr (by rw [degree_eq_natDegree hLm.ne_zero]; exact Polynomial.mem_degreeLT.mp Y.2))

/-- Residue-character invariance modulo `L` when `Y ≡ W * (B * Brest) (mod L)`. -/
theorem residueChar_mod_mul_inv [Fintype F] (ψ : AddChar F ℂ)
    {L B Brest W c r : F[X]} (hLm : L.Monic) (hBL : IsCoprime B L) :
    residueChar F ψ L (W * (c * r * Brest)) =
      residueChar F ψ L (c * ((W * (B * Brest)) %ₘ L) * r * modInv B L) := by
  have h1 : L ∣ B * modInv B L - 1 := by
    simpa only [mul_comm] using modInv_mul_sub_one_dvd hBL
  have h2 : L ∣ (W * (B * Brest)) %ₘ L - W * (B * Brest) := dvd_modByMonic_sub _ L
  have hd : L ∣ (W * (c * r * Brest)) - (c * ((W * (B * Brest)) %ₘ L) * r * modInv B L) := by
    have hcomb : L ∣ -(c * r * modInv B L * ((W * (B * Brest)) %ₘ L - W * (B * Brest))) -
        (W * c * r * Brest * (B * modInv B L - 1)) :=
      dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right h2 _)) (dvd_mul_of_dvd_right h1 _)
    convert hcomb using 1; ring
  unfold residueChar residueCoeff
  rw [modByMonic_eq_of_dvd_sub hLm hd]

/-- Exact sign-flip match for rows 3 and 4:
`∑_{r ≠ 0} conj(ψ(-r.coeff(h-1))) * e_L(-c Y r B⁻¹) * e_{g B}(-X^(a-H) θ r) =
 ∑_{r ≠ 0} ψ(-r.coeff(h-1)) * e_L(c Y r B⁻¹) * e_{g B}(X^(a-H) θ r)`. -/
theorem sum_V_ne_zero_conj_eq [Fintype F] {h a H : ℕ} (ψ : AddChar F ℂ)
    (g B L c θ Y : F[X]) :
    (∑ r ∈ (Finset.univ : Finset (V F h)).filter (fun r => r.val ≠ 0),
        conj (ψ (-(r.val.coeff (h - 1)))) *
          residueChar F ψ L (-(c * Y * r.val * modInv B L)) *
          residueChar F ψ (g * B) (-(X ^ (a - H) * θ * r.val))) =
      ∑ r ∈ (Finset.univ : Finset (V F h)).filter (fun r => r.val ≠ 0),
        ψ (-(r.val.coeff (h - 1))) *
          residueChar F ψ L (c * Y * r.val * modInv B L) *
          residueChar F ψ (g * B) (X ^ (a - H) * θ * r.val) := by
  have hconj_ψ : ∀ x : F, conj (ψ (-x)) = ψ x := fun x => by
    have hna : ‖ψ (-x)‖ = 1 := by
      have h0 : Fintype.card F • (-x) = 0 := by
        have hpow : (Multiplicative.ofAdd (-x)) ^ Fintype.card (Multiplicative F) = 1 := pow_card_eq_one
        have hcard : Fintype.card (Multiplicative F) = Fintype.card F :=
          Fintype.card_congr Multiplicative.toAdd
        rw [hcard, ← ofAdd_nsmul] at hpow
        exact Multiplicative.ofAdd.injective hpow
      have hpow : (ψ (-x)) ^ Fintype.card F = 1 := by
        rw [← AddChar.map_nsmul_eq_pow, h0, AddChar.map_zero_eq_one]
      exact Complex.norm_eq_one_of_pow_eq_one hpow (Fintype.card_ne_zero (α := F))
    have hmul : ψ (-x) * conj (ψ (-x)) = 1 := by rw [Complex.mul_conj', hna]; norm_num
    have hmul2 : ψ (-x) * ψ x = 1 := by rw [← ψ.map_add_eq_mul, neg_add_cancel, ψ.map_zero_eq_one]
    exact mul_left_cancel₀ (by intro h; rw [h, zero_mul] at hmul; norm_num at hmul) (hmul.trans hmul2.symm)
  refine Finset.sum_nbij' (fun r => -r) (fun r => -r)
    (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, neg_ne_zero.mpr (Finset.mem_filter.mp hr).2⟩)
    (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, neg_ne_zero.mpr (Finset.mem_filter.mp hr).2⟩)
    (fun r _ => neg_neg r) (fun r _ => neg_neg r) (fun r _ => ?_)
  change conj (ψ (-(r.val.coeff (h - 1)))) * _ * _ = ψ (-((-r.val).coeff (h - 1))) * _ * _
  rw [hconj_ψ, coeff_neg, neg_neg]
  change ψ (r.val.coeff (h - 1)) * residueChar F ψ L (-(c * Y * r.val * modInv B L)) *
      residueChar F ψ (g * B) (-(X ^ (a - H) * θ * r.val)) =
    ψ (r.val.coeff (h - 1)) * residueChar F ψ L (c * Y * (-r.val) * modInv B L) *
      residueChar F ψ (g * B) (X ^ (a - H) * θ * (-r.val))
  have hL : -(c * Y * r.val * modInv B L) = c * Y * (-r.val) * modInv B L := by ring
  have hG : -(X ^ (a - H) * θ * r.val) = X ^ (a - H) * θ * (-r.val) := by ring
  rw [hL, hG]

/-- Disjointness and `lcm4` factorization when `A'_ν = g_ν * B_ν` with `B_ν` pairwise coprime and
coprime to `g₁ * g₂ * g₃ * g₄`. -/
theorem lcm4_smooth_coprime_eq {F : Type*} [Field F]
    {g₁ g₂ g₃ g₄ B₁ B₂ B₃ B₄ : F[X]}
    (hg1 : g₁.Monic) (hg2 : g₂.Monic) (hg3 : g₃.Monic) (hg4 : g₄.Monic)
    (hB1 : B₁.Monic) (hB2 : B₂.Monic) (hB3 : B₃.Monic) (hB4 : B₄.Monic)
    (hB12 : IsCoprime B₁ B₂) (hB13 : IsCoprime B₁ B₃) (hB14 : IsCoprime B₁ B₄)
    (hB23 : IsCoprime B₂ B₃) (hB24 : IsCoprime B₂ B₄) (hB34 : IsCoprime B₃ B₄)
    (hc1 : IsCoprime B₁ (g₁ * g₂ * g₃ * g₄)) (hc2 : IsCoprime B₂ (g₁ * g₂ * g₃ * g₄))
    (hc3 : IsCoprime B₃ (g₁ * g₂ * g₃ * g₄)) (hc4 : IsCoprime B₄ (g₁ * g₂ * g₃ * g₄)) :
    lcm4 (g₁ * B₁) (g₂ * B₂) (g₃ * B₃) (g₄ * B₄) =
      lcm4 g₁ g₂ g₃ g₄ * B₁ * B₂ * B₃ * B₄ := by
  set G := lcm4 g₁ g₂ g₃ g₄
  have hGm : G.Monic := lcm4_monic hg1.ne_zero hg2.ne_zero hg3.ne_zero hg4.ne_zero
  have hGD : G ∣ g₁ * g₂ * g₃ * g₄ := lcm4_dvd_prod4 hg1.ne_zero hg2.ne_zero hg3.ne_zero hg4.ne_zero
  obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all hg1.ne_zero hg2.ne_zero hg3.ne_zero hg4.ne_zero
  have h1 : lcm4 (g₁ * B₁) (g₂ * B₂) (g₃ * B₃) (g₄ * B₄) ∣ G * B₁ * B₂ * B₃ * B₄ :=
    lcm4_dvd_of_dvd_all (mul_ne_zero hg1.ne_zero hB1.ne_zero) (mul_ne_zero hg2.ne_zero hB2.ne_zero)
      (mul_ne_zero hg3.ne_zero hB3.ne_zero) (mul_ne_zero hg4.ne_zero hB4.ne_zero)
      (by rw [show G * B₁ * B₂ * B₃ * B₄ = (G * B₂ * B₃ * B₄) * B₁ by ring]
          exact mul_dvd_mul (d1.trans ⟨B₂ * B₃ * B₄, by ring⟩) dvd_rfl)
      (by rw [show G * B₁ * B₂ * B₃ * B₄ = (G * B₁ * B₃ * B₄) * B₂ by ring]
          exact mul_dvd_mul (d2.trans ⟨B₁ * B₃ * B₄, by ring⟩) dvd_rfl)
      (by rw [show G * B₁ * B₂ * B₃ * B₄ = (G * B₁ * B₂ * B₄) * B₃ by ring]
          exact mul_dvd_mul (d3.trans ⟨B₁ * B₂ * B₄, by ring⟩) dvd_rfl)
      (by rw [show G * B₁ * B₂ * B₃ * B₄ = (G * B₁ * B₂ * B₃) * B₄ by ring]
          exact mul_dvd_mul (d4.trans ⟨B₁ * B₂ * B₃, by ring⟩) dvd_rfl)
  set L := lcm4 (g₁ * B₁) (g₂ * B₂) (g₃ * B₃) (g₄ * B₄)
  have hLm : L.Monic := lcm4_monic (mul_ne_zero hg1.ne_zero hB1.ne_zero) (mul_ne_zero hg2.ne_zero hB2.ne_zero)
    (mul_ne_zero hg3.ne_zero hB3.ne_zero) (mul_ne_zero hg4.ne_zero hB4.ne_zero)
  obtain ⟨e1, e2, e3, e4⟩ := dvd_lcm4_all (mul_ne_zero hg1.ne_zero hB1.ne_zero)
    (mul_ne_zero hg2.ne_zero hB2.ne_zero) (mul_ne_zero hg3.ne_zero hB3.ne_zero) (mul_ne_zero hg4.ne_zero hB4.ne_zero)
  have hG_L : G ∣ L := lcm4_dvd_of_dvd_all hg1.ne_zero hg2.ne_zero hg3.ne_zero hg4.ne_zero
    ((dvd_mul_right g₁ B₁).trans e1) ((dvd_mul_right g₂ B₂).trans e2)
    ((dvd_mul_right g₃ B₃).trans e3) ((dvd_mul_right g₄ B₄).trans e4)
  have hB1_L : B₁ ∣ L := (dvd_mul_left B₁ g₁).trans e1
  have hB2_L : B₂ ∣ L := (dvd_mul_left B₂ g₂).trans e2
  have hB3_L : B₃ ∣ L := (dvd_mul_left B₃ g₃).trans e3
  have hB4_L : B₄ ∣ L := (dvd_mul_left B₄ g₄).trans e4
  have hBG1 : IsCoprime G B₁ := (isCoprime_of_dvd_coprime hc1.symm hGD)
  have hBG2 : IsCoprime G B₂ := (isCoprime_of_dvd_coprime hc2.symm hGD)
  have hBG3 : IsCoprime G B₃ := (isCoprime_of_dvd_coprime hc3.symm hGD)
  have hBG4 : IsCoprime G B₄ := (isCoprime_of_dvd_coprime hc4.symm hGD)
  have h2 : G * B₁ * B₂ * B₃ * B₄ ∣ L :=
    (((hBG4.mul_left hB14).mul_left hB24).mul_left hB34).mul_dvd
      (((hBG3.mul_left hB13).mul_left hB23).mul_dvd
        ((hBG2.mul_left hB12).mul_dvd (hBG1.mul_dvd hG_L hB1_L) hB2_L) hB3_L) hB4_L
  exact eq_of_monic_of_associated hLm ((((hGm.mul hB1).mul hB2).mul hB3).mul hB4) (associated_of_dvd_dvd h1 h2)



/-! ### `q_ndvd_inner_Y_bound` and `q_ndvd_fixed_g_bound` -/

theorem q_ndvd_inner_Y_bound [Fintype F]
    {a H τ j i g v₀ f₀ ℓ : ℕ} (hHa : H ≤ a) (hτa : τ ≤ a) (hτ2H : τ ≤ 2 * H)
    (_hj : j < τ) (hvg : v₀ ≤ g) (hℓ_hi : ℓ ≤ a + H + i)
    (u s : Fin 4 → ℕ)
    (hu_le : ∀ ν, u ν < H) (hs_le : ∀ ν, s ν ≤ a - u ν)
    (h2v : 2 * v₀ ≤ s 0 + s 1 + s 2 + s 3)
    (hvS : ∀ ν : Fin 4, v₀ ≤ (s 0 + s 1 + s 2 + s 3) - s ν)
    (hgS : ∀ ν : Fin 4, g ≤ (s 0 + s 1 + s 2 + s 3) - s ν)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {F₀ Q : F[X]} (hF₀m : F₀.Monic) (hF₀d : F₀.natDegree = f₀)
    (hQm : Q.Monic) (hQd : Q.natDegree = ℓ)
    (gpoly : Fin 4 → F[X])
    (hgm : ∀ ν, (gpoly ν).Monic) (hgd : ∀ ν, (gpoly ν).natDegree = s ν)
    (hGlcm_deg : (lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3)).natDegree = (s 0 + s 1 + s 2 + s 3) - g)
    (hQndvd : ¬ Q ∣ lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3))
    {J : ℕ} (hJj : J ≤ j + 1) (θ : V F J)
    (β : ∀ ν : Fin 4, M F (a - u ν - s ν) → ℂ)
    {Bmax Cdiv ε₁ : ℝ} (hBmax : 0 ≤ Bmax) (hCdiv : 1 ≤ Cdiv) (hε₁ : 0 ≤ ε₁)
    (hβ : ∀ ν B, ‖β ν B‖ ≤ Bmax)
    (hdiv : ∀ f : F[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (f.natDegree : ℝ))) :
    let L := F₀ * Q
    let G_lcm := lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3)
    let q : ℝ := Fintype.card F
    ‖∑ Y ∈ (Finset.univ : Finset (V F L.natDegree)).filter (fun Y => IsCoprime Y.val Q),
        ∏ ν : Fin 4, rowZ (b := a - u ν - s ν) (h := H - u ν) ψ (gpoly ν) L (G_lcm / gpoly ν) θ.val a H (β ν) Y.val‖ ≤
      Bmax ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
        q ^ (2 * ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) *
        q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀ : ℤ) - (ℓ : ℤ) -
          ((u 0 + u 1 + u 2 + u 3 : ℕ) : ℤ) - (τ : ℤ)) *
        q ^ (f₀ + ℓ) := by
  dsimp only
  set L := F₀ * Q
  set G_lcm := lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3)
  set S₀ := s 0 + s 1 + s 2 + s 3
  set uStar := u 0 + u 1 + u 2 + u 3
  let q : ℝ := Fintype.card F
  have hq0 : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hLm : L.Monic := hF₀m.mul hQm
  have hLd : L.natDegree = f₀ + ℓ := by rw [hF₀m.natDegree_mul hQm, hF₀d, hQd]
  have hℓpos : 1 ≤ ℓ := by
    by_contra h0
    have hQ1 : Q = 1 := eq_one_of_monic_natDegree_zero hQm (by rw [hQd]; omega)
    exact hQndvd (hQ1 ▸ one_dvd _)
  have hLpos : 0 < L.natDegree := by rw [hLd]; omega
  have hGm : G_lcm.Monic := lcm4_monic (hgm 0).ne_zero (hgm 1).ne_zero (hgm 2).ne_zero (hgm 3).ne_zero
  obtain ⟨dg0, dg1, dg2, dg3⟩ := dvd_lcm4_all (hgm 0).ne_zero (hgm 1).ne_zero (hgm 2).ne_zero (hgm 3).ne_zero
  have hdvd_G : ∀ ν : Fin 4, gpoly ν ∣ G_lcm := fun ν => by fin_cases ν <;> assumption
  let S_Y := (Finset.univ : Finset (V F L.natDegree)).filter (fun Y => IsCoprime Y.val Q)
  have hLndvd : ∀ ν : Fin 4, ∀ Y ∈ S_Y, ¬ L ∣ (G_lcm / gpoly ν) * Y.val := fun ν Y hY hd => by
    have hQdvd : Q ∣ (G_lcm / gpoly ν) * Y.val := (dvd_mul_left Q F₀).trans hd
    have hQc : Q ∣ G_lcm / gpoly ν := (Finset.mem_filter.mp hY).2.symm.dvd_of_dvd_mul_right hQdvd
    have hcG : G_lcm / gpoly ν ∣ G_lcm :=
      ⟨gpoly ν, (EuclideanDomain.mul_div_cancel' (hgm ν).ne_zero (hdvd_G ν)).symm.trans (mul_comm _ _)⟩
    exact hQndvd (hQc.trans hcG)
  have hθd : θ.val.natDegree ≤ j := by
    by_cases hz : θ.val = 0
    · simp [hz]
    · have := Polynomial.mem_degreeLT.mp θ.2
      rw [degree_eq_natDegree hz, Nat.cast_lt] at this; omega
  -- Permute `Fin 4` so `s (σ 0) ≥ s (σ 1) ≥ s (σ 2) ≥ s (σ 3)`.
  obtain ⟨σ, h10, h21, h32⟩ := exists_perm4_antitone s
  let Z (ν : Fin 4) (Y : V F L.natDegree) : ℂ :=
    rowZ (b := a - u ν - s ν) (h := H - u ν) ψ (gpoly ν) L (G_lcm / gpoly ν) θ.val a H (β ν) Y.val
  have hperm_prod : ∀ Y : V F L.natDegree,
      (∏ ν : Fin 4, Z ν Y) = Z (σ 0) Y * Z (σ 1) Y * Z (σ 2) Y * Z (σ 3) Y := fun Y => by
    rw [← Equiv.prod_comp σ (fun ν => Z ν Y), Fin.prod_univ_four]
  have hS0_perm : s (σ 0) + s (σ 1) + s (σ 2) + s (σ 3) = S₀ := by
    have := Equiv.sum_comp σ s; rw [Fin.sum_univ_four, Fin.sum_univ_four] at this; exact this
  have hu_perm : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = uStar := by
    have := Equiv.sum_comp σ u; rw [Fin.sum_univ_four, Fin.sum_univ_four] at this; exact this
  -- `L^∞` bounds on `σ 2` and `σ 3`.
  let M_inf (ν : Fin 4) : ℝ :=
    Bmax * (2 * Cdiv) * q ^ (ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ)) *
      q ^ (a - u ν - min (s ν) (a - H))
  have hlinf : ∀ ν : Fin 4, ∀ Y ∈ S_Y, ‖Z ν Y‖ ≤ M_inf ν := fun ν Y hY => by
    have h1 := rowZ_linf_bound (b := a - u ν - s ν) (h := H - u ν) (a := a) (H := H) (u := u ν) (s := s ν)
      hHa (by have := hs_le ν; omega) rfl (hu_le ν).le hψ (hgm ν) (hgd ν) hLm hLpos
      (hLndvd ν Y hY) θ.val (β ν) hBmax (hβ ν) (by linarith) hε₁ hdiv
    have h2 : 1 + Cdiv * q ^ (ε₁ * ((L.natDegree + (a - H) + θ.val.natDegree + 1 : ℕ) : ℝ)) ≤
        2 * Cdiv * q ^ (ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ)) := by
      have hexp : q ^ (ε₁ * ((L.natDegree + (a - H) + θ.val.natDegree + 1 : ℕ) : ℝ)) ≤
          q ^ (ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hq1 (mul_le_mul_of_nonneg_left (by exact_mod_cast (by rw [hLd]; omega : _ ≤ _)) hε₁)
      have h1le : (1 : ℝ) ≤ Cdiv * q ^ (ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ)) :=
        one_le_mul_of_one_le_of_one_le hCdiv (Real.one_le_rpow hq1 (by positivity))
      nlinarith
    exact h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hBmax) (by positivity)).trans_eq (by dsimp only [M_inf]; ring))
  -- `L²` bounds on `σ 0` and `σ 1`.
  let d_of (ν : Fin 4) : ℕ := (EuclideanDomain.gcd L (G_lcm / gpoly ν)).natDegree
  have hd_le : ∀ ν : Fin 4, d_of ν ≤ S₀ - g - s ν := fun ν => by
    have hmul := EuclideanDomain.mul_div_cancel' (hgm ν).ne_zero (hdvd_G ν)
    have hcm : (G_lcm / gpoly ν).Monic := (hgm ν).of_mul_monic_left (hmul.symm ▸ hGm)
    have h1 : d_of ν ≤ (G_lcm / gpoly ν).natDegree :=
      natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right L _) hcm.ne_zero
    have hdeg := congrArg natDegree hmul
    rw [(hgm ν).natDegree_mul hcm, hgd ν, hGlcm_deg] at hdeg
    have hgSν := hgS ν
    omega
  have hl2 : ∀ ν : Fin 4,
      Real.sqrt (∑ Y ∈ S_Y, ‖Z ν Y‖ ^ 2) ≤
        Bmax * Real.sqrt (2 * ((a : ℝ) + 1) * Cdiv) *
          q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ) / 2) *
          Real.sqrt (q ^ (f₀ + ℓ)) *
          q ^ (a + H - s ν - 2 * u ν) *
          q ^ (-(1 / 2 : ℝ) * ((min (f₀ + ℓ - d_of ν) (a + H - s ν - 2 * u ν) : ℕ) : ℝ)) := fun ν => by
    have hsub : (∑ Y ∈ S_Y, ‖Z ν Y‖ ^ 2) ≤ ∑ Y : V F L.natDegree, ‖Z ν Y‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hraw := rowZ_l2_bound (b := a - u ν - s ν) (h := H - u ν) (a := a) (H := H)
      (c := G_lcm / gpoly ν) hψ (gpoly ν) hLm θ.val (β ν) hBmax (hβ ν)
    dsimp only at hraw
    have hqL_pos : 0 < q ^ L.natDegree := pow_pos hq0 _
    have hsum_le : (∑ Y : V F L.natDegree, ‖Z ν Y‖ ^ 2) ≤
        q ^ L.natDegree * (2 * Bmax ^ 2 * (((a - u ν - s ν : ℕ) : ℝ) + 1) *
          ((monicDivisors (normalize (L / EuclideanDomain.gcd L (G_lcm / gpoly ν)))).card : ℝ) *
          q ^ (2 * ((a - u ν - s ν) + (H - u ν)) - min (L.natDegree - d_of ν) ((a - u ν - s ν) + (H - u ν)))) := by
      have := mul_le_mul_of_nonneg_left hraw hqL_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hqL_pos.ne', one_mul] at this
    have hGne : EuclideanDomain.gcd L (G_lcm / gpoly ν) ≠ 0 :=
      fun hz => hLm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
    have hLνne : normalize (L / EuclideanDomain.gcd L (G_lcm / gpoly ν)) ≠ 0 := by
      refine (Polynomial.monic_normalize (fun hz => hLm.ne_zero ?_)).ne_zero
      have hmul := EuclideanDomain.mul_div_cancel' hGne (EuclideanDomain.gcd_dvd_left L _)
      rw [hz, mul_zero] at hmul; exact hmul.symm
    have hLνd : (normalize (L / EuclideanDomain.gcd L (G_lcm / gpoly ν))).natDegree ≤ f₀ + ℓ := by
      rw [(nf_and_deg_normalize (fun hz => hLm.ne_zero (by
        have hmul := EuclideanDomain.mul_div_cancel' hGne (EuclideanDomain.gcd_dvd_left L _)
        rw [hz, mul_zero] at hmul; exact hmul.symm))).2]
      have hle := natDegree_le_of_dvd
        ⟨EuclideanDomain.gcd L (G_lcm / gpoly ν),
          (EuclideanDomain.mul_div_cancel' hGne (EuclideanDomain.gcd_dvd_left L _)).symm.trans (mul_comm _ _)⟩
        hLm.ne_zero
      omega
    have hτLν : ((monicDivisors (normalize (L / EuclideanDomain.gcd L (G_lcm / gpoly ν)))).card : ℝ) ≤
        Cdiv * q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) :=
      (hdiv _ hLνne).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hq1 (mul_le_mul_of_nonneg_left (by exact_mod_cast hLνd) hε₁))
        (by linarith))
    have hble : ((a - u ν - s ν : ℕ) : ℝ) + 1 ≤ (a : ℝ) + 1 := by exact_mod_cast (by omega : _ ≤ a + 1)
    have hbh : (a - u ν - s ν) + (H - u ν) = a + H - s ν - 2 * u ν := by
      have := hs_le ν; have := hu_le ν; omega
    set Mν := a + H - s ν - 2 * u ν
    set mν := min (f₀ + ℓ - d_of ν) Mν
    have hsq_le : (∑ Y ∈ S_Y, ‖Z ν Y‖ ^ 2) ≤
        (Bmax * Real.sqrt (2 * ((a : ℝ) + 1) * Cdiv) *
          q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ) / 2) *
          Real.sqrt (q ^ (f₀ + ℓ)) *
          q ^ Mν *
          q ^ (-(1 / 2 : ℝ) * (mν : ℝ))) ^ 2 := by
      have hstep1 := (hsub.trans hsum_le)
      rw [show q ^ L.natDegree = q ^ (f₀ + ℓ) by rw [hLd],
        show 2 * ((a - u ν - s ν) + (H - u ν)) - min (L.natDegree - d_of ν) ((a - u ν - s ν) + (H - u ν)) =
          2 * Mν - mν by dsimp only [Mν, mν]; rw [hLd, hbh]] at hstep1
      have hrhs_sq :
          (Bmax * Real.sqrt (2 * ((a : ℝ) + 1) * Cdiv) *
            q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ) / 2) *
            Real.sqrt (q ^ (f₀ + ℓ)) *
            q ^ Mν *
            q ^ (-(1 / 2 : ℝ) * (mν : ℝ))) ^ 2 =
          q ^ (f₀ + ℓ) * (2 * Bmax ^ 2 * ((a : ℝ) + 1) *
            (Cdiv * q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ))) * q ^ (2 * Mν - mν)) := by
        have hs1 : Real.sqrt (2 * ((a : ℝ) + 1) * Cdiv) ^ 2 = 2 * ((a : ℝ) + 1) * Cdiv :=
          Real.sq_sqrt (by positivity)
        have hs2 : Real.sqrt (q ^ (f₀ + ℓ)) ^ 2 = q ^ (f₀ + ℓ) := Real.sq_sqrt (by positivity)
        have he1 : (q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ) / 2)) ^ 2 = q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast (q ^ _) 2, ← Real.rpow_mul hq0.le]; congr 1; push_cast; ring
        have he2 : (q ^ (-(1 / 2 : ℝ) * (mν : ℝ))) ^ 2 = q ^ (-(mν : ℝ)) := by
          rw [← Real.rpow_natCast (q ^ _) 2, ← Real.rpow_mul hq0.le]; congr 1; push_cast; ring
        have hm_le : mν ≤ 2 * Mν := (min_le_right _ _).trans (by omega)
        have hpM : (q ^ Mν) ^ 2 * q ^ (-(mν : ℝ)) = q ^ (2 * Mν - mν) := by
          rw [← pow_mul, ← Real.rpow_natCast q (Mν * 2), ← Real.rpow_add hq0, ← Real.rpow_natCast q (2 * Mν - mν)]
          congr 1; rw [Nat.cast_sub hm_le]; push_cast; ring
        calc _ = Bmax ^ 2 * (Real.sqrt (2 * ((a : ℝ) + 1) * Cdiv) ^ 2) *
                ((q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ) / 2)) ^ 2) *
                (Real.sqrt (q ^ (f₀ + ℓ)) ^ 2) *
                ((q ^ Mν) ^ 2 * (q ^ (-(1 / 2 : ℝ) * (mν : ℝ))) ^ 2) := by ring
          _ = Bmax ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
                q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) * q ^ (f₀ + ℓ) * q ^ (2 * Mν - mν) := by
                rw [hs1, hs2, he1, he2, hpM]
          _ = _ := by ring
      rw [hrhs_sq]
      exact hstep1.trans (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))
    have hrhs_nn : 0 ≤ Bmax * Real.sqrt (2 * ((a : ℝ) + 1) * Cdiv) *
        q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ) / 2) * Real.sqrt (q ^ (f₀ + ℓ)) *
        q ^ Mν * q ^ (-(1 / 2 : ℝ) * (mν : ℝ)) := by positivity
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq hrhs_nn)
  -- Apply `L²`–`L²`–`L^∞`–`L^∞` Hölder!
  have hholder : ‖∑ Y ∈ S_Y, ∏ ν : Fin 4, Z ν Y‖ ≤
      M_inf (σ 2) * M_inf (σ 3) *
        Real.sqrt (∑ Y ∈ S_Y, ‖Z (σ 0) Y‖ ^ 2) * Real.sqrt (∑ Y ∈ S_Y, ‖Z (σ 1) Y‖ ^ 2) := by
    rw [Finset.sum_congr rfl fun Y _ => hperm_prod Y]
    exact norm_sum_mul4_le_l2_l2_linf_linf S_Y (Z (σ 0)) (Z (σ 1)) (Z (σ 2)) (Z (σ 3))
      (by positivity) (by positivity) (hlinf (σ 2)) (hlinf (σ 3))
  have hcomb := hholder.trans (mul_le_mul
    (mul_le_mul (mul_le_mul le_rfl le_rfl (by positivity) (by positivity)) (hl2 (σ 0)) (Real.sqrt_nonneg _) (by positivity))
    (hl2 (σ 1)) (Real.sqrt_nonneg _) (by positivity))
  -- Apply `four_row_exponent_le` to the sorted exponents!
  have hexp_Q :
      -(i : ℚ) + (ℓ : ℚ) + (v₀ : ℚ) - 2 * (H : ℚ) - (s (σ 0) : ℚ) - (s (σ 1) : ℚ) -
        (u (σ 0) : ℚ) - (u (σ 1) : ℚ) - min (s (σ 2) : ℚ) ((a : ℚ) - (H : ℚ)) -
        min (s (σ 3) : ℚ) ((a : ℚ) - (H : ℚ)) -
        (1 / 2) * min ((f₀ : ℚ) + (ℓ : ℚ) - (d_of (σ 0) : ℚ)) ((a : ℚ) + (H : ℚ) - (s (σ 0) : ℚ) - 2 * (u (σ 0) : ℚ)) -
        (1 / 2) * min ((f₀ : ℚ) + (ℓ : ℚ) - (d_of (σ 1) : ℚ)) ((a : ℚ) + (H : ℚ) - (s (σ 1) : ℚ) - 2 * (u (σ 1) : ℚ)) ≤
      -(τ : ℚ) := by
    refine four_row_exponent_le (a := (a : ℚ)) (H := (H : ℚ)) (τ := (τ : ℚ))
      (i := (i : ℚ)) (g := (g : ℚ)) (v₀ := (v₀ : ℚ)) (f₀ := (f₀ : ℚ))
      (u₁ := (u (σ 0) : ℚ)) (u₂ := (u (σ 1) : ℚ)) (u₃ := (u (σ 2) : ℚ)) (u₄ := (u (σ 3) : ℚ))
      (s₁ := (s (σ 0) : ℚ)) (s₂ := (s (σ 1) : ℚ)) (s₃ := (s (σ 2) : ℚ)) (s₄ := (s (σ 3) : ℚ))
      (d₁ := (d_of (σ 0) : ℚ)) (d₂ := (d_of (σ 1) : ℚ)) (ℓ := (ℓ : ℚ))
      (Nat.cast_nonneg _) (by exact_mod_cast hHa) (Nat.cast_nonneg _)
      (by exact_mod_cast hτa) (by exact_mod_cast hτ2H) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by exact_mod_cast hvg) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (by exact_mod_cast h32) (by exact_mod_cast h21) (by exact_mod_cast h10)
      (by have := hs_le (σ 0); have := hu_le (σ 0); have h0 : ((s (σ 0) + u (σ 0) : ℕ) : ℚ) ≤ (a : ℚ) := Nat.cast_le.mpr (by omega); push_cast at h0; linarith)
      (by have := hs_le (σ 1); have := hu_le (σ 1); have h0 : ((s (σ 1) + u (σ 1) : ℕ) : ℚ) ≤ (a : ℚ) := Nat.cast_le.mpr (by omega); push_cast at h0; linarith)
      (by have := hs_le (σ 2); have := hu_le (σ 2); have h0 : ((s (σ 2) + u (σ 2) : ℕ) : ℚ) ≤ (a : ℚ) := Nat.cast_le.mpr (by omega); push_cast at h0; linarith)
      (by have := hs_le (σ 3); have := hu_le (σ 3); have h0 : ((s (σ 3) + u (σ 3) : ℕ) : ℚ) ≤ (a : ℚ) := Nat.cast_le.mpr (by omega); push_cast at h0; linarith)
      (by exact_mod_cast (by omega : 2 * v₀ ≤ s (σ 0) + s (σ 1) + s (σ 2) + s (σ 3)))
      (by have := hvS (σ 0); exact_mod_cast (by omega : v₀ ≤ s (σ 1) + s (σ 2) + s (σ 3)))
      (by have := hgS (σ 0); exact_mod_cast (by omega : g ≤ s (σ 1) + s (σ 2) + s (σ 3)))
      (by have := hd_le (σ 0); have := hgS (σ 0); have h0 : ((d_of (σ 0) + g : ℕ) : ℚ) ≤ ((s (σ 1) + s (σ 2) + s (σ 3) : ℕ) : ℚ) := Nat.cast_le.mpr (by omega); push_cast at h0; linarith)
      (by have := hd_le (σ 1); have := hgS (σ 1); have h0 : ((d_of (σ 1) + g : ℕ) : ℚ) ≤ ((s (σ 0) + s (σ 2) + s (σ 3) : ℕ) : ℚ) := Nat.cast_le.mpr (by omega); push_cast at h0; linarith)
      (by exact_mod_cast hℓ_hi)
  have hexp_R :
      ((a - u (σ 2) - min (s (σ 2)) (a - H) : ℕ) : ℝ) +
      ((a - u (σ 3) - min (s (σ 3)) (a - H) : ℕ) : ℝ) +
      ((a + H - s (σ 0) - 2 * u (σ 0) : ℕ) : ℝ) +
      ((a + H - s (σ 1) - 2 * u (σ 1) : ℕ) : ℝ) -
      (1 / 2 : ℝ) * ((min (f₀ + ℓ - d_of (σ 0)) (a + H - s (σ 0) - 2 * u (σ 0)) : ℕ) : ℝ) -
      (1 / 2 : ℝ) * ((min (f₀ + ℓ - d_of (σ 1)) (a + H - s (σ 1) - 2 * u (σ 1)) : ℕ) : ℝ) ≤
      (((4 * (a + H) : ℤ) + (i : ℤ) - (v₀ : ℤ) - (ℓ : ℤ) - (uStar : ℤ) - (τ : ℤ) : ℤ) : ℝ) := by
    have hR : (-(i : ℝ) + (ℓ : ℝ) + (v₀ : ℝ) - 2 * (H : ℝ) - (s (σ 0) : ℝ) - (s (σ 1) : ℝ) -
        (u (σ 0) : ℝ) - (u (σ 1) : ℝ) - min (s (σ 2) : ℝ) ((a : ℝ) - (H : ℝ)) -
        min (s (σ 3) : ℝ) ((a : ℝ) - (H : ℝ)) -
        (1 / 2) * min ((f₀ : ℝ) + (ℓ : ℝ) - (d_of (σ 0) : ℝ)) ((a : ℝ) + (H : ℝ) - (s (σ 0) : ℝ) - 2 * (u (σ 0) : ℝ)) -
        (1 / 2) * min ((f₀ : ℝ) + (ℓ : ℝ) - (d_of (σ 1) : ℝ)) ((a : ℝ) + (H : ℝ) - (s (σ 1) : ℝ) - 2 * (u (σ 1) : ℝ))) ≤
        -(τ : ℝ) := by
      have hcast := Rat.cast_le (K := ℝ).mpr hexp_Q
      push_cast at hcast
      exact hcast
    have hcast_min : ∀ x y : ℕ, ((min x y : ℕ) : ℝ) = min (x : ℝ) (y : ℝ) := fun x y => by
      rcases le_total x y with h | h <;> simp [h]
    have hsub1 : ∀ x y : ℕ, y ≤ x → ((x - y : ℕ) : ℝ) = (x : ℝ) - (y : ℝ) := fun x y h => Nat.cast_sub h
    have hd0 : d_of (σ 0) ≤ f₀ + ℓ := by
      have h1 := natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left L (G_lcm / gpoly (σ 0))) hLm.ne_zero
      change d_of (σ 0) ≤ L.natDegree at h1; omega
    have hd1 : d_of (σ 1) ≤ f₀ + ℓ := by
      have h1 := natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left L (G_lcm / gpoly (σ 1))) hLm.ne_zero
      change d_of (σ 1) ≤ L.natDegree at h1; omega
    have hm2 : min (s (σ 2)) (a - H) ≤ a - u (σ 2) := (min_le_left _ _).trans (hs_le (σ 2))
    have hm3 : min (s (σ 3)) (a - H) ≤ a - u (σ 3) := (min_le_left _ _).trans (hs_le (σ 3))
    have hsu0 : s (σ 0) + 2 * u (σ 0) ≤ a + H := by have := hs_le (σ 0); have := hu_le (σ 0); omega
    have hsu1 : s (σ 1) + 2 * u (σ 1) ≤ a + H := by have := hs_le (σ 1); have := hu_le (σ 1); omega
    have hu_sum : (u (σ 0) : ℝ) + (u (σ 1) : ℝ) + (u (σ 2) : ℝ) + (u (σ 3) : ℝ) = (uStar : ℝ) := by
      exact_mod_cast hu_perm
    simp only [hsub1 _ _ hm2, hsub1 _ _ ((hu_le (σ 2)).le.trans hHa), hsub1 _ _ hm3,
      hsub1 _ _ ((hu_le (σ 3)).le.trans hHa),
      show a + H - s (σ 0) - 2 * u (σ 0) = a + H - (s (σ 0) + 2 * u (σ 0)) by omega,
      show a + H - s (σ 1) - 2 * u (σ 1) = a + H - (s (σ 1) + 2 * u (σ 1)) by omega,
      hcast_min, hsub1 _ _ hsu0, hsub1 _ _ hsu1,
      hsub1 (f₀ + ℓ) _ hd0, hsub1 (f₀ + ℓ) _ hd1, hsub1 a H hHa]
    push_cast at hR ⊢
    rw [show (a : ℝ) + (H : ℝ) - ((s (σ 0) : ℝ) + 2 * (u (σ 0) : ℝ)) =
        (a : ℝ) + (H : ℝ) - (s (σ 0) : ℝ) - 2 * (u (σ 0) : ℝ) by ring,
      show (a : ℝ) + (H : ℝ) - ((s (σ 1) : ℝ) + 2 * (u (σ 1) : ℝ)) =
        (a : ℝ) + (H : ℝ) - (s (σ 1) : ℝ) - 2 * (u (σ 1) : ℝ) by ring]
    linarith
  have hrpow_le :
      q ^ (a - u (σ 2) - min (s (σ 2)) (a - H)) *
      q ^ (a - u (σ 3) - min (s (σ 3)) (a - H)) *
      q ^ (a + H - s (σ 0) - 2 * u (σ 0)) *
      q ^ (a + H - s (σ 1) - 2 * u (σ 1)) *
      q ^ (-(1 / 2 : ℝ) * ((min (f₀ + ℓ - d_of (σ 0)) (a + H - s (σ 0) - 2 * u (σ 0)) : ℕ) : ℝ)) *
      q ^ (-(1 / 2 : ℝ) * ((min (f₀ + ℓ - d_of (σ 1)) (a + H - s (σ 1) - 2 * u (σ 1)) : ℕ) : ℝ)) ≤
      q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀ : ℤ) - (ℓ : ℤ) - (uStar : ℤ) - (τ : ℤ)) := by
    rw [← Real.rpow_natCast q (a - u (σ 2) - _), ← Real.rpow_natCast q (a - u (σ 3) - _),
      ← Real.rpow_natCast q (a + H - s (σ 0) - _), ← Real.rpow_natCast q (a + H - s (σ 1) - _),
      ← Real.rpow_intCast q]
    simp only [← Real.rpow_add hq0]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  refine hcomb.trans ?_
  have hsq_r : Real.sqrt (2 * ((a : ℝ) + 1) * Cdiv) * Real.sqrt (2 * ((a : ℝ) + 1) * Cdiv) =
      2 * ((a : ℝ) + 1) * Cdiv := Real.mul_self_sqrt (by positivity)
  have hsq_L : Real.sqrt (q ^ (f₀ + ℓ)) * Real.sqrt (q ^ (f₀ + ℓ)) = q ^ (f₀ + ℓ) :=
    Real.mul_self_sqrt (by positivity)
  have heps_r : q ^ (ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ)) *
      q ^ (ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ)) *
      q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ) / 2) * q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ) / 2) =
      q ^ (2 * ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) := by
    simp only [← Real.rpow_add hq0]; congr 1; ring
  calc _ = Bmax ^ 4 * (2 * Cdiv) ^ 2 *
          (Real.sqrt (2 * ((a : ℝ) + 1) * Cdiv) * Real.sqrt (2 * ((a : ℝ) + 1) * Cdiv)) *
          (q ^ (ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ)) *
           q ^ (ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ)) *
           q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ) / 2) * q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ) / 2)) *
          (q ^ (a - u (σ 2) - min (s (σ 2)) (a - H)) *
           q ^ (a - u (σ 3) - min (s (σ 3)) (a - H)) *
           q ^ (a + H - s (σ 0) - 2 * u (σ 0)) *
           q ^ (a + H - s (σ 1) - 2 * u (σ 1)) *
           q ^ (-(1 / 2 : ℝ) * ((min (f₀ + ℓ - d_of (σ 0)) (a + H - s (σ 0) - 2 * u (σ 0)) : ℕ) : ℝ)) *
           q ^ (-(1 / 2 : ℝ) * ((min (f₀ + ℓ - d_of (σ 1)) (a + H - s (σ 1) - 2 * u (σ 1)) : ℕ) : ℝ))) *
          (Real.sqrt (q ^ (f₀ + ℓ)) * Real.sqrt (q ^ (f₀ + ℓ))) := by ring
    _ = Bmax ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
          q ^ (2 * ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) *
          _ * q ^ (f₀ + ℓ) := by rw [hsq_r, heps_r, hsq_L]
    _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)


/-! ### `q_ndvd_fixed_g_bound` -/

theorem prod_sixthProb_eq_one {P : Type*} [Fintype P] (r₀ : ℝ) (w : P → ℂ) :
    (∑ m : P → Fin 6, ∏ π : P, sixthProb r₀ (w π) (m π)) = 1 := by
  have h := (Fintype.prod_sum (fun (π : P) (k : Fin 6) => sixthProb r₀ (w π) k)).symm
  rw [h]
  exact Finset.prod_eq_one fun π _ => sum_sixthProb_eq_one r₀ (w π)

theorem prod_sixthProb_nonneg {P : Type*} [Fintype P] {r₀ : ℝ} {w : P → ℂ}
    (hr₀ : 0 < r₀) (hw : ∀ π : P, ‖w π‖ ≤ r₀ / 2) (m : P → Fin 6) :
    0 ≤ ∏ π : P, sixthProb r₀ (w π) (m π) :=
  Finset.prod_nonneg fun π _ => sixthProb_nonneg hr₀ (hw π) (m π)

/-- `factorSet` of a product of nonzero polynomials equals the union of their `factorSet`s. -/
theorem factorSet_mul_eq {F : Type*} [Field F] {a b : F[X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    AsymmetricRough.factorSet (a * b) = AsymmetricRough.factorSet a ∪ AsymmetricRough.factorSet b := by
  classical
  ext p
  simp only [AsymmetricRough.factorSet, normalizedFactors_mul ha hb, Multiset.mem_toFinset,
    Finset.mem_union, Multiset.mem_add]

/-- Disjoint `factorSet`s for coprime nonzero polynomials. -/
theorem disjoint_factorSet_of_isCoprime {F : Type*} [Field F] {a b : F[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hcop : IsCoprime a b) :
    Disjoint (AsymmetricRough.factorSet a) (AsymmetricRough.factorSet b) := by
  rw [Finset.disjoint_left]
  intro p hpa hpb
  obtain ⟨hpi, _, hda⟩ := (AsymmetricRough.mem_factorSet ha).mp hpa
  obtain ⟨_, _, hdb⟩ := (AsymmetricRough.mem_factorSet hb).mp hpb
  obtain ⟨s, t, hst⟩ := hcop
  exact hpi.not_isUnit (isUnit_of_dvd_one (by
    rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hda s) (dvd_mul_of_dvd_right hdb t)))

/-- Conversely, disjoint `factorSet`s of nonzero polynomials imply `IsCoprime`. -/
theorem isCoprime_of_disjoint_factorSet {F : Type*} [Field F] {a b : F[X]}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hdisj : Disjoint (AsymmetricRough.factorSet a) (AsymmetricRough.factorSet b)) :
    IsCoprime a b := by
  by_contra hnot
  obtain ⟨p, hpi, hpa, hpb⟩ := exists_irred_dvd_of_not_coprime hnot ha
  have hmem : ∀ {x : F[X]}, x ≠ 0 → p ∣ x → normalize p ∈ AsymmetricRough.factorSet x :=
    fun {x} hx hpx => (AsymmetricRough.mem_factorSet hx).mpr
      ⟨(normalize_associated p).irreducible_iff.mpr hpi, Polynomial.monic_normalize hpi.ne_zero,
        (normalize_associated p).dvd_iff_dvd_left.mpr hpx⟩
  exact Finset.disjoint_left.mp hdisj (hmem ha hpa) (hmem hb hpb)

/-- Monic irreducibles of degree `1 ≤ deg ≤ a`. -/
def monicIrredsUpTo (F : Type*) [Field F] [Fintype F] (a : ℕ) : Finset F[X] := by
  classical
  exact (Finset.Icc 1 a).biUnion fun d =>
    ((Finset.univ : Finset (M F d)).filter (fun p => Irreducible p.val)).image Subtype.val

theorem factorSet_subset_monicIrredsUpTo {F : Type*} [Field F] [Fintype F]
    {a : ℕ} {B : F[X]} (hBm : B.Monic) (hBd : B.natDegree ≤ a) :
    AsymmetricRough.factorSet B ⊆ monicIrredsUpTo F a := by
  classical
  intro p hp
  obtain ⟨hpi, hpm, hpB⟩ := (AsymmetricRough.mem_factorSet hBm.ne_zero).mp hp
  have hle : p.natDegree ≤ a := (natDegree_le_of_dvd hpB hBm.ne_zero).trans hBd
  unfold monicIrredsUpTo
  refine Finset.mem_biUnion.mpr ⟨p.natDegree, Finset.mem_Icc.mpr ⟨hpi.natDegree_pos, hle⟩, ?_⟩
  exact Finset.mem_image.mpr ⟨⟨p, hpm, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi⟩, rfl⟩

/-- Factorization of `residueChar F ψ D' (X^(a-H) * θ * reducedNum A'₀..A'₃ r'₀..r'₃)` into
the product of the four single-row residue characters `e_{A'_ν}(ε_ν * X^(a-H) * θ * r'_ν)`. -/
theorem residueChar_reducedNum_split [Fintype F] {a H : ℕ} (ψ : AddChar F ℂ)
    {A₀ A₁ A₂ A₃ : F[X]} (h0 : A₀.Monic) (h1 : A₁.Monic) (h2 : A₂.Monic) (h3 : A₃.Monic)
    (hp0 : 0 < A₀.natDegree) (hp1 : 0 < A₁.natDegree) (hp2 : 0 < A₂.natDegree) (hp3 : 0 < A₃.natDegree)
    (θ r₀ r₁ r₂ r₃ : F[X]) :
    let D' := lcm4 A₀ A₁ A₂ A₃
    residueChar F ψ D' (X ^ (a - H) * θ * reducedNum A₀ A₁ A₂ A₃ r₀ r₁ r₂ r₃) =
      residueChar F ψ A₀ (X ^ (a - H) * θ * r₀) *
      residueChar F ψ A₁ (X ^ (a - H) * θ * r₁) *
      residueChar F ψ A₂ (-(X ^ (a - H) * θ * r₂)) *
      residueChar F ψ A₃ (-(X ^ (a - H) * θ * r₃)) := by
  dsimp only
  set D' := lcm4 A₀ A₁ A₂ A₃
  obtain ⟨d0, d1, d2, d3⟩ := dvd_lcm4_all h0.ne_zero h1.ne_zero h2.ne_zero h3.ne_zero
  have hDm : D'.Monic := lcm4_monic h0.ne_zero h1.ne_zero h2.ne_zero h3.ne_zero
  have hrow : ∀ {A : F[X]}, A.Monic → 0 < A.natDegree → A ∣ D' → ∀ (P : F[X]),
      residueChar F ψ D' (P * (D' / A)) = residueChar F ψ A P := fun {A} hAm hAp hAD P => by
    have hmul := EuclideanDomain.mul_div_cancel' hAm.ne_zero hAD
    have hQm : (D' / A).Monic := hAm.of_mul_monic_left (hmul.symm ▸ hDm)
    unfold residueChar
    congr 1
    have hEq : D' = (D' / A) * A := by rw [mul_comm]; exact hmul.symm
    rw [show P * (D' / A) = (D' / A) * P by ring]
    conv_lhs => arg 2; rw [hEq]
    exact residueCoeff_mul_left hQm hAm hAp P
  have hsum : X ^ (a - H) * θ * reducedNum A₀ A₁ A₂ A₃ r₀ r₁ r₂ r₃ =
      (X ^ (a - H) * θ * r₀) * (D' / A₀) +
      (X ^ (a - H) * θ * r₁) * (D' / A₁) +
      (-(X ^ (a - H) * θ * r₂)) * (D' / A₂) +
      (-(X ^ (a - H) * θ * r₃)) * (D' / A₃) := by unfold reducedNum; ring
  rw [hsum, residueChar_add, residueChar_add, residueChar_add,
    hrow h0 hp0 d0, hrow h1 hp1 d1, hrow h2 hp2 d2, hrow h3 hp3 d3]




set_option maxHeartbeats 800000 in
theorem q_ndvd_B_term_eq [Fintype F]
    {a H g u₁ u₂ u₃ u₄ s₁ s₂ s₃ s₄ f₀ ℓ J : ℕ}
    (hHa : H ≤ a)
    (hu1 : u₁ < H) (hu2 : u₂ < H) (hu3 : u₃ < H) (hu4 : u₄ < H)
    (hs1 : s₁ ≤ a - u₁) (hs2 : s₂ ≤ a - u₂) (hs3 : s₃ ≤ a - u₃) (hs4 : s₄ ≤ a - u₄)
    (hdD_pos : J ≤ (4 * a - g - (u₁ + u₂ + u₃ + u₄)) + H - a)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (α : M F a → ℂ)
    {F₀ Q : F[X]} (hF₀m : F₀.Monic) (hF₀d : F₀.natDegree = f₀) (hQm : Q.Monic) (hQd : Q.natDegree = ℓ)
    {U₀ U₁ U₂ U₃ g₀ g₁ g₂ g₃ : F[X]}
    (hU0m : U₀.Monic) (hU1m : U₁.Monic) (hU2m : U₂.Monic) (hU3m : U₃.Monic)
    (hU0d : U₀.natDegree = u₁) (hU1d : U₁.natDegree = u₂) (hU2d : U₂.natDegree = u₃) (hU3d : U₃.natDegree = u₄)
    (hg0m : g₀.Monic) (hg1m : g₁.Monic) (hg2m : g₂.Monic) (hg3m : g₃.Monic)
    (hg0d : g₀.natDegree = s₁) (hg1d : g₁.natDegree = s₂) (hg2d : g₂.natDegree = s₃) (hg3d : g₃.natDegree = s₄)
    (hGlcm_deg : (lcm4 g₀ g₁ g₂ g₃).natDegree = (s₁ + s₂ + s₃ + s₄) - g)
    (hg_le_S0 : g ≤ s₁ + s₂ + s₃ + s₄)
    {B₀ : M F (a - u₁ - s₁)} {B₁ : M F (a - u₂ - s₂)}
    {B₂ : M F (a - u₃ - s₃)} {B₃ : M F (a - u₄ - s₄)}
    (hB12 : IsCoprime B₀.val B₁.val) (hB13 : IsCoprime B₀.val B₂.val) (hB14 : IsCoprime B₀.val B₃.val)
    (hB23 : IsCoprime B₁.val B₂.val) (hB24 : IsCoprime B₁.val B₃.val) (hB34 : IsCoprime B₂.val B₃.val)
    (hBc0 : IsCoprime B₀.val (g₀ * g₁ * g₂ * g₃)) (hBc1 : IsCoprime B₁.val (g₀ * g₁ * g₂ * g₃))
    (hBc2 : IsCoprime B₂.val (g₀ * g₁ * g₂ * g₃)) (hBc3 : IsCoprime B₃.val (g₀ * g₁ * g₂ * g₃))
    (hBL0 : IsCoprime B₀.val (F₀ * Q)) (hBL1 : IsCoprime B₁.val (F₀ * Q))
    (hBL2 : IsCoprime B₂.val (F₀ * Q)) (hBL3 : IsCoprime B₃.val (F₀ * Q)) :
    let G_lcm := lcm4 g₀ g₁ g₂ g₃
    let L := F₀ * Q
    let dD' := 4 * a - g - (u₁ + u₂ + u₃ + u₄)
    let S_Y := (Finset.univ : Finset (V F L.natDegree)).filter (fun Y => IsCoprime Y.val Q)
    let GoodR4 := (Finset.univ : Finset (V F (H - u₁) × V F (H - u₂) × V F (H - u₃) × V F (H - u₄))).filter fun r =>
      r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0
    let A₀_M : M F a := ⟨U₀ * g₀ * B₀.val, (hU0m.mul hg0m).mul B₀.2.1, by
      rw [(hU0m.mul hg0m).natDegree_mul B₀.2.1, hU0m.natDegree_mul hg0m, hU0d, hg0d, B₀.2.2]; omega⟩
    let A₁_M : M F a := ⟨U₁ * g₁ * B₁.val, (hU1m.mul hg1m).mul B₁.2.1, by
      rw [(hU1m.mul hg1m).natDegree_mul B₁.2.1, hU1m.natDegree_mul hg1m, hU1d, hg1d, B₁.2.2]; omega⟩
    let A₂_M : M F a := ⟨U₂ * g₂ * B₂.val, (hU2m.mul hg2m).mul B₂.2.1, by
      rw [(hU2m.mul hg2m).natDegree_mul B₂.2.1, hU2m.natDegree_mul hg2m, hU2d, hg2d, B₂.2.2]; omega⟩
    let A₃_M : M F a := ⟨U₃ * g₃ * B₃.val, (hU3m.mul hg3m).mul B₃.2.1, by
      rw [(hU3m.mul hg3m).natDegree_mul B₃.2.1, hU3m.natDegree_mul hg3m, hU3d, hg3d, B₃.2.2]; omega⟩
    let liftR {uν : ℕ} (Uν : F[X]) (hUm : Uν.Monic) (hUd : Uν.natDegree = uν) (huν : uν < H) (r : V F (H - uν)) : V F H :=
      ⟨Uν * r.val, Polynomial.mem_degreeLT.mpr (by
        by_cases hz : r.val = 0
        · simp [hz]
        · have hlt : r.val.natDegree < H - uν := by
            have := Polynomial.mem_degreeLT.mp r.2; rwa [degree_eq_natDegree hz, Nat.cast_lt] at this
          rw [degree_eq_natDegree (mul_ne_zero hUm.ne_zero hz), natDegree_mul hUm.ne_zero hz, hUd, Nat.cast_lt]; omega)⟩
    (∑ r ∈ GoodR4,
      let X' := reducedNum (g₀ * B₀.val) (g₁ * B₁.val) (g₂ * B₂.val) (g₃ * B₃.val)
        r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
      if X' ∈ V F (dD' + H - a - J) ∧ F₀ ∣ X' then
        refl4Coeff ψ α
          (A₀_M, liftR U₀ hU0m hU0d hu1 r.1) (A₁_M, liftR U₁ hU1m hU1d hu2 r.2.1)
          (A₂_M, liftR U₂ hU2m hU2d hu3 r.2.2.1) (A₃_M, liftR U₃ hU3m hU3d hu4 r.2.2.2) *
        (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
          ∑ d ∈ (monicDivisors Q).filter (fun d => d ∣ X' / F₀),
            (moebius F (Q / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
      else 0) =
    ((Fintype.card F : ℂ) ^ (f₀ + ℓ))⁻¹ * ((Fintype.card F : ℂ) ^ J)⁻¹ *
      ∑ θ : V F J, ∑ Y ∈ S_Y,
        (α A₀_M * ∑ r ∈ (Finset.univ : Finset (V F (H - u₁))).filter (fun r => r.val ≠ 0),
            ψ (-(r.val.coeff (H - u₁ - 1))) *
            residueChar F ψ L ((G_lcm / g₀) * Y.val * r.val * modInv B₀.val L) *
            residueChar F ψ (g₀ * B₀.val) (X ^ (a - H) * θ.val * r.val)) *
        (α A₁_M * ∑ r ∈ (Finset.univ : Finset (V F (H - u₂))).filter (fun r => r.val ≠ 0),
            ψ (-(r.val.coeff (H - u₂ - 1))) *
            residueChar F ψ L ((G_lcm / g₁) * Y.val * r.val * modInv B₁.val L) *
            residueChar F ψ (g₁ * B₁.val) (X ^ (a - H) * θ.val * r.val)) *
        (conj (α A₂_M) * ∑ r ∈ (Finset.univ : Finset (V F (H - u₃))).filter (fun r => r.val ≠ 0),
            ψ (-(r.val.coeff (H - u₃ - 1))) *
            residueChar F ψ L ((G_lcm / g₂) * Y.val * r.val * modInv B₂.val L) *
            residueChar F ψ (g₂ * B₂.val) (X ^ (a - H) * θ.val * r.val)) *
        (conj (α A₃_M) * ∑ r ∈ (Finset.univ : Finset (V F (H - u₄))).filter (fun r => r.val ≠ 0),
            ψ (-(r.val.coeff (H - u₄ - 1))) *
            residueChar F ψ L ((G_lcm / g₃) * Y.val * r.val * modInv B₃.val L) *
            residueChar F ψ (g₃ * B₃.val) (X ^ (a - H) * θ.val * r.val)) := by
  classical
  dsimp only
  set G_lcm := lcm4 g₀ g₁ g₂ g₃
  set L := F₀ * Q
  set dD' := 4 * a - g - (u₁ + u₂ + u₃ + u₄)
  set A'₀ := g₀ * B₀.val; set A'₁ := g₁ * B₁.val
  set A'₂ := g₂ * B₂.val; set A'₃ := g₃ * B₃.val
  set D' := lcm4 A'₀ A'₁ A'₂ A'₃
  let A₀_M : M F a := ⟨U₀ * g₀ * B₀.val, (hU0m.mul hg0m).mul B₀.2.1, by
    rw [(hU0m.mul hg0m).natDegree_mul B₀.2.1, hU0m.natDegree_mul hg0m, hU0d, hg0d, B₀.2.2]; omega⟩
  let A₁_M : M F a := ⟨U₁ * g₁ * B₁.val, (hU1m.mul hg1m).mul B₁.2.1, by
    rw [(hU1m.mul hg1m).natDegree_mul B₁.2.1, hU1m.natDegree_mul hg1m, hU1d, hg1d, B₁.2.2]; omega⟩
  let A₂_M : M F a := ⟨U₂ * g₂ * B₂.val, (hU2m.mul hg2m).mul B₂.2.1, by
    rw [(hU2m.mul hg2m).natDegree_mul B₂.2.1, hU2m.natDegree_mul hg2m, hU2d, hg2d, B₂.2.2]; omega⟩
  let A₃_M : M F a := ⟨U₃ * g₃ * B₃.val, (hU3m.mul hg3m).mul B₃.2.1, by
    rw [(hU3m.mul hg3m).natDegree_mul B₃.2.1, hU3m.natDegree_mul hg3m, hU3d, hg3d, B₃.2.2]; omega⟩
  let S_Y := (Finset.univ : Finset (V F L.natDegree)).filter fun Y => IsCoprime Y.val Q
  let R0 := (Finset.univ : Finset (V F (H - u₁))).filter fun r => r.val ≠ 0
  let R1 := (Finset.univ : Finset (V F (H - u₂))).filter fun r => r.val ≠ 0
  let R2 := (Finset.univ : Finset (V F (H - u₃))).filter fun r => r.val ≠ 0
  let R3 := (Finset.univ : Finset (V F (H - u₄))).filter fun r => r.val ≠ 0
  have hqC_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hLm : L.Monic := hF₀m.mul hQm
  have hLd : L.natDegree = f₀ + ℓ := by rw [hF₀m.natDegree_mul hQm, hF₀d, hQd]
  have hGm : G_lcm.Monic := lcm4_monic hg0m.ne_zero hg1m.ne_zero hg2m.ne_zero hg3m.ne_zero
  have hD'_eq : D' = G_lcm * B₀.val * B₁.val * B₂.val * B₃.val :=
    lcm4_smooth_coprime_eq hg0m hg1m hg2m hg3m B₀.2.1 B₁.2.1 B₂.2.1 B₃.2.1
      hB12 hB13 hB14 hB23 hB24 hB34 hBc0 hBc1 hBc2 hBc3
  have hA'm0 : A'₀.Monic := hg0m.mul B₀.2.1
  have hA'm1 : A'₁.Monic := hg1m.mul B₁.2.1
  have hA'm2 : A'₂.Monic := hg2m.mul B₂.2.1
  have hA'm3 : A'₃.Monic := hg3m.mul B₃.2.1
  have hA'd0 : A'₀.natDegree = a - u₁ := by rw [hg0m.natDegree_mul B₀.2.1, hg0d, B₀.2.2]; omega
  have hA'd1 : A'₁.natDegree = a - u₂ := by rw [hg1m.natDegree_mul B₁.2.1, hg1d, B₁.2.2]; omega
  have hA'd2 : A'₂.natDegree = a - u₃ := by rw [hg2m.natDegree_mul B₂.2.1, hg2d, B₂.2.2]; omega
  have hA'd3 : A'₃.natDegree = a - u₄ := by rw [hg3m.natDegree_mul B₃.2.1, hg3d, B₃.2.2]; omega
  have hDm : D'.Monic := lcm4_monic hA'm0.ne_zero hA'm1.ne_zero hA'm2.ne_zero hA'm3.ne_zero
  have hDd : D'.natDegree = dD' := by
    rw [hD'_eq, ((((hGm.mul B₀.2.1).mul B₁.2.1).mul B₂.2.1).natDegree_mul B₃.2.1),
      (((hGm.mul B₀.2.1).mul B₁.2.1).natDegree_mul B₂.2.1),
      ((hGm.mul B₀.2.1).natDegree_mul B₁.2.1), hGm.natDegree_mul B₀.2.1,
      hGlcm_deg, B₀.2.2, B₁.2.2, B₂.2.2, B₃.2.2]
    omega
  obtain ⟨dg0, dg1, dg2, dg3⟩ := dvd_lcm4_all hg0m.ne_zero hg1m.ne_zero hg2m.ne_zero hg3m.ne_zero
  obtain ⟨dA0, dA1, dA2, dA3⟩ := dvd_lcm4_all hA'm0.ne_zero hA'm1.ne_zero hA'm2.ne_zero hA'm3.ne_zero
  have hq0 : D' / A'₀ = (G_lcm / g₀) * (B₁.val * B₂.val * B₃.val) := mul_left_cancel₀ hA'm0.ne_zero (by
    rw [EuclideanDomain.mul_div_cancel' hA'm0.ne_zero dA0, show lcm4 A'₀ A'₁ A'₂ A'₃ = D' from rfl, hD'_eq]
    have := EuclideanDomain.mul_div_cancel' hg0m.ne_zero dg0
    dsimp only [A'₀]; linear_combination -B₀.val * B₁.val * B₂.val * B₃.val * this)
  have hq1 : D' / A'₁ = (G_lcm / g₁) * (B₀.val * B₂.val * B₃.val) := mul_left_cancel₀ hA'm1.ne_zero (by
    rw [EuclideanDomain.mul_div_cancel' hA'm1.ne_zero dA1, show lcm4 A'₀ A'₁ A'₂ A'₃ = D' from rfl, hD'_eq]
    have := EuclideanDomain.mul_div_cancel' hg1m.ne_zero dg1
    dsimp only [A'₁]; linear_combination -B₀.val * B₁.val * B₂.val * B₃.val * this)
  have hq2 : D' / A'₂ = (G_lcm / g₂) * (B₀.val * B₁.val * B₃.val) := mul_left_cancel₀ hA'm2.ne_zero (by
    rw [EuclideanDomain.mul_div_cancel' hA'm2.ne_zero dA2, show lcm4 A'₀ A'₁ A'₂ A'₃ = D' from rfl, hD'_eq]
    have := EuclideanDomain.mul_div_cancel' hg2m.ne_zero dg2
    dsimp only [A'₂]; linear_combination -B₀.val * B₁.val * B₂.val * B₃.val * this)
  have hq3 : D' / A'₃ = (G_lcm / g₃) * (B₀.val * B₁.val * B₂.val) := mul_left_cancel₀ hA'm3.ne_zero (by
    rw [EuclideanDomain.mul_div_cancel' hA'm3.ne_zero dA3, show lcm4 A'₀ A'₁ A'₂ A'₃ = D' from rfl, hD'_eq]
    have := EuclideanDomain.mul_div_cancel' hg3m.ne_zero dg3
    dsimp only [A'₃]; linear_combination -B₀.val * B₁.val * B₂.val * B₃.val * this)
  have hterm_deg : ∀ {Aν rν : F[X]} {uν : ℕ}, Aν.Monic → Aν.natDegree = a - uν → Aν ∣ D' →
      rν ∈ V F (H - uν) → uν < H → rν * (D' / Aν) ∈ V F (dD' + H - a) := by
    intro Aν rν uν hAm hAd hAD hr huν
    by_cases hz : rν = 0
    · simp [hz]
    · have hmul := EuclideanDomain.mul_div_cancel' hAm.ne_zero hAD
      have hQm : (D' / Aν).Monic := hAm.of_mul_monic_left (hmul.symm ▸ hDm)
      have hqd : (D' / Aν).natDegree = dD' - (a - uν) := by
        have hd := congrArg natDegree hmul; rw [hAm.natDegree_mul hQm, hAd, hDd] at hd; omega
      have hrl : rν.natDegree < H - uν := by
        have := Polynomial.mem_degreeLT.mp hr; rwa [degree_eq_natDegree hz, Nat.cast_lt] at this
      have hA_le : a - uν ≤ dD' := by rw [← hAd, ← hDd]; exact natDegree_le_of_dvd hAD hDm.ne_zero
      refine Polynomial.mem_degreeLT.mpr ?_
      rw [degree_eq_natDegree (mul_ne_zero hz hQm.ne_zero), natDegree_mul hz hQm.ne_zero, hqd, Nat.cast_lt]
      omega
  have hBprod_L : IsCoprime (B₀.val * B₁.val * B₂.val * B₃.val) L :=
    ((hBL0.mul_left hBL1).mul_left hBL2).mul_left hBL3
  -- Rewrite every `(r0, r1, r2, r3)` summand as an average over `(θ, Y)`.
  let liftR {uν : ℕ} (Uν : F[X]) (hUm : Uν.Monic) (hUd : Uν.natDegree = uν) (huν : uν < H) (r : V F (H - uν)) : V F H :=
    ⟨Uν * r.val, Polynomial.mem_degreeLT.mpr (by
      by_cases hz : r.val = 0
      · simp [hz]
      · have hlt : r.val.natDegree < H - uν := by
          have := Polynomial.mem_degreeLT.mp r.2; rwa [degree_eq_natDegree hz, Nat.cast_lt] at this
        rw [degree_eq_natDegree (mul_ne_zero hUm.ne_zero hz), natDegree_mul hUm.ne_zero hz, hUd, Nat.cast_lt]; omega)⟩
  have hsum_eq : ∀ (r : V F (H - u₁) × V F (H - u₂) × V F (H - u₃) × V F (H - u₄)),
      r.1.val ≠ 0 → r.2.1.val ≠ 0 → r.2.2.1.val ≠ 0 → r.2.2.2.val ≠ 0 →
      let X' := reducedNum A'₀ A'₁ A'₂ A'₃ r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
      (if X' ∈ V F (dD' + H - a - J) ∧ F₀ ∣ X' then
        refl4Coeff ψ α
          (A₀_M, liftR U₀ hU0m hU0d hu1 r.1) (A₁_M, liftR U₁ hU1m hU1d hu2 r.2.1)
          (A₂_M, liftR U₂ hU2m hU2d hu3 r.2.2.1) (A₃_M, liftR U₃ hU3m hU3d hu4 r.2.2.2) *
        (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
          ∑ d ∈ (monicDivisors Q).filter (fun d => d ∣ X' / F₀),
            (moebius F (Q / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
      else 0) =
      ((Fintype.card F : ℂ) ^ (f₀ + ℓ))⁻¹ * ((Fintype.card F : ℂ) ^ J)⁻¹ *
        ∑ θ : V F J, ∑ Y ∈ S_Y,
          (α A₀_M * (ψ (-(r.1.val.coeff (H - u₁ - 1))) *
            residueChar F ψ L ((G_lcm / g₀) * Y.val * r.1.val * modInv B₀.val L) *
            residueChar F ψ A'₀ (X ^ (a - H) * θ.val * r.1.val))) *
          (α A₁_M * (ψ (-(r.2.1.val.coeff (H - u₂ - 1))) *
            residueChar F ψ L ((G_lcm / g₁) * Y.val * r.2.1.val * modInv B₁.val L) *
            residueChar F ψ A'₁ (X ^ (a - H) * θ.val * r.2.1.val))) *
          (conj (α A₂_M) * (conj (ψ (-(r.2.2.1.val.coeff (H - u₃ - 1)))) *
            residueChar F ψ L (-((G_lcm / g₂) * Y.val * r.2.2.1.val * modInv B₂.val L)) *
            residueChar F ψ A'₂ (-(X ^ (a - H) * θ.val * r.2.2.1.val)))) *
          (conj (α A₃_M) * (conj (ψ (-(r.2.2.2.val.coeff (H - u₄ - 1)))) *
            residueChar F ψ L (-((G_lcm / g₃) * Y.val * r.2.2.2.val * modInv B₃.val L)) *
            residueChar F ψ A'₃ (-(X ^ (a - H) * θ.val * r.2.2.2.val)))) := fun r hr0 hr1 hr2 hr3 => by
    dsimp only
    set X' := reducedNum A'₀ A'₁ A'₂ A'₃ r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
    have hX'V : X' ∈ V F (dD' + H - a) := by
      unfold X' reducedNum
      exact (V F _).sub_mem ((V F _).sub_mem
        ((V F _).add_mem (hterm_deg hA'm0 hA'd0 dA0 r.1.2 hu1) (hterm_deg hA'm1 hA'd1 dA1 r.2.1.2 hu2))
        (hterm_deg hA'm2 hA'd2 dA2 r.2.2.1.2 hu3))
        (hterm_deg hA'm3 hA'd3 dA3 r.2.2.2.2 hu4)
    have hθ := sum_V_theta_eq_ite hHa hdD_pos hψ hDm hDd hX'V
    have hF0Q := ortho_F0_Q ψ hψ hF₀m hQm X'
    rw [hQd, hLd] at hF0Q
    have hprod_ind :
        (if X' ∈ V F (dD' + H - a - J) ∧ F₀ ∣ X' then
          (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
            ∑ d ∈ (monicDivisors Q).filter (fun d => d ∣ X' / F₀),
              (moebius F (Q / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
         else 0) =
        ((Fintype.card F : ℂ) ^ (f₀ + ℓ))⁻¹ * ((Fintype.card F : ℂ) ^ J)⁻¹ *
          ∑ θ : V F J, ∑ W ∈ S_Y,
            residueChar F ψ D' (X ^ (a - H) * θ.val * X') * residueChar F ψ L (W.val * X') := by
      have h1 : (∑ θ : V F J, ∑ W ∈ S_Y, residueChar F ψ D' (X ^ (a - H) * θ.val * X') * residueChar F ψ L (W.val * X')) =
          (∑ θ : V F J, residueChar F ψ D' (X ^ (a - H) * θ.val * X')) *
          (∑ W ∈ S_Y, residueChar F ψ L (W.val * X')) := (Finset.sum_mul_sum _ _ _ _).symm
      rw [h1, hθ]
      have h2 : ((Fintype.card F : ℂ) ^ (f₀ + ℓ))⁻¹ * (∑ W ∈ S_Y, residueChar F ψ L (W.val * X')) =
          if F₀ ∣ X' then
            ((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
              ∑ d ∈ (monicDivisors Q).filter (fun d => d ∣ X' / F₀),
                (moebius F (Q / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree
          else 0 := by
        have hcast_sum : ∀ (d : ℕ) (hd : (F₀ * Q).natDegree = d),
            (∑ W ∈ (Finset.univ : Finset (V F (F₀ * Q).natDegree)).filter (fun W => IsCoprime W.val Q),
              residueChar F ψ (F₀ * Q) (W.val * X')) =
            ∑ W ∈ (Finset.univ : Finset (V F d)).filter (fun W => IsCoprime W.val Q),
              residueChar F ψ (F₀ * Q) (W.val * X') := fun d hd => by subst hd; rfl
        have := hF0Q.symm
        rw [← hcast_sum (f₀ + ℓ) (by rw [← hLd])] at this
        exact this
      calc _ = (if X' ∈ V F (dD' + H - a - J) then (1 : ℂ) else 0) *
              (if F₀ ∣ X' then
                ((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                  ∑ d ∈ (monicDivisors Q).filter (fun d => d ∣ X' / F₀),
                    (moebius F (Q / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree
               else 0) := by
              by_cases hA : X' ∈ V F (dD' + H - a - J) <;> by_cases hB : F₀ ∣ X' <;> simp [hA, hB]
        _ = (((Fintype.card F : ℂ) ^ J)⁻¹ * (if X' ∈ V F (dD' + H - a - J) then (Fintype.card F : ℂ) ^ J else 0)) *
              (((Fintype.card F : ℂ) ^ (f₀ + ℓ))⁻¹ * (∑ W ∈ S_Y, residueChar F ψ L (W.val * X'))) := by
              rw [h2]; congr 1; by_cases hA : X' ∈ V F (dD' + H - a - J) <;> simp [hA]
        _ = _ := by ring
    have hcoeff : refl4Coeff ψ α
          (A₀_M, liftR U₀ hU0m hU0d hu1 r.1) (A₁_M, liftR U₁ hU1m hU1d hu2 r.2.1)
          (A₂_M, liftR U₂ hU2m hU2d hu3 r.2.2.1) (A₃_M, liftR U₃ hU3m hU3d hu4 r.2.2.2) =
        α A₀_M * α A₁_M * conj (α A₂_M) * conj (α A₃_M) *
        (ψ (-(r.1.val.coeff (H - u₁ - 1))) * ψ (-(r.2.1.val.coeff (H - u₂ - 1))) *
         conj (ψ (-(r.2.2.1.val.coeff (H - u₃ - 1)))) * conj (ψ (-(r.2.2.2.val.coeff (H - u₄ - 1))))) := by
      unfold refl4Coeff reflCoeff
      dsimp only [liftR]
      rw [ite_eq_right (show liftR U₀ hU0m hU0d hu1 r.1 ≠ 0 from fun hz => mul_ne_zero hU0m.ne_zero hr0 (congrArg Subtype.val hz)),
        ite_eq_right (show liftR U₁ hU1m hU1d hu2 r.2.1 ≠ 0 from fun hz => mul_ne_zero hU1m.ne_zero hr1 (congrArg Subtype.val hz)),
        ite_eq_right (show liftR U₂ hU2m hU2d hu3 r.2.2.1 ≠ 0 from fun hz => mul_ne_zero hU2m.ne_zero hr2 (congrArg Subtype.val hz)),
        ite_eq_right (show liftR U₃ hU3m hU3d hu4 r.2.2.2 ≠ 0 from fun hz => mul_ne_zero hU3m.ne_zero hr3 (congrArg Subtype.val hz)),
        coeff_mul_monic_top hU0m hU0d hu1 r.1.2, coeff_mul_monic_top hU1m hU1d hu2 r.2.1.2,
        coeff_mul_monic_top hU2m hU2d hu3 r.2.2.1.2, coeff_mul_monic_top hU3m hU3d hu4 r.2.2.2.2,
        map_mul, map_mul]
      ring
    have hmul_if :
        (if X' ∈ V F (dD' + H - a - J) ∧ F₀ ∣ X' then
          refl4Coeff ψ α
            (A₀_M, liftR U₀ hU0m hU0d hu1 r.1) (A₁_M, liftR U₁ hU1m hU1d hu2 r.2.1)
            (A₂_M, liftR U₂ hU2m hU2d hu3 r.2.2.1) (A₃_M, liftR U₃ hU3m hU3d hu4 r.2.2.2) *
          (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
            ∑ d ∈ (monicDivisors Q).filter (fun d => d ∣ X' / F₀),
              (moebius F (Q / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree) else 0) =
        refl4Coeff ψ α
          (A₀_M, liftR U₀ hU0m hU0d hu1 r.1) (A₁_M, liftR U₁ hU1m hU1d hu2 r.2.1)
          (A₂_M, liftR U₂ hU2m hU2d hu3 r.2.2.1) (A₃_M, liftR U₃ hU3m hU3d hu4 r.2.2.2) *
        (if X' ∈ V F (dD' + H - a - J) ∧ F₀ ∣ X' then
          (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
            ∑ d ∈ (monicDivisors Q).filter (fun d => d ∣ X' / F₀),
              (moebius F (Q / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree) else 0) := by
      split_ifs <;> simp
    rw [hmul_if, hprod_ind, hcoeff]
    have hswap : ∀ θ : V F J,
        (∑ W ∈ S_Y, residueChar F ψ D' (X ^ (a - H) * θ.val * X') * residueChar F ψ L (W.val * X')) =
        ∑ Y ∈ S_Y,
          (residueChar F ψ L ((G_lcm / g₀) * Y.val * r.1.val * modInv B₀.val L) *
           residueChar F ψ A'₀ (X ^ (a - H) * θ.val * r.1.val)) *
          (residueChar F ψ L ((G_lcm / g₁) * Y.val * r.2.1.val * modInv B₁.val L) *
           residueChar F ψ A'₁ (X ^ (a - H) * θ.val * r.2.1.val)) *
          (residueChar F ψ L (-((G_lcm / g₂) * Y.val * r.2.2.1.val * modInv B₂.val L)) *
           residueChar F ψ A'₂ (-(X ^ (a - H) * θ.val * r.2.2.1.val))) *
          (residueChar F ψ L (-((G_lcm / g₃) * Y.val * r.2.2.2.val * modInv B₃.val L)) *
           residueChar F ψ A'₃ (-(X ^ (a - H) * θ.val * r.2.2.2.val))) := fun θ => by
      have hDsplit := residueChar_reducedNum_split (a := a) (H := H) ψ hA'm0 hA'm1 hA'm2 hA'm3
        (by omega) (by omega) (by omega) (by omega) θ.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
      have hLbij := sum_V_coprime_mul_bij hLm (dvd_mul_left Q F₀) hBprod_L
        (fun Y =>
          (residueChar F ψ L ((G_lcm / g₀) * Y.val * r.1.val * modInv B₀.val L) *
           residueChar F ψ A'₀ (X ^ (a - H) * θ.val * r.1.val)) *
          (residueChar F ψ L ((G_lcm / g₁) * Y.val * r.2.1.val * modInv B₁.val L) *
           residueChar F ψ A'₁ (X ^ (a - H) * θ.val * r.2.1.val)) *
          (residueChar F ψ L (-((G_lcm / g₂) * Y.val * r.2.2.1.val * modInv B₂.val L)) *
           residueChar F ψ A'₂ (-(X ^ (a - H) * θ.val * r.2.2.1.val))) *
          (residueChar F ψ L (-((G_lcm / g₃) * Y.val * r.2.2.2.val * modInv B₃.val L)) *
           residueChar F ψ A'₃ (-(X ^ (a - H) * θ.val * r.2.2.2.val))))
      refine (Finset.sum_congr rfl fun W _ => ?_).trans hLbij
      have hLsplit : residueChar F ψ L (W.val * X') =
          residueChar F ψ L ((G_lcm / g₀) * ((W.val * (B₀.val * B₁.val * B₂.val * B₃.val)) %ₘ L) * r.1.val * modInv B₀.val L) *
          residueChar F ψ L ((G_lcm / g₁) * ((W.val * (B₀.val * B₁.val * B₂.val * B₃.val)) %ₘ L) * r.2.1.val * modInv B₁.val L) *
          residueChar F ψ L (-((G_lcm / g₂) * ((W.val * (B₀.val * B₁.val * B₂.val * B₃.val)) %ₘ L) * r.2.2.1.val * modInv B₂.val L)) *
          residueChar F ψ L (-((G_lcm / g₃) * ((W.val * (B₀.val * B₁.val * B₂.val * B₃.val)) %ₘ L) * r.2.2.2.val * modInv B₃.val L)) := by
        have h0 := residueChar_mod_mul_inv ψ (L := L) (B := B₀.val) (Brest := B₁.val * B₂.val * B₃.val) (W := W.val) (c := G_lcm / g₀) (r := r.1.val) hLm hBL0
        have h1 := residueChar_mod_mul_inv ψ (L := L) (B := B₁.val) (Brest := B₀.val * B₂.val * B₃.val) (W := W.val) (c := G_lcm / g₁) (r := r.2.1.val) hLm hBL1
        have h2 := residueChar_mod_mul_inv ψ (L := L) (B := B₂.val) (Brest := B₀.val * B₁.val * B₃.val) (W := W.val) (c := G_lcm / g₂) (r := -r.2.2.1.val) hLm hBL2
        have h3 := residueChar_mod_mul_inv ψ (L := L) (B := B₃.val) (Brest := B₀.val * B₁.val * B₂.val) (W := W.val) (c := G_lcm / g₃) (r := -r.2.2.2.val) hLm hBL3
        have hXeq : W.val * X' =
            W.val * ((G_lcm / g₀) * r.1.val * (B₁.val * B₂.val * B₃.val)) +
            W.val * ((G_lcm / g₁) * r.2.1.val * (B₀.val * B₂.val * B₃.val)) +
            W.val * ((G_lcm / g₂) * (-r.2.2.1.val) * (B₀.val * B₁.val * B₃.val)) +
            W.val * ((G_lcm / g₃) * (-r.2.2.2.val) * (B₀.val * B₁.val * B₂.val)) := by
          unfold X' reducedNum; dsimp only; rw [hq0, hq1, hq2, hq3]; ring
        rw [hXeq, residueChar_add, residueChar_add, residueChar_add, h0, h1, h2, h3]
        have hp0 : B₀.val * (B₁.val * B₂.val * B₃.val) = B₀.val * B₁.val * B₂.val * B₃.val := by ring
        have hp1 : B₁.val * (B₀.val * B₂.val * B₃.val) = B₀.val * B₁.val * B₂.val * B₃.val := by ring
        have hp2 : B₂.val * (B₀.val * B₁.val * B₃.val) = B₀.val * B₁.val * B₂.val * B₃.val := by ring
        have hp3 : B₃.val * (B₀.val * B₁.val * B₂.val) = B₀.val * B₁.val * B₂.val * B₃.val := by ring
        have hn2 : (G_lcm / g₂) * ((W.val * (B₀.val * B₁.val * B₂.val * B₃.val)) %ₘ L) * (-r.2.2.1.val) * modInv B₂.val L =
            -((G_lcm / g₂) * ((W.val * (B₀.val * B₁.val * B₂.val * B₃.val)) %ₘ L) * r.2.2.1.val * modInv B₂.val L) := by ring
        have hn3 : (G_lcm / g₃) * ((W.val * (B₀.val * B₁.val * B₂.val * B₃.val)) %ₘ L) * (-r.2.2.2.val) * modInv B₃.val L =
            -((G_lcm / g₃) * ((W.val * (B₀.val * B₁.val * B₂.val * B₃.val)) %ₘ L) * r.2.2.2.val * modInv B₃.val L) := by ring
        rw [hp0, hp1, hp2, hp3, hn2, hn3]
      rw [hLsplit, hDsplit]; ring
    simp_rw [hswap]
    set P : ℂ := α A₀_M * α A₁_M * conj (α A₂_M) * conj (α A₃_M) *
      (ψ (-(r.1.val.coeff (H - u₁ - 1))) * ψ (-(r.2.1.val.coeff (H - u₂ - 1))) *
       conj (ψ (-(r.2.2.1.val.coeff (H - u₃ - 1)))) * conj (ψ (-(r.2.2.2.val.coeff (H - u₄ - 1)))))
    have hpull : ∀ (c₁ c₂ s : ℂ), P * (c₁ * c₂ * s) = c₁ * c₂ * (P * s) := fun _ _ _ => by ring
    rw [hpull]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => by dsimp only [P]; ring
  -- Now swap `∑ r` inside `∑ θ, ∑ Y`, factor as product of 4 sums, and apply `sum_V_ne_zero_conj_eq` on rows 2 and 3!
  have hsum_swap :
      (∑ r ∈ (Finset.univ : Finset (V F (H - u₁) × V F (H - u₂) × V F (H - u₃) × V F (H - u₄))).filter
        (fun r => r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0),
        ∑ θ : V F J, ∑ Y ∈ S_Y,
          (α A₀_M * (ψ (-(r.1.val.coeff (H - u₁ - 1))) *
            residueChar F ψ L ((G_lcm / g₀) * Y.val * r.1.val * modInv B₀.val L) *
            residueChar F ψ A'₀ (X ^ (a - H) * θ.val * r.1.val))) *
          (α A₁_M * (ψ (-(r.2.1.val.coeff (H - u₂ - 1))) *
            residueChar F ψ L ((G_lcm / g₁) * Y.val * r.2.1.val * modInv B₁.val L) *
            residueChar F ψ A'₁ (X ^ (a - H) * θ.val * r.2.1.val))) *
          (conj (α A₂_M) * (conj (ψ (-(r.2.2.1.val.coeff (H - u₃ - 1)))) *
            residueChar F ψ L (-((G_lcm / g₂) * Y.val * r.2.2.1.val * modInv B₂.val L)) *
            residueChar F ψ A'₂ (-(X ^ (a - H) * θ.val * r.2.2.1.val)))) *
          (conj (α A₃_M) * (conj (ψ (-(r.2.2.2.val.coeff (H - u₄ - 1)))) *
            residueChar F ψ L (-((G_lcm / g₃) * Y.val * r.2.2.2.val * modInv B₃.val L)) *
            residueChar F ψ A'₃ (-(X ^ (a - H) * θ.val * r.2.2.2.val))))) =
      ∑ θ : V F J, ∑ Y ∈ S_Y,
        (α A₀_M * ∑ r ∈ R0, ψ (-(r.val.coeff (H - u₁ - 1))) * residueChar F ψ L ((G_lcm / g₀) * Y.val * r.val * modInv B₀.val L) * residueChar F ψ A'₀ (X ^ (a - H) * θ.val * r.val)) *
        (α A₁_M * ∑ r ∈ R1, ψ (-(r.val.coeff (H - u₂ - 1))) * residueChar F ψ L ((G_lcm / g₁) * Y.val * r.val * modInv B₁.val L) * residueChar F ψ A'₁ (X ^ (a - H) * θ.val * r.val)) *
        (conj (α A₂_M) * ∑ r ∈ R2, ψ (-(r.val.coeff (H - u₃ - 1))) * residueChar F ψ L ((G_lcm / g₂) * Y.val * r.val * modInv B₂.val L) * residueChar F ψ A'₂ (X ^ (a - H) * θ.val * r.val)) *
        (conj (α A₃_M) * ∑ r ∈ R3, ψ (-(r.val.coeff (H - u₄ - 1))) * residueChar F ψ L ((G_lcm / g₃) * Y.val * r.val * modInv B₃.val L) * residueChar F ψ A'₃ (X ^ (a - H) * θ.val * r.val)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ => ?_
    have hprod_eq : (Finset.univ : Finset (V F (H - u₁) × V F (H - u₂) × V F (H - u₃) × V F (H - u₄))).filter
        (fun r => r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0) =
        R0 ×ˢ (R1 ×ˢ (R2 ×ˢ R3)) := by
      ext ⟨r0, r1, r2, r3⟩; simp [R0, R1, R2, R3]
    rw [hprod_eq, Finset.sum_product]
    simp_rw [Finset.sum_product]
    have hconj2 := sum_V_ne_zero_conj_eq (h := H - u₃) (a := a) (H := H) ψ g₂ B₂.val L (G_lcm / g₂) θ.val Y.val
    have hconj3 := sum_V_ne_zero_conj_eq (h := H - u₄) (a := a) (H := H) ψ g₃ B₃.val L (G_lcm / g₃) θ.val Y.val
    rw [← hconj2, ← hconj3]
    have hfac4 : ∀ (s₀ : Finset (V F (H - u₁))) (s₁ : Finset (V F (H - u₂)))
        (s₂ : Finset (V F (H - u₃))) (s₃ : Finset (V F (H - u₄)))
        (f₀ : V F (H - u₁) → ℂ) (f₁ : V F (H - u₂) → ℂ) (f₂ : V F (H - u₃) → ℂ) (f₃ : V F (H - u₄) → ℂ),
        (∑ x₀ ∈ s₀, ∑ x₁ ∈ s₁, ∑ x₂ ∈ s₂, ∑ x₃ ∈ s₃, f₀ x₀ * f₁ x₁ * f₂ x₂ * f₃ x₃) =
          (∑ x₀ ∈ s₀, f₀ x₀) * (∑ x₁ ∈ s₁, f₁ x₁) * (∑ x₂ ∈ s₂, f₂ x₂) * (∑ x₃ ∈ s₃, f₃ x₃) :=
      fun s₀ s₁ s₂ s₃ f₀ f₁ f₂ f₃ => by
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
    exact (hfac4 R0 R1 R2 R3
      (fun r0 => α A₀_M * (ψ (-(r0.val.coeff (H - u₁ - 1))) * residueChar F ψ L ((G_lcm / g₀) * Y.val * r0.val * modInv B₀.val L) * residueChar F ψ A'₀ (X ^ (a - H) * θ.val * r0.val)))
      (fun r1 => α A₁_M * (ψ (-(r1.val.coeff (H - u₂ - 1))) * residueChar F ψ L ((G_lcm / g₁) * Y.val * r1.val * modInv B₁.val L) * residueChar F ψ A'₁ (X ^ (a - H) * θ.val * r1.val)))
      (fun r2 => conj (α A₂_M) * (conj (ψ (-(r2.val.coeff (H - u₃ - 1)))) * residueChar F ψ L (-((G_lcm / g₂) * Y.val * r2.val * modInv B₂.val L)) * residueChar F ψ A'₂ (-(X ^ (a - H) * θ.val * r2.val))))
      (fun r3 => conj (α A₃_M) * (conj (ψ (-(r3.val.coeff (H - u₄ - 1)))) * residueChar F ψ L (-((G_lcm / g₃) * Y.val * r3.val * modInv B₃.val L)) * residueChar F ψ A'₃ (-(X ^ (a - H) * θ.val * r3.val))))).trans
      (congrArg₂ (· * ·)
        (congrArg₂ (· * ·)
          (congrArg₂ (· * ·) (Finset.mul_sum _ _ _).symm (Finset.mul_sum _ _ _).symm)
          (Finset.mul_sum _ _ _).symm)
        (Finset.mul_sum _ _ _).symm)
  rw [Finset.sum_congr rfl fun r hr => by
    have h := (Finset.mem_filter.mp hr).2
    exact hsum_eq r h.1 h.2.1 h.2.2.1 h.2.2.2]
  simp_rw [← Finset.mul_sum]
  rw [hsum_swap]


/-! ### `smoothCount_le_rpow_reflRho` and `q_ndvd_fixed_g_bound` -/

theorem reflR0_mono {a b : ℕ} (h : a ≤ b) : reflR0 a ≤ reflR0 b := by
  unfold reflR0
  have hlog : Real.log ((a : ℝ) + 2) ≤ Real.log ((b : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right h 2)
  exact mul_le_mul_of_nonneg_left (max_le_max_left 2 hlog) (by norm_num)

theorem smoothCount_le_rpow_reflRho {F : Type*} [Field F] [Fintype F]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : ℕ) (M : F[X]) (s : ℕ),
      M ≠ 0 → s ≤ a → M.natDegree ≤ 4 * a →
      ((smoothCount (F := F) M s : ℕ) : ℝ) ≤
        C * (Fintype.card F : ℝ) ^ (ε * (a : ℝ)) := by
  let q : ℝ := Fintype.card F
  have hq1 : (1 : ℝ) < q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : 0 < q := by linarith
  obtain ⟨C₁, hC₁, hρ⟩ := reflRho_inv_pow_le hq1 (show 0 < ε / 2 by linarith)
  obtain ⟨C₂, hC₂, hr0⟩ := reflR0_pow_omega_le (F := F) (show 0 < ε / 8 by linarith)
  refine ⟨max 1 (C₁ * C₂), le_max_left _ _, fun a M s hM hsa hMd => ?_⟩
  have hρb := reflRho_bounds a
  have hρpos : 0 < reflRho a := by linarith [hρb.1]
  have hF := smoothCount_eq_discrete_fourier (F := F) hM s hρpos
  dsimp only at hF
  set K : ℕ := s * (M.natDegree + 1) + 1
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hnorm_eq : ((smoothCount (F := F) M s : ℕ) : ℝ) =
      ‖((smoothCount (F := F) M s : ℕ) : ℂ)‖ := by simp
  rw [hnorm_eq, hF, norm_mul, norm_inv, Complex.norm_natCast]
  have hm_le : ∀ m : Fin K,
      ‖((reflRho a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (K : ℂ)))⁻¹ ^ s *
          ∏ π ∈ AsymmetricRough.factorSet M,
            ∑ e ∈ range (s + 1),
              ((reflRho a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (K : ℂ))) ^
                (e * π.natDegree)‖ ≤
        C₁ * C₂ * q ^ (ε * (a : ℝ)) := fun m => by
    set zm : ℂ := (reflRho a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (K : ℂ))
    have hzm_norm : ‖zm‖ = reflRho a := by
      dsimp only [zm]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρpos.le]
      have he : ‖Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (K : ℂ))‖ = 1 := by
        rw [show (2 * Real.pi * Complex.I * (m.val : ℂ) / (K : ℂ) : ℂ) =
          ((2 * Real.pi * (m.val : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [he, mul_one]
    rw [norm_mul, norm_pow, norm_inv, hzm_norm, norm_prod]
    have h1 : (reflRho a)⁻¹ ^ s ≤ C₁ * q ^ ((ε / 2) * (a : ℝ)) := hρ a s hsa
    have h2 : (∏ π ∈ AsymmetricRough.factorSet M,
          ‖∑ e ∈ range (s + 1), zm ^ (e * π.natDegree)‖) ≤
        reflR0 (4 * a) ^ (AsymmetricRough.factorSet M).card := by
      calc (∏ π ∈ AsymmetricRough.factorSet M, ‖∑ e ∈ range (s + 1), zm ^ (e * π.natDegree)‖)
          ≤ ∏ _π ∈ AsymmetricRough.factorSet M, reflR0 (4 * a) := by
            gcongr with π hπ
            have hpi := ((AsymmetricRough.mem_factorSet hM).mp hπ).1
            have hb := norm_geom_trunc_reflRho_le (a := a) (i := s) hpi.natDegree_pos hzm_norm.le
            have hr0_pos : 0 ≤ reflR0 a := by
              unfold reflR0; have := le_max_left (2 : ℝ) (Real.log ((a : ℝ) + 2)); linarith
            exact hb.trans (by linarith [reflR0_mono (by omega : a ≤ 4 * a)])
        _ = reflR0 (4 * a) ^ (AsymmetricRough.factorSet M).card := Finset.prod_const _
    have h3 : reflR0 (4 * a) ^ (AsymmetricRough.factorSet M).card ≤ C₂ * q ^ ((ε / 2) * (a : ℝ)) := by
      have hb := hr0 (4 * a) M hM hMd
      refine hb.trans_eq ?_
      dsimp only [q]; congr 2; push_cast; ring
    calc (reflRho a)⁻¹ ^ s * ∏ π ∈ AsymmetricRough.factorSet M, _
        ≤ (C₁ * q ^ ((ε / 2) * (a : ℝ))) * (C₂ * q ^ ((ε / 2) * (a : ℝ))) :=
          mul_le_mul h1 (h2.trans h3) (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = C₁ * C₂ * (q ^ ((ε / 2) * (a : ℝ)) * q ^ ((ε / 2) * (a : ℝ))) := by ring
      _ = C₁ * C₂ * q ^ (ε * (a : ℝ)) := by
          rw [← Real.rpow_add hq0]; congr 2; ring
  calc (K : ℝ)⁻¹ * ‖∑ m : Fin K, _‖
      ≤ (K : ℝ)⁻¹ * ∑ m : Fin K, ‖_‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (K : ℝ)⁻¹ * ∑ _m : Fin K, (C₁ * C₂ * q ^ (ε * (a : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hm_le m) (by positivity)
    _ = C₁ * C₂ * q ^ (ε * (a : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hKpos.ne', one_mul]
    _ ≤ max 1 (C₁ * C₂) * q ^ (ε * (a : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end StrongDiffUnconditional

end
end OddTwin.Char3Prop26Final


end
