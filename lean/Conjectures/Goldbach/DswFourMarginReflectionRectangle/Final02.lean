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

/-! ### 1.4 Four-Row Exponent Closure and Row `L^∞` / `L²` Bounds -/

/-- **12-Case Exact Linear Exponent Closure (`main.tex` line 609)**:
Applying `L²` to the two rows of largest `s_ν` (`s₁ ≥ s₂ ≥ s₃ ≥ s₄`) and `L^∞` to the remaining two
rows always gives total normalized exponent `≤ -min(a, 2H) ≤ -τ`. -/
theorem four_row_exponent_le {a H τ i g v₀ f₀ u₁ u₂ u₃ u₄ s₁ s₂ s₃ s₄ d₁ d₂ ℓ : ℚ}
    (hH : 0 ≤ H) (_hHa : H ≤ a) (_hτ0 : 0 ≤ τ) (hτa : τ ≤ a) (hτ2H : τ ≤ 2 * H)
    (hi : 0 ≤ i) (_hg : 0 ≤ g) (_hv0 : 0 ≤ v₀) (hvg : v₀ ≤ g) (hf0 : 0 ≤ f₀)
    (hu1 : 0 ≤ u₁) (hu2 : 0 ≤ u₂) (_hu3 : 0 ≤ u₃) (_hu4 : 0 ≤ u₄)
    (hs4 : 0 ≤ s₄) (hs43 : s₄ ≤ s₃) (hs32 : s₃ ≤ s₂) (hs21 : s₂ ≤ s₁)
    (hs1a : s₁ ≤ a - u₁) (_hs2a : s₂ ≤ a - u₂) (_hs3a : s₃ ≤ a - u₃) (_hs4a : s₄ ≤ a - u₄)
    (h2v : 2 * v₀ ≤ s₁ + s₂ + s₃ + s₄) (hvS1 : v₀ ≤ s₂ + s₃ + s₄)
    (_hgS1 : g ≤ s₂ + s₃ + s₄)
    (hd1 : d₁ ≤ s₂ + s₃ + s₄ - g) (hd2 : d₂ ≤ s₁ + s₃ + s₄ - g)
    (hℓ : ℓ ≤ a + H + i) :
    -i + ℓ + v₀ - 2 * H - s₁ - s₂ - u₁ - u₂ - min s₃ (a - H) - min s₄ (a - H) -
      (1 / 2) * min (f₀ + ℓ - d₁) (a + H - s₁ - 2 * u₁) -
      (1 / 2) * min (f₀ + ℓ - d₂) (a + H - s₂ - 2 * u₂) ≤ -τ := by
  have hs1le : s₁ ≤ a := by linarith
  have hs2le : s₂ ≤ a := by linarith
  have hs3le : s₃ ≤ a := by linarith
  have hs4le : s₄ ≤ a := by linarith
  rcases le_total (f₀ + ℓ - d₁) (a + H - s₁ - 2 * u₁) with hm1 | hm1 <;>
  rcases le_total (f₀ + ℓ - d₂) (a + H - s₂ - 2 * u₂) with hm2 | hm2 <;>
  rcases le_total s₃ (a - H) with h3 | h3 <;>
  rcases le_total s₄ (a - H) with h4 | h4 <;>
  simp only [min_eq_left, min_eq_right, hm1, hm2, h3, h4] <;>
  linarith

section RowZBounds

variable {F : Type*} [Field F]

/-- Monic divisor-vanishing characterization of `residueCoeff`: for monic `M` of degree `N`,
`P ∈ V F N`, and `h ≤ N`, `residueCoeff F M (P * X^k) = 0` for all `k < h` iff `P ∈ V F (N - h)`. -/
theorem mem_V_sub_of_residueCoeff_X_pow_eq_zero {M P : F[X]} (hM : M.Monic) {h : ℕ}
    (hP : P ∈ V F M.natDegree) (hh : h ≤ M.natDegree)
    (hzero : ∀ k < h, residueCoeff F M (P * X ^ k) = 0) :
    P ∈ V F (M.natDegree - h) := by
  by_contra hnot
  have hP0 : P ≠ 0 := fun hz => hnot (hz ▸ (V F (M.natDegree - h)).zero_mem)
  have hPlt : P.natDegree < M.natDegree := by
    have := Polynomial.mem_degreeLT.mp hP; rwa [degree_eq_natDegree hP0, Nat.cast_lt] at this
  have hPge : M.natDegree - h ≤ P.natDegree := by
    by_contra hlt
    exact hnot (Polynomial.mem_degreeLT.mpr (by rw [degree_eq_natDegree hP0, Nat.cast_lt]; omega))
  let k : ℕ := M.natDegree - 1 - P.natDegree
  have hk : k < h := by omega
  have hdeg_lt : (P * X ^ k).degree < M.degree := by
    rw [degree_eq_natDegree (mul_ne_zero hP0 (monic_X_pow k).ne_zero),
      natDegree_mul hP0 (monic_X_pow k).ne_zero, natDegree_X_pow,
      degree_eq_natDegree hM.ne_zero, Nat.cast_lt]
    omega
  have hrc : residueCoeff F M (P * X ^ k) = P.leadingCoeff := by
    unfold residueCoeff
    rw [(modByMonic_eq_self_iff hM).mpr hdeg_lt,
      show M.natDegree - 1 = P.natDegree + k by omega, coeff_mul_X_pow, coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hP0 (hrc.symm.trans (hzero k hk))

/-- Exact `X^h` shift identity for `residueCoeff`: for monic `M` with `h ≤ M.natDegree` and
`k < h`, `residueCoeff F M ((M /ₘ X^h) * X^k) = if k = h - 1 then 1 else 0`. -/
theorem residueCoeff_divByMonic_X_pow {M : F[X]} (hM : M.Monic) {h k : ℕ}
    (hh : h ≤ M.natDegree) (hk : k < h) :
    residueCoeff F M ((M /ₘ X ^ h) * X ^ k) = if k = h - 1 then 1 else 0 := by
  have hXh : (X ^ h : F[X]).Monic := monic_X_pow h
  have hqdeg : (M /ₘ X ^ h).natDegree = M.natDegree - h := by
    have hdiv := (modByMonic_add_div M (X ^ h)).symm
    have hrem : (M %ₘ X ^ h).degree < ((M.natDegree : ℕ) : WithBot ℕ) :=
      (degree_modByMonic_lt M hXh).trans_le (by rw [degree_X_pow]; exact_mod_cast hh)
    by_cases hq0 : M /ₘ X ^ h = 0
    · rw [hq0, mul_zero, add_zero] at hdiv
      have hlt1 : (M %ₘ X ^ h).degree < ((M.natDegree : ℕ) : WithBot ℕ) :=
        (degree_modByMonic_lt M hXh).trans_le (by rw [degree_X_pow]; exact_mod_cast hh)
      have : M.degree < ((M.natDegree : ℕ) : WithBot ℕ) := by
        calc M.degree = (M %ₘ X ^ h).degree := congrArg Polynomial.degree hdiv
          _ < ((M.natDegree : ℕ) : WithBot ℕ) := hlt1
      rw [degree_eq_natDegree hM.ne_zero] at this
      exact absurd this (lt_irrefl _)
    · have hrlt : (M %ₘ X ^ h).degree < (X ^ h * (M /ₘ X ^ h)).degree :=
        (degree_modByMonic_lt M hXh).trans_le (by
          rw [degree_X_pow, degree_eq_natDegree (mul_ne_zero hXh.ne_zero hq0),
            natDegree_mul hXh.ne_zero hq0, natDegree_X_pow]; exact_mod_cast Nat.le_add_right _ _)
      have hdeg := congrArg natDegree hdiv
      rw [natDegree_add_eq_right_of_degree_lt hrlt, natDegree_mul hXh.ne_zero hq0, natDegree_X_pow] at hdeg
      omega
  have hqm : (M /ₘ X ^ h).Monic := by
    have hdiv := (modByMonic_add_div M (X ^ h)).symm
    have hrem : (M %ₘ X ^ h).degree < M.degree :=
      (degree_modByMonic_lt M hXh).trans_le (by
        rw [degree_X_pow, degree_eq_natDegree hM.ne_zero]; exact_mod_cast hh)
    have hmul : (X ^ h * (M /ₘ X ^ h)).Monic := by
      have : X ^ h * (M /ₘ X ^ h) = M - M %ₘ X ^ h := by linear_combination -hdiv
      rw [this]; exact hM.sub_of_left hrem
    exact hXh.of_mul_monic_left hmul
  have hdeg_lt : ((M /ₘ X ^ h) * X ^ k).degree < M.degree := by
    rw [degree_eq_natDegree (mul_ne_zero hqm.ne_zero (monic_X_pow k).ne_zero),
      natDegree_mul hqm.ne_zero (monic_X_pow k).ne_zero, hqdeg, natDegree_X_pow,
      degree_eq_natDegree hM.ne_zero, Nat.cast_lt]
    omega
  unfold residueCoeff
  rw [(modByMonic_eq_self_iff hM).mpr hdeg_lt]
  by_cases hkeq : k = h - 1
  · rw [ite_eq_left hkeq, show M.natDegree - 1 = (M.natDegree - h) + k by omega,
      coeff_mul_X_pow, ← hqdeg, coeff_natDegree, hqm.leadingCoeff]
  · rw [ite_eq_right hkeq]
    have hlt_top : ((M /ₘ X ^ h) * X ^ k).degree < ((M.natDegree - 1 : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree (mul_ne_zero hqm.ne_zero (monic_X_pow k).ne_zero),
        natDegree_mul hqm.ne_zero (monic_X_pow k).ne_zero, hqdeg, natDegree_X_pow, Nat.cast_lt]
      omega
    exact coeff_eq_zero_of_degree_lt hlt_top

/-- Single-row exponential sum `Z_ν(Y)` from Lemma 2.5(2) (`main.tex` lines 606–608). -/
def rowZ [Fintype F] {b h : ℕ} (ψ : AddChar F ℂ) (g L c θ : F[X]) (a H : ℕ)
    (β : M F b → ℂ) (Y : F[X]) : ℂ :=
  ∑ B ∈ (Finset.univ : Finset (M F b)).filter (fun B => IsCoprime B.val L),
    β B * ∑ r ∈ (Finset.univ : Finset (V F h)).filter (fun r => r.val ≠ 0),
      ψ (-(r.val.coeff (h - 1))) *
        residueChar F ψ L (c * Y * r.val * modInv B.val L) *
        residueChar F ψ (g * B.val) (X ^ (a - H) * θ * r.val)

/-- **Unconditional Row `L^∞` Bound (`main.tex` line 608)**:
For monic `g ∈ M F s`, monic `L` (`0 < deg L`), `¬ L ∣ c * Y`, `H ≤ a`, `b + s = a - u`, `h = H - u`,
`ψ ≠ 1`, and `∀ B, ‖β B‖ ≤ Bmax`:
`‖rowZ ψ g L c θ a H β Y‖ ≤ Bmax * (1 + Cdiv * q^(ε₁ * (deg L + a - H + deg θ + 1))) * q^(a - u - min s (a - H))`. -/
theorem rowZ_linf_bound [Fintype F] {b h a H u s : ℕ}
    (hHa : H ≤ a) (hbs : b + s = a - u) (hhu : h = H - u) (hua : u ≤ H)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {g L : F[X]} (hgm : g.Monic) (hgd : g.natDegree = s)
    (hLm : L.Monic) (hLpos : 0 < L.natDegree) {c Y : F[X]} (hLndvd : ¬ L ∣ c * Y) (θ : F[X])
    (β : M F b → ℂ) {Bmax : ℝ} (hBmax : 0 ≤ Bmax) (hβ : ∀ B, ‖β B‖ ≤ Bmax)
    {Cdiv ε₁ : ℝ} (hCdiv : 0 ≤ Cdiv) (hε₁ : 0 ≤ ε₁)
    (hdiv : ∀ f : F[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (f.natDegree : ℝ))) :
    ‖rowZ (b := b) (h := h) ψ g L c θ a H β Y‖ ≤
      Bmax * (1 + Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * ((L.natDegree + (a - H) + θ.natDegree + 1 : ℕ) : ℝ))) *
        (Fintype.card F : ℝ) ^ (a - u - min s (a - H)) := by
  let q : ℝ := Fintype.card F
  have hq1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq0 : 0 < q := by linarith
  by_cases hh0 : h = 0
  · subst hh0
    have hempty : (Finset.univ : Finset (V F 0)).filter (fun r => r.val ≠ 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro r _; simp [(mem_V_zero_iff F).mp r.2]
    unfold rowZ; simp only [hempty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, norm_zero]
    positivity
  have hhpos : 0 < h := Nat.pos_of_ne_zero hh0
  have hsu : s + b = a - u := by omega
  have hsb_ge_h : h ≤ s + b := by omega
  have hsb_sub_h : s + b - h = a - H := by omega
  let S_B := (Finset.univ : Finset (M F b)).filter (fun B => IsCoprime B.val L)
  -- Separate `r ≠ 0` as full `∑_{r ∈ V F h}` minus `r = 0`.
  have hsplit_r : rowZ (b := b) (h := h) ψ g L c θ a H β Y =
      (∑ B ∈ S_B, β B * ∑ r : V F h,
          ψ (-(r.val.coeff (h - 1))) *
            residueChar F ψ L (c * Y * r.val * modInv B.val L) *
            residueChar F ψ (g * B.val) (X ^ (a - H) * θ * r.val)) -
      (∑ B ∈ S_B, β B) := by
    unfold rowZ
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    have h0mem : (0 : V F h) ∈ (Finset.univ : Finset (V F h)) := Finset.mem_univ _
    have hf0 : ψ (-((0 : V F h).val.coeff (h - 1))) *
        residueChar F ψ L (c * Y * (0 : V F h).val * modInv B.val L) *
        residueChar F ψ (g * B.val) (X ^ (a - H) * θ * (0 : V F h).val) = 1 := by
      simp [residueChar_zero, ψ.map_zero_eq_one]
    have hfeq : (Finset.univ : Finset (V F h)).filter (fun r => r.val ≠ 0) =
        (Finset.univ : Finset (V F h)).erase 0 := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h hz => h (congrArg Subtype.val hz), fun h hz => h (Subtype.ext hz)⟩
    rw [hfeq, ← Finset.add_sum_erase Finset.univ _ h0mem, hf0]; ring
  rw [hsplit_r]
  have h0_bound : ‖∑ B ∈ S_B, β B‖ ≤ Bmax * q ^ (a - u - min s (a - H)) := by
    calc
      ‖∑ B ∈ S_B, β B‖ ≤ ∑ _B ∈ S_B, Bmax := (norm_sum_le _ _).trans (Finset.sum_le_sum fun B _ => hβ B)
      _ = (S_B.card : ℝ) * Bmax := by simp
      _ ≤ (Fintype.card (M F b) : ℝ) * Bmax :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ S_B) hBmax
      _ = Bmax * q ^ b := by rw [card_M, Nat.cast_pow, mul_comm]
      _ ≤ Bmax * q ^ (a - u - min s (a - H)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 (by omega)) hBmax
  -- Evaluate the inner character sum over `r ∈ V F h` by orthogonality.
  let GoodB := S_B.filter fun B =>
    ∀ r : V F h,
      residueCoeff F L (c * Y * modInv B.val L * r.val) +
      residueCoeff F (g * B.val) (X ^ (a - H) * θ * r.val) -
      r.val.coeff (h - 1) = 0
  have hfull_eq :
      ‖∑ B ∈ S_B, β B * ∑ r : V F h,
          ψ (-(r.val.coeff (h - 1))) *
            residueChar F ψ L (c * Y * r.val * modInv B.val L) *
            residueChar F ψ (g * B.val) (X ^ (a - H) * θ * r.val)‖ ≤
        Bmax * (GoodB.card : ℝ) * q ^ h := by
    have hinner : ∀ B ∈ S_B,
        (∑ r : V F h,
            ψ (-(r.val.coeff (h - 1))) *
              residueChar F ψ L (c * Y * r.val * modInv B.val L) *
              residueChar F ψ (g * B.val) (X ^ (a - H) * θ * r.val)) =
          if B ∈ GoodB then (Fintype.card F : ℂ) ^ h else 0 := fun B hB => by
      let χ : AddChar (V F h) ℂ :=
        ψ.compAddMonoidHom
          { toFun := fun r =>
              residueCoeff F L (c * Y * modInv B.val L * r.val) +
              residueCoeff F (g * B.val) (X ^ (a - H) * θ * r.val) -
              r.val.coeff (h - 1)
            map_zero' := by simp [residueCoeff_zero]
            map_add' := fun r₁ r₂ => by
              change residueCoeff F L (c * Y * modInv B.val L * (r₁.val + r₂.val)) +
                residueCoeff F (g * B.val) (X ^ (a - H) * θ * (r₁.val + r₂.val)) -
                (r₁.val + r₂.val).coeff (h - 1) = _
              rw [mul_add, mul_add, residueCoeff_add, residueCoeff_add, coeff_add]; ring }
      have hsum_χ : (∑ r : V F h,
          ψ (-(r.val.coeff (h - 1))) *
            residueChar F ψ L (c * Y * r.val * modInv B.val L) *
            residueChar F ψ (g * B.val) (X ^ (a - H) * θ * r.val)) = ∑ r : V F h, χ r := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have hm1 : c * Y * r.val * modInv B.val L = c * Y * modInv B.val L * r.val := by ring
        rw [hm1]; unfold residueChar
        change _ = ψ (residueCoeff F L _ + residueCoeff F (g * B.val) _ - r.val.coeff (h - 1))
        rw [sub_eq_add_neg, ψ.map_add_eq_mul, ψ.map_add_eq_mul]; ring
      rw [hsum_χ, AddChar.sum_eq_ite]
      have htriv : χ = 0 ↔ B ∈ GoodB := by
        rw [← AddChar.one_eq_zero, AddChar.eq_one_iff]
        simp only [GoodB, Finset.mem_filter, hB, true_and]
        constructor
        · intro hall r
          by_contra hnz
          obtain ⟨α, hα⟩ := AddChar.ne_one_iff.mp hψ
          let t : F := α / (residueCoeff F L (c * Y * modInv B.val L * r.val) +
            residueCoeff F (g * B.val) (X ^ (a - H) * θ * r.val) - r.val.coeff (h - 1))
          have hlin : χ (⟨C t * r.val, by simpa only [Algebra.smul_def, Polynomial.algebraMap_eq] using (V F h).smul_mem t r.2⟩) = ψ α := by
            change ψ (residueCoeff F L (c * Y * modInv B.val L * (C t * r.val)) +
              residueCoeff F (g * B.val) (X ^ (a - H) * θ * (C t * r.val)) -
              (C t * r.val).coeff (h - 1)) = ψ α
            have hrc_C : ∀ (M P : F[X]), M.Monic → residueCoeff F M (C t * P) = t * residueCoeff F M P := by
              intro M P hM; unfold residueCoeff
              have hdiv := (modByMonic_add_div P M).symm
              have hlt : (C t * (P %ₘ M)).degree < M.degree := by
                by_cases ht : t = 0
                · rw [ht, map_zero, zero_mul, degree_zero, degree_eq_natDegree hM.ne_zero]
                  exact WithBot.bot_lt_coe _
                · rw [degree_mul, degree_C ht, zero_add]; exact degree_modByMonic_lt P hM
              have hmod : (C t * P) %ₘ M = C t * (P %ₘ M) := by
                rw [show C t * P = M * (C t * (P /ₘ M)) + C t * (P %ₘ M) by
                  calc C t * P = C t * (P %ₘ M + M * (P /ₘ M)) := by rw [← hdiv]
                    _ = M * (C t * (P /ₘ M)) + C t * (P %ₘ M) := by ring, add_modByMonic, (modByMonic_eq_zero_iff_dvd hM).mpr (dvd_mul_right M _),
                  zero_add, (modByMonic_eq_self_iff hM).mpr hlt]
              rw [hmod, coeff_C_mul]
            rw [show c * Y * modInv B.val L * (C t * r.val) = C t * (c * Y * modInv B.val L * r.val) by ring,
              show X ^ (a - H) * θ * (C t * r.val) = C t * (X ^ (a - H) * θ * r.val) by ring,
              hrc_C L _ hLm, hrc_C (g * B.val) _ (hgm.mul B.2.1), coeff_C_mul]
            congr 1; dsimp only [t]; field_simp [hnz]
          exact hα (hlin.symm.trans (hall _))
        · intro hall r
          exact ψ.map_zero_eq_one ▸ congrArg ψ (hall r)
      by_cases hm : B ∈ GoodB
      · rw [ite_eq_left (htriv.mpr hm), ite_eq_left hm, card_V, Nat.cast_pow]
      · rw [ite_eq_right (mt htriv.mp hm), ite_eq_right hm]
    calc
      ‖∑ B ∈ S_B, β B * ∑ r : V F h, _‖
        = ‖∑ B ∈ S_B, β B * (if B ∈ GoodB then (Fintype.card F : ℂ) ^ h else 0)‖ := by
          congr 1; exact Finset.sum_congr rfl fun B hB => by rw [hinner B hB]
      _ = ‖∑ B ∈ GoodB, β B * (Fintype.card F : ℂ) ^ h‖ := by
          congr 1
          simp_rw [mul_ite, mul_zero]
          rw [← Finset.sum_filter (s := S_B)]
          refine Finset.sum_congr (by ext B; simp [GoodB, S_B]) (fun _ _ => rfl)
      _ ≤ ∑ B ∈ GoodB, ‖β B * (Fintype.card F : ℂ) ^ h‖ := norm_sum_le _ _
      _ ≤ ∑ _B ∈ GoodB, Bmax * q ^ h := Finset.sum_le_sum fun B _ => by
          rw [norm_mul, norm_pow, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_right (hβ B) (by positivity)
      _ = Bmax * (GoodB.card : ℝ) * q ^ h := by simp; ring
  -- Bound `GoodB.card` via `B ∣ cY + L * K'` with `cY ≠ 0` and `K' + Q_θ ∈ M/V`.
  let cY : F[X] := (c * Y) %ₘ L
  have hcY_ne : cY ≠ 0 := fun hz => hLndvd ((modByMonic_eq_zero_iff_dvd hLm).mp hz)
  let Qθ : F[X] := (X ^ (a - H) * θ) /ₘ g
  let Rθ : F[X] := (X ^ (a - H) * θ) %ₘ g
  let Kset : Finset F[X] :=
    if s < a - H then
      (Finset.univ : Finset (M F (a - H - s))).image (fun K => K.val - Qθ)
    else
      {(if s = a - H then (1 : F[X]) else 0) - Qθ}
  have hKset_card : (Kset.card : ℝ) ≤ q ^ (a - H - min s (a - H)) := by
    dsimp only [Kset]
    by_cases hs_lt : s < a - H
    · rw [ite_eq_left hs_lt, min_eq_left hs_lt.le]
      have h1 : (((Finset.univ : Finset (M F (a - H - s))).image (fun K : M F (a - H - s) => K.val - Qθ)).card : ℝ) ≤
          (Fintype.card (M F (a - H - s)) : ℝ) := by exact_mod_cast Finset.card_image_le
      rwa [card_M, Nat.cast_pow] at h1
    · rw [ite_eq_right hs_lt, Finset.card_singleton, Nat.cast_one,
        min_eq_right (Nat.le_of_not_lt hs_lt), Nat.sub_self, pow_zero]
  have hGood_sub : GoodB.image Subtype.val ⊆ Kset.biUnion (fun K => monicDivisors (cY + L * K)) := by
    intro Bval hBval
    obtain ⟨B, hBgood, rfl⟩ := Finset.mem_image.mp hBval
    obtain ⟨hBS, hBchar⟩ := Finset.mem_filter.mp hBgood
    have hBcop : IsCoprime B.val L := (Finset.mem_filter.mp hBS).2
    let ξ : F[X] := (c * Y * modInv B.val L) %ₘ L
    let ρ : F[X] := (X ^ (a - H) * θ) %ₘ (g * B.val)
    let qθ : F[X] := (X ^ (a - H) * θ) /ₘ (g * B.val)
    have hGBm : (g * B.val).Monic := hgm.mul B.2.1
    have hGBLm : (g * B.val * L).Monic := hGBm.mul hLm
    have hGBd : (g * B.val).natDegree = s + b := by rw [hgm.natDegree_mul B.2.1, hgd, B.2.2]
    have hGBLd : (g * B.val * L).natDegree = s + b + L.natDegree := by
      rw [hGBm.natDegree_mul hLm, hGBd]
    have hξ_lt : ξ.degree < L.degree := degree_modByMonic_lt _ hLm
    have hρ_lt : ρ.degree < (g * B.val).degree := degree_modByMonic_lt _ hGBm
    let P : F[X] := g * B.val * ξ + L * ρ - (g * B.val * L) /ₘ X ^ h
    have hP_memV : P ∈ V F (g * B.val * L).natDegree := Polynomial.mem_degreeLT.mpr (by
      rw [← degree_eq_natDegree hGBLm.ne_zero]
      refine (degree_sub_le _ _).trans_lt (max_lt ((degree_add_le _ _).trans_lt (max_lt ?_ ?_)) ?_)
      · by_cases hξ0 : ξ = 0
        · rw [hξ0, mul_zero, degree_zero, degree_eq_natDegree hGBLm.ne_zero]; exact WithBot.bot_lt_coe _
        · rw [degree_eq_natDegree (mul_ne_zero hGBm.ne_zero hξ0), natDegree_mul hGBm.ne_zero hξ0]
          have := (show ξ.degree < (L.natDegree : WithBot ℕ) by rwa [degree_eq_natDegree hLm.ne_zero] at hξ_lt)
          rw [degree_eq_natDegree hξ0, Nat.cast_lt] at this
          rw [degree_eq_natDegree hGBLm.ne_zero, Nat.cast_lt]; omega
      · by_cases hρ0 : ρ = 0
        · rw [hρ0, mul_zero, degree_zero, degree_eq_natDegree hGBLm.ne_zero]; exact WithBot.bot_lt_coe _
        · rw [degree_eq_natDegree (mul_ne_zero hLm.ne_zero hρ0), natDegree_mul hLm.ne_zero hρ0]
          have := (show ρ.degree < ((g * B.val).natDegree : WithBot ℕ) by rwa [degree_eq_natDegree hGBm.ne_zero] at hρ_lt)
          rw [degree_eq_natDegree hρ0, Nat.cast_lt] at this
          rw [degree_eq_natDegree hGBLm.ne_zero, Nat.cast_lt]; omega
      · have hXh : (X ^ h : F[X]).Monic := monic_X_pow h
        have hlt_q : ((g * B.val * L) /ₘ X ^ h).degree < (g * B.val * L).degree := by
          have hdiv := (modByMonic_add_div (g * B.val * L) (X ^ h)).symm
          by_cases hq0 : (g * B.val * L) /ₘ X ^ h = 0
          · rw [hq0, degree_zero, degree_eq_natDegree hGBLm.ne_zero]; exact WithBot.bot_lt_coe _
          · have hrlt : ((g * B.val * L) %ₘ X ^ h).degree < (X ^ h * ((g * B.val * L) /ₘ X ^ h)).degree :=
              (degree_modByMonic_lt _ hXh).trans_le (by
                rw [degree_X_pow, degree_eq_natDegree (mul_ne_zero hXh.ne_zero hq0),
                  natDegree_mul hXh.ne_zero hq0, natDegree_X_pow]; exact_mod_cast Nat.le_add_right _ _)
            have hdeg := congrArg natDegree hdiv
            rw [natDegree_add_eq_right_of_degree_lt hrlt, natDegree_mul hXh.ne_zero hq0, natDegree_X_pow] at hdeg
            rw [degree_eq_natDegree hq0, degree_eq_natDegree hGBLm.ne_zero, Nat.cast_lt]; omega
        exact hlt_q)
    have hP_zero : ∀ k < h, residueCoeff F (g * B.val * L) (P * X ^ k) = 0 := fun k hk => by
      have hXk : (X ^ k : F[X]) ∈ V F h := Polynomial.mem_degreeLT.mpr (by rw [degree_X_pow]; exact_mod_cast hk)
      have hc := hBchar ⟨X ^ k, hXk⟩
      have h1 : residueCoeff F (g * B.val * L) (g * B.val * ξ * X ^ k) =
          residueCoeff F L (c * Y * modInv B.val L * X ^ k) := by
        rw [show g * B.val * ξ * X ^ k = g * B.val * (ξ * X ^ k) by ring,
          residueCoeff_mul_left hGBm hLm hLpos]
        refine residueCoeff_eq_of_dvd_sub hLm ?_
        rw [← sub_mul]
        exact dvd_mul_of_dvd_left (dvd_modByMonic_sub (c * Y * modInv B.val L) L) (X ^ k)
      have h2 : residueCoeff F (g * B.val * L) (L * ρ * X ^ k) =
          residueCoeff F (g * B.val) (X ^ (a - H) * θ * X ^ k) := by
        rw [mul_comm (g * B.val) L, show L * ρ * X ^ k = L * (ρ * X ^ k) by ring,
          residueCoeff_mul_left hLm hGBm (by omega)]
        refine residueCoeff_eq_of_dvd_sub hGBm ?_
        rw [← sub_mul]
        exact dvd_mul_of_dvd_left (dvd_modByMonic_sub (X ^ (a - H) * θ) (g * B.val)) (X ^ k)
      have h3 : residueCoeff F (g * B.val * L) (((g * B.val * L) /ₘ X ^ h) * X ^ k) =
          (X ^ k : F[X]).coeff (h - 1) := by
        rw [residueCoeff_divByMonic_X_pow hGBLm (by omega) hk, coeff_X_pow]
        by_cases hkeq : k = h - 1
        · simp [hkeq]
        · simp [hkeq, Ne.symm hkeq]
      dsimp only [P]
      rw [sub_mul, add_mul, show residueCoeff F (g * B.val * L) (g * B.val * ξ * X ^ k + L * ρ * X ^ k -
        (g * B.val * L) /ₘ X ^ h * X ^ k) =
          residueCoeff F (g * B.val * L) (g * B.val * ξ * X ^ k) +
          residueCoeff F (g * B.val * L) (L * ρ * X ^ k) -
          residueCoeff F (g * B.val * L) ((g * B.val * L) /ₘ X ^ h * X ^ k) by
        rw [sub_eq_add_neg, residueCoeff_add, residueCoeff_add, residueCoeff_neg, sub_eq_add_neg]]
      rw [h1, h2, h3]; exact hc
    have hP_small : P ∈ V F (a - H + L.natDegree) := by
      have := mem_V_sub_of_residueCoeff_X_pow_eq_zero hGBLm hP_memV (by omega) hP_zero
      rwa [show (g * B.val * L).natDegree - h = a - H + L.natDegree by omega] at this
    -- Extract `K` from `L ∣ B * ξ - cY` and set `K' := K - B * qθ`.
    have hBξ_sub : L ∣ B.val * ξ - cY := by
      have hd1 : L ∣ B.val * (ξ - c * Y * modInv B.val L) := dvd_mul_of_dvd_right (dvd_modByMonic_sub _ L) _
      have hd2 : L ∣ c * Y * (B.val * modInv B.val L - 1) := by
        have hm := modInv_mul_sub_one_dvd hBcop
        rw [mul_comm (modInv B.val L) B.val] at hm
        exact dvd_mul_of_dvd_right hm _
      have hd3 : L ∣ c * Y - cY := by simpa using dvd_neg.mpr (dvd_modByMonic_sub (c * Y) L)
      convert dvd_add (dvd_add hd1 hd2) hd3 using 1; ring
    obtain ⟨K, hKeq⟩ := hBξ_sub
    let K' : F[X] := K - B.val * qθ
    have hK'_dvd : B.val ∣ cY + L * K' := by
      refine ⟨ξ - L * qθ, ?_⟩
      dsimp only [K']
      linear_combination -hKeq
    have hK'_ne : cY + L * K' ≠ 0 := fun hz => hcY_ne (by
      have h1 : L ∣ cY := by
        have : cY = -(L * K') := by linear_combination hz
        rw [this]; exact dvd_neg.mpr (dvd_mul_right L K')
      exact modByMonic_eq_zero_iff_dvd hLm |>.mpr (by
        have h2 : L ∣ c * Y - cY := by simpa using dvd_neg.mpr (dvd_modByMonic_sub (c * Y) L)
        simpa [cY] using dvd_add h2 h1))
    -- Show `K' ∈ Kset`.
    have hK'_mem : K' ∈ Kset := by
      have hP_rew : P = g * cY + L * (g * K' + X ^ (a - H) * θ - g * (B.val /ₘ X ^ h)) -
          (L * (g * (B.val %ₘ X ^ h))) /ₘ X ^ h := by
        -- Wait: write `g * B * L = X^h * (L * g * (B /ₘ X^h)) + L * g * (B %ₘ X^h)`!
        have hBdiv : B.val = B.val %ₘ X ^ h + X ^ h * (B.val /ₘ X ^ h) := (modByMonic_add_div B.val (X ^ h)).symm
        have hdivL : (g * B.val * L) /ₘ X ^ h =
            L * g * (B.val /ₘ X ^ h) + (L * (g * (B.val %ₘ X ^ h))) /ₘ X ^ h := by
          have h1 : g * B.val * L =
              X ^ h * (L * g * (B.val /ₘ X ^ h)) + L * (g * (B.val %ₘ X ^ h)) := by
            conv_lhs => rw [hBdiv]
            ring
          have hXh : (X ^ h : F[X]).Monic := monic_X_pow h
          have huniq := (modByMonic_add_div (L * (g * (B.val %ₘ X ^ h))) (X ^ h)).symm
          have htot : g * B.val * L = (L * (g * (B.val %ₘ X ^ h))) %ₘ X ^ h +
              X ^ h * (L * g * (B.val /ₘ X ^ h) + (L * (g * (B.val %ₘ X ^ h))) /ₘ X ^ h) := by
            calc g * B.val * L = X ^ h * (L * g * (B.val /ₘ X ^ h)) + L * (g * (B.val %ₘ X ^ h)) := h1
              _ = X ^ h * (L * g * (B.val /ₘ X ^ h)) +
                    ((L * (g * (B.val %ₘ X ^ h))) %ₘ X ^ h +
                     X ^ h * ((L * (g * (B.val %ₘ X ^ h))) /ₘ X ^ h)) := by rw [← huniq]
              _ = _ := by ring
          have hlt := degree_modByMonic_lt (L * (g * (B.val %ₘ X ^ h))) hXh
          have hdiv_uniq : ∀ (a b q r : F[X]), b.Monic → a = r + b * q → r.degree < b.degree → a /ₘ b = q :=
            fun a b q r hb heq hr => by
              have hmod : a %ₘ b = r := by
                rw [heq, add_comm, add_modByMonic, (modByMonic_eq_zero_iff_dvd hb).mpr (dvd_mul_right b q),
                  zero_add, (modByMonic_eq_self_iff hb).mpr hr]
              have hsum := modByMonic_add_div a b
              rw [hmod] at hsum
              exact mul_left_cancel₀ hb.ne_zero (by linear_combination hsum + heq)
          exact hdiv_uniq _ _ _ _ hXh htot hlt
        have hρ_eq : ρ = X ^ (a - H) * θ - g * B.val * qθ := by
          have := modByMonic_add_div (X ^ (a - H) * θ) (g * B.val); linear_combination this
        dsimp only [P, K']
        rw [hdivL, hρ_eq]
        linear_combination g * hKeq
      have hrem_deg : ((L * (g * (B.val %ₘ X ^ h))) /ₘ X ^ h).degree < ((s + L.natDegree : ℕ) : WithBot ℕ) := by
        have hXh : (X ^ h : F[X]).Monic := monic_X_pow h
        by_cases hz : (L * (g * (B.val %ₘ X ^ h))) /ₘ X ^ h = 0
        · simp [hz]
        · have hdiv := (modByMonic_add_div (L * (g * (B.val %ₘ X ^ h))) (X ^ h)).symm
          have hnum_lt : (L * (g * (B.val %ₘ X ^ h))).degree < ((L.natDegree + s + h : ℕ) : WithBot ℕ) := by
            by_cases hbr0 : B.val %ₘ X ^ h = 0
            · simp [hbr0]
            · have hbrlt : (B.val %ₘ X ^ h).natDegree < h := by
                have := degree_modByMonic_lt B.val hXh
                rwa [degree_X_pow, degree_eq_natDegree hbr0, Nat.cast_lt] at this
              rw [degree_eq_natDegree (mul_ne_zero hLm.ne_zero (mul_ne_zero hgm.ne_zero hbr0)),
                natDegree_mul hLm.ne_zero (mul_ne_zero hgm.ne_zero hbr0),
                natDegree_mul hgm.ne_zero hbr0, hgd, Nat.cast_lt]; omega
          have hrlt : ((L * (g * (B.val %ₘ X ^ h))) %ₘ X ^ h).degree <
              (X ^ h * ((L * (g * (B.val %ₘ X ^ h))) /ₘ X ^ h)).degree :=
            (degree_modByMonic_lt _ hXh).trans_le (by
              rw [degree_X_pow, degree_eq_natDegree (mul_ne_zero hXh.ne_zero hz),
                natDegree_mul hXh.ne_zero hz, natDegree_X_pow]; exact_mod_cast Nat.le_add_right _ _)
          have hdeg := congrArg natDegree hdiv
          rw [natDegree_add_eq_right_of_degree_lt hrlt, natDegree_mul hXh.ne_zero hz, natDegree_X_pow] at hdeg
          have hnl : (L * (g * (B.val %ₘ X ^ h))).natDegree < L.natDegree + s + h := by
            have hbrne : B.val %ₘ X ^ h ≠ 0 := fun h0 => hz (by rw [h0, mul_zero, mul_zero, zero_divByMonic])
            have hne := mul_ne_zero hLm.ne_zero (mul_ne_zero hgm.ne_zero hbrne)
            rwa [degree_eq_natDegree hne, Nat.cast_lt] at hnum_lt
          rw [degree_eq_natDegree hz, Nat.cast_lt]; omega
      have hgcY_deg : (g * cY).degree < ((s + L.natDegree : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree (mul_ne_zero hgm.ne_zero hcY_ne), natDegree_mul hgm.ne_zero hcY_ne, hgd]
        have hclt : cY.natDegree < L.natDegree := by
          have := degree_modByMonic_lt (c * Y) hLm
          rwa [degree_eq_natDegree hLm.ne_zero, degree_eq_natDegree hcY_ne, Nat.cast_lt] at this
        exact_mod_cast (by omega : s + cY.natDegree < s + L.natDegree)
      have hLmul_deg : (L * (g * (K' - B.val /ₘ X ^ h + Qθ) + Rθ)).degree <
          ((max (a - H) s + L.natDegree : ℕ) : WithBot ℕ) := by
        have hEq : L * (g * (K' - B.val /ₘ X ^ h + Qθ) + Rθ) =
            P - g * cY + (L * (g * (B.val %ₘ X ^ h))) /ₘ X ^ h := by
          have hθ : X ^ (a - H) * θ = Rθ + g * Qθ := (modByMonic_add_div (X ^ (a - H) * θ) g).symm
          rw [hP_rew]; rw [hθ]; ring
        rw [hEq]
        refine (degree_add_le _ _).trans_lt (max_lt ((degree_sub_le _ _).trans_lt (max_lt ?_ ?_)) ?_)
        · exact (Polynomial.mem_degreeLT.mp hP_small).trans_le (by exact_mod_cast (by omega : a - H + L.natDegree ≤ max (a - H) s + L.natDegree))
        · exact hgcY_deg.trans_le (by exact_mod_cast (by omega : s + L.natDegree ≤ max (a - H) s + L.natDegree))
        · exact hrem_deg.trans_le (by exact_mod_cast (by omega : s + L.natDegree ≤ max (a - H) s + L.natDegree))
      have hW_deg : (g * (K' - B.val /ₘ X ^ h + Qθ) + Rθ).degree < ((max (a - H) s : ℕ) : WithBot ℕ) := by
        by_cases hW0 : g * (K' - B.val /ₘ X ^ h + Qθ) + Rθ = 0
        · simp [hW0]
        · rw [degree_eq_natDegree (mul_ne_zero hLm.ne_zero hW0), natDegree_mul hLm.ne_zero hW0, Nat.cast_lt] at hLmul_deg
          rw [degree_eq_natDegree hW0, Nat.cast_lt]; omega
      have hRθ_deg : Rθ.degree < ((max (a - H) s : ℕ) : WithBot ℕ) :=
        (degree_modByMonic_lt _ hgm).trans_le (by rw [degree_eq_natDegree hgm.ne_zero, hgd]; exact_mod_cast le_max_right _ _)
      have hdiff_deg : (g * (K' - B.val /ₘ X ^ h + Qθ)).degree < ((max (a - H) s : ℕ) : WithBot ℕ) := by
        rw [show g * (K' - B.val /ₘ X ^ h + Qθ) = (g * (K' - B.val /ₘ X ^ h + Qθ) + Rθ) - Rθ by ring]
        exact (degree_sub_le _ _).trans_lt (max_lt hW_deg hRθ_deg)
      dsimp only [Kset]
      by_cases hs_lt : s < a - H
      · rw [ite_eq_left hs_lt]
        have hmax : max (a - H) s = a - H := max_eq_left hs_lt.le
        rw [hmax] at hdiff_deg
        have hqB : B.val /ₘ X ^ h ∈ M F (a - H - s) := by
          have hXh : (X ^ h : F[X]).Monic := monic_X_pow h
          have hrem : (B.val %ₘ X ^ h).degree < B.val.degree :=
            (degree_modByMonic_lt B.val hXh).trans_le (by
              rw [degree_X_pow, degree_eq_natDegree B.2.1.ne_zero, B.2.2]; exact_mod_cast (by omega))
          have hdiv := (modByMonic_add_div B.val (X ^ h)).symm
          have hmulm : (X ^ h * (B.val /ₘ X ^ h)).Monic := by
            rw [show X ^ h * (B.val /ₘ X ^ h) = B.val - B.val %ₘ X ^ h by linear_combination -hdiv]
            exact B.2.1.sub_of_left hrem
          have hqm := hXh.of_mul_monic_left hmulm
          refine ⟨hqm, ?_⟩
          have hrlt : (B.val %ₘ X ^ h).degree < (X ^ h * (B.val /ₘ X ^ h)).degree :=
            (degree_modByMonic_lt B.val hXh).trans_le (by
              rw [degree_X_pow, degree_eq_natDegree hmulm.ne_zero, natDegree_mul hXh.ne_zero hqm.ne_zero,
                natDegree_X_pow]; exact_mod_cast Nat.le_add_right _ _)
          have hdeg := congrArg natDegree hdiv
          rw [natDegree_add_eq_right_of_degree_lt hrlt, natDegree_mul hXh.ne_zero hqm.ne_zero,
            natDegree_X_pow, B.2.2] at hdeg
          omega
        have hδ_lt : (K' - B.val /ₘ X ^ h + Qθ).degree < ((a - H - s : ℕ) : WithBot ℕ) := by
          by_cases hz : K' - B.val /ₘ X ^ h + Qθ = 0
          · simp [hz]
          · rw [degree_eq_natDegree (mul_ne_zero hgm.ne_zero hz), natDegree_mul hgm.ne_zero hz, hgd, Nat.cast_lt] at hdiff_deg
            rw [degree_eq_natDegree hz, Nat.cast_lt]; omega
        have hKq_M : K' + Qθ ∈ M F (a - H - s) := by
          rw [mem_M_iff_sub_X_pow_mem_V]
          rw [show K' + Qθ - X ^ (a - H - s) = (K' - B.val /ₘ X ^ h + Qθ) + (B.val /ₘ X ^ h - X ^ (a - H - s)) by ring]
          exact (V F (a - H - s)).add_mem (Polynomial.mem_degreeLT.mpr hδ_lt)
            ((mem_M_iff_sub_X_pow_mem_V _).mp hqB)
        exact Finset.mem_image.mpr ⟨⟨K' + Qθ, hKq_M⟩, Finset.mem_univ _, by ring⟩
      · rw [ite_eq_right hs_lt, Finset.mem_singleton]
        have hmax : max (a - H) s = s := max_eq_right (Nat.le_of_not_lt hs_lt)
        rw [hmax] at hdiff_deg
        have hzero : K' - B.val /ₘ X ^ h + Qθ = 0 := by
          by_contra hne
          rw [degree_eq_natDegree (mul_ne_zero hgm.ne_zero hne), natDegree_mul hgm.ne_zero hne, hgd, Nat.cast_lt] at hdiff_deg
          omega
        have hqval : B.val /ₘ X ^ h = if s = a - H then (1 : F[X]) else 0 := by
          have hXh : (X ^ h : F[X]).Monic := monic_X_pow h
          by_cases hseq : s = a - H
          · rw [ite_eq_left hseq]
            have hbh : b = h := by omega
            have hsub : B.val - X ^ h ∈ V F h := by
              rw [← hbh]; exact (mem_M_iff_sub_X_pow_mem_V _).mp B.2
            have htot : B.val = (B.val - X ^ h) + X ^ h * 1 := by ring
            have hlt : (B.val - X ^ h).degree < (X ^ h : F[X]).degree := by
              rw [degree_X_pow]; exact Polynomial.mem_degreeLT.mp hsub
            have hmod : B.val %ₘ X ^ h = B.val - X ^ h := by
              have hstep : (X ^ h * 1 + (B.val - X ^ h)) %ₘ X ^ h = B.val - X ^ h := by
                rw [add_modByMonic, (modByMonic_eq_zero_iff_dvd hXh).mpr (dvd_mul_right _ _),
                  zero_add, (modByMonic_eq_self_iff hXh).mpr hlt]
              have heqB : B.val = X ^ h * 1 + (B.val - X ^ h) := by ring
              calc B.val %ₘ X ^ h = (X ^ h * 1 + (B.val - X ^ h)) %ₘ X ^ h := congrArg (· %ₘ X ^ h) heqB
                _ = B.val - X ^ h := hstep
            have hsum := modByMonic_add_div B.val (X ^ h)
            rw [hmod] at hsum
            exact mul_left_cancel₀ hXh.ne_zero (by linear_combination hsum - htot)
          · rw [ite_eq_right hseq]
            have hbh : b < h := by omega
            have hlt : B.val.degree < (X ^ h : F[X]).degree := by
              rw [degree_X_pow, degree_eq_natDegree B.2.1.ne_zero, B.2.2]; exact_mod_cast hbh
            exact (divByMonic_eq_zero_iff hXh).mpr hlt
        linear_combination hzero + hqval
    refine Finset.mem_biUnion.mpr ⟨K', hK'_mem, ?_⟩
    exact (mem_monicDivisors_iff hK'_ne).mpr ⟨B.2.1, hK'_dvd⟩
  -- Bound `deg (cY + L * K)` for every `K ∈ Kset`.
  have hK_div_le : ∀ K ∈ Kset, ((monicDivisors (cY + L * K)).card : ℝ) ≤
      Cdiv * q ^ (ε₁ * ((L.natDegree + (a - H) + θ.natDegree + 1 : ℕ) : ℝ)) := by
    intro K hK
    by_cases hz : cY + L * K = 0
    · rw [hz]
      have h0 : (monicDivisors (0 : F[X])).card = 0 := by simp [monicDivisors]
      rw [h0, Nat.cast_zero]; positivity
    · refine (hdiv (cY + L * K) hz).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hq1 (mul_le_mul_of_nonneg_left ?_ hε₁)) hCdiv)
      have hQθ_le : Qθ.natDegree ≤ a - H + θ.natDegree := by
        by_cases hq0 : Qθ = 0
        · simp [hq0]
        · have hdivQ := (modByMonic_add_div (X ^ (a - H) * θ) g).symm
          have hrlt : Rθ.degree < (g * Qθ).degree :=
            (degree_modByMonic_lt _ hgm).trans_le (by
              rw [degree_eq_natDegree hgm.ne_zero, degree_eq_natDegree (mul_ne_zero hgm.ne_zero hq0),
                natDegree_mul hgm.ne_zero hq0]; exact_mod_cast Nat.le_add_right _ _)
          have hdeg := congrArg natDegree hdivQ
          rw [natDegree_add_eq_right_of_degree_lt hrlt, natDegree_mul hgm.ne_zero hq0] at hdeg
          have hθ_ne : θ ≠ 0 := fun h0 => hq0 (by simp [Qθ, h0])
          rw [natDegree_mul (monic_X_pow _).ne_zero hθ_ne, natDegree_X_pow] at hdeg
          omega
      have hK_deg : K.natDegree ≤ a - H + θ.natDegree + 1 := by
        dsimp only [Kset] at hK
        by_cases hs_lt : s < a - H
        · rw [ite_eq_left hs_lt] at hK
          obtain ⟨M0, _, rfl⟩ := Finset.mem_image.mp hK
          exact (natDegree_sub_le _ _).trans (max_le (by rw [M0.2.2]; omega) (by omega))
        · rw [ite_eq_right hs_lt, Finset.mem_singleton] at hK
          subst hK
          refine (natDegree_sub_le _ _).trans (max_le ?_ (by omega))
          split_ifs <;> simp
      have hcY_deg : cY.natDegree < L.natDegree := by
        have := degree_modByMonic_lt (c * Y) hLm
        rwa [degree_eq_natDegree hLm.ne_zero, degree_eq_natDegree hcY_ne, Nat.cast_lt] at this
      have htot_deg : (cY + L * K).natDegree ≤ L.natDegree + (a - H) + θ.natDegree + 1 := by
        refine (natDegree_add_le _ _).trans (max_le (by omega) ?_)
        by_cases hK0 : K = 0
        · simp [hK0]
        · rw [natDegree_mul hLm.ne_zero hK0]; omega
      exact_mod_cast htot_deg
  have hGood_card : (GoodB.card : ℝ) ≤
      Cdiv * q ^ (ε₁ * ((L.natDegree + (a - H) + θ.natDegree + 1 : ℕ) : ℝ)) *
        q ^ (a - H - min s (a - H)) := by
    have hinj : (GoodB.image Subtype.val).card = GoodB.card :=
      Finset.card_image_of_injective GoodB Subtype.val_injective
    have hnat : GoodB.card ≤ ∑ K ∈ Kset, (monicDivisors (cY + L * K)).card := by
      rw [← hinj]
      exact (Finset.card_le_card hGood_sub).trans Finset.card_biUnion_le
    calc
      (GoodB.card : ℝ) ≤ ∑ K ∈ Kset, ((monicDivisors (cY + L * K)).card : ℝ) := by
        simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ).mpr hnat)
      _ ≤ ∑ _K ∈ Kset, Cdiv * q ^ (ε₁ * ((L.natDegree + (a - H) + θ.natDegree + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hK_div_le
      _ = (Kset.card : ℝ) * (Cdiv * q ^ (ε₁ * ((L.natDegree + (a - H) + θ.natDegree + 1 : ℕ) : ℝ))) := by
        simp
      _ ≤ q ^ (a - H - min s (a - H)) *
            (Cdiv * q ^ (ε₁ * ((L.natDegree + (a - H) + θ.natDegree + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right hKset_card (by positivity)
      _ = _ := by ring
  have hpow_comb : q ^ (a - H - min s (a - H)) * q ^ h = q ^ (a - u - min s (a - H)) := by
    rw [← pow_add]; congr 1; omega
  calc
    ‖(∑ B ∈ S_B, β B * ∑ r : V F h, _) - (∑ B ∈ S_B, β B)‖
      ≤ ‖∑ B ∈ S_B, β B * ∑ r : V F h, _‖ + ‖∑ B ∈ S_B, β B‖ := norm_sub_le _ _
    _ ≤ Bmax * (GoodB.card : ℝ) * q ^ h + Bmax * q ^ (a - u - min s (a - H)) := add_le_add hfull_eq h0_bound
    _ ≤ Bmax * (Cdiv * q ^ (ε₁ * ((L.natDegree + (a - H) + θ.natDegree + 1 : ℕ) : ℝ)) *
          q ^ (a - H - min s (a - H))) * q ^ h + Bmax * q ^ (a - u - min s (a - H)) := add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGood_card hBmax) (by positivity)) le_rfl
    _ = Bmax * (Cdiv * q ^ (ε₁ * ((L.natDegree + (a - H) + θ.natDegree + 1 : ℕ) : ℝ))) *
          (q ^ (a - H - min s (a - H)) * q ^ h) + Bmax * q ^ (a - u - min s (a - H)) := by ring
    _ = Bmax * (1 + Cdiv * q ^ (ε₁ * ((L.natDegree + (a - H) + θ.natDegree + 1 : ℕ) : ℝ))) *
          q ^ (a - u - min s (a - H)) := by rw [hpow_comb]; ring

/-- **Unconditional Row `L²` Bound (`main.tex` line 608)**:
For monic `g, L` (`c ≠ 0`), `L_ν = L / gcd(L, c)` of degree `ℓ_ν = deg L - deg gcd(L, c)`,
`ψ ≠ 1`, and `∀ B, ‖β B‖ ≤ Bmax`:
`q^{-deg L} * ∑_{Y ∈ V F (deg L)} ‖rowZ Y‖² ≤ 2 * Bmax² * (b + 1) * τ(L_ν) * q^(2(b+h) - min ℓ_ν (b+h))`. -/
theorem rowZ_l2_bound [Fintype F] {b h a H : ℕ}
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (g : F[X]) {L c : F[X]} (hLm : L.Monic) (θ : F[X])
    (β : M F b → ℂ) {Bmax : ℝ} (hBmax : 0 ≤ Bmax) (hβ : ∀ B, ‖β B‖ ≤ Bmax) :
    let ℓν : ℕ := L.natDegree - (EuclideanDomain.gcd L c).natDegree
    let Lν : F[X] := normalize (L / EuclideanDomain.gcd L c)
    ((Fintype.card F : ℝ) ^ L.natDegree)⁻¹ *
        ∑ Y : V F L.natDegree, ‖rowZ (b := b) (h := h) ψ g L c θ a H β Y.val‖ ^ 2 ≤
      2 * Bmax ^ 2 * ((b : ℝ) + 1) * ((monicDivisors Lν).card : ℝ) *
        (Fintype.card F : ℝ) ^ (2 * (b + h) - min ℓν (b + h)) := by
  dsimp only
  let q : ℝ := Fintype.card F
  have hq0 : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  let G := EuclideanDomain.gcd L c
  have hGne : G ≠ 0 := fun hz => hLm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left L c))
  let Lν : F[X] := normalize (L / G)
  have hLνm : Lν.Monic := Polynomial.monic_normalize (fun hz => hLm.ne_zero (by
    have := EuclideanDomain.mul_div_cancel' hGne (EuclideanDomain.gcd_dvd_left L c)
    rw [hz, mul_zero] at this; exact this.symm))
  have hLνd : Lν.natDegree = L.natDegree - G.natDegree := by
    rw [(nf_and_deg_normalize (fun hz => hLm.ne_zero (by
      have := EuclideanDomain.mul_div_cancel' hGne (EuclideanDomain.gcd_dvd_left L c)
      rw [hz, mul_zero] at this; exact this.symm))).2]
    have hmul := EuclideanDomain.mul_div_cancel' hGne (EuclideanDomain.gcd_dvd_left L c)
    have hqne : L / G ≠ 0 := fun hz => hLm.ne_zero (by rw [hz, mul_zero] at hmul; exact hmul.symm)
    have hdeg := congrArg natDegree hmul
    rw [natDegree_mul hGne hqne] at hdeg; omega
  set ℓν : ℕ := L.natDegree - G.natDegree
  -- Expand `∑_{Y ∈ V F (deg L)} ‖rowZ Y‖²` via orthogonality.
  let S := ((Finset.univ : Finset (M F b)).filter (fun B => IsCoprime B.val L)) ×ˢ
    ((Finset.univ : Finset (V F h)).filter (fun r => r.val ≠ 0))
  let γ (p : M F b × V F h) : ℂ :=
    β p.1 * ψ (-(p.2.val.coeff (h - 1))) * residueChar F ψ (g * p.1.val) (X ^ (a - H) * θ * p.2.val)
  have hγ_le : ∀ p : M F b × V F h, ‖γ p‖ ≤ Bmax := fun p => by
    have hna : ∀ x : F, ‖ψ x‖ = 1 := fun x => by
      have h0 : Fintype.card F • x = 0 := by
        have hpow : (Multiplicative.ofAdd x) ^ Fintype.card (Multiplicative F) = 1 := pow_card_eq_one
        have hcard : Fintype.card (Multiplicative F) = Fintype.card F :=
          Fintype.card_congr Multiplicative.toAdd
        rw [hcard, ← ofAdd_nsmul] at hpow
        exact Multiplicative.ofAdd.injective hpow
      have hpow : (ψ x) ^ Fintype.card F = 1 := by
        rw [← AddChar.map_nsmul_eq_pow, h0, AddChar.map_zero_eq_one]
      exact Complex.norm_eq_one_of_pow_eq_one hpow (Fintype.card_ne_zero (α := F))
    dsimp only [γ]
    rw [norm_mul, norm_mul, hna _, residueChar, hna _, mul_one, mul_one]
    exact hβ p.1
  have hrow_rew : ∀ Y : F[X],
      rowZ (b := b) (h := h) ψ g L c θ a H β Y =
        ∑ p ∈ S, γ p * residueChar F ψ L (Y * (c * p.2.val * modInv p.1.val L)) := fun Y => by
    unfold rowZ
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [γ]
    have hEq : Y * (c * r.val * modInv B.val L) = c * Y * r.val * modInv B.val L := by ring
    rw [hEq]; ring
  have hEq_C : ((∑ Y : V F L.natDegree, ‖rowZ (b := b) (h := h) ψ g L c θ a H β Y.val‖ ^ 2 : ℝ) : ℂ) =
      (Fintype.card F : ℂ) ^ L.natDegree *
        ∑ p₁ ∈ S, ∑ p₂ ∈ S,
          if Lν ∣ p₁.2.val * p₂.1.val - p₂.2.val * p₁.1.val then γ p₁ * conj (γ p₂) else 0 := by
    have hnorm2 : ∀ Y : V F L.natDegree,
        ((‖rowZ (b := b) (h := h) ψ g L c θ a H β Y.val‖ ^ 2 : ℝ) : ℂ) =
          ∑ p₁ ∈ S, ∑ p₂ ∈ S, γ p₁ * conj (γ p₂) *
            residueChar F ψ L (Y.val * (c * (p₁.2.val * modInv p₁.1.val L - p₂.2.val * modInv p₂.1.val L))) := fun Y => by
      have h2 : ((‖rowZ (b := b) (h := h) ψ g L c θ a H β Y.val‖ ^ 2 : ℝ) : ℂ) =
          rowZ (b := b) (h := h) ψ g L c θ a H β Y.val *
            conj (rowZ (b := b) (h := h) ψ g L c θ a H β Y.val) := by
        rw [Complex.mul_conj']; push_cast; rfl
      rw [h2, hrow_rew Y.val, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
      rw [map_mul, conj_residueChar]
      have hadd : residueChar F ψ L (Y.val * (c * p₁.2.val * modInv p₁.1.val L)) *
          residueChar F ψ L (-(Y.val * (c * p₂.2.val * modInv p₂.1.val L))) =
          residueChar F ψ L (Y.val * (c * (p₁.2.val * modInv p₁.1.val L - p₂.2.val * modInv p₂.1.val L))) := by
        rw [← residueChar_add]; congr 1; ring
      calc _ = γ p₁ * conj (γ p₂) * (residueChar F ψ L (Y.val * (c * p₁.2.val * modInv p₁.1.val L)) *
              residueChar F ψ L (-(Y.val * (c * p₂.2.val * modInv p₂.1.val L)))) := by ring
        _ = _ := by rw [hadd]
    rw [Complex.ofReal_sum]
    simp_rw [hnorm2]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
    rw [← Finset.mul_sum, sum_V_residueChar_eq_ite ψ hψ ⟨hLm, rfl⟩]
    have hcop1 : IsCoprime p₁.1.val L := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
    have hcop2 : IsCoprime p₂.1.val L := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2
    have hdvd_iff : L ∣ c * (p₁.2.val * modInv p₁.1.val L - p₂.2.val * modInv p₂.1.val L) ↔
        Lν ∣ p₁.2.val * p₂.1.val - p₂.2.val * p₁.1.val := by
      have h1 : L ∣ c * (p₁.2.val * modInv p₁.1.val L - p₂.2.val * modInv p₂.1.val L) ↔
          L ∣ c * (p₁.2.val * p₂.1.val - p₂.2.val * p₁.1.val) := by
        have hm1 : L ∣ p₁.1.val * modInv p₁.1.val L - 1 := by
          simpa only [mul_comm] using modInv_mul_sub_one_dvd hcop1
        have hm2 : L ∣ p₂.1.val * modInv p₂.1.val L - 1 := by
          simpa only [mul_comm] using modInv_mul_sub_one_dvd hcop2
        have hrel : L ∣ (p₁.1.val * p₂.1.val) * (p₁.2.val * modInv p₁.1.val L - p₂.2.val * modInv p₂.1.val L) -
            (p₁.2.val * p₂.1.val - p₂.2.val * p₁.1.val) := by
          convert dvd_sub (dvd_mul_of_dvd_right hm1 (p₁.2.val * p₂.1.val))
            (dvd_mul_of_dvd_right hm2 (p₂.2.val * p₁.1.val)) using 1; ring
        have hcrel : L ∣ (p₁.1.val * p₂.1.val) * (c * (p₁.2.val * modInv p₁.1.val L - p₂.2.val * modInv p₂.1.val L)) -
            c * (p₁.2.val * p₂.1.val - p₂.2.val * p₁.1.val) := by
          convert dvd_mul_of_dvd_right hrel c using 1; ring
        constructor
        · intro hd
          convert dvd_sub (dvd_mul_of_dvd_right hd (p₁.1.val * p₂.1.val)) hcrel using 1; ring
        · intro hd
          have hmul : L ∣ (p₁.1.val * p₂.1.val) * (c * (p₁.2.val * modInv p₁.1.val L - p₂.2.val * modInv p₂.1.val L)) := by
            convert dvd_add hd hcrel using 1; ring
          exact (hcop1.mul_left hcop2).symm.dvd_of_dvd_mul_left hmul
      rw [h1]
      have hLG := EuclideanDomain.mul_div_cancel' hGne (EuclideanDomain.gcd_dvd_left L c)
      have hcG := EuclideanDomain.mul_div_cancel' hGne (EuclideanDomain.gcd_dvd_right L c)
      have hcop_red : IsCoprime (L / G) (c / G) := by
        by_contra hnot
        have hLqne : L / G ≠ 0 := fun hz => hLm.ne_zero (by rw [hz, mul_zero] at hLG; exact hLG.symm)
        obtain ⟨p, hpi, hpL, hpc⟩ := exists_irred_dvd_of_not_coprime hnot hLqne
        have hpG : G * p ∣ G := EuclideanDomain.dvd_gcd
          (hLG ▸ mul_dvd_mul_left G hpL) (hcG ▸ mul_dvd_mul_left G hpc)
        have hpu : IsUnit p := isUnit_of_dvd_one (by
          obtain ⟨t, ht⟩ := hpG
          have : p * t = 1 := mul_left_cancel₀ hGne (by linear_combination -ht)
          exact ⟨t, this.symm⟩)
        exact hpi.not_isUnit hpu
      have h2 : L ∣ c * (p₁.2.val * p₂.1.val - p₂.2.val * p₁.1.val) ↔
          L / G ∣ p₁.2.val * p₂.1.val - p₂.2.val * p₁.1.val := by
        conv_lhs => rw [← hLG, ← hcG]
        rw [mul_assoc, mul_dvd_mul_iff_left hGne]
        exact ⟨fun hd => hcop_red.dvd_of_dvd_mul_left hd, fun hd => dvd_mul_of_dvd_right hd _⟩
      rw [h2]
      exact (normalize_associated (L / G)).dvd_iff_dvd_left.symm
    by_cases hd : Lν ∣ p₁.2.val * p₂.1.val - p₂.2.val * p₁.1.val
    · rw [ite_eq_left (hdvd_iff.mpr hd), ite_eq_left hd]; ring
    · rw [ite_eq_right (mt hdvd_iff.mp hd), ite_eq_right hd, mul_zero, mul_zero]
  -- Cancel `q^deg L` and bound the pair count `C_pair`.
  let PairSet := (S ×ˢ S).filter fun x => Lν ∣ x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val
  have hLHS_le : ((Fintype.card F : ℝ) ^ L.natDegree)⁻¹ *
      ∑ Y : V F L.natDegree, ‖rowZ (b := b) (h := h) ψ g L c θ a H β Y.val‖ ^ 2 ≤
        Bmax ^ 2 * (PairSet.card : ℝ) := by
    have hqL_pos : 0 < q ^ L.natDegree := pow_pos hq0 _
    have hsum_nn : 0 ≤ ∑ Y : V F L.natDegree, ‖rowZ (b := b) (h := h) ψ g L c θ a H β Y.val‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hbound : ∑ Y : V F L.natDegree, ‖rowZ (b := b) (h := h) ψ g L c θ a H β Y.val‖ ^ 2 ≤
        q ^ L.natDegree * (Bmax ^ 2 * (PairSet.card : ℝ)) := by
      have h1 : (∑ Y : V F L.natDegree, ‖rowZ (b := b) (h := h) ψ g L c θ a H β Y.val‖ ^ 2) =
          ‖((∑ Y : V F L.natDegree, ‖rowZ (b := b) (h := h) ψ g L c θ a H β Y.val‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hsum_nn]
      rw [h1, hEq_C, norm_mul, norm_pow, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ hqL_pos.le
      have hflat : (∑ p₁ ∈ S, ∑ p₂ ∈ S,
          if Lν ∣ p₁.2.val * p₂.1.val - p₂.2.val * p₁.1.val then γ p₁ * conj (γ p₂) else 0) =
          ∑ x ∈ PairSet, γ x.1 * conj (γ x.2) := by
        rw [← Finset.sum_product', Finset.sum_filter]
      rw [hflat]
      calc
        ‖∑ x ∈ PairSet, γ x.1 * conj (γ x.2)‖
          ≤ ∑ x ∈ PairSet, ‖γ x.1 * conj (γ x.2)‖ := norm_sum_le _ _
        _ ≤ ∑ _x ∈ PairSet, Bmax ^ 2 := Finset.sum_le_sum fun x _ => by
            rw [norm_mul, Complex.norm_conj]
            calc ‖γ x.1‖ * ‖γ x.2‖ ≤ Bmax * Bmax := mul_le_mul (hγ_le _) (hγ_le _) (norm_nonneg _) hBmax
              _ = Bmax ^ 2 := by ring
        _ = Bmax ^ 2 * (PairSet.card : ℝ) := by simp; ring
    have := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hqL_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hqL_pos.ne', one_mul] at this
  -- Split `PairSet` into diagonal (`r₁ B₂ = r₂ B₁`) and off-diagonal (`r₁ B₂ ≠ r₂ B₁`).
  let Diag := PairSet.filter fun x => x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val = 0
  let Off := PairSet.filter fun x => x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val ≠ 0
  have hsplit : PairSet.card ≤ Diag.card + Off.card := by
    have := Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not PairSet PairSet
      (fun x => x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val = 0))
    rw [Finset.filter_union_filter_not_eq] at this; exact this.le
  -- Bound `Diag.card ≤ (b + 1) * q^(b + h)`.
  have hDiag : Diag.card ≤ (b + 1) * (Fintype.card F) ^ (b + h) := by
    let Fiber (e : ℕ) := Diag.filter fun x => (EuclideanDomain.gcd x.1.1.val x.1.2.val).natDegree = e
    have hpart : Diag.card ≤ ∑ e ∈ range (b + 1), (Fiber e).card := by
      rw [← Finset.card_biUnion (fun e₁ _ e₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      refine Finset.card_le_card fun x hx => Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr ?_,
        Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
      have hdvd := EuclideanDomain.gcd_dvd_left x.1.1.val x.1.2.val
      have := natDegree_le_of_dvd hdvd x.1.1.2.1.ne_zero
      rw [x.1.1.2.2] at this; omega
    have hF_le : ∀ e ∈ range (b + 1), (Fiber e).card ≤ (Fintype.card F) ^ (b + h) := fun e he => by
      have heb : e ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
      by_cases heh : e < h
      · -- Map `x ↦ (d, B₀, r₀, d')` where `B₁ = d B₀`, `r₁ = d r₀`, `B₂ = d' B₀` (`r₂ = d' r₀` forced!).
        let φ (x : (M F b × V F h) × (M F b × V F h)) :
            M F e × M F (b - e) × V F (h - e) × M F e :=
          let d := normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val)
          if h1 : d.natDegree = e ∧ d ∣ x.1.1.val ∧ d ∣ x.1.2.val ∧
              (x.1.1.val / d).natDegree = b - e ∧ (x.1.1.val / d).Monic ∧
              x.1.2.val / d ∈ V F (h - e) ∧
              x.2.1.val / (x.1.1.val / d) ∈ M F e then
            (⟨d, Polynomial.monic_normalize (fun hz => x.1.1.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))), h1.1⟩,
             ⟨x.1.1.val / d, h1.2.2.2.2.1, h1.2.2.2.1⟩,
             ⟨x.1.2.val / d, h1.2.2.2.2.2.1⟩,
             ⟨x.2.1.val / (x.1.1.val / d), h1.2.2.2.2.2.2⟩)
          else
            (⟨X ^ e, monic_X_pow e, natDegree_X_pow e⟩,
             ⟨X ^ (b - e), monic_X_pow _, natDegree_X_pow _⟩, 0,
             ⟨X ^ e, monic_X_pow e, natDegree_X_pow e⟩)
        have hok : ∀ x ∈ Fiber e,
            let d := normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val)
            d.natDegree = e ∧ d ∣ x.1.1.val ∧ d ∣ x.1.2.val ∧
            (x.1.1.val / d).natDegree = b - e ∧ (x.1.1.val / d).Monic ∧
            x.1.2.val / d ∈ V F (h - e) ∧
            x.2.1.val / (x.1.1.val / d) ∈ M F e ∧
            (x.1.1.val / d) ∣ x.2.1.val := fun x hx => by
          obtain ⟨hxd, hxe⟩ := Finset.mem_filter.mp hx
          have hr1ne : x.1.2.val ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hxd).1).1).1).2).2
          have hgeq : x.1.2.val * x.2.1.val = x.2.2.val * x.1.1.val := sub_eq_zero.mp (Finset.mem_filter.mp hxd).2
          let g0 := EuclideanDomain.gcd x.1.1.val x.1.2.val
          have hg0ne : g0 ≠ 0 := fun hz => x.1.1.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
          let d := normalize g0
          have hdm : d.Monic := Polynomial.monic_normalize hg0ne
          have hdd : d.natDegree = e := (nf_and_deg_normalize hg0ne).2.trans hxe
          have hdB1 : d ∣ x.1.1.val := (normalize_associated g0).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
          have hdr1 : d ∣ x.1.2.val := (normalize_associated g0).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
          have hB1m := EuclideanDomain.mul_div_cancel' hdm.ne_zero hdB1
          have hr1m := EuclideanDomain.mul_div_cancel' hdm.ne_zero hdr1
          have hB0m : (x.1.1.val / d).Monic := hdm.of_mul_monic_left (hB1m.symm ▸ x.1.1.2.1)
          have hB0d : (x.1.1.val / d).natDegree = b - e := by
            have := congrArg natDegree hB1m; rw [hdm.natDegree_mul hB0m, hdd, x.1.1.2.2] at this; omega
          have hr0ne : x.1.2.val / d ≠ 0 := fun hz => hr1ne (by rw [hz, mul_zero] at hr1m; exact hr1m.symm)
          have hr0V : x.1.2.val / d ∈ V F (h - e) := Polynomial.mem_degreeLT.mpr (by
            have hr1lt : x.1.2.val.natDegree < h := by
              have := Polynomial.mem_degreeLT.mp x.1.2.2; rwa [degree_eq_natDegree hr1ne, Nat.cast_lt] at this
            have := congrArg natDegree hr1m; rw [natDegree_mul hdm.ne_zero hr0ne, hdd] at this
            rw [degree_eq_natDegree hr0ne, Nat.cast_lt]; omega)
          have hcop : IsCoprime (x.1.1.val / d) (x.1.2.val / d) := by
            by_contra hnot
            obtain ⟨p, hpi, hpB, hpr⟩ := exists_irred_dvd_of_not_coprime hnot hB0m.ne_zero
            have hpG : d * p ∣ g0 := EuclideanDomain.dvd_gcd
              (hB1m ▸ mul_dvd_mul_left d hpB) (hr1m ▸ mul_dvd_mul_left d hpr)
            have hpG' : d * p ∣ d := hpG.trans (normalize_associated g0).symm.dvd
            obtain ⟨t, ht⟩ := hpG'
            exact hpi.not_isUnit (isUnit_of_dvd_one ⟨t, (mul_left_cancel₀ hdm.ne_zero (by linear_combination -ht)).symm⟩)
          have hB0_dvd : x.1.1.val / d ∣ x.2.1.val := by
            have hmul : (x.1.1.val / d) ∣ (x.1.2.val / d) * x.2.1.val := by
              refine ⟨x.2.2.val, mul_left_cancel₀ hdm.ne_zero ?_⟩
              calc d * ((x.1.2.val / d) * x.2.1.val) = x.1.2.val * x.2.1.val := by rw [← mul_assoc, hr1m]
                _ = x.2.2.val * x.1.1.val := hgeq
                _ = x.2.2.val * (d * (x.1.1.val / d)) := by rw [hB1m]
                _ = d * ((x.1.1.val / d) * x.2.2.val) := by ring
            exact hcop.dvd_of_dvd_mul_left hmul
          have hd'mul := EuclideanDomain.mul_div_cancel' hB0m.ne_zero hB0_dvd
          have hd'm : (x.2.1.val / (x.1.1.val / d)).Monic := hB0m.of_mul_monic_left (hd'mul.symm ▸ x.2.1.2.1)
          have hd'd : (x.2.1.val / (x.1.1.val / d)).natDegree = e := by
            have := congrArg natDegree hd'mul; rw [hB0m.natDegree_mul hd'm, hB0d, x.2.1.2.2] at this; omega
          exact ⟨hdd, hdB1, hdr1, hB0d, hB0m, hr0V, ⟨hd'm, hd'd⟩, hB0_dvd⟩
        have hinj : Set.InjOn φ (Fiber e : Set _) := fun x₁ hx₁ x₂ hx₂ hEq => by
          have o₁ := hok x₁ hx₁; have o₂ := hok x₂ hx₂
          dsimp only [φ] at hEq
          rw [dite_eq_left ⟨o₁.1, o₁.2.1, o₁.2.2.1, o₁.2.2.2.1, o₁.2.2.2.2.1, o₁.2.2.2.2.2.1, o₁.2.2.2.2.2.2.1⟩,
              dite_eq_left ⟨o₂.1, o₂.2.1, o₂.2.2.1, o₂.2.2.2.1, o₂.2.2.2.2.1, o₂.2.2.2.2.2.1, o₂.2.2.2.2.2.2.1⟩] at hEq
          have hdEq : normalize (EuclideanDomain.gcd x₁.1.1.val x₁.1.2.val) =
              normalize (EuclideanDomain.gcd x₂.1.1.val x₂.1.2.val) := congrArg (fun t => t.1.val) hEq
          have hB0Eq : x₁.1.1.val / normalize (EuclideanDomain.gcd x₁.1.1.val x₁.1.2.val) =
              x₂.1.1.val / normalize (EuclideanDomain.gcd x₂.1.1.val x₂.1.2.val) := congrArg (fun t => t.2.1.val) hEq
          have hr0Eq : x₁.1.2.val / normalize (EuclideanDomain.gcd x₁.1.1.val x₁.1.2.val) =
              x₂.1.2.val / normalize (EuclideanDomain.gcd x₂.1.1.val x₂.1.2.val) := congrArg (fun t => t.2.2.1.val) hEq
          have hd'Eq : x₁.2.1.val / (x₁.1.1.val / normalize (EuclideanDomain.gcd x₁.1.1.val x₁.1.2.val)) =
              x₂.2.1.val / (x₂.1.1.val / normalize (EuclideanDomain.gcd x₂.1.1.val x₂.1.2.val)) := congrArg (fun t => t.2.2.2.val) hEq
          have hB1 : x₁.1.1.val = x₂.1.1.val := by
            have e1 := EuclideanDomain.mul_div_cancel' (Polynomial.monic_normalize (fun hz => x₁.1.1.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _)))).ne_zero o₁.2.1
            have e2 := EuclideanDomain.mul_div_cancel' (Polynomial.monic_normalize (fun hz => x₂.1.1.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _)))).ne_zero o₂.2.1
            rw [← e1, ← e2]; exact congrArg₂ (· * ·) hdEq hB0Eq
          have hr1 : x₁.1.2.val = x₂.1.2.val := by
            have e1 := EuclideanDomain.mul_div_cancel' (Polynomial.monic_normalize (fun hz => x₁.1.1.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _)))).ne_zero o₁.2.2.1
            have e2 := EuclideanDomain.mul_div_cancel' (Polynomial.monic_normalize (fun hz => x₂.1.1.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _)))).ne_zero o₂.2.2.1
            rw [← e1, ← e2]; exact congrArg₂ (· * ·) hdEq hr0Eq
          have hB2 : x₁.2.1.val = x₂.2.1.val := by
            have e1 := EuclideanDomain.mul_div_cancel' o₁.2.2.2.2.1.ne_zero o₁.2.2.2.2.2.2.2
            have e2 := EuclideanDomain.mul_div_cancel' o₂.2.2.2.2.1.ne_zero o₂.2.2.2.2.2.2.2
            rw [← e1, ← e2]; exact congrArg₂ (· * ·) hB0Eq hd'Eq
          have hr2 : x₁.2.2.val = x₂.2.2.val := by
            have e1 : x₁.1.2.val * x₁.2.1.val = x₁.2.2.val * x₁.1.1.val := sub_eq_zero.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2
            have e2 : x₂.1.2.val * x₂.2.1.val = x₂.2.2.val * x₂.1.1.val := sub_eq_zero.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).2
            rw [hB1, hr1, hB2] at e1
            exact mul_right_cancel₀ x₂.1.1.2.1.ne_zero (e1.symm.trans e2)
          exact Prod.ext (Prod.ext (Subtype.ext hB1) (Subtype.ext hr1)) (Prod.ext (Subtype.ext hB2) (Subtype.ext hr2))
        calc (Fiber e).card ≤ Fintype.card (M F e × M F (b - e) × V F (h - e) × M F e) :=
              Finset.card_le_card_of_injOn φ (fun _ _ => Finset.mem_univ _) hinj
          _ = (Fintype.card F) ^ (b + h) := by
              simp only [Fintype.card_prod, card_M, card_V, ← pow_add]; congr 1; omega
      · have hempty : Fiber e = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro x hx hxe
          have hr1ne : x.1.2.val ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).2).2
          have hdvd := EuclideanDomain.gcd_dvd_right x.1.1.val x.1.2.val
          have hle := natDegree_le_of_dvd hdvd hr1ne
          have hlt : x.1.2.val.natDegree < h := by
            have := Polynomial.mem_degreeLT.mp x.1.2.2; rwa [degree_eq_natDegree hr1ne, Nat.cast_lt] at this
          omega
        rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    calc Diag.card ≤ ∑ e ∈ range (b + 1), (Fiber e).card := hpart
      _ ≤ ∑ _e ∈ range (b + 1), (Fintype.card F) ^ (b + h) := Finset.sum_le_sum hF_le
      _ = (b + 1) * (Fintype.card F) ^ (b + h) := by simp
  -- Bound `Off.card ≤ (b + 1) * τ(Lν) * q^(2(b + h) - ℓν)`.
  have hOff : Off.card ≤ (b + 1) * (monicDivisors Lν).card * (Fintype.card F) ^ (2 * (b + h) - ℓν) := by
    by_cases hℓ_ge : b + h ≤ ℓν
    · have hempty : Off = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro x hx hne
        have hdvd := (Finset.mem_filter.mp hx).2
        have hle := natDegree_le_of_dvd hdvd hne
        have hlt : (x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val).natDegree < b + h := by
          have hmem : x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val ∈ V F (b + h) := by
            refine (V F (b + h)).sub_mem ?_ ?_
            · by_cases hr : x.1.2.val = 0
              · simp [hr]
              · have := Polynomial.mem_degreeLT.mp x.1.2.2
                rw [degree_eq_natDegree hr, Nat.cast_lt] at this
                rw [Polynomial.mem_degreeLT, degree_eq_natDegree (mul_ne_zero hr x.2.1.2.1.ne_zero),
                  natDegree_mul hr x.2.1.2.1.ne_zero, x.2.1.2.2, Nat.cast_lt]; omega
            · by_cases hr : x.2.2.val = 0
              · simp [hr]
              · have := Polynomial.mem_degreeLT.mp x.2.2.2
                rw [degree_eq_natDegree hr, Nat.cast_lt] at this
                rw [Polynomial.mem_degreeLT, degree_eq_natDegree (mul_ne_zero hr x.1.1.2.1.ne_zero),
                  natDegree_mul hr x.1.1.2.1.ne_zero, x.1.1.2.2, Nat.cast_lt]; omega
          have := Polynomial.mem_degreeLT.mp hmem; rwa [degree_eq_natDegree hne, Nat.cast_lt] at this
        rw [hLνd] at hle; omega
      rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    · have hℓ_lt : ℓν < b + h := Nat.lt_of_not_ge hℓ_ge
      -- Partition `Off` by `(e, m)` where `e = deg d` (`d = normalize gcd B₁ r₁`) and `m = normalize gcd d Lν`.
      let Fiber (e : ℕ) (m : F[X]) := Off.filter fun x =>
        (EuclideanDomain.gcd x.1.1.val x.1.2.val).natDegree = e ∧
        normalize (EuclideanDomain.gcd (normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val)) Lν) = m
      have hpart : Off.card ≤ ∑ e ∈ range (b + 1), ∑ m ∈ monicDivisors Lν, (Fiber e m).card := by
        calc Off.card ≤ ((range (b + 1)).biUnion fun e => (monicDivisors Lν).biUnion fun m => Fiber e m).card := by
              refine Finset.card_le_card fun x hx => ?_
              have hd_ne : EuclideanDomain.gcd x.1.1.val x.1.2.val ≠ 0 :=
                fun hz => x.1.1.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
              have hdeg_le : (EuclideanDomain.gcd x.1.1.val x.1.2.val).natDegree ≤ b := by
                have := natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left x.1.1.val x.1.2.val) x.1.1.2.1.ne_zero
                rwa [x.1.1.2.2] at this
              let gm := EuclideanDomain.gcd (normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val)) Lν
              have hgm_ne : gm ≠ 0 := fun hz => hLνm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_right _ _))
              refine Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr (by omega),
                Finset.mem_biUnion.mpr ⟨normalize gm, (mem_monicDivisors_iff hLνm.ne_zero).mpr
                  ⟨Polynomial.monic_normalize hgm_ne,
                   (normalize_associated gm).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)⟩,
                  Finset.mem_filter.mpr ⟨hx, rfl, rfl⟩⟩⟩
          _ ≤ ∑ e ∈ range (b + 1), ((monicDivisors Lν).biUnion fun m => Fiber e m).card := Finset.card_biUnion_le
          _ ≤ ∑ e ∈ range (b + 1), ∑ m ∈ monicDivisors Lν, (Fiber e m).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      have hF_le : ∀ e ∈ range (b + 1), ∀ m ∈ monicDivisors Lν,
          (Fiber e m).card ≤ (Fintype.card F) ^ (2 * (b + h) - ℓν) := fun e he m hm => by
        have heb : e ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
        obtain ⟨hmm, hmL⟩ := (mem_monicDivisors_iff hLνm.ne_zero).mp hm
        by_cases hme : m.natDegree ≤ e
        · by_cases heh : e < h
          · -- For each `(d, B₀, r₀, k)` with `m ∣ d`, `(d/m) ∣ k`, `B₂` lies in a unique class mod `B₀`.
            let Dset := (Finset.univ : Finset (M F e)).filter fun d => m ∣ d.val
            let R0set := (Finset.univ : Finset (V F (h - e)))
            let B0set := (Finset.univ : Finset (M F (b - e)))
            let Kset (d : F[X]) := (Finset.univ : Finset (V F (b + h - ℓν))).filter fun k => (d / m) ∣ k.val
            let B2set (B0 r0 k : F[X]) (d : F[X]) :=
              (Finset.univ : Finset (M F b)).filter fun B2 => B0 ∣ r0 * B2.val - (Lν * k) / d
            -- Direct bound: `∑ d ∈ Dset, ∑ B0, ∑ r0, ∑ k ∈ Kset d, (B2set ...).card`.
            have hD_card : Dset.card ≤ (Fintype.card F) ^ (e - m.natDegree) := by
              have h1 : Dset.card ≤ ((Finset.univ : Finset (V F e)).filter (fun r => m ∣ r.val - (-X ^ e))).card := by
                refine Finset.card_le_card_of_injOn (fun d => ⟨d.val - X ^ e, (mem_M_iff_sub_X_pow_mem_V _).mp d.2⟩)
                  (fun d hd => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    simp only [sub_neg_eq_add, sub_add_cancel]; exact (Finset.mem_filter.mp hd).2⟩)
                  (fun d₁ _ d₂ _ hEq => Subtype.ext (by
                    have := congrArg Subtype.val hEq; dsimp only at this; linear_combination this))
              exact h1.trans (card_V_dvd_sub_le hmm.ne_zero (-X ^ e) e)
            have hK_card : ∀ d ∈ Dset, (Kset d.val).card ≤ (Fintype.card F) ^ (b + h - ℓν - (e - m.natDegree)) := by
              intro d hd
              have hmd : m ∣ d.val := (Finset.mem_filter.mp hd).2
              have hq_mul := EuclideanDomain.mul_div_cancel' hmm.ne_zero hmd
              have hqm : (d.val / m).Monic := hmm.of_mul_monic_left (hq_mul.symm ▸ d.2.1)
              have hqd : (d.val / m).natDegree = e - m.natDegree := by
                have := congrArg natDegree hq_mul; rw [hmm.natDegree_mul hqm, d.2.2] at this; omega
              have hsub : Kset d.val ⊆ (Finset.univ : Finset (V F (b + h - ℓν))).filter (fun k => (d.val / m) ∣ k.val - 0) :=
                fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hk).2⟩
              exact ((Finset.card_le_card hsub).trans (card_V_dvd_sub_le hqm.ne_zero 0 _)).trans_eq (by rw [hqd])
            have hB2_card : ∀ (B0 : M F (b - e)) (r0 : F[X]), IsCoprime B0.val r0 → ∀ (c0 : F[X]),
                ((Finset.univ : Finset (M F b)).filter fun B2 => B0.val ∣ r0 * B2.val - c0).card ≤
                  (Fintype.card F) ^ e := by
              intro B0 r0 hcop c0
              obtain ⟨s, t, hst⟩ := hcop
              have hsub : ((Finset.univ : Finset (M F b)).filter fun B2 => B0.val ∣ r0 * B2.val - c0).card ≤
                  ((Finset.univ : Finset (V F b)).filter fun v => B0.val ∣ v.val - (t * c0 - X ^ b)).card := by
                refine Finset.card_le_card_of_injOn (fun B2 => ⟨B2.val - X ^ b, (mem_M_iff_sub_X_pow_mem_V _).mp B2.2⟩)
                  (fun B2 hB2 => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hB2).2
                    refine ⟨s * B2.val + t * w, ?_⟩
                    dsimp only
                    linear_combination t * hw - B2.val * hst⟩)
                  (fun B₁ _ B₂ _ hEq => Subtype.ext (by
                    have := congrArg Subtype.val hEq; dsimp only at this; linear_combination this))
              have hbd := hsub.trans (card_V_dvd_sub_le B0.2.1.ne_zero (t * c0 - X ^ b) b)
              rw [B0.2.2] at hbd
              have heq : b - (b - e) = e := by omega
              rwa [heq] at hbd
            have hfib_le : (Fiber e m).card ≤
                Dset.card * (B0set.card * (R0set.card *
                  ((Fintype.card F) ^ (b + h - ℓν - (e - m.natDegree)) * (Fintype.card F) ^ e))) := by
              -- Partition `Fiber e m` by `(d, B0, r0, k)` using `d = normalize gcd(B1, r1)`, `k = (r1 B2 - r2 B1) / Lν`.
              let proj (x : (M F b × V F h) × (M F b × V F h)) :
                  (M F e × M F (b - e) × V F (h - e)) × F[X] :=
                let d := normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val)
                let k := (x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val) / Lν
                if h1 : d.natDegree = e ∧ (x.1.1.val / d).Monic ∧ (x.1.1.val / d).natDegree = b - e ∧
                    x.1.2.val / d ∈ V F (h - e) then
                  ((⟨d, Polynomial.monic_normalize (fun hz => x.1.1.2.1.ne_zero
                      (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))), h1.1⟩,
                    ⟨x.1.1.val / d, h1.2.1, h1.2.2.1⟩,
                    ⟨x.1.2.val / d, h1.2.2.2⟩), k)
                else
                  ((⟨X ^ e, monic_X_pow e, natDegree_X_pow e⟩,
                    ⟨X ^ (b - e), monic_X_pow _, natDegree_X_pow _⟩, 0), 0)
              let Target := (Dset ×ˢ (B0set ×ˢ R0set)).biUnion fun t =>
                (Kset t.1.val).image fun k => (t, k.val)
              have hT_card : Target.card ≤
                  Dset.card * (B0set.card * (R0set.card * (Fintype.card F) ^ (b + h - ℓν - (e - m.natDegree)))) := by
                calc Target.card
                    ≤ ∑ t ∈ Dset ×ˢ (B0set ×ˢ R0set), ((Kset t.1.val).image fun k => (t, k.val)).card :=
                      Finset.card_biUnion_le
                  _ ≤ ∑ t ∈ Dset ×ˢ (B0set ×ˢ R0set), (Kset t.1.val).card :=
                      Finset.sum_le_sum fun _ _ => Finset.card_image_le
                  _ ≤ ∑ _t ∈ Dset ×ˢ (B0set ×ˢ R0set), (Fintype.card F) ^ (b + h - ℓν - (e - m.natDegree)) :=
                      Finset.sum_le_sum fun t ht => hK_card t.1 (Finset.mem_product.mp ht).1
                  _ = Dset.card * (B0set.card * (R0set.card * (Fintype.card F) ^ (b + h - ℓν - (e - m.natDegree)))) := by
                      simp [Finset.card_product, mul_assoc]
              have hok : ∀ x ∈ Fiber e m,
                  let d := normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val)
                  let k := (x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val) / Lν
                  d.Monic ∧ d.natDegree = e ∧ m ∣ d ∧ d ∣ x.1.1.val ∧ d ∣ x.1.2.val ∧
                  (x.1.1.val / d).Monic ∧ (x.1.1.val / d).natDegree = b - e ∧
                  x.1.2.val / d ∈ V F (h - e) ∧ IsCoprime (x.1.1.val / d) (x.1.2.val / d) ∧
                  k ∈ V F (b + h - ℓν) ∧ (d / m) ∣ k ∧ Lν * k = x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val ∧
                  d ∣ Lν * k ∧ (x.1.1.val / d) ∣ (x.1.2.val / d) * x.2.1.val - (Lν * k) / d := by
                intro x hx
                obtain ⟨hxoff, hxe, hxm⟩ := Finset.mem_filter.mp hx
                obtain ⟨hxpair, hΔne⟩ := Finset.mem_filter.mp hxoff
                obtain ⟨hxS, hLΔ⟩ := Finset.mem_filter.mp hxpair
                have hr1ne : x.1.2.val ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hxS).1).2).2
                let g0 := EuclideanDomain.gcd x.1.1.val x.1.2.val
                have hg0ne : g0 ≠ 0 := fun hz => x.1.1.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
                let d := normalize g0
                have hdm : d.Monic := Polynomial.monic_normalize hg0ne
                have hdd : d.natDegree = e := (nf_and_deg_normalize hg0ne).2.trans hxe
                have hmd : m ∣ d := hxm ▸ (normalize_associated (EuclideanDomain.gcd d Lν)).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left d Lν)
                have hdB1 : d ∣ x.1.1.val := (normalize_associated g0).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
                have hdr1 : d ∣ x.1.2.val := (normalize_associated g0).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
                have hB1m := EuclideanDomain.mul_div_cancel' hdm.ne_zero hdB1
                have hr1m := EuclideanDomain.mul_div_cancel' hdm.ne_zero hdr1
                have hB0m : (x.1.1.val / d).Monic := hdm.of_mul_monic_left (hB1m.symm ▸ x.1.1.2.1)
                have hB0d : (x.1.1.val / d).natDegree = b - e := by
                  have := congrArg natDegree hB1m; rw [hdm.natDegree_mul hB0m, hdd, x.1.1.2.2] at this; omega
                have hr0ne : x.1.2.val / d ≠ 0 := fun hz => hr1ne (by rw [hz, mul_zero] at hr1m; exact hr1m.symm)
                have hr0V : x.1.2.val / d ∈ V F (h - e) := Polynomial.mem_degreeLT.mpr (by
                  have hr1lt : x.1.2.val.natDegree < h := by
                    have := Polynomial.mem_degreeLT.mp x.1.2.2; rwa [degree_eq_natDegree hr1ne, Nat.cast_lt] at this
                  have := congrArg natDegree hr1m; rw [natDegree_mul hdm.ne_zero hr0ne, hdd] at this
                  rw [degree_eq_natDegree hr0ne, Nat.cast_lt]; omega)
                have hcop : IsCoprime (x.1.1.val / d) (x.1.2.val / d) := by
                  by_contra hnot
                  obtain ⟨p, hpi, hpB, hpr⟩ := exists_irred_dvd_of_not_coprime hnot hB0m.ne_zero
                  have hpG : d * p ∣ g0 := EuclideanDomain.dvd_gcd
                    (hB1m ▸ mul_dvd_mul_left d hpB) (hr1m ▸ mul_dvd_mul_left d hpr)
                  obtain ⟨t, ht⟩ := hpG.trans (normalize_associated g0).symm.dvd
                  exact hpi.not_isUnit (isUnit_of_dvd_one ⟨t, (mul_left_cancel₀ hdm.ne_zero (by linear_combination -ht)).symm⟩)
                let k := (x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val) / Lν
                have hLk : Lν * k = x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val :=
                  EuclideanDomain.mul_div_cancel' hLνm.ne_zero hLΔ
                have hkne : k ≠ 0 := fun hz => hΔne (by rw [hz, mul_zero] at hLk; exact hLk.symm)
                have hkV : k ∈ V F (b + h - ℓν) := Polynomial.mem_degreeLT.mpr (by
                  have hΔmem : x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val ∈ V F (b + h) := by
                    refine (V F (b + h)).sub_mem ?_ ?_
                    · have := Polynomial.mem_degreeLT.mp x.1.2.2
                      rw [degree_eq_natDegree hr1ne, Nat.cast_lt] at this
                      rw [Polynomial.mem_degreeLT, degree_eq_natDegree (mul_ne_zero hr1ne x.2.1.2.1.ne_zero),
                        natDegree_mul hr1ne x.2.1.2.1.ne_zero, x.2.1.2.2, Nat.cast_lt]; omega
                    · by_cases hr2 : x.2.2.val = 0
                      · simp [hr2]
                      · have := Polynomial.mem_degreeLT.mp x.2.2.2
                        rw [degree_eq_natDegree hr2, Nat.cast_lt] at this
                        rw [Polynomial.mem_degreeLT, degree_eq_natDegree (mul_ne_zero hr2 x.1.1.2.1.ne_zero),
                          natDegree_mul hr2 x.1.1.2.1.ne_zero, x.1.1.2.2, Nat.cast_lt]; omega
                  have hΔlt : (x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val).natDegree < b + h := by
                    have := Polynomial.mem_degreeLT.mp hΔmem; rwa [degree_eq_natDegree hΔne, Nat.cast_lt] at this
                  have hdeg := congrArg natDegree hLk
                  rw [natDegree_mul hLνm.ne_zero hkne, hLνd] at hdeg
                  rw [degree_eq_natDegree hkne, Nat.cast_lt]; omega)
                have hdLk : d ∣ Lν * k := hLk.symm ▸ dvd_sub (dvd_mul_of_dvd_left hdr1 _) (dvd_mul_of_dvd_right hdB1 _)
                have hdmk : (d / m) ∣ k := by
                  have hd_mul := EuclideanDomain.mul_div_cancel' hmm.ne_zero hmd
                  have hL_mul := EuclideanDomain.mul_div_cancel' hmm.ne_zero hmL
                  have hcop_dm : IsCoprime (d / m) (Lν / m) := by
                    by_contra hnot
                    have hqne : d / m ≠ 0 := fun hz => hdm.ne_zero (by rw [hz, mul_zero] at hd_mul; exact hd_mul.symm)
                    obtain ⟨p, hpi, hpd, hpL⟩ := exists_irred_dvd_of_not_coprime hnot hqne
                    have hpG : m * p ∣ EuclideanDomain.gcd d Lν := EuclideanDomain.dvd_gcd
                      (hd_mul ▸ mul_dvd_mul_left m hpd) (hL_mul ▸ mul_dvd_mul_left m hpL)
                    obtain ⟨t, ht⟩ := hpG.trans (hxm ▸ (normalize_associated (EuclideanDomain.gcd d Lν)).symm.dvd)
                    exact hpi.not_isUnit (isUnit_of_dvd_one ⟨t, (mul_left_cancel₀ hmm.ne_zero (by linear_combination -ht)).symm⟩)
                  have hmul : (d / m) ∣ (Lν / m) * k := by
                    obtain ⟨w, hw⟩ := hdLk
                    refine ⟨w, mul_left_cancel₀ hmm.ne_zero ?_⟩
                    calc m * ((Lν / m) * k) = Lν * k := by rw [← mul_assoc, hL_mul]
                      _ = d * w := hw
                      _ = m * (d / m) * w := by rw [hd_mul]
                      _ = m * ((d / m) * w) := by ring
                  exact hcop_dm.dvd_of_dvd_mul_left hmul
                have hB0_dvd : (x.1.1.val / d) ∣ (x.1.2.val / d) * x.2.1.val - (Lν * k) / d := by
                  refine ⟨x.2.2.val, mul_left_cancel₀ hdm.ne_zero ?_⟩
                  have hdm_div := EuclideanDomain.mul_div_cancel' hdm.ne_zero hdLk
                  calc d * ((x.1.2.val / d) * x.2.1.val - (Lν * k) / d)
                      = x.1.2.val * x.2.1.val - Lν * k := by rw [mul_sub, ← mul_assoc, hr1m, hdm_div]
                    _ = x.2.2.val * x.1.1.val := by linear_combination -hLk
                    _ = x.2.2.val * (d * (x.1.1.val / d)) := by rw [hB1m]
                    _ = d * ((x.1.1.val / d) * x.2.2.val) := by ring
                exact ⟨hdm, hdd, hmd, hdB1, hdr1, hB0m, hB0d, hr0V, hcop, hkV, hdmk, hLk, hdLk, hB0_dvd⟩
              have hpartT : (Fiber e m).card ≤ ∑ y ∈ Target, ((Fiber e m).filter fun x => proj x = y).card := by
                rw [← Finset.card_biUnion (fun y₁ _ y₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
                  hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
                refine Finset.card_le_card fun x hx => ?_
                have o := hok x hx
                refine Finset.mem_biUnion.mpr ⟨proj x, ?_, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
                dsimp only [proj]
                rw [dite_eq_left ⟨o.2.1, o.2.2.2.2.2.1, o.2.2.2.2.2.2.1, o.2.2.2.2.2.2.2.1⟩]
                let d0 : M F e := ⟨normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val), o.1, o.2.1⟩
                let B0 : M F (b - e) := ⟨x.1.1.val / normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val),
                  o.2.2.2.2.2.1, o.2.2.2.2.2.2.1⟩
                let r0 : V F (h - e) := ⟨x.1.2.val / normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val),
                  o.2.2.2.2.2.2.2.1⟩
                let k0 : V F (b + h - ℓν) := ⟨(x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val) / Lν,
                  o.2.2.2.2.2.2.2.2.2.1⟩
                refine Finset.mem_biUnion.mpr ⟨(d0, B0, r0), Finset.mem_product.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, o.2.2.1⟩,
                   Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
                  Finset.mem_image.mpr ⟨k0,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, o.2.2.2.2.2.2.2.2.2.2.1⟩, rfl⟩⟩
              have hfib_y : ∀ y ∈ Target, ((Fiber e m).filter fun x => proj x = y).card ≤ (Fintype.card F) ^ e := by
                intro y hy
                obtain ⟨⟨d, B0, r0⟩, ht, hy_img⟩ := Finset.mem_biUnion.mp hy
                obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy_img
                by_cases hcop : IsCoprime B0.val r0.val
                · refine (Finset.card_le_card_of_injOn (fun x => x.2.1)
                    (fun x hx => by
                      obtain ⟨hxF, hxp⟩ := Finset.mem_filter.mp hx
                      have o := hok x hxF
                      dsimp only [proj] at hxp
                      rw [dite_eq_left ⟨o.2.1, o.2.2.2.2.2.1, o.2.2.2.2.2.2.1, o.2.2.2.2.2.2.2.1⟩] at hxp
                      have hdEq : normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val) = d.val :=
                        congrArg (fun z => z.1.1.val) hxp
                      have hB0Eq : x.1.1.val / normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val) = B0.val :=
                        congrArg (fun z => z.1.2.1.val) hxp
                      have hr0Eq : x.1.2.val / normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val) = r0.val :=
                        congrArg (fun z => z.1.2.2.val) hxp
                      have hkEq : (x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val) / Lν = k.val :=
                        congrArg Prod.snd hxp
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                        rw [← hdEq, ← hB0Eq, ← hr0Eq, ← hkEq]; exact o.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
                    (fun x₁ hx₁ x₂ hx₂ hB2Eq => by
                      obtain ⟨h1F, h1p⟩ := Finset.mem_filter.mp hx₁
                      obtain ⟨h2F, h2p⟩ := Finset.mem_filter.mp hx₂
                      have o₁ := hok x₁ h1F; have o₂ := hok x₂ h2F
                      dsimp only [proj] at h1p h2p
                      rw [dite_eq_left ⟨o₁.2.1, o₁.2.2.2.2.2.1, o₁.2.2.2.2.2.2.1, o₁.2.2.2.2.2.2.2.1⟩] at h1p
                      rw [dite_eq_left ⟨o₂.2.1, o₂.2.2.2.2.2.1, o₂.2.2.2.2.2.2.1, o₂.2.2.2.2.2.2.2.1⟩] at h2p
                      have hEqp := h1p.trans h2p.symm
                      have hdEq : normalize (EuclideanDomain.gcd x₁.1.1.val x₁.1.2.val) =
                          normalize (EuclideanDomain.gcd x₂.1.1.val x₂.1.2.val) := congrArg (fun z => z.1.1.val) hEqp
                      have hB0Eq : x₁.1.1.val / normalize (EuclideanDomain.gcd x₁.1.1.val x₁.1.2.val) =
                          x₂.1.1.val / normalize (EuclideanDomain.gcd x₂.1.1.val x₂.1.2.val) := congrArg (fun z => z.1.2.1.val) hEqp
                      have hr0Eq : x₁.1.2.val / normalize (EuclideanDomain.gcd x₁.1.1.val x₁.1.2.val) =
                          x₂.1.2.val / normalize (EuclideanDomain.gcd x₂.1.1.val x₂.1.2.val) := congrArg (fun z => z.1.2.2.val) hEqp
                      have hkEq : (x₁.1.2.val * x₁.2.1.val - x₁.2.2.val * x₁.1.1.val) / Lν =
                          (x₂.1.2.val * x₂.2.1.val - x₂.2.2.val * x₂.1.1.val) / Lν := congrArg Prod.snd hEqp
                      have hB1 : x₁.1.1.val = x₂.1.1.val := by
                        have e1 := EuclideanDomain.mul_div_cancel' o₁.1.ne_zero o₁.2.2.2.1
                        have e2 := EuclideanDomain.mul_div_cancel' o₂.1.ne_zero o₂.2.2.2.1
                        rw [← e1, ← e2]; exact congrArg₂ (· * ·) hdEq hB0Eq
                      have hr1 : x₁.1.2.val = x₂.1.2.val := by
                        have e1 := EuclideanDomain.mul_div_cancel' o₁.1.ne_zero o₁.2.2.2.2.1
                        have e2 := EuclideanDomain.mul_div_cancel' o₂.1.ne_zero o₂.2.2.2.2.1
                        rw [← e1, ← e2]; exact congrArg₂ (· * ·) hdEq hr0Eq
                      have hr2 : x₁.2.2.val = x₂.2.2.val := by
                        have e1 := o₁.2.2.2.2.2.2.2.2.2.2.2.1
                        have e2 := o₂.2.2.2.2.2.2.2.2.2.2.2.1
                        have hEqB2 : x₁.2.1.val = x₂.2.1.val := congrArg Subtype.val hB2Eq
                        have hdiff : x₁.2.2.val * x₂.1.1.val = x₂.2.2.val * x₂.1.1.val := by
                          linear_combination e1 - e2 - Lν * hkEq + x₁.1.2.val * hEqB2 +
                            x₂.2.1.val * hr1 - x₁.2.2.val * hB1
                        exact mul_right_cancel₀ x₂.1.1.2.1.ne_zero hdiff
                      exact Prod.ext (Prod.ext (Subtype.ext hB1) (Subtype.ext hr1))
                        (Prod.ext hB2Eq (Subtype.ext hr2)))).trans (hB2_card B0 r0.val hcop ((Lν * k.val) / d.val))
                · have hempty : (Fiber e m).filter (fun x => proj x = ((d, B0, r0), k.val)) = ∅ := by
                    rw [Finset.filter_eq_empty_iff]; intro x hxF hxp
                    have o := hok x hxF
                    dsimp only [proj] at hxp
                    rw [dite_eq_left ⟨o.2.1, o.2.2.2.2.2.1, o.2.2.2.2.2.2.1, o.2.2.2.2.2.2.2.1⟩] at hxp
                    have hB0Eq := congrArg (fun z => z.1.2.1.val) hxp
                    have hr0Eq := congrArg (fun z => z.1.2.2.val) hxp
                    exact hcop (hB0Eq ▸ hr0Eq ▸ o.2.2.2.2.2.2.2.2.1)
                  rw [hempty, Finset.card_empty]; exact Nat.zero_le _
              calc (Fiber e m).card ≤ ∑ y ∈ Target, ((Fiber e m).filter fun x => proj x = y).card := hpartT
                _ ≤ ∑ _y ∈ Target, (Fintype.card F) ^ e := Finset.sum_le_sum hfib_y
                _ = Target.card * (Fintype.card F) ^ e := by simp
                _ ≤ (Dset.card * (B0set.card * (R0set.card * (Fintype.card F) ^ (b + h - ℓν - (e - m.natDegree))))) * (Fintype.card F) ^ e :=
                    Nat.mul_le_mul_right _ hT_card
                _ = Dset.card * (B0set.card * (R0set.card * ((Fintype.card F) ^ (b + h - ℓν - (e - m.natDegree)) * (Fintype.card F) ^ e))) := by
                    ring
            have hpow_le : (Fintype.card F) ^ (e - m.natDegree) *
                ((Fintype.card F) ^ (b - e) * ((Fintype.card F) ^ (h - e) *
                  ((Fintype.card F) ^ (b + h - ℓν - (e - m.natDegree)) * (Fintype.card F) ^ e))) ≤
                (Fintype.card F) ^ (2 * (b + h) - ℓν) := by
              rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
              exact Nat.pow_le_pow_right (Fintype.card_pos (α := F)) (by omega)
            calc (Fiber e m).card ≤ _ := hfib_le
              _ ≤ (Fintype.card F) ^ (e - m.natDegree) *
                  ((Fintype.card F) ^ (b - e) * ((Fintype.card F) ^ (h - e) *
                    ((Fintype.card F) ^ (b + h - ℓν - (e - m.natDegree)) * (Fintype.card F) ^ e))) := by
                  simp only [B0set, R0set, Finset.card_univ, card_M, card_V]
                  exact Nat.mul_le_mul_right _ hD_card
              _ ≤ _ := hpow_le
          · have hempty : Fiber e m = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro x hx ⟨hxe, _⟩
              have hr1ne : x.1.2.val ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).2).2
              have hle := natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right x.1.1.val x.1.2.val) hr1ne
              have hlt : x.1.2.val.natDegree < h := by
                have := Polynomial.mem_degreeLT.mp x.1.2.2; rwa [degree_eq_natDegree hr1ne, Nat.cast_lt] at this
              omega
            rw [hempty, Finset.card_empty]; exact Nat.zero_le _
        · have hempty : Fiber e m = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro x _ ⟨hxe, hxm⟩
            have hd_ne : EuclideanDomain.gcd x.1.1.val x.1.2.val ≠ 0 :=
              fun hz => x.1.1.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
            have hdn_ne : normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val) ≠ 0 :=
              (Polynomial.monic_normalize hd_ne).ne_zero
            have hgm_ne : EuclideanDomain.gcd (normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val)) Lν ≠ 0 :=
              fun hz => hdn_ne (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
            have h1 := natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left (normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val)) Lν) hdn_ne
            rw [(nf_and_deg_normalize hd_ne).2, hxe] at h1
            exact hme (by rw [← hxm, (nf_and_deg_normalize hgm_ne).2]; exact h1)
          rw [hempty, Finset.card_empty]; exact Nat.zero_le _
      calc Off.card ≤ ∑ e ∈ range (b + 1), ∑ m ∈ monicDivisors Lν, (Fiber e m).card := hpart
        _ ≤ ∑ _e ∈ range (b + 1), ∑ _m ∈ monicDivisors Lν, (Fintype.card F) ^ (2 * (b + h) - ℓν) :=
            Finset.sum_le_sum fun e he => Finset.sum_le_sum fun m hm => hF_le e he m hm
        _ = (b + 1) * (monicDivisors Lν).card * (Fintype.card F) ^ (2 * (b + h) - ℓν) := by simp [mul_assoc]
  -- Combine `Diag` and `Off`.
  have h1le_τ : 1 ≤ (monicDivisors Lν).card :=
    Finset.card_pos.mpr ⟨1, (mem_monicDivisors_iff hLνm.ne_zero).mpr ⟨monic_one, one_dvd _⟩⟩
  have hpair_le : PairSet.card ≤ 2 * (b + 1) * (monicDivisors Lν).card * (Fintype.card F) ^ (2 * (b + h) - min ℓν (b + h)) := by
    have hD_le : (b + 1) * (Fintype.card F) ^ (b + h) ≤
        (b + 1) * (monicDivisors Lν).card * (Fintype.card F) ^ (2 * (b + h) - min ℓν (b + h)) := by
      have hp : (Fintype.card F) ^ (b + h) ≤ (Fintype.card F) ^ (2 * (b + h) - min ℓν (b + h)) :=
        Nat.pow_le_pow_right (Fintype.card_pos (α := F)) (by omega)
      calc (b + 1) * (Fintype.card F) ^ (b + h)
          ≤ (b + 1) * (monicDivisors Lν).card * (Fintype.card F) ^ (b + h) :=
            Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h1le_τ)
        _ ≤ _ := Nat.mul_le_mul_left _ hp
    have hO_le : (b + 1) * (monicDivisors Lν).card * (Fintype.card F) ^ (2 * (b + h) - ℓν) ≤
        (b + 1) * (monicDivisors Lν).card * (Fintype.card F) ^ (2 * (b + h) - min ℓν (b + h)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fintype.card_pos (α := F)) (by omega))
    calc PairSet.card ≤ Diag.card + Off.card := hsplit
      _ ≤ (b + 1) * (Fintype.card F) ^ (b + h) + (b + 1) * (monicDivisors Lν).card * (Fintype.card F) ^ (2 * (b + h) - ℓν) :=
          Nat.add_le_add hDiag hOff
      _ ≤ (b + 1) * (monicDivisors Lν).card * (Fintype.card F) ^ (2 * (b + h) - min ℓν (b + h)) +
          (b + 1) * (monicDivisors Lν).card * (Fintype.card F) ^ (2 * (b + h) - min ℓν (b + h)) :=
          Nat.add_le_add hD_le hO_le
      _ = 2 * (b + 1) * (monicDivisors Lν).card * (Fintype.card F) ^ (2 * (b + h) - min ℓν (b + h)) := by ring
  calc ((Fintype.card F : ℝ) ^ L.natDegree)⁻¹ *
          ∑ Y : V F L.natDegree, ‖rowZ (b := b) (h := h) ψ g L c θ a H β Y.val‖ ^ 2
      ≤ Bmax ^ 2 * (PairSet.card : ℝ) := hLHS_le
    _ ≤ Bmax ^ 2 * ((2 * (b + 1) * (monicDivisors Lν).card * (Fintype.card F) ^ (2 * (b + h) - min ℓν (b + h)) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hpair_le) (sq_nonneg _)
    _ = 2 * Bmax ^ 2 * ((b : ℝ) + 1) * ((monicDivisors Lν).card : ℝ) *
          (Fintype.card F : ℝ) ^ (2 * (b + h) - min ℓν (b + h)) := by push_cast; ring

end RowZBounds

end
end OddTwin.Char3Prop26Final


end
