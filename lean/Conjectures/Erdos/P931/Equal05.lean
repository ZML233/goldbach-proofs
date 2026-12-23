import Conjectures.Erdos.P931.Equal04

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Erdős 931 task from Xiru An with Claude and OpenAI Codex,
with the proof and finite identity data of Peilin Liu.
https://github.com/dawncx0825/erdos-931-palomar/tree/291365a98bee2671e0d6733ca752fce9498cce63
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
OpenAI math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1. Mathlib contributors.
Related Vojta work by Alpöge et al., Anthropic, PBC and Luke Sernau with Claude.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Changes include proofs, certificate computations, coefficients and rearranged dependencies.
Apache License, Version 2.0. The entry file contains the full license and notices.
-/

/- EqBAM3Conic -/
section
noncomputable section

namespace JSP773.EqB

open Polynomial

namespace M3

section Generic

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜]

def conicClear (m : ℕ) (U F : 𝕜[X]) : 𝕜[X] :=
  C (U.coeff 2) * F ^ 2 + C (U.coeff 1) * F * X ^ m + C (U.coeff 0) * X ^ (2 * m)

theorem conicClear_eval (m : ℕ) {U : 𝕜[X]} (hU : U.natDegree ≤ 2) (F : 𝕜[X]) {τ : 𝕜}
    (hτ : τ ≠ 0) :
    (conicClear m U F).eval τ = τ ^ (2 * m) * U.eval (F.eval τ / τ ^ m) := by
  have hτm : τ ^ m ≠ 0 := pow_ne_zero _ hτ
  rw [eval_eq_sum_range' (n := 3) (by omega) (F.eval τ / τ ^ m)]
  simp only [conicClear, eval_add, eval_mul, eval_pow, eval_C, eval_X, Finset.sum_range_succ,
    Finset.sum_range_zero, pow_zero, pow_one, zero_add]
  rw [show 2 * m = m * 2 from Nat.mul_comm 2 m, pow_mul]
  field_simp
  ring

theorem conicClear_eq_of_eval {m n : ℕ} (U W F G : 𝕜[X])
    (h : ∀ τ : 𝕜, τ ≠ 0 → (conicClear m U F).eval τ = (conicClear n W G).eval τ) :
    conicClear m U F = conicClear n W G := by
  have hsub : (Set.univ \ {(0 : 𝕜)}) ⊆ {x : 𝕜 | (conicClear m U F - conicClear n W G).IsRoot x} := by
    intro τ hτ
    simp only [Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hτ
    simp only [Set.mem_setOf_eq, IsRoot, eval_sub, sub_eq_zero]
    exact h τ hτ
  have hinf := ((Set.infinite_univ (α := 𝕜)).diff (Set.finite_singleton 0)).mono hsub
  have := eq_zero_of_infinite_isRoot _ hinf
  linear_combination this

theorem complete_square {m : ℕ} {F G : 𝕜[X]} {u1 u0 w2 w1 w0 A B γ : 𝕜}
    (hA : A + A = -u1) (hB : w2 * B + w2 * B = -w1) (hγ : γ = w0 - u0 + A ^ 2 - w2 * B ^ 2)
    (h : F ^ 2 + C u1 * F * X ^ m + C u0 * X ^ (2 * m)
       = C w2 * G ^ 2 + C w1 * G * X ^ m + C w0 * X ^ (2 * m)) :
    (F - C A * X ^ m) ^ 2 - C w2 * (G - C B * X ^ m) ^ 2 = C γ * X ^ (2 * m) := by
  have hA' : C A + C A = - C u1 := by simpa using congrArg (C : 𝕜 → 𝕜[X]) hA
  have hB' : C w2 * C B + C w2 * C B = - C w1 := by
    simpa using congrArg (C : 𝕜 → 𝕜[X]) hB
  have hγ' : C γ = C w0 - C u0 + C A ^ 2 - C w2 * C B ^ 2 := by
    simpa using congrArg (C : 𝕜 → 𝕜[X]) hγ
  linear_combination h - (F * X ^ m) * hA' + (G * X ^ m) * hB' - X ^ (2 * m) * hγ'

theorem exists_level_root {m : ℕ} (hm : 1 ≤ m) {P : 𝕜[X]} (h0 : P.eval 0 ≠ 0)
    (hc : P.coeff (2 * m) ≠ 0) (v : 𝕜) : ∃ τ : 𝕜, τ ≠ 0 ∧ P.eval τ = v * τ ^ m := by
  have hXm : (C v * X ^ m).coeff (2 * m) = 0 := by
    rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have hRc : (P - C v * X ^ m).coeff (2 * m) ≠ 0 := by
    rwa [coeff_sub, hXm, sub_zero]
  have hnd : 0 < (P - C v * X ^ m).natDegree :=
    lt_of_lt_of_le (by omega) (le_natDegree_of_ne_zero hRc)
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_root _ (natDegree_pos_iff_degree_pos.mp hnd).ne'
  have hv : P.eval τ = v * τ ^ m := by
    have := hτ
    simp only [IsRoot, eval_sub, eval_mul, eval_pow, eval_C, eval_X, sub_eq_zero] at this
    exact this
  refine ⟨τ, ?_, hv⟩
  rintro rfl
  exact h0 (by rw [hv, zero_pow (by omega : m ≠ 0), mul_zero])

theorem coeff_sub_shift {m : ℕ} (hm : 1 ≤ m) (z : 𝕜) (R : 𝕜[X]) :
    (R - C z * X ^ m).coeff (2 * m) = R.coeff (2 * m) := by
  rw [coeff_sub, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero, sub_zero]

theorem natDegree_sub_shift {m : ℕ} (hm : 1 ≤ m) (z : 𝕜) {R : 𝕜[X]} (hR : R.natDegree = 2 * m) :
    (R - C z * X ^ m).natDegree = 2 * m := by
  have hRne : R ≠ 0 := by rintro rfl; rw [natDegree_zero] at hR; omega
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · refine le_trans (natDegree_sub_le _ _) ?_
    simp only [max_le_iff, hR, le_refl, true_and]
    exact le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X_pow]; omega)
  · rw [coeff_sub_shift hm, ← hR]
    exact mt leadingCoeff_eq_zero.mp hRne

theorem prod_level_eq_zero_iff (n m : ℕ) (P : 𝕜[X]) (τ : 𝕜) :
    (∏ i ∈ Finset.Icc 1 n, (P.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
      ∃ i ∈ Finset.Icc 1 n, P.eval τ = -(i : 𝕜) * τ ^ m := by
  rw [Finset.prod_eq_zero_iff]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

theorem rel_of_id {m : ℕ} {F G : 𝕜[X]} {A₀ B₀ L γ : 𝕜}
    (hid : (F - C A₀ * X ^ m) ^ 2 - C L * (G - C B₀ * X ^ m) ^ 2 = C γ * X ^ (2 * m))
    (τ v w : 𝕜) (hτ : τ ≠ 0) (hv : F.eval τ = v * τ ^ m) (hw : G.eval τ = w * τ ^ m) :
    (v - A₀) ^ 2 - L * (w - B₀) ^ 2 = γ := by
  have h := congrArg (Polynomial.eval τ) hid
  simp only [eval_sub, eval_mul, eval_pow, eval_C, eval_X] at h
  rw [hv, hw, show 2 * m = m * 2 from Nat.mul_comm 2 m, pow_mul] at h
  have hτm : (τ ^ m) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hτ)
  refine mul_right_cancel₀ hτm ?_
  linear_combination h

theorem link_aux {k ℓ m : ℕ} (hm : 1 ≤ m) {F G : 𝕜[X]}
    (hF0 : F.eval 0 ≠ 0) (haF : F.coeff (2 * m) ≠ 0)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
       (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ m)) = 0))
    (rel : 𝕜 → 𝕜 → Prop)
    (hrel : ∀ τ v w : 𝕜, τ ≠ 0 → F.eval τ = v * τ ^ m → G.eval τ = w * τ ^ m → rel v w)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ k) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ ℓ ∧ rel (-(i : 𝕜)) (-(j : 𝕜)) := by
  obtain ⟨τ, hτ0, hτ⟩ := exists_level_root hm hF0 haF (-(i : 𝕜))
  have hFz := (prod_level_eq_zero_iff k m F τ).mpr ⟨i, Finset.mem_Icc.mpr ⟨hi1, hi2⟩, hτ⟩
  obtain ⟨j, hj, hjv⟩ := (prod_level_eq_zero_iff ℓ m G τ).mp ((hmatch τ hτ0).mp hFz)
  exact ⟨j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, hrel τ _ _ hτ0 hτ hjv⟩

theorem invol {m : ℕ} (hm : 1 ≤ m) {F G : 𝕜[X]} {a b A c d B : 𝕜}
    (ha : a ≠ 0) (hb : b ≠ 0) (hbc : b * c = -(a * d))
    (hFev : ∀ t : 𝕜, F.eval t = b + A * t ^ m + a * (t ^ m) ^ 2)
    (hGev : ∀ t : 𝕜, G.eval t = d + B * t ^ m + c * (t ^ m) ^ 2)
    {τ : 𝕜} (hτ : τ ≠ 0) :
    ∃ σ : 𝕜, σ ≠ 0 ∧ F.eval σ * τ ^ m = F.eval τ * σ ^ m ∧
      G.eval σ * τ ^ m + G.eval τ * σ ^ m = (B + B) * (τ ^ m * σ ^ m) := by
  have hτm : τ ^ m ≠ 0 := pow_ne_zero _ hτ
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (b / (a * τ ^ m)) (show 0 < m by omega)
  have hσm : σ ^ m ≠ 0 := by rw [hσ]; exact div_ne_zero hb (mul_ne_zero ha hτm)
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    exact hσm (by rw [zero_pow (by omega : m ≠ 0)])
  have hc : c = -(a * d) / b := by rw [eq_div_iff hb]; linear_combination hbc
  refine ⟨σ, hσ0, ?_, ?_⟩
  · rw [hFev, hFev, hσ]; field_simp; ring
  · rw [hGev, hGev, hσ, hc]; field_simp; ring

theorem midpoint_aux {k ℓ m : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) {F G : 𝕜[X]} {a b A c d B : 𝕜}
    (ha : a ≠ 0) (hb : b ≠ 0) (hbc : b * c = -(a * d))
    (hFev : ∀ t : 𝕜, F.eval t = b + A * t ^ m + a * (t ^ m) ^ 2)
    (hGev : ∀ t : 𝕜, G.eval t = d + B * t ^ m + c * (t ^ m) ^ 2)
    (hG0 : G.eval 0 ≠ 0) (hGc : G.coeff (2 * m) ≠ 0)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
       (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ m)) = 0)) :
    B + B = -((ℓ : 𝕜) + 1) := by
  have key : ∀ j : ℕ, 1 ≤ j → j ≤ ℓ →
      ∃ j' : ℕ, 1 ≤ j' ∧ j' ≤ ℓ ∧ B + B + (j : 𝕜) = -(j' : 𝕜) := by
    intro j hj1 hj2
    obtain ⟨τ, hτ0, hτ⟩ := exists_level_root hm hG0 hGc (-(j : 𝕜))
    have hτm : τ ^ m ≠ 0 := pow_ne_zero _ hτ0
    have hGz := (prod_level_eq_zero_iff ℓ m G τ).mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hj2⟩, hτ⟩
    obtain ⟨i, hi, hiv⟩ := (prod_level_eq_zero_iff k m F τ).mp ((hmatch τ hτ0).mpr hGz)
    obtain ⟨σ, hσ0, e1, e2⟩ := invol hm ha hb hbc hFev hGev hτ0
    have hσm : σ ^ m ≠ 0 := pow_ne_zero _ hσ0
    have hFσ : F.eval σ = -(i : 𝕜) * σ ^ m := by
      refine mul_right_cancel₀ hτm ?_
      rw [e1, hiv]; ring
    have hFz := (prod_level_eq_zero_iff k m F σ).mpr ⟨i, hi, hFσ⟩
    obtain ⟨j', hj', hj'v⟩ := (prod_level_eq_zero_iff ℓ m G σ).mp ((hmatch σ hσ0).mp hFz)
    refine ⟨j', (Finset.mem_Icc.mp hj').1, (Finset.mem_Icc.mp hj').2, ?_⟩
    refine mul_right_cancel₀ (mul_ne_zero hτm hσm) ?_
    rw [hj'v, hτ] at e2
    linear_combination -e2
  obtain ⟨j₁, h1a, h1b, h1e⟩ := key 1 le_rfl hℓ
  obtain ⟨j₂, h2a, h2b, h2e⟩ := key ℓ hℓ le_rfl
  have hcast : ((1 + j₁ : ℕ) : 𝕜) = ((ℓ + j₂ : ℕ) : 𝕜) := by
    push_cast
    push_cast at h1e h2e
    linear_combination h1e - h2e
  have hnat : 1 + j₁ = ℓ + j₂ := Nat.cast_injective hcast
  have hj₁ : j₁ = ℓ := by omega
  subst hj₁
  push_cast at h1e
  linear_combination h1e

theorem affine_core {k ℓ m : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) (hm : 1 ≤ m) {F G : 𝕜[X]}
    (hF0 : F.eval 0 ≠ 0) (haF : F.coeff (2 * m) ≠ 0)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
       (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ m)) = 0))
    (hpt : ∃ τ : 𝕜, τ ≠ 0 ∧ ∃ x y : ℕ,
      F.eval τ = x * τ ^ m ∧ G.eval τ = y * τ ^ m ∧ x + k ≤ y)
    {α β : 𝕜} (hα : α ≠ 0) (hGev : ∀ τ : 𝕜, G.eval τ = α * F.eval τ + β * τ ^ m) : False := by
  have hrel : ∀ τ v w : 𝕜, τ ≠ 0 → F.eval τ = v * τ ^ m → G.eval τ = w * τ ^ m →
      α * v + β = w := by
    intro τ v w hτ hv hw
    refine mul_right_cancel₀ (pow_ne_zero m hτ) ?_
    rw [hGev τ, hv] at hw
    linear_combination hw
  have hlink := link_aux hm hF0 haF hmatch (fun v w => α * v + β = w) hrel
  obtain ⟨j₁, hj₁a, hj₁b, e₁⟩ := hlink 1 le_rfl (by omega)
  obtain ⟨j₂, hj₂a, hj₂b, e₂⟩ := hlink 2 (by omega) (by omega)
  obtain ⟨jk, hjka, hjkb, ek⟩ := hlink k (by omega) le_rfl
  push_cast at e₁ e₂ ek

  have hαint : α = (((j₂ : ℤ) - j₁ : ℤ) : 𝕜) := by push_cast; linear_combination e₁ - e₂
  have hspan : ((((j₂ : ℤ) - j₁) * ((k : ℤ) - 1) : ℤ) : 𝕜) = (((jk : ℤ) - j₁ : ℤ) : 𝕜) := by
    push_cast
    push_cast at hαint
    linear_combination e₁ - ek - ((k : 𝕜) - 1) * hαint
  have hspanZ : ((j₂ : ℤ) - j₁) * ((k : ℤ) - 1) = (jk : ℤ) - j₁ := Int.cast_injective hspan
  have hne : (j₂ : ℤ) - j₁ ≠ 0 := by
    intro h
    exact hα (by rw [hαint, h]; simp)
  have hk3 : 3 ≤ k := le_trans hℓ hk
  have ht : (j₂ : ℤ) - j₁ = 1 ∨ (j₂ : ℤ) - j₁ = -1 := by
    rcases lt_trichotomy ((j₂ : ℤ) - j₁) 0 with h | h | h
    · right
      by_contra hc
      have h2 : (j₂ : ℤ) - j₁ ≤ -2 := by omega
      nlinarith [hspanZ, (by exact_mod_cast hjka : (1 : ℤ) ≤ jk),
        (by exact_mod_cast hj₁b : (j₁ : ℤ) ≤ ℓ), (by exact_mod_cast hk : (ℓ : ℤ) ≤ k),
        (by exact_mod_cast hℓ : (3 : ℤ) ≤ ℓ)]
    · exact absurd h hne
    · left
      by_contra hc
      have h2 : 2 ≤ (j₂ : ℤ) - j₁ := by omega
      nlinarith [hspanZ, (by exact_mod_cast hjkb : (jk : ℤ) ≤ ℓ),
        (by exact_mod_cast hj₁a : (1 : ℤ) ≤ j₁), (by exact_mod_cast hk : (ℓ : ℤ) ≤ k),
        (by exact_mod_cast hℓ : (3 : ℤ) ≤ ℓ)]
  obtain ⟨τ, hτ0, x, y, hx, hy, hxy⟩ := hpt
  have hxy' := hrel τ x y hτ0 hx hy
  rcases ht with ht | ht
  ·
    have hα1 : α = 1 := by rw [hαint, ht]; simp
    rw [hα1, one_mul] at e₁ ek

    have hjkZ : ((jk : ℤ)) = (k : ℤ) - 1 + j₁ := by
      have : ((jk : ℕ) : 𝕜) = ((k : ℕ) : 𝕜) - 1 + ((j₁ : ℕ) : 𝕜) := by
        push_cast; linear_combination ek - e₁
      have h2 : (((jk : ℤ)) : 𝕜) = (((k : ℤ) - 1 + j₁ : ℤ) : 𝕜) := by push_cast; push_cast at this
                                                                      linear_combination this
      exact Int.cast_injective h2
    have hj1 : j₁ = 1 := by
      have := (by exact_mod_cast hjkb : (jk : ℤ) ≤ ℓ)
      have := (by exact_mod_cast hk : (ℓ : ℤ) ≤ k)
      have := (by exact_mod_cast hj₁a : (1 : ℤ) ≤ j₁)
      omega
    subst hj1
    have hβ : β = 0 := by push_cast at e₁; linear_combination e₁
    rw [hα1, hβ, one_mul, add_zero] at hxy'
    have : x = y := Nat.cast_injective hxy'
    omega
  ·
    have hα1 : α = -1 := by rw [hαint, ht]; simp
    rw [hα1] at e₁ hxy'
    have hcast : ((y + x + 1 + j₁ : ℕ) : 𝕜) = ((0 : ℕ) : 𝕜) := by
      push_cast
      push_cast at e₁ hxy'
      linear_combination e₁ - hxy'
    have := Nat.cast_injective hcast
    omega

theorem core_aux {k ℓ m : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) (hm : 1 ≤ m) {F G : 𝕜[X]}
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hdF : F.natDegree = 2 * m) (hdG : G.natDegree = 2 * m)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
       (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ m)) = 0))
    (hpt : ∃ τ : 𝕜, τ ≠ 0 ∧ ∃ x y : ℕ,
      F.eval τ = x * τ ^ m ∧ G.eval τ = y * τ ^ m ∧ x + k ≤ y)
    (hreal : ∀ q : ℚ, (F.coeff (2 * m)) ^ 2 = (q : 𝕜) * (G.coeff (2 * m)) ^ 2 → 0 < q)
    {A₀ B₀ L γ s : 𝕜} (hs : s ^ 2 = L)
    (htop : F.coeff (2 * m) = s * G.coeff (2 * m))
    (hid : (F - C A₀ * X ^ m) ^ 2 - C L * (G - C B₀ * X ^ m) ^ 2 = C γ * X ^ (2 * m)) :
    False := by
  have hFne : F ≠ 0 := fun h => hF0 (by rw [h]; simp)
  have hGne : G ≠ 0 := fun h => hG0 (by rw [h]; simp)
  set a := F.coeff (2 * m) with ha_def
  set c := G.coeff (2 * m) with hc_def
  have ha : a ≠ 0 := by
    rw [ha_def, ← hdF]; exact mt leadingCoeff_eq_zero.mp hFne
  have hc : c ≠ 0 := by
    rw [hc_def, ← hdG]; exact mt leadingCoeff_eq_zero.mp hGne
  have hs0 : s ≠ 0 := by
    rintro rfl; rw [zero_mul] at htop; exact ha htop
  set P := F - C A₀ * X ^ m with hP_def
  set Q := G - C B₀ * X ^ m with hQ_def
  have hPc : P.coeff (2 * m) = a := coeff_sub_shift hm _ _
  have hQc : Q.coeff (2 * m) = c := coeff_sub_shift hm _ _
  have hPd : P.natDegree = 2 * m := natDegree_sub_shift hm _ hdF
  have hQd : Q.natDegree = 2 * m := natDegree_sub_shift hm _ hdG
  have hP0 : P.eval 0 = F.eval 0 := by
    rw [hP_def]; simp [zero_pow (by omega : m ≠ 0)]

  have hfac : (P - C s * Q) * (P + C s * Q) = C γ * X ^ (2 * m) := by
    have hsq : (C s : 𝕜[X]) ^ 2 = C L := by rw [← C_pow, hs]
    linear_combination hid - (Q ^ 2) * hsq
  have hP₂c : (P + C s * Q).coeff (2 * m) = a + a := by
    rw [coeff_add, coeff_C_mul, hPc, hQc, htop]
  have ha2 : a + a ≠ 0 := fun h => ha (by linear_combination h / 2)
  have hP₂ne : (P + C s * Q) ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hP₂c
    exact ha2 hP₂c.symm
  have hP₂d : (P + C s * Q).natDegree = 2 * m := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
    · refine le_trans (natDegree_add_le _ _) ?_
      simp only [max_le_iff, hPd, le_refl, true_and]
      exact le_trans (natDegree_C_mul_le _ _) (by rw [hQd])
    · rw [hP₂c]; exact ha2
  by_cases hγ : γ = 0
  ·
    subst hγ
    rw [map_zero, zero_mul, mul_eq_zero] at hfac
    have hP₁ : P - C s * Q = 0 := hfac.resolve_right hP₂ne
    have hGaff : ∀ τ : 𝕜, G.eval τ = s⁻¹ * F.eval τ + (B₀ - A₀ * s⁻¹) * τ ^ m := by
      intro τ
      have h := congrArg (Polynomial.eval τ) hP₁
      simp only [hP_def, hQ_def, eval_sub, eval_mul, eval_add, eval_C, eval_pow, eval_X,
        eval_zero] at h
      field_simp
      linear_combination -h
    exact affine_core hℓ hk hm hF0 (by rw [← ha_def]; exact ha) hmatch hpt
      (inv_ne_zero hs0) hGaff
  ·
    have hP₁ne : P - C s * Q ≠ 0 := by
      intro h
      rw [h, zero_mul] at hfac
      exact (mul_ne_zero (by simpa using hγ) (pow_ne_zero (2 * m) (X_ne_zero (R := 𝕜)))) hfac.symm
    have hsum : (P - C s * Q).natDegree + (P + C s * Q).natDegree = 2 * m := by
      rw [← natDegree_mul hP₁ne hP₂ne, hfac, natDegree_C_mul_X_pow _ _ hγ]
    have hP₁d : (P - C s * Q).natDegree = 0 := by omega
    set p := (P - C s * Q).coeff 0 with hp_def
    have hp : p ≠ 0 := by
      intro h
      exact hP₁ne (by rw [eq_C_of_natDegree_eq_zero hP₁d, ← hp_def, h, map_zero])
    have hP₁eq : P - C s * Q = C p := by
      rw [eq_C_of_natDegree_eq_zero hP₁d, ← hp_def]
    have hP₂eq : P + C s * Q = C (γ / p) * X ^ (2 * m) := by
      have hpγ : p * (γ / p) = γ := by field_simp
      refine mul_left_cancel₀ (a := (C p : 𝕜[X])) (by simpa using hp) ?_
      calc (C p : 𝕜[X]) * (P + C s * Q) = (P - C s * Q) * (P + C s * Q) := by rw [hP₁eq]
        _ = C γ * X ^ (2 * m) := hfac
        _ = C p * (C (γ / p) * X ^ (2 * m)) := by rw [← mul_assoc, ← map_mul, hpγ]

    have hPeq : P + P = C p + C (γ / p) * X ^ (2 * m) := by
      linear_combination hP₁eq + hP₂eq
    have hQeq : C s * Q + C s * Q = C (γ / p) * X ^ (2 * m) - C p := by
      linear_combination hP₂eq - hP₁eq
    have hFev : ∀ t : 𝕜, F.eval t = p / 2 + A₀ * t ^ m + (γ / (2 * p)) * (t ^ m) ^ 2 := by
      intro t
      have h := congrArg (Polynomial.eval t) hPeq
      simp only [hP_def, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X,
        show 2 * m = m * 2 from Nat.mul_comm 2 m, pow_mul] at h
      field_simp at h ⊢
      linear_combination h
    have hGev : ∀ t : 𝕜, G.eval t = (-(p / (2 * s))) + B₀ * t ^ m
        + (γ / (2 * (s * p))) * (t ^ m) ^ 2 := by
      intro t
      have h := congrArg (Polynomial.eval t) hQeq
      simp only [hQ_def, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X,
        show 2 * m = m * 2 from Nat.mul_comm 2 m, pow_mul] at h
      field_simp at h ⊢
      linear_combination h
    set b' := p / 2 with hb'_def
    set a' := γ / (2 * p) with ha'_def
    set d' := -(p / (2 * s)) with hd'_def
    set c' := γ / (2 * (s * p)) with hc'_def
    have hb' : b' ≠ 0 := div_ne_zero hp two_ne_zero
    have ha' : a' ≠ 0 := div_ne_zero hγ (mul_ne_zero two_ne_zero hp)
    have hd' : d' ≠ 0 := neg_ne_zero.mpr (div_ne_zero hp (mul_ne_zero two_ne_zero hs0))
    have hc' : c' ≠ 0 := div_ne_zero hγ (mul_ne_zero two_ne_zero (mul_ne_zero hs0 hp))
    have hbc : b' * c' = -(a' * d') := by
      rw [hb'_def, ha'_def, hc'_def, hd'_def]; field_simp
    have hbc' : d' * a' = -(c' * b') := by linear_combination -hbc

    have hB₀ : B₀ + B₀ = -((ℓ : 𝕜) + 1) :=
      midpoint_aux hm (by omega) ha' hb' hbc hFev hGev hG0 (by rw [← hc_def]; exact hc) hmatch
    have hA₀ : A₀ + A₀ = -((k : 𝕜) + 1) :=
      midpoint_aux hm (by omega) hc' hd' hbc' hGev hFev hF0 (by rw [← ha_def]; exact ha)
        (fun τ hτ => (hmatch τ hτ).symm)

    have hlink1 : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∃ j : ℕ, 1 ≤ j ∧ j ≤ ℓ ∧
        (-(i : 𝕜) - A₀) ^ 2 - L * (-(j : 𝕜) - B₀) ^ 2 = γ :=
      link_aux hm hF0 (by rw [← ha_def]; exact ha) hmatch _ (rel_of_id hid)
    have hlink2 : ∀ j : ℕ, 1 ≤ j → j ≤ ℓ → ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧
        (-(i : 𝕜) - A₀) ^ 2 - L * (-(j : 𝕜) - B₀) ^ 2 = γ :=
      link_aux hm hG0 (by rw [← hc_def]; exact hc) (fun τ hτ => (hmatch τ hτ).symm)
        (fun w v => (v - A₀) ^ 2 - L * (w - B₀) ^ 2 = γ)
        (fun τ v w hτ hv hw => rel_of_id hid τ w v hτ hw hv)

    have hscale : ∀ i j : ℕ,
        ((-(i : 𝕜) - A₀) ^ 2 - L * (-(j : 𝕜) - B₀) ^ 2 = γ) →
        (((k : ℤ) + 1 - 2 * i : ℤ) : 𝕜) ^ 2 - L * (((ℓ : ℤ) + 1 - 2 * j : ℤ) : 𝕜) ^ 2 = 4 * γ := by
      intro i j h
      push_cast
      linear_combination (4 : 𝕜) * h + ((k : 𝕜) + 1 - 4 * (i : 𝕜) - 2 * A₀) * hA₀
        - L * ((ℓ : 𝕜) + 1 - 4 * (j : 𝕜) - 2 * B₀) * hB₀

    obtain ⟨i₁, hi₁a, hi₁b, f₁⟩ := hlink2 1 le_rfl (by omega)
    obtain ⟨i₂, hi₂a, hi₂b, f₂⟩ := hlink2 2 (by omega) (by omega)
    have g₁ := hscale i₁ 1 f₁
    have g₂ := hscale i₂ 2 f₂
    set NN : ℤ := ((k : ℤ) + 1 - 2 * i₁) ^ 2 - ((k : ℤ) + 1 - 2 * i₂) ^ 2 with hNN
    set DD : ℤ := 4 * (ℓ : ℤ) - 8 with hDD
    have hℓZ : (3 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hℓ
    have hDD0 : DD ≠ 0 := by rw [hDD]; omega
    have hDDk : ((DD : ℤ) : 𝕜) ≠ 0 := Int.cast_ne_zero.mpr hDD0
    have hNL : ((NN : ℤ) : 𝕜) = L * ((DD : ℤ) : 𝕜) := by
      rw [hNN, hDD]; push_cast; push_cast at g₁ g₂; linear_combination g₁ - g₂
    set q : ℚ := (NN : ℚ) / (DD : ℚ) with hq_def
    have hLq : L = ((q : ℚ) : 𝕜) := by
      rw [hq_def]
      push_cast
      rw [eq_div_iff hDDk]
      linear_combination -hNL
    set g : ℚ := (((k : ℚ) + 1 - 2 * i₁) ^ 2 - q * ((ℓ : ℚ) + 1 - 2 * 1) ^ 2) / 4 with hg_def
    have hγg : γ = ((g : ℚ) : 𝕜) := by
      rw [hg_def]
      push_cast
      push_cast at g₁
      rw [hLq] at g₁
      push_cast at g₁
      linear_combination -g₁ / 4

    have hsqac : a ^ 2 = L * c ^ 2 := by
      have hPlc : P.leadingCoeff = a := by
        rw [← hPc, ← hPd]; exact Polynomial.coeff_natDegree.symm
      have hQlc : Q.leadingCoeff = c := by
        rw [← hQc, ← hQd]; exact Polynomial.coeff_natDegree.symm
      have e1 : (P ^ 2).coeff (2 * m + 2 * m) = a * a := by
        have hcm := coeff_mul_degree_add_degree P P
        rw [hPd, hPlc] at hcm
        rw [pow_two]; exact hcm
      have e2 : (Q ^ 2).coeff (2 * m + 2 * m) = c * c := by
        have hcm := coeff_mul_degree_add_degree Q Q
        rw [hQd, hQlc] at hcm
        rw [pow_two]; exact hcm
      have e3 : (C γ * X ^ (2 * m)).coeff (2 * m + 2 * m) = 0 := by
        rw [coeff_C_mul, coeff_X_pow,
          if_neg (show ¬ 2 * m + 2 * m = 2 * m by omega), mul_zero]
      have h4 := congrArg (fun R : 𝕜[X] => R.coeff (2 * m + 2 * m)) hid
      simp only [coeff_sub, coeff_C_mul, e1, e2, e3] at h4
      linear_combination h4
    have hq0 : 0 < q := hreal q (by rw [← hLq]; exact hsqac)

    have hdesc : ∀ i j : ℕ,
        ((((k : ℤ) + 1 - 2 * i : ℤ) : 𝕜) ^ 2 - L * (((ℓ : ℤ) + 1 - 2 * j : ℤ) : 𝕜) ^ 2 = 4 * γ) →
        ((k : ℚ) + 1 - 2 * (i : ℚ)) ^ 2 - q * ((ℓ : ℚ) + 1 - 2 * (j : ℚ)) ^ 2 = 4 * g := by
      intro i j h
      rw [hLq, hγg] at h
      have : (((((k : ℚ) + 1 - 2 * (i : ℚ)) ^ 2
          - q * ((ℓ : ℚ) + 1 - 2 * (j : ℚ)) ^ 2 : ℚ)) : 𝕜) = (((4 * g : ℚ)) : 𝕜) := by
        push_cast
        push_cast at h
        linear_combination h
      exact_mod_cast this
    obtain ⟨τ, hτ0, x, y, hx, hy, hxy⟩ := hpt
    refine M3.arith (k := (k : ℤ)) (ℓ := (ℓ : ℤ)) (q := q) (g := g) (by exact_mod_cast hℓ)
      (by exact_mod_cast hk) hq0 ?_ ?_ (x := (x : ℤ)) (y := (y : ℤ)) (by positivity)
      (by exact_mod_cast hxy) ?_
    · intro i hi1 hi2
      lift i to ℕ using (by omega)
      obtain ⟨j, hj1, hj2, hj⟩ := hlink1 i (by exact_mod_cast hi1) (by exact_mod_cast hi2)
      exact ⟨(j : ℤ), by exact_mod_cast hj1, by exact_mod_cast hj2,
        by have := hdesc i j (hscale i j hj); push_cast; push_cast at this; linear_combination this⟩
    · intro j hj1 hj2
      lift j to ℕ using (by omega)
      obtain ⟨i, hi1, hi2, hi⟩ := hlink2 j (by exact_mod_cast hj1) (by exact_mod_cast hj2)
      exact ⟨(i : ℤ), by exact_mod_cast hi1, by exact_mod_cast hi2,
        by have := hdesc i j (hscale i j hi); push_cast; push_cast at this; linear_combination this⟩
    ·
      have hrelpt : ((x : 𝕜) - A₀) ^ 2 - L * ((y : 𝕜) - B₀) ^ 2 = γ := rel_of_id hid τ x y hτ0 hx hy
      have hk𝕜 : (((k : ℤ) + 1 + 2 * (x : ℤ) : ℤ) : 𝕜) ^ 2
          - L * (((ℓ : ℤ) + 1 + 2 * (y : ℤ) : ℤ) : 𝕜) ^ 2 = 4 * γ := by
        push_cast
        linear_combination (4 : 𝕜) * hrelpt + ((k : 𝕜) + 1 + 4 * (x : 𝕜) - 2 * A₀) * hA₀
          - L * ((ℓ : 𝕜) + 1 + 4 * (y : 𝕜) - 2 * B₀) * hB₀
      rw [hLq, hγg] at hk𝕜
      have : (((((k : ℚ) + 1 + 2 * (x : ℚ)) ^ 2
          - q * ((ℓ : ℚ) + 1 + 2 * (y : ℚ)) ^ 2 : ℚ)) : 𝕜) = (((4 * g : ℚ)) : 𝕜) := by
        push_cast
        push_cast at hk𝕜
        linear_combination hk𝕜
      have h2 : ((k : ℚ) + 1 + 2 * (x : ℚ)) ^ 2 - q * ((ℓ : ℚ) + 1 + 2 * (y : ℚ)) ^ 2 = 4 * g := by
        exact_mod_cast this
      push_cast
      push_cast at h2
      linear_combination h2

theorem conic_core {k ℓ m : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) (hm : 1 ≤ m) {F G : 𝕜[X]}
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hdF : F.natDegree = 2 * m) (hdG : G.natDegree = 2 * m)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
       (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ m)) = 0))
    (hpt : ∃ τ : 𝕜, τ ≠ 0 ∧ ∃ x y : ℕ,
      F.eval τ = x * τ ^ m ∧ G.eval τ = y * τ ^ m ∧ x + k ≤ y)
    (hreal : ∀ q : ℚ, (F.coeff (2 * m)) ^ 2 = (q : 𝕜) * (G.coeff (2 * m)) ^ 2 → 0 < q)
    {A₀ B₀ L γ : 𝕜}
    (hid : (F - C A₀ * X ^ m) ^ 2 - C L * (G - C B₀ * X ^ m) ^ 2 = C γ * X ^ (2 * m)) :
    False := by
  have hFne : F ≠ 0 := fun h => hF0 (by rw [h]; simp)
  have hGne : G ≠ 0 := fun h => hG0 (by rw [h]; simp)
  have ha : F.coeff (2 * m) ≠ 0 := by rw [← hdF]; exact mt leadingCoeff_eq_zero.mp hFne
  have hc : G.coeff (2 * m) ≠ 0 := by rw [← hdG]; exact mt leadingCoeff_eq_zero.mp hGne

  have hsqac : (F.coeff (2 * m)) ^ 2 = L * (G.coeff (2 * m)) ^ 2 := by
    have hPd := natDegree_sub_shift hm A₀ hdF
    have hQd := natDegree_sub_shift hm B₀ hdG
    have hPlc : (F - C A₀ * X ^ m).leadingCoeff = F.coeff (2 * m) := by
      rw [← coeff_sub_shift hm A₀ F, ← hPd]; exact Polynomial.coeff_natDegree.symm
    have hQlc : (G - C B₀ * X ^ m).leadingCoeff = G.coeff (2 * m) := by
      rw [← coeff_sub_shift hm B₀ G, ← hQd]; exact Polynomial.coeff_natDegree.symm
    have e1 : ((F - C A₀ * X ^ m) ^ 2).coeff (2 * m + 2 * m)
        = F.coeff (2 * m) * F.coeff (2 * m) := by
      have hcm := coeff_mul_degree_add_degree (F - C A₀ * X ^ m) (F - C A₀ * X ^ m)
      rw [hPd, hPlc] at hcm
      rw [pow_two]; exact hcm
    have e2 : ((G - C B₀ * X ^ m) ^ 2).coeff (2 * m + 2 * m)
        = G.coeff (2 * m) * G.coeff (2 * m) := by
      have hcm := coeff_mul_degree_add_degree (G - C B₀ * X ^ m) (G - C B₀ * X ^ m)
      rw [hQd, hQlc] at hcm
      rw [pow_two]; exact hcm
    have e3 : (C γ * X ^ (2 * m)).coeff (2 * m + 2 * m) = 0 := by
      rw [coeff_C_mul, coeff_X_pow, if_neg (show ¬ 2 * m + 2 * m = 2 * m by omega), mul_zero]
    have h4 := congrArg (fun R : 𝕜[X] => R.coeff (2 * m + 2 * m)) hid
    simp only [coeff_sub, coeff_C_mul, e1, e2, e3] at h4
    linear_combination h4
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq L (show 0 < 2 by norm_num)
  have hzero : (F.coeff (2 * m) - s * G.coeff (2 * m)) * (F.coeff (2 * m) + s * G.coeff (2 * m))
      = 0 := by
    linear_combination hsqac - (G.coeff (2 * m)) ^ 2 * hs
  rcases mul_eq_zero.mp hzero with h | h
  · exact core_aux hℓ hk hm hF0 hG0 hdF hdG hmatch hpt hreal hs (by linear_combination h) hid
  · exact core_aux hℓ hk hm hF0 hG0 hdF hdG hmatch hpt hreal (s := -s)
      (by rw [neg_sq]; exact hs) (by linear_combination h) hid

end Generic

end M3

end JSP773.EqB

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open Polynomial
open JSP773.EqB.M3

theorem TwoPoleData.not_affine {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) (D : TwoPoleData k ℓ)
    (hmn : D.m = D.n) {α β : K}
    (hG : D.G = C α * D.F + C β * X ^ D.m) : False := by
  obtain ⟨τ, hτ0, x, y, hx, hy, hxy, -⟩ := D.infinite.nonempty
  have hm := D.m_pos
  have hα : α ≠ 0 := by
    rintro rfl
    exact D.G0 (by rw [hG]; simp [zero_pow (show D.m ≠ 0 by omega)])
  have ha : D.F.coeff (2 * D.m) ≠ 0 := by
    rw [← D.degF]
    exact mt leadingCoeff_eq_zero.mp (fun h => D.F0 (by rw [h]; simp))
  refine affine_core hℓ hk hm D.F0 ha ?_ ⟨τ, hτ0, x, y, hx, by rw [hmn]; exact hy, hxy⟩
    (α := α) (β := β) hα
    (fun t => by rw [hG]; simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X])
  intro t ht
  have := D.matching t ht
  rw [← hmn] at this
  exact this

theorem TwoPoleData.not_equal_degree_of_conic {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k)
    (D : TwoPoleData k ℓ) (hmn : D.m = D.n) (U W : K[X]) (hU : U.Monic) (hUdeg : U.natDegree = 2)
    (hWdeg : W.natDegree = 2)
    (hUW : conicClear D.m U D.F = conicClear D.n W D.G) : False := by
  have hm := D.m_pos
  have hu2 : U.coeff 2 = 1 := by rw [← hUdeg]; exact hU
  have hw2 : W.coeff 2 ≠ 0 := by
    rw [← hWdeg]; exact mt leadingCoeff_eq_zero.mp (fun h => by simp [h] at hWdeg)

  set A₀ : K := -(U.coeff 1) / 2 with hA₀
  set B₀ : K := -(W.coeff 1) / (2 * W.coeff 2) with hB₀
  set γ : K := (W.coeff 0 - U.coeff 0 + A₀ ^ 2 - W.coeff 2 * B₀ ^ 2) with hγ
  have hid : (D.F - C A₀ * X ^ D.m) ^ 2 - C (W.coeff 2) * (D.G - C B₀ * X ^ D.m) ^ 2
      = C γ * X ^ (2 * D.m) := by
    refine complete_square (u1 := U.coeff 1) (u0 := U.coeff 0) (w1 := W.coeff 1)
      (w0 := W.coeff 0) ?_ ?_ hγ ?_
    · rw [hA₀]; ring
    · rw [hB₀]; field_simp; ring
    · have := hUW
      rw [conicClear, conicClear, hu2, map_one, one_mul, ← hmn] at this
      linear_combination this

  have hreal : ∀ q : ℚ, (D.F.coeff (2 * D.m)) ^ 2
      = (q : K) * (D.G.coeff (2 * D.m)) ^ 2 → 0 < q := by
    intro q hq
    have hane : D.F.coeff (2 * D.m) ≠ 0 := by
      rw [← D.degF]; exact mt leadingCoeff_eq_zero.mp (fun h => D.F0 (by rw [h]; simp))
    have hcne : D.G.coeff (2 * D.m) ≠ 0 := by
      rw [hmn, ← D.degG]; exact mt leadingCoeff_eq_zero.mp (fun h => D.G0 (by rw [h]; simp))
    have hcxa : cx (D.F.coeff (2 * D.m)) = ((cx (D.F.coeff (2 * D.m))).re : ℂ) := by
      refine Complex.ext (by simp) ?_
      rw [Complex.ofReal_im]
      exact D.realF _
    have hcxc : cx (D.G.coeff (2 * D.m)) = ((cx (D.G.coeff (2 * D.m))).re : ℂ) := by
      refine Complex.ext (by simp) ?_
      rw [Complex.ofReal_im]
      exact D.realG _
    have hane' : (cx (D.F.coeff (2 * D.m))).re ≠ 0 := by
      intro h
      apply hane
      have : cxHom (D.F.coeff (2 * D.m)) = 0 := by
        rw [show cxHom (D.F.coeff (2 * D.m)) = cx (D.F.coeff (2 * D.m)) from rfl, hcxa, h]
        simp
      simpa using this
    have hcne' : (cx (D.G.coeff (2 * D.m))).re ≠ 0 := by
      intro h
      apply hcne
      have : cxHom (D.G.coeff (2 * D.m)) = 0 := by
        rw [show cxHom (D.G.coeff (2 * D.m)) = cx (D.G.coeff (2 * D.m)) from rfl, hcxc, h]
        simp
      simpa using this
    have himg : cx (D.F.coeff (2 * D.m)) ^ 2 = (q : ℂ) * cx (D.G.coeff (2 * D.m)) ^ 2 := by
      have h := congrArg cxHom hq
      rw [map_pow cxHom, map_mul cxHom, map_pow cxHom, map_ratCast cxHom] at h
      exact h
    rw [hcxa, hcxc] at himg
    have hre : ((cx (D.F.coeff (2 * D.m))).re) ^ 2
        = (q : ℝ) * ((cx (D.G.coeff (2 * D.m))).re) ^ 2 := by
      have hC : ((((cx (D.F.coeff (2 * D.m))).re) ^ 2 : ℝ) : ℂ)
          = (((q : ℝ) * ((cx (D.G.coeff (2 * D.m))).re) ^ 2 : ℝ) : ℂ) := by
        push_cast
        push_cast at himg
        linear_combination himg
      exact_mod_cast hC
    have hA2 : 0 < ((cx (D.F.coeff (2 * D.m))).re) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hane'))
    have hC2 : 0 < ((cx (D.G.coeff (2 * D.m))).re) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hcne'))
    have hqR : (0 : ℝ) < (q : ℝ) := by
      rcases lt_trichotomy (q : ℝ) 0 with h | h | h
      · exfalso; nlinarith [hre]
      · exfalso; rw [h, zero_mul] at hre; linarith
      · exact h
    exact_mod_cast hqR
  obtain ⟨τ, hτ0, x, y, hx, hy, hxy, -⟩ := D.infinite.nonempty
  refine conic_core hℓ hk hm D.F0 D.G0 D.degF (by rw [hmn]; exact D.degG) ?_
    ⟨τ, hτ0, x, y, hx, by rw [hmn]; exact hy, hxy⟩ hreal hid
  intro t ht
  have := D.matching t ht
  rw [← hmn] at this
  exact this

theorem TwoPoleData.not_equal_degree_of_conic_eval {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k)
    (D : TwoPoleData k ℓ) (hmn : D.m = D.n) (U W : K[X]) (hU : U.Monic) (hUdeg : U.natDegree = 2)
    (hWdeg : W.natDegree = 2)
    (hUW : ∀ τ : K, τ ≠ 0 →
      U.eval (D.F.eval τ / τ ^ D.m) = W.eval (D.G.eval τ / τ ^ D.n)) : False := by
  refine D.not_equal_degree_of_conic hℓ hk hmn U W hU hUdeg hWdeg ?_
  refine conicClear_eq_of_eval U W D.F D.G (fun τ hτ => ?_)
  rw [conicClear_eval _ (le_of_eq hUdeg) _ hτ, conicClear_eval _ (le_of_eq hWdeg) _ hτ,
    hUW τ hτ, hmn]

end JSP773
end
end

/- EqBAM3Fib -/
section
noncomputable section

namespace JSP773.EqB.M3F

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜] [DecidableEq 𝕜]

def qp (e2 e1 e0 : 𝕜) : 𝕜[X] := C e2 * X ^ 2 + C e1 * X + C e0

@[simp] lemma qp_coeff_two (e2 e1 e0 : 𝕜) : (qp e2 e1 e0).coeff 2 = e2 := by
  simp [qp, coeff_X_pow]

@[simp] lemma qp_coeff_one (e2 e1 e0 : 𝕜) : (qp e2 e1 e0).coeff 1 = e1 := by
  simp [qp, coeff_X_pow]

@[simp] lemma qp_coeff_zero (e2 e1 e0 : 𝕜) : (qp e2 e1 e0).coeff 0 = e0 := by
  simp [qp, coeff_X_pow]

lemma qp_natDegree_le (e2 e1 e0 : 𝕜) : (qp e2 e1 e0).natDegree ≤ 2 := natDegree_quadratic_le

lemma qp_natDegree {e2 : 𝕜} (h : e2 ≠ 0) (e1 e0 : 𝕜) : (qp e2 e1 e0).natDegree = 2 :=
  natDegree_quadratic h

lemma qp_monic (e1 e0 : 𝕜) : (qp 1 e1 e0).Monic := by
  rw [Monic, leadingCoeff, qp_natDegree one_ne_zero, qp_coeff_two]

lemma qp_eval (e2 e1 e0 y : 𝕜) : (qp e2 e1 e0).eval y = e2 * y ^ 2 + e1 * y + e0 := by
  simp only [qp, eval_add, eval_mul, eval_C, eval_pow, eval_X]

def lvl (F : 𝕜[X]) (m k : ℕ) (t : 𝕜) : ℕ :=
  ∑ i ∈ (Finset.Icc 1 k).filter (fun i : ℕ => (LTr.pencil F m ((i : ℕ) : 𝕜)).eval t = 0), i

lemma level_unique {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) {t : 𝕜} (ht : t ≠ 0) {i i' : ℕ}
    (h : (LTr.pencil F m (i : 𝕜)).eval t = 0) (h' : (LTr.pencil F m (i' : 𝕜)).eval t = 0) :
    i = i' := by
  rw [LTr.eval_pencil] at h h'
  have htm : (t : 𝕜) ^ m ≠ 0 := pow_ne_zero _ ht
  have key : ((i : 𝕜) - (i' : 𝕜)) * t ^ m = 0 := by linear_combination h - h'
  rcases mul_eq_zero.mp key with hh | hh
  · exact Nat.cast_injective (sub_eq_zero.mp hh)
  · exact absurd hh htm

lemma lvl_eq {F : 𝕜[X]} {m k : ℕ} (hm : 1 ≤ m) {t : 𝕜} (ht : t ≠ 0) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ k) (h : (LTr.pencil F m (i : 𝕜)).eval t = 0) :
    lvl F m k t = i := by
  have hsingle :
      (Finset.Icc 1 k).filter (fun j : ℕ => (LTr.pencil F m ((j : ℕ) : 𝕜)).eval t = 0)
        = ({i} : Finset ℕ) := by
    refine Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hik⟩, h⟩, fun j hj => ?_⟩
    exact level_unique hm ht (Finset.mem_filter.mp hj).2 h
  rw [lvl, hsingle, Finset.sum_singleton]

lemma lvl_spec {F : 𝕜[X]} {m k : ℕ} (hm : 1 ≤ m) {t : 𝕜} (ht : t ≠ 0)
    (hex : ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ (LTr.pencil F m (i : 𝕜)).eval t = 0) :
    1 ≤ lvl F m k t ∧ lvl F m k t ≤ k ∧
      (LTr.pencil F m ((lvl F m k t : ℕ) : 𝕜)).eval t = 0 := by
  obtain ⟨i, hi1, hik, h⟩ := hex
  rw [lvl_eq hm ht hi1 hik h]
  exact ⟨hi1, hik, h⟩

lemma ne_zero_of_mem_tmarks {F : 𝕜[X]} {m k : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (h0 : F.eval 0 ≠ 0) {t : 𝕜} (ht : t ∈ EqBA2.tmarks F k m) : t ≠ 0 := by
  rintro rfl
  exact EqBA2.zero_notMem_tmarks hm hF h0 k ht

lemma mem_tmarks_iff {F : 𝕜[X]} {m k : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) {t : 𝕜} :
    t ∈ EqBA2.tmarks F k m ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ (LTr.pencil F m (i : 𝕜)).eval t = 0 := by
  rw [EqBA2.mem_tmarks hm hF]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a + 1, by omega, by omega, by exact_mod_cast h⟩
  · rintro ⟨i, hi1, hik, h⟩
    refine ⟨i - 1, by omega, ?_⟩
    have : ((i - 1 + 1 : ℕ) : 𝕜) = (i : 𝕜) := by congr 1; omega
    rw [this]; exact h

lemma filter_eq_fib {F : 𝕜[X]} {m k : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (h0 : F.eval 0 ≠ 0) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    (EqBA2.tmarks F k m).filter (fun t => lvl F m k t = i) = (LTr.fib F m (i : 𝕜)).toFinset := by
  ext t
  rw [Finset.mem_filter, Multiset.mem_toFinset, LTr.fib,
    mem_roots (LTr.pencil_ne_zero hm hF _)]
  constructor
  · rintro ⟨ht, hlv⟩
    have ht0 : t ≠ 0 := ne_zero_of_mem_tmarks hm hF h0 ht
    obtain ⟨-, -, h3⟩ := lvl_spec hm ht0 ((mem_tmarks_iff hm hF).mp ht)
    rw [hlv] at h3
    exact h3
  · intro hroot
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [IsRoot, LTr.eval_pencil, zero_pow (by omega : m ≠ 0), mul_zero, add_zero] at hroot
      exact h0 hroot
    exact ⟨(mem_tmarks_iff hm hF).mpr ⟨i, hi1, hik, hroot⟩, lvl_eq hm ht0 hi1 hik hroot⟩

lemma sum_filter_moment {F : 𝕜[X]} {m k : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (h0 : F.eval 0 ≠ 0) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) (φ : 𝕜 → ℚ) :
    ∑ t ∈ (EqBA2.tmarks F k m).filter (fun t => lvl F m k t = i),
        ((rootMultiplicity t (LTr.pencil F m ((lvl F m k t : ℕ) : 𝕜)) : ℕ) : ℚ) * φ t
      = ((LTr.fib F m (i : 𝕜)).map φ).sum := by
  have hstep : ∑ t ∈ (EqBA2.tmarks F k m).filter (fun t => lvl F m k t = i),
      ((rootMultiplicity t (LTr.pencil F m ((lvl F m k t : ℕ) : 𝕜)) : ℕ) : ℚ) * φ t
      = ∑ t ∈ (LTr.fib F m (i : 𝕜)).toFinset,
          (LTr.fib F m (i : 𝕜)).count t • φ t := by
    rw [← filter_eq_fib hm hF h0 hi1 hik]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hlv := (Finset.mem_filter.mp ht).2
    rw [hlv, nsmul_eq_mul, LTr.fib, count_roots]
  rw [hstep, Finset.sum_multiset_map_count]

private lemma msum_neg (s : Multiset 𝕜) (h : 𝕜 → 𝕜) :
    (s.map (fun t => -h t)).sum = -(s.map h).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring

lemma level_cast {G : 𝕜[X]} {n l : ℕ} (hn : 1 ≤ n) {t : 𝕜} (ht : t ≠ 0)
    (hex : ∃ j : ℕ, 1 ≤ j ∧ j ≤ l ∧ (LTr.pencil G n (j : 𝕜)).eval t = 0) :
    ((lvl G n l t : ℕ) : 𝕜) = -(G.eval t / t ^ n) := by
  obtain ⟨-, -, h3⟩ := lvl_spec hn ht hex
  rw [LTr.eval_pencil] at h3
  have htn : (t : 𝕜) ^ n ≠ 0 := pow_ne_zero _ ht
  field_simp
  linear_combination h3

lemma moment_one_cast {F G : 𝕜[X]} {m n l : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) (hn : 1 ≤ n) {x : 𝕜}
    (hmk : ∀ t ∈ LTr.fib F m x,
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ l ∧ (LTr.pencil G n (j : 𝕜)).eval t = 0) :
    (((((LTr.fib F m x).map (fun t => ((lvl G n l t : ℕ) : ℚ))).sum : ℚ)) : 𝕜)
      = -(LTr.ltr F m G n x) := by
  rw [show ((((LTr.fib F m x).map (fun t => ((lvl G n l t : ℕ) : ℚ))).sum : ℚ) : 𝕜)
      = (((LTr.fib F m x).map (fun t => ((lvl G n l t : ℕ) : ℚ))).map
          (fun r : ℚ => (r : 𝕜))).sum from map_multiset_sum (Rat.castHom 𝕜).toAddMonoidHom _,
    Multiset.map_map]
  rw [LTr.ltr, ← msum_neg]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun t ht => ?_)
  have ht0 := LTr.ne_zero_of_mem_fib hm hF hF0 ht
  have h := level_cast (G := G) (n := n) (l := l) hn ht0 (hmk t ht)
  simpa using h

lemma moment_two_cast {F G : 𝕜[X]} {m n l : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) (hn : 1 ≤ n) {x : 𝕜}
    (hmk : ∀ t ∈ LTr.fib F m x,
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ l ∧ (LTr.pencil G n (j : 𝕜)).eval t = 0) :
    (((((LTr.fib F m x).map (fun t => ((lvl G n l t : ℕ) : ℚ) ^ 2)).sum : ℚ)) : 𝕜)
      = LTr.ltr F m (G ^ 2) (2 * n) x := by
  rw [show ((((LTr.fib F m x).map (fun t => ((lvl G n l t : ℕ) : ℚ) ^ 2)).sum : ℚ) : 𝕜)
      = (((LTr.fib F m x).map (fun t => ((lvl G n l t : ℕ) : ℚ) ^ 2)).map
          (fun r : ℚ => (r : 𝕜))).sum from map_multiset_sum (Rat.castHom 𝕜).toAddMonoidHom _,
    Multiset.map_map, LTr.ltr]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun t ht => ?_)
  have ht0 := LTr.ne_zero_of_mem_fib hm hF hF0 ht
  have htn : (t : 𝕜) ^ n ≠ 0 := pow_ne_zero _ ht0
  have h := level_cast (G := G) (n := n) (l := l) hn ht0 (hmk t ht)
  simp only [Function.comp_apply, Rat.cast_pow, Rat.cast_natCast]
  rw [show (((lvl G n l t : ℕ) : 𝕜)) = -(G.eval t / t ^ n) from h, eval_pow,
    show 2 * n = n * 2 from Nat.mul_comm 2 n, pow_mul]
  field_simp

lemma quad_descend {k : ℕ} (hk : 3 ≤ k) (v : ℕ → ℚ) (Aq Bq Cq : 𝕜)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ k → ((v i : ℚ) : 𝕜) = Aq + Bq * (i : 𝕜) + Cq * (i : 𝕜) ^ 2) :
    ∃ aa bb cc : ℚ, ((aa : ℚ) : 𝕜) = Aq ∧ ((bb : ℚ) : 𝕜) = Bq ∧ ((cc : ℚ) : 𝕜) = Cq ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ k → v i = aa + bb * (i : ℚ) + cc * (i : ℚ) ^ 2 := by
  have h1 := h 1 (by omega) (by omega)
  have h2 := h 2 (by omega) (by omega)
  have h3 := h 3 (by omega) (by omega)
  push_cast at h1 h2 h3
  refine ⟨3 * v 1 - 3 * v 2 + v 3, (-5 * v 1 + 8 * v 2 - 3 * v 3) / 2,
    (v 1 - 2 * v 2 + v 3) / 2, ?_, ?_, ?_, fun i hi1 hik => ?_⟩
  · push_cast
    linear_combination 3 * h1 - 3 * h2 + h3
  · push_cast
    linear_combination (-5 * h1 + 8 * h2 - 3 * h3) / 2
  · push_cast
    linear_combination (h1 - 2 * h2 + h3) / 2
  · have hi := h i hi1 hik
    refine Rat.cast_injective (α := 𝕜) ?_
    push_cast
    push_cast at hi
    linear_combination hi + (-3 + (5 / 2) * (i : 𝕜) - (1 / 2) * (i : 𝕜) ^ 2) * h1
      + (3 - 4 * (i : 𝕜) + (i : 𝕜) ^ 2) * h2
      + (-1 + (3 / 2) * (i : 𝕜) - (1 / 2) * (i : 𝕜) ^ 2) * h3

lemma tmarks_card_ge {F : 𝕜[X]} {m k : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (h0 : F.eval 0 ≠ 0) : 2 * m * k ≤ (EqBA2.tmarks F k m).card + 2 * m := by
  have hdeg : (EqBA2.tgrid F k m).natDegree = 2 * m * k := by
    rw [EqBA2.tgrid, natDegree_prod _ _ (fun a _ => LTr.pencil_ne_zero hm hF _),
      Finset.sum_congr rfl (fun a _ => LTr.pencil_natDegree hm hF ((a + 1 : ℕ) : 𝕜)),
      Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
  have hsum := EqBA2.sum_rootMultiplicity_eq (EqBA2.tgrid_ne_zero hm hF k)
    (EqBA2.tmarks F k m) (le_refl _)
  have hone : ∀ t ∈ EqBA2.tmarks F k m,
      rootMultiplicity t (EqBA2.tgrid F k m) = rootMultiplicity t (LTr.ram F m) + 1 := by
    intro t ht
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact EqBA2.zero_notMem_tmarks hm hF h0 k ht
    rw [EqBA2.mult_tgrid hm hF k ht0, if_pos ht]
  rw [Finset.sum_congr rfl hone, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    mul_one, hdeg] at hsum
  have hram : ∑ t ∈ EqBA2.tmarks F k m, rootMultiplicity t (LTr.ram F m) ≤ 2 * m := by
    calc ∑ t ∈ EqBA2.tmarks F k m, rootMultiplicity t (LTr.ram F m)
        = ∑ t ∈ EqBA2.tmarks F k m, (LTr.ram F m).roots.count t :=
          Finset.sum_congr rfl fun t _ => (count_roots _).symm
      _ ≤ Multiset.card (LTr.ram F m).roots := Fibre.sum_count_le _ _
      _ ≤ (LTr.ram F m).natDegree := card_roots' _
      _ ≤ 2 * m := LTr.ram_natDegree_le hm hF
  omega

lemma conicClear_natDegree_le {F : 𝕜[X]} {m : ℕ} (hF : F.natDegree = 2 * m) (U : 𝕜[X]) :
    (EqB.M3.conicClear m U F).natDegree ≤ 4 * m := by
  have e1 : (C (U.coeff 2) * F ^ 2).natDegree ≤ 4 * m := by
    refine (natDegree_C_mul_le _ _).trans ?_
    refine natDegree_pow_le.trans ?_
    rw [hF]
    omega
  have e2 : (C (U.coeff 1) * F * X ^ m).natDegree ≤ 4 * m := by
    refine natDegree_mul_le.trans ?_
    have h1 : (C (U.coeff 1) * F).natDegree ≤ 2 * m :=
      (natDegree_C_mul_le _ _).trans (le_of_eq hF)
    rw [natDegree_X_pow]
    omega
  have e3 : (C (U.coeff 0) * X ^ (2 * m)).natDegree ≤ 4 * m := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    omega
  rw [EqB.M3.conicClear]
  exact (natDegree_add_le _ _).trans
    ((max_le ((natDegree_add_le _ _).trans (max_le e1 e2)) e3))

lemma conicClear_coeff_top {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (U : 𝕜[X]) :
    (EqB.M3.conicClear m U F).coeff (4 * m) = U.coeff 2 * F.coeff (2 * m) ^ 2 := by
  have h1 : (C (U.coeff 2) * F ^ 2).coeff (4 * m) = U.coeff 2 * F.coeff (2 * m) ^ 2 := by
    rw [coeff_C_mul, sq, show 4 * m = 2 * m + 2 * m from by omega,
      coeff_mul_add_eq_of_natDegree_le (le_of_eq hF) (le_of_eq hF), sq]
  have h2 : (C (U.coeff 1) * F * X ^ m).coeff (4 * m) = 0 := by
    have hz : F.coeff (4 * m - m) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [hF]; omega)
    rw [coeff_mul_X_pow', if_pos (by omega), coeff_C_mul, hz, mul_zero]
  have h3 : (C (U.coeff 0) * X ^ (2 * m)).coeff (4 * m) = 0 := by
    rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  rw [EqB.M3.conicClear, coeff_add, coeff_add, h1, h2, h3, add_zero, add_zero]

def mkAvg {F G : 𝕜[X]} {k l m : ℕ} (hl3 : 3 ≤ l) (hk3 : 3 ≤ k) (hm : 1 ≤ m)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hEeq : EqBA2.tmarks F k m = EqBA2.tmarks G l m) : M3A.Avg 𝕜 where
  E := EqBA2.tmarks F k m
  a := lvl F m k
  b := lvl G m l
  p := fun t => ((rootMultiplicity t (LTr.pencil F m ((lvl F m k t : ℕ) : 𝕜)) : ℕ) : ℚ)
  q := fun t => ((rootMultiplicity t (LTr.pencil G m ((lvl G m l t : ℕ) : 𝕜)) : ℕ) : ℚ)
  k := k
  l := l
  M := 2 * (m : ℚ)
  hk := hk3
  hl := hl3
  hM := by
    have hmq : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
    linarith
  hp := by
    intro t ht
    have ht0 := ne_zero_of_mem_tmarks hm hF hF0 ht
    have h := (lvl_spec hm ht0 ((mem_tmarks_iff hm hF).mp ht)).2.2
    have hpos := (rootMultiplicity_pos (LTr.pencil_ne_zero hm hF _)).mpr h
    exact_mod_cast hpos
  hq := by
    intro t ht
    have ht0 := ne_zero_of_mem_tmarks hm hF hF0 ht
    have h := (lvl_spec hm ht0 ((mem_tmarks_iff hm hG).mp (hEeq ▸ ht))).2.2
    have hpos := (rootMultiplicity_pos (LTr.pencil_ne_zero hm hG _)).mpr h
    exact_mod_cast hpos
  ha := fun t ht =>
    ⟨(lvl_spec hm (ne_zero_of_mem_tmarks hm hF hF0 ht) ((mem_tmarks_iff hm hF).mp ht)).1,
     (lvl_spec hm (ne_zero_of_mem_tmarks hm hF hF0 ht) ((mem_tmarks_iff hm hF).mp ht)).2.1⟩
  hb := fun t ht =>
    ⟨(lvl_spec hm (ne_zero_of_mem_tmarks hm hF hF0 ht)
        ((mem_tmarks_iff hm hG).mp (hEeq ▸ ht))).1,
     (lvl_spec hm (ne_zero_of_mem_tmarks hm hF hF0 ht)
        ((mem_tmarks_iff hm hG).mp (hEeq ▸ ht))).2.1⟩
  hfa := by
    intro i hi1 hik
    have h := sum_filter_moment hm hF hF0 hi1 hik (fun _ => (1 : ℚ))
    simp only [mul_one] at h
    rw [h, Multiset.map_const', Multiset.sum_replicate, LTr.fib_card hm hF, nsmul_eq_mul, mul_one]
    push_cast
    ring
  hfb := by
    intro j hj1 hjl
    rw [hEeq]
    have h := sum_filter_moment hm hG hG0 hj1 hjl (fun _ => (1 : ℚ))
    simp only [mul_one] at h
    rw [h, Multiset.map_const', Multiset.sum_replicate, LTr.fib_card hm hG, nsmul_eq_mul, mul_one]
    push_cast
    ring

theorem conic_of_matching {F G : 𝕜[X]} {k l m : ℕ} (hl : 3 ≤ l) (hk : l ≤ k)
    (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
        (∏ j ∈ Finset.Icc 1 l, (G.eval τ + (j : 𝕜) * τ ^ m)) = 0))
    (hsq : ∀ q : ℚ, (q : 𝕜) =
        (((G.leadingCoeff / F.leadingCoeff) ^ 2 - (G.eval 0 / F.eval 0) ^ 2)
          / (2 * (G.leadingCoeff / F.leadingCoeff) * (G.eval 0 / F.eval 0))) ^ 2 → 0 ≤ q) :
    ∃ U W : 𝕜[X], U.Monic ∧ U.natDegree = 2 ∧ W.natDegree = 2 ∧
      M3.conicClear m U F = M3.conicClear m W G := by
  classical
  have hk3 : 3 ≤ k := le_trans hl hk
  have hra : F.leadingCoeff ≠ 0 := LTr.lc_ne_zero hm hF
  have hrc : G.leadingCoeff ≠ 0 := LTr.lc_ne_zero hm hG
  have hFc : F.coeff (2 * m) = F.leadingCoeff := by rw [leadingCoeff, hF]
  have hGc : G.coeff (2 * m) = G.leadingCoeff := by rw [leadingCoeff, hG]
  have hmne : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2mne : (2 * (m : 𝕜)) ≠ 0 := mul_ne_zero two_ne_zero hmne

  have hEeq : EqBA2.tmarks F k m = EqBA2.tmarks G l m := by
    have hprod : ∀ (P : 𝕜[X]) (N : ℕ) (t : 𝕜),
        (∃ i : ℕ, 1 ≤ i ∧ i ≤ N ∧ (LTr.pencil P m (i : 𝕜)).eval t = 0)
          ↔ (∏ i ∈ Finset.Icc 1 N, (P.eval t + (i : 𝕜) * t ^ m)) = 0 := by
      intro P N t
      rw [Finset.prod_eq_zero_iff]
      constructor
      · rintro ⟨i, h1, h2, h3⟩
        exact ⟨i, Finset.mem_Icc.mpr ⟨h1, h2⟩, by rw [← LTr.eval_pencil]; exact h3⟩
      · rintro ⟨i, hi, h3⟩
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
        exact ⟨i, h1, h2, by rw [LTr.eval_pencil]; exact h3⟩
    ext t
    by_cases ht0 : t = 0
    · subst ht0
      constructor
      · intro h; exact absurd h (EqBA2.zero_notMem_tmarks hm hF hF0 k)
      · intro h; exact absurd h (EqBA2.zero_notMem_tmarks hm hG hG0 l)
    · rw [mem_tmarks_iff hm hF, mem_tmarks_iff hm hG, hprod F k t, hprod G l t, hmatch t ht0]

  obtain ⟨A, hAE, hAa, hAb, hAp, hAq, hAk, hAl, hAM⟩ :
      ∃ A : M3A.Avg 𝕜, A.E = EqBA2.tmarks F k m ∧ A.a = lvl F m k ∧ A.b = lvl G m l ∧
        A.p = (fun t => ((rootMultiplicity t (LTr.pencil F m ((lvl F m k t : ℕ) : 𝕜)) : ℕ) : ℚ)) ∧
        A.q = (fun t => ((rootMultiplicity t (LTr.pencil G m ((lvl G m l t : ℕ) : 𝕜)) : ℕ) : ℚ)) ∧
        A.k = k ∧ A.l = l ∧ A.M = 2 * (m : ℚ) :=
    ⟨mkAvg hl hk3 hm hF hG hF0 hG0 hEeq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hSval : ∀ (w : ℕ → ℚ) (i : ℕ), A.S w i
      = (∑ t ∈ (EqBA2.tmarks F k m).filter (fun t => lvl F m k t = i),
          ((rootMultiplicity t (LTr.pencil F m ((lvl F m k t : ℕ) : 𝕜)) : ℕ) : ℚ)
            * w (lvl G m l t)) / (2 * (m : ℚ)) := by
    intro w i
    simp only [M3A.Avg.S, hAE, hAa, hAb, hAp, hAM]
  have hTval : ∀ (v : ℕ → ℚ) (j : ℕ), A.T v j
      = (∑ t ∈ (EqBA2.tmarks G l m).filter (fun t => lvl G m l t = j),
          ((rootMultiplicity t (LTr.pencil G m ((lvl G m l t : ℕ) : 𝕜)) : ℕ) : ℚ)
            * v (lvl F m k t)) / (2 * (m : ℚ)) := by
    intro v j
    simp only [M3A.Avg.T, hAE, hAa, hAb, hAq, hAM, hEeq]

  have hmkG : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ t ∈ LTr.fib F m ((i : ℕ) : 𝕜),
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ l ∧ (LTr.pencil G m ((j : ℕ) : 𝕜)).eval t = 0 := by
    intro i hi1 hik t ht
    have hroot : (LTr.pencil F m ((i : ℕ) : 𝕜)).eval t = 0 :=
      (mem_roots (LTr.pencil_ne_zero hm hF _)).mp ht
    have htm : t ∈ EqBA2.tmarks F k m := (mem_tmarks_iff hm hF).mpr ⟨i, hi1, hik, hroot⟩
    exact (mem_tmarks_iff hm hG).mp (hEeq ▸ htm)
  have hmkF : ∀ j : ℕ, 1 ≤ j → j ≤ l → ∀ t ∈ LTr.fib G m ((j : ℕ) : 𝕜),
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ (LTr.pencil F m ((i : ℕ) : 𝕜)).eval t = 0 := by
    intro j hj1 hjl t ht
    have hroot : (LTr.pencil G m ((j : ℕ) : 𝕜)).eval t = 0 :=
      (mem_roots (LTr.pencil_ne_zero hm hG _)).mp ht
    have htm : t ∈ EqBA2.tmarks G l m := (mem_tmarks_iff hm hG).mpr ⟨j, hj1, hjl, hroot⟩
    exact (mem_tmarks_iff hm hF).mp (hEeq ▸ htm)

  obtain ⟨u1, hu1⟩ := LTr.ltr_affine hm hF hF0 (A := G) (le_of_eq hG)
  have hu1' : ∀ x : 𝕜, LTr.ltr F m G m x
      = u1 + -(m : 𝕜) * (G.leadingCoeff / F.leadingCoeff + G.eval 0 / F.eval 0) * x := by
    intro x; rw [hu1 x, hGc, coeff_zero_eq_eval_zero]
  obtain ⟨b1, a1, z1, hb1, ha1, hz1, hS1'⟩ := quad_descend (𝕜 := 𝕜) (k := k) hk3
    (fun i => A.S M3A.lev1 i) (-u1 / (2 * (m : 𝕜)))
    ((G.leadingCoeff / F.leadingCoeff + G.eval 0 / F.eval 0) / 2) 0 (by
      intro i hi1 hik
      have e1 : A.S M3A.lev1 i
          = (((LTr.fib F m ((i : ℕ) : 𝕜)).map (fun t => ((lvl G m l t : ℕ) : ℚ))).sum)
              / (2 * (m : ℚ)) := by
        rw [hSval M3A.lev1 i]
        congr 1
        simpa using sum_filter_moment hm hF hF0 hi1 hik (fun t => ((lvl G m l t : ℕ) : ℚ))
      rw [e1, Rat.cast_div, moment_one_cast (G := G) (l := l) hm hF hF0 hm (hmkG i hi1 hik),
        hu1' ((i : ℕ) : 𝕜)]
      push_cast
      field_simp
      try ring)
  have hz1' : z1 = 0 := Rat.cast_injective (α := 𝕜) (by rw [hz1]; simp)
  have hS1 : ∀ i, 1 ≤ i → i ≤ A.k → A.S M3A.lev1 i = b1 + a1 * (i : ℚ) := by
    intro i hi1 hik
    rw [hAk] at hik
    have h := hS1' i hi1 hik
    rw [hz1'] at h
    simpa using h
  have hG2deg : (G ^ 2).natDegree ≤ 4 * m := by
    refine natDegree_pow_le.trans ?_
    rw [hG]; omega
  obtain ⟨u2, v2, hu2⟩ := LTr.ltr_quadratic hm hF hF0 (A := G ^ 2) hG2deg
  have hG2top : (G ^ 2).coeff (4 * m) = G.leadingCoeff ^ 2 := by
    rw [sq, show 4 * m = 2 * m + 2 * m from by omega,
      coeff_mul_add_eq_of_natDegree_le (le_of_eq hG) (le_of_eq hG), hGc, sq]
  have hG2zero : (G ^ 2).coeff 0 = (G.eval 0) ^ 2 := by
    rw [sq, mul_coeff_zero, coeff_zero_eq_eval_zero, sq]
  have hu2' : ∀ x : 𝕜, LTr.ltr F m (G ^ 2) (2 * m) x
      = u2 + v2 * x
        + (m : 𝕜) * (G.leadingCoeff ^ 2 / F.leadingCoeff ^ 2
            + (G.eval 0) ^ 2 / (F.eval 0) ^ 2) * x ^ 2 := by
    intro x; rw [hu2 x, hG2top, hG2zero]
  obtain ⟨d1, c1, l1, hd1, hc1, hl1, hS2'⟩ := quad_descend (𝕜 := 𝕜) (k := k) hk3
    (fun i => A.S M3A.lev2 i) (u2 / (2 * (m : 𝕜))) (v2 / (2 * (m : 𝕜)))
    (((G.leadingCoeff / F.leadingCoeff) ^ 2 + (G.eval 0 / F.eval 0) ^ 2) / 2) (by
      intro i hi1 hik
      have e1 : A.S M3A.lev2 i
          = (((LTr.fib F m ((i : ℕ) : 𝕜)).map (fun t => ((lvl G m l t : ℕ) : ℚ) ^ 2)).sum)
              / (2 * (m : ℚ)) := by
        rw [hSval M3A.lev2 i]
        congr 1
        simpa using sum_filter_moment hm hF hF0 hi1 hik (fun t => ((lvl G m l t : ℕ) : ℚ) ^ 2)
      rw [e1, Rat.cast_div, moment_two_cast (G := G) (l := l) hm hF hF0 hm (hmkG i hi1 hik),
        hu2' ((i : ℕ) : 𝕜)]
      push_cast
      field_simp
      try ring)
  have hS2 : ∀ i, 1 ≤ i → i ≤ A.k →
      A.S M3A.lev2 i = d1 + c1 * (i : ℚ) + l1 * (i : ℚ) ^ 2 := by
    intro i hi1 hik
    rw [hAk] at hik
    exact hS2' i hi1 hik

  obtain ⟨w1, hw1⟩ := LTr.ltr_affine hm hG hG0 (A := F) (le_of_eq hF)
  have hw1' : ∀ x : 𝕜, LTr.ltr G m F m x
      = w1 + -(m : 𝕜) * (F.leadingCoeff / G.leadingCoeff + F.eval 0 / G.eval 0) * x := by
    intro x; rw [hw1 x, hFc, coeff_zero_eq_eval_zero]
  obtain ⟨b2, a2, z2, hb2, ha2, hz2, hT1'⟩ := quad_descend (𝕜 := 𝕜) (k := l) hl
    (fun j => A.T M3A.lev1 j) (-w1 / (2 * (m : 𝕜)))
    ((F.leadingCoeff / G.leadingCoeff + F.eval 0 / G.eval 0) / 2) 0 (by
      intro j hj1 hjl
      have e1 : A.T M3A.lev1 j
          = (((LTr.fib G m ((j : ℕ) : 𝕜)).map (fun t => ((lvl F m k t : ℕ) : ℚ))).sum)
              / (2 * (m : ℚ)) := by
        rw [hTval M3A.lev1 j]
        congr 1
        simpa using sum_filter_moment hm hG hG0 hj1 hjl (fun t => ((lvl F m k t : ℕ) : ℚ))
      rw [e1, Rat.cast_div, moment_one_cast (G := F) (l := k) hm hG hG0 hm (hmkF j hj1 hjl),
        hw1' ((j : ℕ) : 𝕜)]
      push_cast
      field_simp
      try ring)
  have hz2' : z2 = 0 := Rat.cast_injective (α := 𝕜) (by rw [hz2]; simp)
  have hT1 : ∀ j, 1 ≤ j → j ≤ A.l → A.T M3A.lev1 j = b2 + a2 * (j : ℚ) := by
    intro j hj1 hjl
    rw [hAl] at hjl
    have h := hT1' j hj1 hjl
    rw [hz2'] at h
    simpa using h
  have hF2deg : (F ^ 2).natDegree ≤ 4 * m := by
    refine natDegree_pow_le.trans ?_
    rw [hF]; omega
  obtain ⟨w2, x2, hw2⟩ := LTr.ltr_quadratic hm hG hG0 (A := F ^ 2) hF2deg
  have hF2top : (F ^ 2).coeff (4 * m) = F.leadingCoeff ^ 2 := by
    rw [sq, show 4 * m = 2 * m + 2 * m from by omega,
      coeff_mul_add_eq_of_natDegree_le (le_of_eq hF) (le_of_eq hF), hFc, sq]
  have hF2zero : (F ^ 2).coeff 0 = (F.eval 0) ^ 2 := by
    rw [sq, mul_coeff_zero, coeff_zero_eq_eval_zero, sq]
  have hw2' : ∀ x : 𝕜, LTr.ltr G m (F ^ 2) (2 * m) x
      = w2 + x2 * x
        + (m : 𝕜) * (F.leadingCoeff ^ 2 / G.leadingCoeff ^ 2
            + (F.eval 0) ^ 2 / (G.eval 0) ^ 2) * x ^ 2 := by
    intro x; rw [hw2 x, hF2top, hF2zero]
  obtain ⟨d2, c2, l2, hd2, hc2, hl2, hT2'⟩ := quad_descend (𝕜 := 𝕜) (k := l) hl
    (fun j => A.T M3A.lev2 j) (w2 / (2 * (m : 𝕜))) (x2 / (2 * (m : 𝕜)))
    (((F.leadingCoeff / G.leadingCoeff) ^ 2 + (F.eval 0 / G.eval 0) ^ 2) / 2) (by
      intro j hj1 hjl
      have e1 : A.T M3A.lev2 j
          = (((LTr.fib G m ((j : ℕ) : 𝕜)).map (fun t => ((lvl F m k t : ℕ) : ℚ) ^ 2)).sum)
              / (2 * (m : ℚ)) := by
        rw [hTval M3A.lev2 j]
        congr 1
        simpa using sum_filter_moment hm hG hG0 hj1 hjl (fun t => ((lvl F m k t : ℕ) : ℚ) ^ 2)
      rw [e1, Rat.cast_div, moment_two_cast (G := F) (l := k) hm hG hG0 hm (hmkF j hj1 hjl),
        hw2' ((j : ℕ) : 𝕜)]
      push_cast
      field_simp
      try ring)
  have hT2 : ∀ j, 1 ≤ j → j ≤ A.l →
      A.T M3A.lev2 j = d2 + c2 * (j : ℚ) + l2 * (j : ℚ) ^ 2 := by
    intro j hj1 hjl
    rw [hAl] at hjl
    exact hT2' j hj1 hjl

  obtain ⟨hlamle, hcond⟩ := A.main hS1 hS2 hT1 hT2
  have hzsq : ((l1 * l2 - 1 : ℚ) : 𝕜)
      = (((G.leadingCoeff / F.leadingCoeff) ^ 2 - (G.eval 0 / F.eval 0) ^ 2)
          / (2 * (G.leadingCoeff / F.leadingCoeff) * (G.eval 0 / F.eval 0))) ^ 2 := by
    push_cast
    rw [hl1, hl2]
    field_simp
    ring
  have hlam1 : l1 * l2 = 1 := by
    have h0 := hsq (l1 * l2 - 1) hzsq
    linarith
  have hz : (((G.leadingCoeff / F.leadingCoeff) ^ 2 - (G.eval 0 / F.eval 0) ^ 2)
      / (2 * (G.leadingCoeff / F.leadingCoeff) * (G.eval 0 / F.eval 0))) = 0 := by
    have h2 : (((G.leadingCoeff / F.leadingCoeff) ^ 2 - (G.eval 0 / F.eval 0) ^ 2)
        / (2 * (G.leadingCoeff / F.leadingCoeff) * (G.eval 0 / F.eval 0))) ^ 2 = 0 := by
      rw [← hzsq, hlam1]; simp
    exact (pow_eq_zero_iff (two_ne_zero)).mp h2
  have hAB : (G.leadingCoeff / F.leadingCoeff) ^ 2 = (G.eval 0 / F.eval 0) ^ 2 := by
    rcases div_eq_zero_iff.mp hz with h | h
    · linear_combination h
    · exact absurd h (by
        refine mul_ne_zero (mul_ne_zero two_ne_zero (div_ne_zero hrc hra)) (div_ne_zero hG0 hF0))
  have hABinv : (F.leadingCoeff / G.leadingCoeff) ^ 2 = (F.eval 0 / G.eval 0) ^ 2 := by
    have e1 : ((G.leadingCoeff / F.leadingCoeff) ^ 2)⁻¹ = (F.leadingCoeff / G.leadingCoeff) ^ 2 := by
      rw [← inv_pow, inv_div]
    have e2 : ((G.eval 0 / F.eval 0) ^ 2)⁻¹ = (F.eval 0 / G.eval 0) ^ 2 := by
      rw [← inv_pow, inv_div]
    rw [← e1, ← e2, hAB]
  have hl2val : ((l2 : ℚ) : 𝕜) = (F.leadingCoeff / G.leadingCoeff) ^ 2 := by
    rw [hl2, ← hABinv]; ring
  have hl2ne : ((l2 : ℚ) : 𝕜) ≠ 0 := by
    rw [hl2val]
    exact pow_ne_zero _ (div_ne_zero hra hrc)
  have hcoefftop : F.leadingCoeff ^ 2 = ((l2 : ℚ) : 𝕜) * G.leadingCoeff ^ 2 := by
    rw [hl2val, div_pow]
    field_simp

  obtain ⟨g, hgpt⟩ := hcond hlam1
  refine ⟨qp 1 (-(g : 𝕜)) 0,
    qp ((l2 : ℚ) : 𝕜) (-(((c2 : ℚ) : 𝕜) + (g : 𝕜) * ((a2 : ℚ) : 𝕜)))
      (((d2 : ℚ) : 𝕜) + (g : 𝕜) * ((b2 : ℚ) : 𝕜)),
    qp_monic _ _, qp_natDegree one_ne_zero _ _, qp_natDegree hl2ne _ _, ?_⟩
  have hpt : ∀ t ∈ EqBA2.tmarks F k m,
      (M3.conicClear m (qp 1 (-(g : 𝕜)) 0) F).eval t
        = (M3.conicClear m (qp ((l2 : ℚ) : 𝕜) (-(((c2 : ℚ) : 𝕜) + (g : 𝕜) * ((a2 : ℚ) : 𝕜)))
            (((d2 : ℚ) : 𝕜) + (g : 𝕜) * ((b2 : ℚ) : 𝕜))) G).eval t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_zero_of_mem_tmarks hm hF hF0 ht
    rw [M3.conicClear_eval m (qp_natDegree_le _ _ _) F ht0,
      M3.conicClear_eval m (qp_natDegree_le _ _ _) G ht0]
    congr 1
    rw [qp_eval, qp_eval]
    have hiF := level_cast (G := F) (n := m) (l := k) hm ht0 ((mem_tmarks_iff hm hF).mp ht)
    have hjG := level_cast (G := G) (n := m) (l := l) hm ht0
      ((mem_tmarks_iff hm hG).mp (hEeq ▸ ht))
    have hgq := hgpt t (hAE ▸ ht)
    rw [hAa, hAb] at hgq
    have hgk : ((lvl F m k t : ℕ) : 𝕜) ^ 2 + (g : 𝕜) * ((lvl F m k t : ℕ) : 𝕜)
        = ((l2 : ℚ) : 𝕜) * ((lvl G m l t : ℕ) : 𝕜) ^ 2
          + (((c2 : ℚ) : 𝕜) + (g : 𝕜) * ((a2 : ℚ) : 𝕜)) * ((lvl G m l t : ℕ) : 𝕜)
          + (((d2 : ℚ) : 𝕜) + (g : 𝕜) * ((b2 : ℚ) : 𝕜)) := by
      have h := congrArg (fun r : ℚ => (r : 𝕜)) hgq
      push_cast at h
      push_cast
      linear_combination h
    rw [hiF, hjG] at hgk
    linear_combination hgk

  have hzero : M3.conicClear m (qp 1 (-(g : 𝕜)) 0) F
      - M3.conicClear m (qp ((l2 : ℚ) : 𝕜) (-(((c2 : ℚ) : 𝕜) + (g : 𝕜) * ((a2 : ℚ) : 𝕜)))
          (((d2 : ℚ) : 𝕜) + (g : 𝕜) * ((b2 : ℚ) : 𝕜))) G = 0 := by
    by_contra hne
    have hdeg : (M3.conicClear m (qp 1 (-(g : 𝕜)) 0) F
        - M3.conicClear m (qp ((l2 : ℚ) : 𝕜) (-(((c2 : ℚ) : 𝕜) + (g : 𝕜) * ((a2 : ℚ) : 𝕜)))
            (((d2 : ℚ) : 𝕜) + (g : 𝕜) * ((b2 : ℚ) : 𝕜))) G).natDegree ≤ 4 * m :=
      (natDegree_sub_le _ _).trans
        (max_le (conicClear_natDegree_le hF _) (conicClear_natDegree_le hG _))
    have hctop : (M3.conicClear m (qp 1 (-(g : 𝕜)) 0) F
        - M3.conicClear m (qp ((l2 : ℚ) : 𝕜) (-(((c2 : ℚ) : 𝕜) + (g : 𝕜) * ((a2 : ℚ) : 𝕜)))
            (((d2 : ℚ) : 𝕜) + (g : 𝕜) * ((b2 : ℚ) : 𝕜))) G).coeff (4 * m) = 0 := by
      rw [coeff_sub, conicClear_coeff_top hm hF, conicClear_coeff_top hm hG, qp_coeff_two,
        qp_coeff_two, hFc, hGc, one_mul, sub_eq_zero]
      exact hcoefftop
    have hdeg' : (M3.conicClear m (qp 1 (-(g : 𝕜)) 0) F
        - M3.conicClear m (qp ((l2 : ℚ) : 𝕜) (-(((c2 : ℚ) : 𝕜) + (g : 𝕜) * ((a2 : ℚ) : 𝕜)))
            (((d2 : ℚ) : 𝕜) + (g : 𝕜) * ((b2 : ℚ) : 𝕜))) G).natDegree < 4 * m := by
      rcases lt_or_eq_of_le hdeg with h | h
      · exact h
      · exact absurd (leadingCoeff_eq_zero.mp (by rw [leadingCoeff, h, hctop])) hne
    have hsub : EqBA2.tmarks F k m
        ⊆ (M3.conicClear m (qp 1 (-(g : 𝕜)) 0) F
            - M3.conicClear m (qp ((l2 : ℚ) : 𝕜) (-(((c2 : ℚ) : 𝕜) + (g : 𝕜) * ((a2 : ℚ) : 𝕜)))
                (((d2 : ℚ) : 𝕜) + (g : 𝕜) * ((b2 : ℚ) : 𝕜))) G).roots.toFinset := by
      intro t ht
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, sub_eq_zero]
      exact hpt t ht
    have hcard : (EqBA2.tmarks F k m).card ≤ _ :=
      le_trans (Finset.card_le_card hsub)
        (le_trans (Multiset.toFinset_card_le _) (card_roots' _))
    have hbig := tmarks_card_ge (F := F) (m := m) (k := k) hm hF hF0
    have h3 : 2 * m * 3 ≤ 2 * m * k := Nat.mul_le_mul_left _ hk3
    omega
  exact sub_eq_zero.mp hzero

end JSP773.EqB.M3F
end
end

/- EqBAM3 -/
section
noncomputable section

namespace JSP773.EqB

open OAI.NumberTheory.Vojta.Unbounded.Four Polynomial

open scoped Classical

theorem twoPole_not_equal_degree {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k)
    (D : TwoPoleData k ℓ) (h : D.m = D.n) : False := by
  have hG : D.G.natDegree = 2 * D.m := by rw [D.degG, h]

  have hmatch : ∀ τ : K, τ ≠ 0 →
      ((∏ i ∈ Finset.Icc 1 k, (D.F.eval τ + (i : K) * τ ^ D.m)) = 0 ↔
        (∏ j ∈ Finset.Icc 1 ℓ, (D.G.eval τ + (j : K) * τ ^ D.m)) = 0) := by
    intro τ hτ
    have hmt := D.matching τ hτ
    rw [← h] at hmt
    exact hmt

  have hraR : EqBA2.IsRealVal D.F.leadingCoeff := EqBA2.IsRealPoly.leadingCoeff D.realF
  have hrbR : EqBA2.IsRealVal (D.F.eval 0) := EqBA2.IsRealPoly.eval_zero D.realF
  have hrcR : EqBA2.IsRealVal D.G.leadingCoeff := EqBA2.IsRealPoly.leadingCoeff D.realG
  have hrdR : EqBA2.IsRealVal (D.G.eval 0) := EqBA2.IsRealPoly.eval_zero D.realG
  have hzreal : EqBA2.IsRealVal
      ((((D.G.leadingCoeff / D.F.leadingCoeff) ^ 2 - (D.G.eval 0 / D.F.eval 0) ^ 2))
        / (2 * (D.G.leadingCoeff / D.F.leadingCoeff) * (D.G.eval 0 / D.F.eval 0))) :=
    (((hrcR.div hraR).pow 2).sub ((hrdR.div hrbR).pow 2)).div
      ((EqBA2.isRealVal_two.mul (hrcR.div hraR)).mul (hrdR.div hrbR))
  have hsq : ∀ q : ℚ, (q : K) =
      (((D.G.leadingCoeff / D.F.leadingCoeff) ^ 2 - (D.G.eval 0 / D.F.eval 0) ^ 2)
        / (2 * (D.G.leadingCoeff / D.F.leadingCoeff) * (D.G.eval 0 / D.F.eval 0))) ^ 2 →
      0 ≤ q := by
    intro q hq
    by_cases hz0 : (((D.G.leadingCoeff / D.F.leadingCoeff) ^ 2 - (D.G.eval 0 / D.F.eval 0) ^ 2)
        / (2 * (D.G.leadingCoeff / D.F.leadingCoeff) * (D.G.eval 0 / D.F.eval 0))) = 0
    · rw [hz0] at hq
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hq
      have : q = 0 := by exact_mod_cast hq
      exact le_of_eq this.symm
    · exact le_of_lt (EqBA2.rat_pos_of_real_sq hz0 hzreal hq.symm)

  obtain ⟨U, W, hUm, hUd, hWd, hUW⟩ :=
    M3F.conic_of_matching hℓ hk D.m_pos D.degF hG D.F0 D.G0 hmatch hsq

  refine D.not_equal_degree_of_conic hℓ hk h U W hUm hUd hWd ?_
  rw [← h]
  exact hUW

end JSP773.EqB
end
end

/- EqBMile -/
section
noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open Polynomial

theorem OnePoleData.strict_degree_bound_equal {k : ℕ} (hk : 3 ≤ k) (D : OnePoleData k k) :
    (k - 1) * D.G.natDegree < k * D.F.natDegree :=
  EqB.onePole_strict_degree_bound_equal hk D

theorem TwoPoleData.strict_degree_bound {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k)
    (D : TwoPoleData k ℓ) : (ℓ - 1) * D.n < k * D.m :=
  EqB.twoPole_strict_degree_bound hℓ hk D

theorem TwoPoleData.not_equal_degree {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k)
    (D : TwoPoleData k ℓ) (h : D.m = D.n) : False :=
  EqB.twoPole_not_equal_degree hℓ hk D h

theorem TwoPoleData.lower_degree_bound {k ℓ : ℕ} (D : TwoPoleData k ℓ) :
    (k - 1) * D.m ≤ ℓ * D.n :=
  EqB.twoPole_lower_degree_bound D

end JSP773
end
end

/- EqBBridge -/
section
noncomputable section

namespace JSP773.EqB

open Polynomial Finset

def cenP (𝕜 : Type*) [Field 𝕜] (k : ℕ) (F : 𝕜[X]) : 𝕜[X] := C 2 * F + C ((k : 𝕜) + 1)

def cenL (𝕜 : Type*) [Field 𝕜] (k m : ℕ) (F : 𝕜[X]) : 𝕜[X] :=
  C 2 * F + C ((k : 𝕜) + 1) * X ^ m

section generic

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜] [DecidableEq 𝕜]

lemma natDegree_cenP {k : ℕ} {F : 𝕜[X]} (hF : 1 ≤ F.natDegree) :
    (cenP 𝕜 k F).natDegree = F.natDegree := by
  rw [cenP, natDegree_add_C, natDegree_C_mul (two_ne_zero)]

lemma marksP_cenP {k : ℕ} (hk : 1 ≤ k) {F : 𝕜[X]} (hF : 1 ≤ F.natDegree) :
    DSec1.marksP (DSec1.pg (k - 1)) (cenP 𝕜 k F) k = Strict.marks (-(F + C 1)) k := by
  have hf : 1 ≤ (cenP 𝕜 k F).natDegree := by rw [natDegree_cenP hF]; exact hF
  have hg : 1 ≤ (-(F + C 1)).natDegree := by rw [natDegree_neg, natDegree_add_C]; exact hF
  have hc1 : ((k - 1 : ℕ) : 𝕜) = (k : 𝕜) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  ext τ
  rw [DSec1.mem_marksP hf, Strict.mem_marks hg]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨k - 1 - i, by omega, ?_⟩
    have hc2 : ((k - 1 - i : ℕ) : 𝕜) = (k : 𝕜) - 1 - (i : 𝕜) := by
      rw [Nat.cast_sub (by omega : i ≤ k - 1), hc1]
    simp only [cenP, eval_add, eval_mul, eval_C, DSec1.pg, hc1] at h
    simp only [eval_neg, eval_add, eval_C, hc2]
    linear_combination -h / 2
  · rintro ⟨j, hj, h⟩
    refine ⟨k - 1 - j, by omega, ?_⟩
    have hc2 : ((k - 1 - j : ℕ) : 𝕜) = (k : 𝕜) - 1 - (j : 𝕜) := by
      rw [Nat.cast_sub (by omega : j ≤ k - 1), hc1]
    simp only [eval_neg, eval_add, eval_C] at h
    simp only [cenP, eval_add, eval_mul, eval_C, DSec1.pg, hc1, hc2]
    linear_combination -2 * h

lemma isMark_polyF {k : ℕ} (hk : 1 ≤ k) {F : 𝕜[X]} (hF : 1 ≤ F.natDegree) (τ : 𝕜) :
    IsMark k (polyF (cenP 𝕜 k F)) τ ↔ τ ∈ DSec1.marksP (DSec1.pg (k - 1)) (cenP 𝕜 k F) k := by
  have hf : 1 ≤ (cenP 𝕜 k F).natDegree := by rw [natDegree_cenP hF]; exact hF
  rw [DSec1.mem_marksP hf]
  simp only [IsMark]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  have hne : cenP 𝕜 k F ≠ C (gv 𝕜 k i) := by
    intro h
    rw [h, natDegree_C] at hf
    omega
  rw [RF.ordAt_ofPoly_sub_C_pos hne, gv_pg hk i]

private lemma lauF_sub_C (p : 𝕜[X]) (m : ℕ) (c : 𝕜) :
    lauF p m - RatFunc.C c = RF.ofPoly (p - C c * X ^ m) / RF.ofPoly (X ^ m : 𝕜[X]) := by
  have hq0 : (RF.ofPoly (X ^ m : 𝕜[X]) : RatFunc 𝕜) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero m X_ne_zero)
  have h1 : (RF.ofPoly (p - C c * X ^ m) : RatFunc 𝕜)
      = RF.ofPoly p - RatFunc.C c * RF.ofPoly (X ^ m : 𝕜[X]) := by
    show algebraMap 𝕜[X] (RatFunc 𝕜) _ = _
    rw [map_sub, map_mul, RatFunc.algebraMap_C]
  rw [h1, sub_div, mul_div_assoc, div_self hq0, mul_one]

lemma cenL_facts {k m : ℕ} (hm : 1 ≤ m) {F : 𝕜[X]} (hF0 : F.eval 0 ≠ 0)
    (hdF : F.natDegree = 2 * m) :
    (cenL 𝕜 k m F).eval 0 ≠ 0 ∧ (cenL 𝕜 k m F).natDegree = 2 * m := by
  have hm0 : m ≠ 0 := by omega
  have h2 : (C (2 : 𝕜) * F).natDegree = 2 * m := by
    rw [natDegree_C_mul (two_ne_zero), hdF]
  have h1 : (C ((k : 𝕜) + 1) * X ^ m).natDegree ≤ m := by
    refine (natDegree_C_mul_le _ _).trans ?_
    simp
  refine ⟨?_, ?_⟩
  · simp only [cenL, eval_add, eval_mul, eval_C, eval_pow, eval_X, zero_pow hm0, mul_zero, add_zero]
    exact mul_ne_zero two_ne_zero hF0
  · rw [cenL, natDegree_add_eq_left_of_natDegree_lt (by omega), h2]

lemma isMark_lauF {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {F : 𝕜[X]} (hF0 : F.eval 0 ≠ 0)
    (hdF : F.natDegree = 2 * m) {τ : 𝕜} (hτ : τ ≠ 0) :
    IsMark k (lauF (cenL 𝕜 k m F) m) τ ↔
      (∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 := by
  have hm0 : m ≠ 0 := by omega
  have hXm : (X ^ m : 𝕜[X]) ≠ 0 := pow_ne_zero m X_ne_zero
  have hXmτ : (X ^ m : 𝕜[X]).rootMultiplicity τ = 0 :=
    rootMultiplicity_eq_zero (by simp [IsRoot, hτ, hm0])
  have key : ∀ i : ℕ, i < k →
      (0 < RF.ordAt τ (lauF (cenL 𝕜 k m F) m - RatFunc.C (gv 𝕜 k i)) ↔
        F.eval τ + ((k - i : ℕ) : 𝕜) * τ ^ m = 0) := by
    intro i hi
    have hcast : ((k - i : ℕ) : 𝕜) = (k : 𝕜) - (i : 𝕜) := by rw [Nat.cast_sub (by omega)]
    have hev : ∀ σ : 𝕜, (cenL 𝕜 k m F - C (gv 𝕜 k i) * X ^ m).eval σ
        = 2 * (F.eval σ + ((k - i : ℕ) : 𝕜) * σ ^ m) := by
      intro σ
      simp only [cenL, gv, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X, hcast]
      ring
    have hN0 : cenL 𝕜 k m F - C (gv 𝕜 k i) * X ^ m ≠ 0 := by
      intro h
      apply hF0
      have h0 := hev 0
      rw [h, eval_zero, zero_pow hm0, mul_zero, add_zero] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left two_ne_zero
    rw [lauF_sub_C, RF.ordAt_div_poly τ hN0 hXm, hXmτ, Nat.cast_zero, sub_zero]
    constructor
    · intro hpos
      have hrm : 0 < (cenL 𝕜 k m F - C (gv 𝕜 k i) * X ^ m).rootMultiplicity τ := by
        exact_mod_cast hpos
      have hroot := (rootMultiplicity_pos hN0).mp hrm
      rw [IsRoot, hev τ] at hroot
      exact (mul_eq_zero.mp hroot).resolve_left two_ne_zero
    · intro hz
      have hroot : (cenL 𝕜 k m F - C (gv 𝕜 k i) * X ^ m).IsRoot τ := by
        rw [IsRoot, hev τ, hz, mul_zero]
      exact_mod_cast (rootMultiplicity_pos hN0).mpr hroot
  simp only [IsMark]
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, hi, hord⟩
    exact ⟨k - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, (key i hi).mp hord⟩
  · rintro ⟨j, hj, hz⟩
    rw [Finset.mem_Icc] at hj
    refine ⟨k - j, by omega, (key (k - j) (by omega)).mpr ?_⟩
    rw [show k - (k - j) = j by omega]
    exact hz

end generic

section frozen

open OAI.NumberTheory.Vojta.Unbounded.Four

open scoped Classical

lemma exists_lone {k : ℕ} (D : OnePoleData k k) :
    ∃ tstar : K, ∀ τ : K,
      (τ ∈ Strict.marks (-(D.F + C 1)) k ∧ τ ∉ Strict.marks (-(D.G + C 1)) k) ∨
        (τ ∈ Strict.marks (-(D.G + C 1)) k ∧ τ ∉ Strict.marks (-(D.F + C 1)) k) → τ = tstar := by
  obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.mp D.symm_card
  refine ⟨x, fun τ hτ => ?_⟩
  have hmem : τ ∈ (Strict.marks (-(D.F + C 1)) k \ Strict.marks (-(D.G + C 1)) k) ∪
      (Strict.marks (-(D.G + C 1)) k \ Strict.marks (-(D.F + C 1)) k) := by
    simp only [Finset.mem_union, Finset.mem_sdiff]
    exact hτ
  simpa using hx hmem

lemma onePole_degrees {k : ℕ} (hk : 3 ≤ k) (D : OnePoleData k k) :
    1 ≤ D.F.natDegree ∧ D.F.natDegree < D.G.natDegree :=
  ⟨D.degF_pos, lt_of_le_of_ne D.deg_le fun h => D.not_equal_degree hk le_rfl h⟩

lemma twoPole_orders {k : ℕ} (hk : 3 ≤ k) (D : TwoPoleData k k) : 1 ≤ D.m ∧ D.m < D.n :=
  ⟨D.m_pos, lt_of_le_of_ne D.m_le fun h => D.not_equal_degree hk le_rfl h⟩

end frozen

end JSP773.EqB
end
end

/- EqBBigOne -/
section
noncomputable section

namespace JSP773.EqB

open Polynomial Finset OAI.NumberTheory.Vojta.Unbounded.Four

open scoped Classical

theorem onePole_ge7 {k : ℕ} (hk : 7 ≤ k) : IsEmpty (OnePoleData k k) := by
  refine ⟨fun D => ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hA1 : k - 1 + 1 = k := by omega
  obtain ⟨hmF, hdeg⟩ := onePole_degrees (by omega) D
  have hmG : 1 ≤ D.G.natDegree := by omega
  have hub : (k - 1) * D.G.natDegree < k * D.F.natDegree :=
    OnePoleData.strict_degree_bound_equal (by omega) D
  obtain ⟨s, q, p, h, hs, hq1, hmq, hnp, hpq, hh, hcop, hqh⟩ :=
    exists_reduction hk1 hmF hdeg hub
  obtain ⟨R⟩ := colRel_exists hk hh hpq hqh hcop
  obtain ⟨tstar, hlone0⟩ := exists_lone D
  have hf : 1 ≤ (cenP K k D.F).natDegree := by rw [natDegree_cenP hmF]; exact hmF
  have hg : 1 ≤ (cenP K k D.G).natDegree := by rw [natDegree_cenP hmG]; exact hmG
  have hdf : (cenP K k D.F).natDegree = s * q := by rw [natDegree_cenP hmF]; exact hmq
  have hdg : (cenP K k D.G).natDegree = s * p := by rw [natDegree_cenP hmG]; exact hnp

  have hsl : ∀ x : Col,
      DSec1.slackT (k - 1) (k - 1) (cenP K k D.F).natDegree (cenP K k D.G).natDegree 3 1 1 x
        = (s : ℤ) * dslack k q p x := by
    intro x; rw [hdf, hdg]; exact slackT_eq_smul_dslack hk1 x
  have hs0 : (0 : ℤ) < (s : ℤ) := by exact_mod_cast hs
  refine DSec1.no_relation_peilin (𝕜 := K) hf hg (Cols := R.Cols)
    (c := fun x => ((R.c x : ℚ) : K)) (K := k - 1) (L := k - 1) (u := R.u) (v := R.v) (w := 3)
    (x := 1) (y := 1) (A := k) (B := k) le_rfl le_rfl (by omega) (by omega) (tstar := tstar)
    ?_ R.hr R.ha R.hb R.hparX R.hparY ?_ ?_ (p₀ := R.x₀) R.hx₀ ?_ ?_
  ·
    rw [hA1, marksP_cenP hk1 hmF, marksP_cenP hk1 hmG]
    exact hlone0
  ·
    intro i j hij t ht hrt sl hsl' hrs
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    refine Or.inl fun e d he hd hew hdw _ hh' hhh => ?_
    have he1 : e = 1 := by omega
    have hd1 : d = 1 := by omega
    have hh0 : hh' = 0 := by omega
    subst he1; subst hd1; subst hh0
    simpa using colRel_cast_vanish (𝕜 := K) hk1 (i := t) (j := sl) (by omega) (by omega)
      (R.hvanish t (by omega) sl (by omega))
  ·
    intro x hx hc
    rw [hsl x]
    exact mul_pos hs0 (R.hpos x hx (by simpa using hc))
  ·
    simpa using R.hc₀
  ·
    intro x hx hne hc
    rw [hsl x, hsl R.x₀]
    exact Int.mul_lt_mul_of_pos_left (R.huniq x hx hne (by simpa using hc)) hs0

end JSP773.EqB
end
end

/- EqBMark -/
section
noncomputable section

namespace JSP773.EqB

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

private lemma ordAt_zero'_EqBMark (τ : 𝕜) : RF.ordAt τ (0 : RatFunc 𝕜) = 0 := by
  have h := RF.ordAt_inv τ (0 : RatFunc 𝕜)
  rw [inv_zero] at h
  omega

private lemma C_ne_zero'_EqBMark {c : 𝕜} (hc : c ≠ 0) : (RatFunc.C c : RatFunc 𝕜) ≠ 0 := by
  rw [← RatFunc.algebraMap_C]
  exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hc)

private lemma X_sub_C_ne_zero' (τ : 𝕜) : (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ≠ 0 := by
  intro h
  have h2 := RF.ordAt_X_sub_C (F := 𝕜) τ
  rw [h, ordAt_zero'_EqBMark] at h2
  exact absurd h2 (by norm_num)

private lemma ordGE_div_of_ordAt_zero_EqBMark {τ : 𝕜} {a : ℤ} {x y : RatFunc 𝕜} (hx : RF.OrdGE τ a x)
    (hy : RF.ordAt τ y = 0) (hy0 : y ≠ 0) : RF.OrdGE τ a (x / y) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact Or.inl (by simp)
  · exact Or.inr (by rw [RF.ordAt_div τ hx0 hy0, hy, sub_zero]; exact hx.resolve_left hx0)

private lemma ordGE_C_mul {τ : 𝕜} {a : ℤ} {x : RatFunc 𝕜} (c : 𝕜) (hx : RF.OrdGE τ a x) :
    RF.OrdGE τ a (RatFunc.C c * x) := by
  simpa using (RF.OrdGE.C τ c).mul hx

private lemma unit_of_congr {τ : 𝕜} {A : RatFunc 𝕜} {a : 𝕜} (ha : a ≠ 0)
    (hA : RF.OrdGE τ 1 (A - RatFunc.C a)) : A ≠ 0 ∧ RF.ordAt τ A = 0 := by
  have hCa : (RatFunc.C a : RatFunc 𝕜) ≠ 0 := C_ne_zero'_EqBMark ha
  have hCa0 : RF.ordAt τ (RatFunc.C a : RatFunc 𝕜) = 0 := RF.ordAt_C τ ha
  have hsum : (RatFunc.C a + (A - RatFunc.C a) : RatFunc 𝕜) = A := by ring
  rcases eq_or_ne (A - RatFunc.C a) 0 with h0 | hne
  · rw [h0, add_zero] at hsum
    exact ⟨hsum ▸ hCa, hsum ▸ hCa0⟩
  · have hlt : RF.ordAt τ (RatFunc.C a : RatFunc 𝕜) < RF.ordAt τ (A - RatFunc.C a) := by
      rw [hCa0]
      exact lt_of_lt_of_le (by norm_num) (hA.resolve_left hne)
    obtain ⟨h1, h2⟩ := RF.ordAt_add_eq_of_lt τ hCa hne hlt
    rw [hsum] at h1 h2
    exact ⟨h1, by rw [h2, hCa0]⟩

private lemma ordGE_prod_sub {α : Type*} {τ : 𝕜} {x : RatFunc 𝕜} (hx : RF.OrdGE τ 1 x)
    (c : α → 𝕜) (s : Finset α) :
    RF.OrdGE τ 1 ((∏ l ∈ s, (x + RatFunc.C (c l))) - RatFunc.C (∏ l ∈ s, c l)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact Or.inl (by simp)
  | cons a s ha ih =>
    have hCprod : (RatFunc.C (∏ l ∈ Finset.cons a s ha, c l) : RatFunc 𝕜)
        = RatFunc.C (c a) * RatFunc.C (∏ l ∈ s, c l) := by
      rw [Finset.prod_cons, map_mul]
    have hreg : RF.OrdGE τ 0 (∏ l ∈ s, (x + RatFunc.C (c l))) := by
      have h := (ih.mono (by norm_num : (0:ℤ) ≤ 1)).add (RF.OrdGE.C τ (∏ l ∈ s, c l))
      simpa using h
    have key : (∏ l ∈ Finset.cons a s ha, (x + RatFunc.C (c l)))
          - RatFunc.C (∏ l ∈ Finset.cons a s ha, c l)
        = x * (∏ l ∈ s, (x + RatFunc.C (c l)))
          + RatFunc.C (c a) * ((∏ l ∈ s, (x + RatFunc.C (c l)))
              - RatFunc.C (∏ l ∈ s, c l)) := by
      rw [Finset.prod_cons, hCprod]; ring
    have hxP : RF.OrdGE τ 1 (x * (∏ l ∈ s, (x + RatFunc.C (c l)))) := by
      simpa using hx.mul hreg
    rw [key]
    exact hxP.add (ordGE_C_mul _ ih)

private lemma euler_one {τ : 𝕜} {T : RatFunc 𝕜} (hT : RF.OrdGE τ 1 T) :
    RF.OrdGE τ 2 ((RatFunc.X - RatFunc.C τ) * RF.deriv T - T) := by
  have hu0 : (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ≠ 0 := X_sub_C_ne_zero' τ
  have huord : RF.ordAt τ (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) = 1 := RF.ordAt_X_sub_C τ
  have hdu : RF.deriv (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) = 1 := by
    rw [RF.deriv_sub, RF.deriv_X, RF.deriv_C, sub_zero]
  have hquot : RF.OrdGE τ 0 (T / (RatFunc.X - RatFunc.C τ)) := by
    rcases eq_or_ne T 0 with rfl | hT0
    · exact Or.inl (by simp)
    · refine Or.inr ?_
      rw [RF.ordAt_div τ hT0 hu0, huord]
      have := hT.resolve_left hT0
      omega
  have hkey : (RatFunc.X - RatFunc.C τ) * RF.deriv T - T
      = (RatFunc.X - RatFunc.C τ) ^ 2 * RF.deriv (T / (RatFunc.X - RatFunc.C τ)) := by
    rw [RF.deriv_div' _ _ hu0, hdu]
    field_simp
  rw [hkey]
  have hu1 : RF.OrdGE τ 1 (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) := Or.inr (by rw [huord])
  simpa using (hu1.pow 2).mul (RF.OrdGE.deriv_regular hquot)

private lemma gv_sub_ne_zero_EqBMark {k l m : ℕ} (h : l ≠ m) : gv ℚ k l - gv ℚ k m ≠ 0 := by
  simp only [gv]
  intro hc
  have hlm : (l : ℚ) = (m : ℚ) := by linarith
  exact h (Nat.cast_injective hlm)

private lemma dgP_eval {k i : ℕ} (hi : i < k) :
    (derivative (gP ℚ k)).eval (gv ℚ k i)
      = ∏ l ∈ (range k).erase i, (gv ℚ k i - gv ℚ k l) := by
  classical
  have hsplit : gP ℚ k = (X - C (gv ℚ k i)) * ∏ l ∈ (range k).erase i, (X - C (gv ℚ k l)) := by
    rw [gP]
    exact (Finset.mul_prod_erase (range k) _ (mem_range.mpr hi)).symm
  rw [hsplit, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  simp [Polynomial.eval_prod]

private lemma rres_mul_prod {k i : ℕ} (hi : i < k) :
    rres k (gv ℚ k i) * (∏ l ∈ (range k).erase i, (gv ℚ k i - gv ℚ k l)) = 1 := by
  classical
  have hne : (∏ l ∈ (range k).erase i, (gv ℚ k i - gv ℚ k l)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l hl => gv_sub_ne_zero_EqBMark (Finset.ne_of_mem_erase hl).symm
  rw [rres, dgP_eval hi]
  field_simp

private def cst (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] : ℚ →+* RatFunc 𝕜 :=
  (RatFunc.C : 𝕜 →+* RatFunc 𝕜).comp (Rat.castHom 𝕜)

private lemma cst_apply (c : ℚ) : cst 𝕜 c = RatFunc.C ((c : ℚ) : 𝕜) := rfl

private lemma cst_ne_zero {c : ℚ} (hc : c ≠ 0) : cst 𝕜 c ≠ 0 := by
  rw [cst_apply]
  exact C_ne_zero'_EqBMark (by exact_mod_cast hc)

private lemma ordAt_cst (τ : 𝕜) {c : ℚ} (hc : c ≠ 0) : RF.ordAt τ (cst 𝕜 c) = 0 := by
  rw [cst_apply]
  exact RF.ordAt_C τ (by exact_mod_cast hc)

private lemma ordGE_cst_mul {τ : 𝕜} {a : ℤ} {x : RatFunc 𝕜} (c : ℚ) (hx : RF.OrdGE τ a x) :
    RF.OrdGE τ a (cst 𝕜 c * x) := by
  rw [cst_apply]
  exact ordGE_C_mul _ hx

private lemma mark_tU {k : ℕ} {f : RatFunc 𝕜} {τ : 𝕜} {i p : ℕ} (hi : i < k) (hp : 1 ≤ p)
    (hfm : RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i)) = (p : ℤ)) :
    Uf k f ≠ 0 ∧
      RF.OrdGE τ 1 ((RatFunc.X - RatFunc.C τ) * Uf k f
        - RatFunc.C (((rres k (gv ℚ k i) : ℚ) : 𝕜) * (p : 𝕜))) := by
  classical
  set x : RatFunc 𝕜 := f - RatFunc.C (gv 𝕜 k i) with hxdef
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, ordAt_zero'_EqBMark] at hfm
    omega
  have hx1 : RF.OrdGE τ 1 x := Or.inr (by rw [hfm]; exact_mod_cast hp)

  set Q : RatFunc 𝕜 := ∏ l ∈ (range k).erase i, (f - RatFunc.C (gv 𝕜 k l)) with hQdef
  have hPat : Pat k f = x * Q := by
    rw [Pat, hQdef, hxdef]
    exact (Finset.mul_prod_erase (range k) _ (mem_range.mpr hi)).symm
  have hfac : ∀ l : ℕ, f - RatFunc.C (gv 𝕜 k l) = x + RatFunc.C (gv 𝕜 k i - gv 𝕜 k l) := by
    intro l
    rw [hxdef, map_sub]
    ring
  set cq : ℚ := ∏ l ∈ (range k).erase i, (gv ℚ k i - gv ℚ k l) with hcqdef
  have hcq0 : cq ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l hl => gv_sub_ne_zero_EqBMark (Finset.ne_of_mem_erase hl).symm
  have hcqk : ((cq : ℚ) : 𝕜) = ∏ l ∈ (range k).erase i, (gv 𝕜 k i - gv 𝕜 k l) := by
    rw [hcqdef]
    push_cast
    exact Finset.prod_congr rfl fun l _ => by rw [gv_cast, gv_cast]
  have hQsub : RF.OrdGE τ 1 (Q - RatFunc.C ((cq : ℚ) : 𝕜)) := by
    rw [hQdef, hcqk, Finset.prod_congr rfl (fun l (_ : l ∈ (range k).erase i) => hfac l)]
    exact ordGE_prod_sub hx1 (fun l => gv 𝕜 k i - gv 𝕜 k l) _
  obtain ⟨hQ0, hQord⟩ := unit_of_congr (a := ((cq : ℚ) : 𝕜))
    (by exact_mod_cast hcq0) hQsub

  have hdf : RF.deriv f = RF.deriv x := by rw [hxdef, RF.deriv_sub, RF.deriv_C, sub_zero]
  obtain ⟨hdx0, _⟩ := RF.ordAt_deriv τ hx0 (by rw [hfm]; omega)
  have hUrw : Uf k f = (RF.deriv x / x) / Q := by
    rw [Uf, hPat, hdf]
    field_simp
  refine ⟨by rw [hUrw]; exact div_ne_zero (div_ne_zero hdx0 hx0) hQ0, ?_⟩

  have hu0 : (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ≠ 0 := X_sub_C_ne_zero' τ
  have hu1 : RF.OrdGE τ 1 (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) :=
    Or.inr (by rw [RF.ordAt_X_sub_C])
  have hlog := RF.OrdGE.logDeriv τ hx0
  rw [hfm] at hlog
  have hL : RF.OrdGE τ 1 ((RatFunc.X - RatFunc.C τ) * (RF.deriv x / x)
      - RatFunc.C ((p : 𝕜))) := by
    have h := hu1.mul hlog
    have heq : (RatFunc.X - RatFunc.C τ) * (RF.deriv x / x
          - RatFunc.C (((p : ℤ) : 𝕜)) / (RatFunc.X - RatFunc.C τ))
        = (RatFunc.X - RatFunc.C τ) * (RF.deriv x / x) - RatFunc.C ((p : 𝕜)) := by
      push_cast
      field_simp
    rw [heq] at h
    simpa using h

  set ρ : 𝕜 := ((rres k (gv ℚ k i) : ℚ) : 𝕜) with hρdef
  have hρcq : ρ * ((cq : ℚ) : 𝕜) = 1 := by
    rw [hρdef, ← Rat.cast_mul, hcqdef]
    rw [rres_mul_prod hi]
    norm_num
  have hCid : (RatFunc.C (ρ * (p : 𝕜)) * RatFunc.C ((cq : ℚ) : 𝕜) : RatFunc 𝕜)
      = RatFunc.C ((p : 𝕜)) := by
    rw [← map_mul]
    congr 1
    calc ρ * (p : 𝕜) * ((cq : ℚ) : 𝕜) = (ρ * ((cq : ℚ) : 𝕜)) * (p : 𝕜) := by ring
      _ = (p : 𝕜) := by rw [hρcq]; ring
  have hnum : RF.OrdGE τ 1 ((RatFunc.X - RatFunc.C τ) * (RF.deriv x / x)
      - RatFunc.C (ρ * (p : 𝕜)) * Q) := by
    have hsplit : (RatFunc.X - RatFunc.C τ) * (RF.deriv x / x) - RatFunc.C (ρ * (p : 𝕜)) * Q
        = ((RatFunc.X - RatFunc.C τ) * (RF.deriv x / x) - RatFunc.C ((p : 𝕜)))
          + RatFunc.C (ρ * (p : 𝕜)) * (RatFunc.C ((cq : ℚ) : 𝕜) - Q) := by
      linear_combination -hCid
    rw [hsplit]
    exact hL.add (ordGE_C_mul _ (by simpa using hQsub.neg))
  have hfinal : (RatFunc.X - RatFunc.C τ) * Uf k f - RatFunc.C (ρ * (p : 𝕜))
      = ((RatFunc.X - RatFunc.C τ) * (RF.deriv x / x) - RatFunc.C (ρ * (p : 𝕜)) * Q) / Q := by
    rw [hUrw]
    field_simp
  rw [hfinal]
  exact ordGE_div_of_ordAt_zero_EqBMark hnum hQord hQ0

private lemma mark_TS {τ : 𝕜} {U V : RatFunc 𝕜} {ρ ρ' pp qq : 𝕜}
    (hρ0 : ρ ≠ 0) (hρ'0 : ρ' ≠ 0) (hpp0 : pp ≠ 0) (hqq0 : qq ≠ 0)
    (hU0 : U ≠ 0) (_hV0 : V ≠ 0)
    (hA : RF.OrdGE τ 1 ((RatFunc.X - RatFunc.C τ) * U - RatFunc.C (ρ * pp)))
    (hB : RF.OrdGE τ 1 ((RatFunc.X - RatFunc.C τ) * V - RatFunc.C (ρ' * qq))) :
    RF.ordAt τ U = -1 ∧
      ∃ T S : RatFunc 𝕜,
        RF.OrdGE τ 1 T ∧ RF.OrdGE τ 2 S ∧
        RatFunc.C ρ * RatFunc.C pp * V = RatFunc.C ρ' * U * (RatFunc.C qq + T) ∧
        RatFunc.C pp * RatFunc.C ρ * RF.deriv T = U * (T + S) := by
  have hu0 : (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ≠ 0 := X_sub_C_ne_zero' τ
  have huord : RF.ordAt τ (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) = 1 := RF.ordAt_X_sub_C τ
  have hCρ : (RatFunc.C ρ : RatFunc 𝕜) ≠ 0 := C_ne_zero'_EqBMark hρ0
  have hCρ' : (RatFunc.C ρ' : RatFunc 𝕜) ≠ 0 := C_ne_zero'_EqBMark hρ'0
  have hCpp : (RatFunc.C pp : RatFunc 𝕜) ≠ 0 := C_ne_zero'_EqBMark hpp0
  obtain ⟨hA0, hAord⟩ := unit_of_congr (mul_ne_zero hρ0 hpp0) hA
  obtain ⟨hB0, hBord⟩ := unit_of_congr (mul_ne_zero hρ'0 hqq0) hB
  have hUord : RF.ordAt τ U = -1 := by
    have h := RF.ordAt_mul τ hu0 hU0
    rw [huord, hAord] at h
    omega
  refine ⟨hUord, (RatFunc.C (pp * ρ) * V - RatFunc.C (qq * ρ') * U) / (RatFunc.C ρ' * U),
    (RatFunc.C (pp * ρ) *
        RF.deriv ((RatFunc.C (pp * ρ) * V - RatFunc.C (qq * ρ') * U) / (RatFunc.C ρ' * U))
      - U * ((RatFunc.C (pp * ρ) * V - RatFunc.C (qq * ρ') * U) / (RatFunc.C ρ' * U))) / U,
    ?_, ?_, ?_, ?_⟩
  ·
    have hrw : (RatFunc.C (pp * ρ) * V - RatFunc.C (qq * ρ') * U) / (RatFunc.C ρ' * U)
        = (RatFunc.C (pp * ρ) * ((RatFunc.X - RatFunc.C τ) * V)
            - RatFunc.C (qq * ρ') * ((RatFunc.X - RatFunc.C τ) * U))
          / (RatFunc.C ρ' * ((RatFunc.X - RatFunc.C τ) * U)) := by
      field_simp
      try ring
    have hnum : RF.OrdGE τ 1 (RatFunc.C (pp * ρ) * ((RatFunc.X - RatFunc.C τ) * V)
        - RatFunc.C (qq * ρ') * ((RatFunc.X - RatFunc.C τ) * U)) := by
      have hc : (RatFunc.C (pp * ρ) * RatFunc.C (ρ' * qq) : RatFunc 𝕜)
          = RatFunc.C (qq * ρ') * RatFunc.C (ρ * pp) := by
        rw [← map_mul, ← map_mul]
        congr 1
        ring
      have hsp : RatFunc.C (pp * ρ) * ((RatFunc.X - RatFunc.C τ) * V)
            - RatFunc.C (qq * ρ') * ((RatFunc.X - RatFunc.C τ) * U)
          = RatFunc.C (pp * ρ) * ((RatFunc.X - RatFunc.C τ) * V - RatFunc.C (ρ' * qq))
            - RatFunc.C (qq * ρ') * ((RatFunc.X - RatFunc.C τ) * U - RatFunc.C (ρ * pp)) := by
        linear_combination hc
      rw [hsp]
      exact (ordGE_C_mul _ hB).sub (ordGE_C_mul _ hA)
    rw [hrw]
    refine ordGE_div_of_ordAt_zero_EqBMark hnum ?_ (mul_ne_zero hCρ' hA0)
    rw [RF.ordAt_mul τ hCρ' hA0, RF.ordAt_C τ hρ'0, hAord]
    norm_num
  ·
    set T : RatFunc 𝕜 :=
      (RatFunc.C (pp * ρ) * V - RatFunc.C (qq * ρ') * U) / (RatFunc.C ρ' * U) with hTdef
    have hT1 : RF.OrdGE τ 1 T := by
      have hrw : T = (RatFunc.C (pp * ρ) * ((RatFunc.X - RatFunc.C τ) * V)
            - RatFunc.C (qq * ρ') * ((RatFunc.X - RatFunc.C τ) * U))
          / (RatFunc.C ρ' * ((RatFunc.X - RatFunc.C τ) * U)) := by
        rw [hTdef]
        field_simp
        try ring
      have hc : (RatFunc.C (pp * ρ) * RatFunc.C (ρ' * qq) : RatFunc 𝕜)
          = RatFunc.C (qq * ρ') * RatFunc.C (ρ * pp) := by
        rw [← map_mul, ← map_mul]
        congr 1
        ring
      have hsp : RatFunc.C (pp * ρ) * ((RatFunc.X - RatFunc.C τ) * V)
            - RatFunc.C (qq * ρ') * ((RatFunc.X - RatFunc.C τ) * U)
          = RatFunc.C (pp * ρ) * ((RatFunc.X - RatFunc.C τ) * V - RatFunc.C (ρ' * qq))
            - RatFunc.C (qq * ρ') * ((RatFunc.X - RatFunc.C τ) * U - RatFunc.C (ρ * pp)) := by
        linear_combination hc
      rw [hrw, hsp]
      refine ordGE_div_of_ordAt_zero_EqBMark ((ordGE_C_mul _ hB).sub (ordGE_C_mul _ hA)) ?_
        (mul_ne_zero hCρ' hA0)
      rw [RF.ordAt_mul τ hCρ' hA0, RF.ordAt_C τ hρ'0, hAord]
      norm_num
    have hrw : (RatFunc.C (pp * ρ) * RF.deriv T - U * T) / U
        = (RatFunc.C (pp * ρ) * ((RatFunc.X - RatFunc.C τ) * RF.deriv T)
            - ((RatFunc.X - RatFunc.C τ) * U) * T) / ((RatFunc.X - RatFunc.C τ) * U) := by
      field_simp
      try ring
    have hsp : RatFunc.C (pp * ρ) * ((RatFunc.X - RatFunc.C τ) * RF.deriv T)
          - ((RatFunc.X - RatFunc.C τ) * U) * T
        = RatFunc.C (pp * ρ) * ((RatFunc.X - RatFunc.C τ) * RF.deriv T - T)
          - ((RatFunc.X - RatFunc.C τ) * U - RatFunc.C (ρ * pp)) * T := by
      have hc : (RatFunc.C (pp * ρ) : RatFunc 𝕜) = RatFunc.C (ρ * pp) := by
        congr 1
        ring
      linear_combination T * hc
    rw [hrw, hsp]
    refine ordGE_div_of_ordAt_zero_EqBMark ?_ hAord hA0
    refine (ordGE_C_mul _ (euler_one hT1)).sub ?_
    simpa using hA.mul hT1
  ·
    simp only [map_mul]
    field_simp
    ring
  ·
    simp only [map_mul]
    field_simp
    try ring

private lemma wronskian_eq {U V T S : RatFunc 𝕜} {ρ ρ' pp qq : 𝕜}
    (hV : RatFunc.C ρ * RatFunc.C pp * V = RatFunc.C ρ' * U * (RatFunc.C qq + T))
    (hS : RatFunc.C pp * RatFunc.C ρ * RF.deriv T = U * (T + S)) :
    (RatFunc.C ρ * RatFunc.C pp) ^ 2 * (U * RF.deriv V - RF.deriv U * V)
      = RatFunc.C ρ' * U ^ 3 * (T + S) := by
  have hL : RF.deriv (RatFunc.C ρ * RatFunc.C pp * V)
      = RatFunc.C ρ * RatFunc.C pp * RF.deriv V := by
    rw [← map_mul, RF.deriv_C_mul, map_mul]
  have hR : RF.deriv (RatFunc.C ρ' * U * (RatFunc.C qq + T))
      = RatFunc.C ρ' * (RF.deriv U * (RatFunc.C qq + T) + U * RF.deriv T) := by
    rw [mul_assoc, RF.deriv_C_mul, RF.deriv_mul, RF.deriv_add, RF.deriv_C, zero_add]
  have hdV : RatFunc.C ρ * RatFunc.C pp * RF.deriv V
      = RatFunc.C ρ' * (RF.deriv U * (RatFunc.C qq + T) + U * RF.deriv T) := by
    have h := congrArg RF.deriv hV
    rw [hL, hR] at h
    exact h
  linear_combination (-(RatFunc.C ρ * RatFunc.C pp * RF.deriv U)) * hV
    + (RatFunc.C ρ * RatFunc.C pp * U) * hdV + (RatFunc.C ρ' * U ^ 2) * hS

private lemma term_identity {c d e a b w : ℕ} (hw : c + d + 3 * e = w)
    {U V Pf Pg F G T S : RatFunc 𝕜} {ρ ρ' pp qq : 𝕜}
    (hV : RatFunc.C ρ * RatFunc.C pp * V = RatFunc.C ρ' * U * (RatFunc.C qq + T))
    (hS : RatFunc.C pp * RatFunc.C ρ * RF.deriv T = U * (T + S)) :
    (Pf * Pg * F ^ a * G ^ b * U ^ c * V ^ d * (U * RF.deriv V - RF.deriv U * V) ^ e)
        * (RatFunc.C ρ * RatFunc.C pp) ^ w
      = (RatFunc.C ρ * RatFunc.C pp) ^ (c + e) * RatFunc.C ρ' ^ (d + e) * U ^ w
          * (Pf * F ^ a) * (Pg * G ^ b) * (RatFunc.C qq + T) ^ d * (T + S) ^ e := by
  subst hw
  have hZ := wronskian_eq hV hS
  have h1 : (RatFunc.C ρ * RatFunc.C pp) ^ d * V ^ d
      = RatFunc.C ρ' ^ d * U ^ d * (RatFunc.C qq + T) ^ d := by
    have h := congrArg (fun z : RatFunc 𝕜 => z ^ d) hV
    simpa [mul_pow] using h
  have h2 : (((RatFunc.C ρ * RatFunc.C pp) ^ 2) ^ e) * (U * RF.deriv V - RF.deriv U * V) ^ e
      = RatFunc.C ρ' ^ e * (U ^ 3) ^ e * (T + S) ^ e := by
    have h := congrArg (fun z : RatFunc 𝕜 => z ^ e) hZ
    simpa [mul_pow] using h
  linear_combination
    (Pf * Pg * F ^ a * G ^ b * U ^ c * (RatFunc.C ρ * RatFunc.C pp) ^ (c + e)
      * ((((RatFunc.C ρ * RatFunc.C pp) ^ 2) ^ e)
        * (U * RF.deriv V - RF.deriv U * V) ^ e)) * h1
    + (Pf * Pg * F ^ a * G ^ b * U ^ c * (RatFunc.C ρ * RatFunc.C pp) ^ (c + e)
      * (RatFunc.C ρ' ^ d * U ^ d * (RatFunc.C qq + T) ^ d)) * h2

private lemma eval₂_prod {R : Type*} [CommRing R] (φ : ℚ →+* R) (z : R) (t : Finset ℕ)
    (G : ℕ → ℚ[X]) :
    Polynomial.eval₂ φ z (∏ l ∈ t, G l) = ∏ l ∈ t, Polynomial.eval₂ φ z (G l) := by
  classical
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih => rw [Finset.prod_cons, Finset.prod_cons, Polynomial.eval₂_mul, ih]

private lemma pat_pow_expand {k : ℕ} (ξ : ℚ) (a : ℕ) (f : RatFunc 𝕜) {N : ℕ} (hN : k + a < N) :
    Pat k f * f ^ a = ∑ n ∈ range N, cst 𝕜 (phi k ξ a n) * (f - cst 𝕜 ξ) ^ n := by
  classical
  set Ψ : ℚ[X] := ((gP ℚ k).comp (X + C ξ)) * (X + C ξ) ^ a with hΨ
  have hzf : (f - cst 𝕜 ξ) + cst 𝕜 ξ = f := by ring
  have hgPdeg : (gP ℚ k).natDegree = k := by
    rw [gP, Polynomial.natDegree_prod _ _ (fun l _ => Polynomial.X_sub_C_ne_zero (gv ℚ k l))]
    simp
  have hdeg : Ψ.natDegree < N := by
    refine lt_of_le_of_lt (le_trans Polynomial.natDegree_mul_le ?_) hN
    have h1 : ((gP ℚ k).comp (X + C ξ)).natDegree = k := by
      rw [Polynomial.natDegree_comp, hgPdeg, Polynomial.natDegree_X_add_C, mul_one]
    have h2 : ((X + C ξ : ℚ[X]) ^ a).natDegree = a := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
    rw [h1, h2]
  have h2 := Polynomial.eval₂_eq_sum_range' (cst 𝕜) hdeg (f - cst 𝕜 ξ)
  have h1 : Polynomial.eval₂ (cst 𝕜) (f - cst 𝕜 ξ) Ψ = Pat k f * f ^ a := by
    rw [hΨ, Polynomial.eval₂_mul, Polynomial.eval₂_comp]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, hzf]
    congr 1
    rw [gP, eval₂_prod, Pat]
    exact Finset.prod_congr rfl fun l _ => by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, cst_apply, gv_cast]
  rw [← h1, h2]
  exact Finset.sum_congr rfl fun n _ => by rw [hΨ]; rfl

private lemma binTS_expand (d e : ℕ) (qq : ℚ) (T S : RatFunc 𝕜) {M : ℕ} (hM : d + e < M) :
    (cst 𝕜 qq + T) ^ d * (T + S) ^ e
      = ∑ l ∈ range M, ∑ h ∈ range M, cst 𝕜 (binTS d e qq l h) * (T ^ l * S ^ h) := by
  classical
  rw [Finset.sum_comm]
  have inner : ∀ h ∈ range M,
      (∑ l ∈ range M, cst 𝕜 (binTS d e qq l h) * (T ^ l * S ^ h))
        = if h ≤ e then
            (∑ t ∈ range (d + 1),
              cst 𝕜 ((d.choose t : ℚ) * qq ^ (d - t) * ((e.choose h : ℕ) : ℚ))
                * (T ^ (t + (e - h)) * S ^ h))
          else 0 := by
    intro h _
    by_cases hhe : h ≤ e
    · rw [if_pos hhe]
      have hb : ∀ l : ℕ, cst 𝕜 (binTS d e qq l h)
          = ∑ t ∈ range (d + 1),
              (if t + (e - h) = l then
                 cst 𝕜 ((d.choose t : ℚ) * qq ^ (d - t) * ((e.choose h : ℕ) : ℚ)) else 0) := by
        intro l
        rw [binTS, if_pos hhe, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hc : t + (e - h) = l
        · simp [hc]
        · simp [hc]
      calc (∑ l ∈ range M, cst 𝕜 (binTS d e qq l h) * (T ^ l * S ^ h))
          = ∑ l ∈ range M, ∑ t ∈ range (d + 1),
              (if t + (e - h) = l then
                cst 𝕜 ((d.choose t : ℚ) * qq ^ (d - t) * ((e.choose h : ℕ) : ℚ))
                  * (T ^ l * S ^ h) else 0) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [hb l, Finset.sum_mul]
            exact Finset.sum_congr rfl fun t _ => by
              by_cases hc : t + (e - h) = l
              · simp [hc]
              · simp [hc]
        _ = ∑ t ∈ range (d + 1), ∑ l ∈ range M,
              (if t + (e - h) = l then
                cst 𝕜 ((d.choose t : ℚ) * qq ^ (d - t) * ((e.choose h : ℕ) : ℚ))
                  * (T ^ l * S ^ h) else 0) := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun t ht => ?_
            rw [Finset.sum_ite_eq (range M) (t + (e - h))
              (fun l => cst 𝕜 ((d.choose t : ℚ) * qq ^ (d - t) * ((e.choose h : ℕ) : ℚ))
                * (T ^ l * S ^ h)),
              if_pos (mem_range.mpr (by have := mem_range.mp ht; omega))]
    · rw [if_neg hhe]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [binTS, if_neg hhe, map_zero, zero_mul]
  rw [Finset.sum_congr rfl inner, ← Finset.sum_filter]
  have hfil : (range M).filter (fun h => h ≤ e) = range (e + 1) := by
    ext h
    simp only [mem_filter, mem_range]
    omega
  rw [hfil, add_comm (cst 𝕜 qq) T, add_pow T (cst 𝕜 qq) d, add_comm T S, add_pow S T e,
    Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [map_mul, map_pow, map_natCast, pow_add]
  ring

private lemma phi_zero {k i : ℕ} (hi : i < k) (a : ℕ) : phi k (gv ℚ k i) a 0 = 0 := by
  classical
  have hP : (gP ℚ k).eval (gv ℚ k i) = 0 := by
    rw [gP, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (mem_range.mpr hi) ?_
    simp
  rw [phi, Polynomial.coeff_zero_eq_eval_zero]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_comp, zero_add, hP, zero_mul]

private lemma mul_sum4 {A : Type*} [CommRing A] (c : A) (N M : ℕ) (a b : ℕ → A)
    (cc : ℕ → ℕ → A) :
    c * ((∑ n ∈ range N, a n) * ((∑ m ∈ range N, b m)
        * (∑ l ∈ range M, ∑ h ∈ range M, cc l h)))
      = ∑ n ∈ range N, ∑ m ∈ range N, ∑ l ∈ range M, ∑ h ∈ range M,
          c * (a n * (b m * cc l h)) := by
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

private lemma sum_swap4 {A : Type*} [AddCommMonoid A] {ι : Type*} (s : Finset ι) (N M : ℕ)
    (F : ι → ℕ → ℕ → ℕ → ℕ → A) :
    (∑ σ ∈ s, ∑ n ∈ range N, ∑ m ∈ range N, ∑ l ∈ range M, ∑ h ∈ range M, F σ n m l h)
      = ∑ n ∈ range N, ∑ m ∈ range N, ∑ l ∈ range M, ∑ h ∈ range M, ∑ σ ∈ s, F σ n m l h := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]

theorem ordGE_Jv_mark {k w : ℕ} {ι : Type*} (hk : 2 ≤ k) {f g : RatFunc 𝕜} {τ : 𝕜} {i j p q : ℕ}
    (hi : i < k) (hj : j < k) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hfm : RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i)) = (p : ℤ))
    (hgm : RF.ordAt τ (g - RatFunc.C (gv 𝕜 k j)) = (q : ℤ))
    {s : Finset ι} {tm : ι → Term} {Cc : ι → ℚ}
    (hwt : ∀ x ∈ s, (tm x).wt = w)
    (hcert : LocalCert k w s tm Cc (gv ℚ k i) (gv ℚ k j) p q) :
    RF.OrdGE τ 0 (Jv k s tm Cc f g) := by
  classical

  have hrq : rres k (gv ℚ k i) ≠ 0 := left_ne_zero_of_mul_eq_one (rres_mul_prod hi)
  have hrq' : rres k (gv ℚ k j) ≠ 0 := left_ne_zero_of_mul_eq_one (rres_mul_prod hj)

  obtain ⟨ρ, hρ⟩ : ∃ r : 𝕜, r = ((rres k (gv ℚ k i) : ℚ) : 𝕜) := ⟨_, rfl⟩
  obtain ⟨ρ', hρ'⟩ : ∃ r : 𝕜, r = ((rres k (gv ℚ k j) : ℚ) : 𝕜) := ⟨_, rfl⟩
  obtain ⟨pp, hpp⟩ : ∃ r : 𝕜, r = ((p : ℕ) : 𝕜) := ⟨_, rfl⟩
  obtain ⟨qq, hqq⟩ : ∃ r : 𝕜, r = ((q : ℕ) : 𝕜) := ⟨_, rfl⟩
  have hρ0 : ρ ≠ 0 := by rw [hρ]; exact_mod_cast hrq
  have hρ'0 : ρ' ≠ 0 := by rw [hρ']; exact_mod_cast hrq'
  have hpp0 : pp ≠ 0 := by rw [hpp]; exact Nat.cast_ne_zero.mpr (by omega)
  have hqq0 : qq ≠ 0 := by rw [hqq]; exact Nat.cast_ne_zero.mpr (by omega)
  have hcst1 : cst 𝕜 (rres k (gv ℚ k i) * ((p : ℕ) : ℚ)) = RatFunc.C ρ * RatFunc.C pp := by
    rw [hρ, hpp, map_mul, cst_apply, cst_apply, Rat.cast_natCast]
  have hcst2 : cst 𝕜 (rres k (gv ℚ k j)) = RatFunc.C ρ' := by rw [hρ', cst_apply]
  have hcstq : cst 𝕜 ((q : ℕ) : ℚ) = RatFunc.C qq := by rw [hqq, cst_apply, Rat.cast_natCast]

  obtain ⟨hU0, hAcong⟩ := mark_tU hi hp hfm
  obtain ⟨hV0, hBcong⟩ := mark_tU hj hq hgm
  rw [← hρ, ← hpp] at hAcong
  rw [← hρ', ← hqq] at hBcong
  obtain ⟨hUord, T, S, hT1, hS2, hVid, hSid⟩ :=
    mark_TS hρ0 hρ'0 hpp0 hqq0 hU0 hV0 hAcong hBcong

  have hx : RF.OrdGE τ (p : ℤ) (f - cst 𝕜 (gv ℚ k i)) := by
    rw [cst_apply, gv_cast]
    exact Or.inr (le_of_eq hfm.symm)
  have hy : RF.OrdGE τ (q : ℤ) (g - cst 𝕜 (gv ℚ k j)) := by
    rw [cst_apply, gv_cast]
    exact Or.inr (le_of_eq hgm.symm)

  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = k + (s.sup fun σ => max (tm σ).a (tm σ).b) + 1 := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = (s.sup fun σ => (tm σ).d + (tm σ).e) + 1 := ⟨_, rfl⟩
  have hNa : ∀ σ ∈ s, k + (tm σ).a < N := by
    intro σ hσ
    have h1 := Finset.le_sup (f := fun σ => max (tm σ).a (tm σ).b) hσ
    have h2 : (tm σ).a ≤ max (tm σ).a (tm σ).b := le_max_left _ _
    omega
  have hNb : ∀ σ ∈ s, k + (tm σ).b < N := by
    intro σ hσ
    have h1 := Finset.le_sup (f := fun σ => max (tm σ).a (tm σ).b) hσ
    have h2 : (tm σ).b ≤ max (tm σ).a (tm σ).b := le_max_right _ _
    omega
  have hMd : ∀ σ ∈ s, (tm σ).d + (tm σ).e < M := by
    intro σ hσ
    have h1 := Finset.le_sup (f := fun σ => (tm σ).d + (tm σ).e) hσ
    omega

  have key : ∀ σ ∈ s,
      cst 𝕜 (Cc σ) * termV k f g (tm σ) * (RatFunc.C ρ * RatFunc.C pp) ^ w
        = Uf k f ^ w * (cst 𝕜 (Cc σ * ((rres k (gv ℚ k i) * ((p : ℕ) : ℚ))
                ^ ((tm σ).c + (tm σ).e) * rres k (gv ℚ k j) ^ ((tm σ).d + (tm σ).e)))
            * ((Pat k f * f ^ (tm σ).a) * ((Pat k g * g ^ (tm σ).b)
                * ((cst 𝕜 ((q : ℕ) : ℚ) + T) ^ (tm σ).d * (T + S) ^ (tm σ).e)))) := by
    intro σ hσ
    have hwσ : (tm σ).c + (tm σ).d + 3 * (tm σ).e = w := hwt σ hσ
    have hid := term_identity (a := (tm σ).a) (b := (tm σ).b) (Pf := Pat k f) (Pg := Pat k g)
      (F := f) (G := g) hwσ hVid hSid
    have hcc : cst 𝕜 (Cc σ * ((rres k (gv ℚ k i) * ((p : ℕ) : ℚ)) ^ ((tm σ).c + (tm σ).e)
          * rres k (gv ℚ k j) ^ ((tm σ).d + (tm σ).e)))
        = cst 𝕜 (Cc σ) * ((RatFunc.C ρ * RatFunc.C pp) ^ ((tm σ).c + (tm σ).e)
            * RatFunc.C ρ' ^ ((tm σ).d + (tm σ).e)) := by
      rw [map_mul, map_mul, map_pow, map_pow, hcst1, hcst2]
    rw [hcc, hcstq]
    simp only [termV, Zf]
    linear_combination (cst 𝕜 (Cc σ)) * hid
  have hJ : Jv k s tm Cc f g * (RatFunc.C ρ * RatFunc.C pp) ^ w
      = Uf k f ^ w * ∑ σ ∈ s, (cst 𝕜 (Cc σ * ((rres k (gv ℚ k i) * ((p : ℕ) : ℚ))
                ^ ((tm σ).c + (tm σ).e) * rres k (gv ℚ k j) ^ ((tm σ).d + (tm σ).e)))
            * ((Pat k f * f ^ (tm σ).a) * ((Pat k g * g ^ (tm σ).b)
                * ((cst 𝕜 ((q : ℕ) : ℚ) + T) ^ (tm σ).d * (T + S) ^ (tm σ).e)))) := by
    rw [show Jv k s tm Cc f g = ∑ σ ∈ s, cst 𝕜 (Cc σ) * termV k f g (tm σ) from rfl,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl key

  have hord : RF.OrdGE τ (w : ℤ) (∑ σ ∈ s, (cst 𝕜 (Cc σ * ((rres k (gv ℚ k i) * ((p : ℕ) : ℚ))
                ^ ((tm σ).c + (tm σ).e) * rres k (gv ℚ k j) ^ ((tm σ).d + (tm σ).e)))
            * ((Pat k f * f ^ (tm σ).a) * ((Pat k g * g ^ (tm σ).b)
                * ((cst 𝕜 ((q : ℕ) : ℚ) + T) ^ (tm σ).d * (T + S) ^ (tm σ).e))))) := by
    have hexp : ∀ σ ∈ s,
        (cst 𝕜 (Cc σ * ((rres k (gv ℚ k i) * ((p : ℕ) : ℚ)) ^ ((tm σ).c + (tm σ).e)
              * rres k (gv ℚ k j) ^ ((tm σ).d + (tm σ).e)))
            * ((Pat k f * f ^ (tm σ).a) * ((Pat k g * g ^ (tm σ).b)
                * ((cst 𝕜 ((q : ℕ) : ℚ) + T) ^ (tm σ).d * (T + S) ^ (tm σ).e))))
          = ∑ n ∈ range N, ∑ m ∈ range N, ∑ l ∈ range M, ∑ h ∈ range M,
              cst 𝕜 (Cc σ * certTerm k (gv ℚ k i) (gv ℚ k j) p q (tm σ) n m l h)
                * ((f - cst 𝕜 (gv ℚ k i)) ^ n * (g - cst 𝕜 (gv ℚ k j)) ^ m * (T ^ l * S ^ h)) := by
      intro σ hσ
      rw [pat_pow_expand (gv ℚ k i) (tm σ).a f (hNa σ hσ),
        pat_pow_expand (gv ℚ k j) (tm σ).b g (hNb σ hσ),
        binTS_expand (tm σ).d (tm σ).e ((q : ℕ) : ℚ) T S (hMd σ hσ), mul_sum4]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ =>
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun h _ => ?_
      simp only [certTerm, map_mul, map_pow]
      ring
    rw [Finset.sum_congr rfl hexp, sum_swap4]
    refine RF.OrdGE.sum fun n _ => RF.OrdGE.sum fun m _ => RF.OrdGE.sum fun l _ =>
      RF.OrdGE.sum fun h _ => ?_
    rw [← Finset.sum_mul, ← map_sum]
    by_cases hn0 : n = 0
    · have hz : (∑ σ ∈ s, Cc σ * certTerm k (gv ℚ k i) (gv ℚ k j) p q (tm σ) n m l h) = 0 :=
        Finset.sum_eq_zero fun σ _ => by simp [certTerm, hn0, phi_zero hi]
      rw [hz, map_zero, zero_mul]
      exact Or.inl rfl
    by_cases hm0 : m = 0
    · have hz : (∑ σ ∈ s, Cc σ * certTerm k (gv ℚ k i) (gv ℚ k j) p q (tm σ) n m l h) = 0 :=
        Finset.sum_eq_zero fun σ _ => by simp [certTerm, hm0, phi_zero hj]
      rw [hz, map_zero, zero_mul]
      exact Or.inl rfl
    by_cases hlt : p * n + q * m + l + 2 * h < w
    · rw [hcert n m l h (by omega) (by omega) hlt, map_zero, zero_mul]
      exact Or.inl rfl
    · push_neg at hlt
      refine (ordGE_cst_mul _
        (((hx.pow n).mul (hy.pow m)).mul ((hT1.pow l).mul (hS2.pow h)))).mono ?_
      have hcast : (w : ℤ) ≤ (p : ℤ) * (n : ℤ) + (q : ℤ) * (m : ℤ) + (l : ℤ) + 2 * (h : ℤ) := by
        exact_mod_cast hlt
      linarith [hcast, mul_comm (n : ℤ) (p : ℤ), mul_comm (m : ℤ) (q : ℤ)]

  have hUw : RF.OrdGE τ (-(w : ℤ)) (Uf k f ^ w) := by
    have h := (show RF.OrdGE τ (-1) (Uf k f) from Or.inr (le_of_eq hUord.symm)).pow w
    simpa using h
  have h0 : RF.OrdGE τ 0 (Jv k s tm Cc f g * (RatFunc.C ρ * RatFunc.C pp) ^ w) := by
    rw [hJ]
    simpa using hUw.mul hord
  have hKne : ((RatFunc.C ρ * RatFunc.C pp : RatFunc 𝕜)) ^ w ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (C_ne_zero'_EqBMark hρ0) (C_ne_zero'_EqBMark hpp0))
  have hKord : RF.ordAt τ ((RatFunc.C ρ * RatFunc.C pp : RatFunc 𝕜) ^ w) = 0 := by
    rw [RF.ordAt_pow, RF.ordAt_mul τ (C_ne_zero'_EqBMark hρ0) (C_ne_zero'_EqBMark hpp0),
      RF.ordAt_C τ hρ0, RF.ordAt_C τ hpp0]
    ring
  have hfin := ordGE_div_of_ordAt_zero_EqBMark h0 hKord hKne
  rwa [mul_div_assoc, div_self hKne, mul_one] at hfin

end JSP773.EqB
end
end

/- EqBPole -/
section
noncomputable section

namespace JSP773.EqB

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

private lemma ordAt_one'_EqBPole (τ : 𝕜) : RF.ordAt τ (1 : RatFunc 𝕜) = 0 := by
  have h : (1 : RatFunc 𝕜) = RatFunc.C 1 := (map_one _).symm
  rw [h, RF.ordAt_C τ one_ne_zero]

private lemma ordAt_zero'_EqBPole (τ : 𝕜) : RF.ordAt τ (0 : RatFunc 𝕜) = 0 := by
  have h := RF.ordAt_inv τ (0 : RatFunc 𝕜)
  rw [inv_zero] at h
  omega

private lemma ordInf_one' : RF.ordInf (1 : RatFunc 𝕜) = 0 := by
  have h : (1 : RatFunc 𝕜) = RF.ofPoly 1 := (map_one _).symm
  rw [h, RF.ordInf_ofPoly]
  simp

private lemma ordInf_zero' : RF.ordInf (0 : RatFunc 𝕜) = 0 := by
  have h := RF.ordInf_inv (0 : RatFunc 𝕜)
  rw [inv_zero] at h
  omega

private lemma ordInf_C'_EqBPole (c : 𝕜) : RF.ordInf (RatFunc.C c) = 0 := by
  have h : (RatFunc.C c : RatFunc 𝕜) = RF.ofPoly (Polynomial.C c) := (RatFunc.algebraMap_C c).symm
  rw [h, RF.ordInf_ofPoly]
  simp

private lemma ordAt_prod {ι : Type*} {τ : 𝕜} {s : Finset ι} {F : ι → RatFunc 𝕜}
    (h : ∀ i ∈ s, F i ≠ 0) : RF.ordAt τ (∏ i ∈ s, F i) = ∑ i ∈ s, RF.ordAt τ (F i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [ordAt_one'_EqBPole τ]
  | cons i s hi ih =>
    have hmem : ∀ j ∈ s, F j ≠ 0 := fun j hj => h j (Finset.mem_cons_of_mem hj)
    rw [Finset.prod_cons, Finset.sum_cons,
      RF.ordAt_mul τ (h i (Finset.mem_cons_self i s))
        (Finset.prod_ne_zero_iff.mpr hmem), ih hmem]

private lemma ordGE_div_of_ordAt_zero_EqBPole {τ : 𝕜} {a : ℤ} {x y : RatFunc 𝕜} (hx : RF.OrdGE τ a x)
    (hy : RF.ordAt τ y = 0) (hy0 : y ≠ 0) : RF.OrdGE τ a (x / y) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact Or.inl (by simp)
  · exact Or.inr (by rw [RF.ordAt_div τ hx0 hy0, hy, sub_zero]; exact hx.resolve_left hx0)

private lemma Zf_eq {k : ℕ} (f g : RatFunc 𝕜) (hU : Uf k f ≠ 0) :
    Zf k f g = Uf k f ^ 2 * RF.deriv (Uf k g / Uf k f) := by
  rw [RF.deriv_div' _ _ hU,
    show Zf k f g = Uf k f * RF.deriv (Uf k g) - RF.deriv (Uf k f) * Uf k g from rfl]
  field_simp

structure Val (𝕜 : Type*) [Field 𝕜] where

  v : RatFunc 𝕜 → ℤ

  sg : ℤ
  v_zero : v 0 = 0
  v_one : v 1 = 0
  v_mul : ∀ {x y : RatFunc 𝕜}, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y
  v_div : ∀ {x y : RatFunc 𝕜}, x ≠ 0 → y ≠ 0 → v (x / y) = v x - v y
  v_pow : ∀ (x : RatFunc 𝕜) (n : ℕ), v (x ^ n) = n * v x
  v_neg : ∀ x : RatFunc 𝕜, v (-x) = v x
  v_C : ∀ {c : 𝕜}, c ≠ 0 → v (RatFunc.C c) = 0
  v_add : ∀ {x y : RatFunc 𝕜}, x ≠ 0 → y ≠ 0 → v x < v y → x + y ≠ 0 ∧ v (x + y) = v x
  v_deriv : ∀ {x : RatFunc 𝕜}, x ≠ 0 → v x ≠ 0 → RF.deriv x ≠ 0 ∧ v (RF.deriv x) = v x + sg

private def valInf (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] : Val 𝕜 where
  v := RF.ordInf
  sg := 1
  v_zero := ordInf_zero'
  v_one := ordInf_one'
  v_mul := fun hx hy => RF.ordInf_mul hx hy
  v_div := fun hx hy => RF.ordInf_div hx hy
  v_pow := fun x n => RF.ordInf_pow x n
  v_neg := fun x => RF.ordInf_neg x
  v_C := fun _ => ordInf_C'_EqBPole _
  v_add := fun hx hy h => RF.ordInf_add_eq_of_lt hx hy h
  v_deriv := fun hx h => RF.ordInf_deriv hx h

private def valAt (τ : 𝕜) : Val 𝕜 where
  v := RF.ordAt τ
  sg := -1
  v_zero := ordAt_zero'_EqBPole τ
  v_one := ordAt_one'_EqBPole τ
  v_mul := fun hx hy => RF.ordAt_mul τ hx hy
  v_div := fun hx hy => RF.ordAt_div τ hx hy
  v_pow := fun x n => RF.ordAt_pow τ x n
  v_neg := fun x => RF.ordAt_neg τ x
  v_C := fun hc => RF.ordAt_C τ hc
  v_add := fun hx hy h => RF.ordAt_add_eq_of_lt τ hx hy h
  v_deriv := fun hx h => ⟨(RF.ordAt_deriv τ hx h).1, by rw [(RF.ordAt_deriv τ hx h).2]; ring⟩

namespace Val

variable (V : Val 𝕜)

private lemma ne_zero_of_v {x : RatFunc 𝕜} (h : V.v x ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact h V.v_zero

private lemma sub_C {x : RatFunc 𝕜} (hx0 : x ≠ 0) (hx : V.v x < 0) (c : 𝕜) :
    x - RatFunc.C c ≠ 0 ∧ V.v (x - RatFunc.C c) = V.v x := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [map_zero, sub_zero]
    exact ⟨hx0, rfl⟩
  · have hCne : (RatFunc.C c : RatFunc 𝕜) ≠ 0 := by
      rw [← RatFunc.algebraMap_C]
      exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hc)
    have hlt : V.v x < V.v (-(RatFunc.C c : RatFunc 𝕜)) := by
      rw [V.v_neg, V.v_C hc]; exact hx
    have h := V.v_add hx0 (neg_ne_zero.2 hCne) hlt
    rw [sub_eq_add_neg]
    exact h

private lemma prod_sub_C {x : RatFunc 𝕜} (hx0 : x ≠ 0) (hx : V.v x < 0) (cs : ℕ → 𝕜) (N : ℕ) :
    (∏ i ∈ range N, (x - RatFunc.C (cs i))) ≠ 0 ∧
      V.v (∏ i ∈ range N, (x - RatFunc.C (cs i))) = (N : ℤ) * V.v x := by
  induction N with
  | zero => simp [V.v_one]
  | succ N ih =>
    obtain ⟨hne, hv⟩ := ih
    obtain ⟨hne2, hv2⟩ := V.sub_C hx0 hx (cs N)
    rw [prod_range_succ]
    refine ⟨mul_ne_zero hne hne2, ?_⟩
    rw [V.v_mul hne hne2, hv, hv2]
    push_cast
    ring

private lemma pat (k : ℕ) {m : ℕ} (hm : 1 ≤ m) {f : RatFunc 𝕜} (hf : V.v f = -(m : ℤ)) :
    Pat k f ≠ 0 ∧ V.v (Pat k f) = -((k : ℤ) * (m : ℤ)) := by
  have hlt : V.v f < 0 := by rw [hf]; omega
  have hf0 : f ≠ 0 := V.ne_zero_of_v (by rw [hf]; omega)
  obtain ⟨h1, h2⟩ := V.prod_sub_C hf0 hlt (gv 𝕜 k) k
  refine ⟨h1, ?_⟩
  rw [show Pat k f = ∏ i ∈ range k, (f - RatFunc.C (gv 𝕜 k i)) from rfl, h2, hf]
  ring

private lemma uf {k m : ℕ} (hm : 1 ≤ m) {f : RatFunc 𝕜} (hf : V.v f = -(m : ℤ)) :
    Uf k f ≠ 0 ∧ V.v (Uf k f) = ((k : ℤ) - 1) * (m : ℤ) + V.sg := by
  have hf0 : f ≠ 0 := V.ne_zero_of_v (by rw [hf]; omega)
  obtain ⟨hP0, hPv⟩ := V.pat k hm hf
  obtain ⟨hd0, hdv⟩ := V.v_deriv hf0 (by rw [hf]; omega)
  refine ⟨div_ne_zero hd0 hP0, ?_⟩
  rw [show Uf k f = RF.deriv f / Pat k f from rfl, V.v_div hd0 hP0, hdv, hPv, hf]
  ring

private lemma zf {k m n : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n)
    {f g : RatFunc 𝕜} (hf : V.v f = -(m : ℤ)) (hg : V.v g = -(n : ℤ)) :
    Zf k f g ≠ 0 ∧ V.v (Zf k f g) = ((k : ℤ) - 1) * ((m : ℤ) + (n : ℤ)) + 3 * V.sg := by
  obtain ⟨hU0, hUv⟩ := V.uf (k := k) hm hf
  obtain ⟨hW0, hWv⟩ := V.uf (k := k) hn hg
  have hq0 : Uf k g / Uf k f ≠ 0 := div_ne_zero hW0 hU0
  have hqv : V.v (Uf k g / Uf k f) = ((k : ℤ) - 1) * ((n : ℤ) - (m : ℤ)) := by
    rw [V.v_div hW0 hU0, hUv, hWv]; ring
  have hqne : V.v (Uf k g / Uf k f) ≠ 0 := by
    rw [hqv]
    refine mul_ne_zero ?_ ?_
    · have : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      omega
    · have : (m : ℤ) ≠ (n : ℤ) := by exact_mod_cast hmn
      omega
  obtain ⟨hdq0, hdqv⟩ := V.v_deriv hq0 hqne
  have hrep : Zf k f g = Uf k f ^ 2 * RF.deriv (Uf k g / Uf k f) := Zf_eq f g hU0
  refine ⟨by rw [hrep]; exact mul_ne_zero (pow_ne_zero 2 hU0) hdq0, ?_⟩
  rw [hrep, V.v_mul (pow_ne_zero 2 hU0) hdq0, V.v_pow, hUv, hdqv, hqv]
  push_cast
  ring

private lemma term {k m n : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n)
    {f g : RatFunc 𝕜} (hf : V.v f = -(m : ℤ)) (hg : V.v g = -(n : ℤ)) (t : Term) :
    termV k f g t ≠ 0 ∧
      V.v (termV k f g t)
        = t.Iv k * (m : ℤ) + t.Lv k * (n : ℤ) + V.sg * (t.wt : ℤ) := by
  have hf0 : f ≠ 0 := V.ne_zero_of_v (by rw [hf]; omega)
  have hg0 : g ≠ 0 := V.ne_zero_of_v (by rw [hg]; omega)
  obtain ⟨hPf0, hPfv⟩ := V.pat k hm hf
  obtain ⟨hPg0, hPgv⟩ := V.pat k hn hg
  obtain ⟨hU0, hUv⟩ := V.uf (k := k) hm hf
  obtain ⟨hW0, hWv⟩ := V.uf (k := k) hn hg
  obtain ⟨hZ0, hZv⟩ := V.zf hk hm hn hmn hf hg
  have n1 : Pat k f * Pat k g ≠ 0 := mul_ne_zero hPf0 hPg0
  have n2 : Pat k f * Pat k g * f ^ t.a ≠ 0 := mul_ne_zero n1 (pow_ne_zero _ hf0)
  have n3 : Pat k f * Pat k g * f ^ t.a * g ^ t.b ≠ 0 := mul_ne_zero n2 (pow_ne_zero _ hg0)
  have n4 : Pat k f * Pat k g * f ^ t.a * g ^ t.b * Uf k f ^ t.c ≠ 0 :=
    mul_ne_zero n3 (pow_ne_zero _ hU0)
  have n5 : Pat k f * Pat k g * f ^ t.a * g ^ t.b * Uf k f ^ t.c * Uf k g ^ t.d ≠ 0 :=
    mul_ne_zero n4 (pow_ne_zero _ hW0)
  have hterm : termV k f g t
      = Pat k f * Pat k g * f ^ t.a * g ^ t.b * Uf k f ^ t.c * Uf k g ^ t.d * Zf k f g ^ t.e :=
    rfl
  refine ⟨by rw [hterm]; exact mul_ne_zero n5 (pow_ne_zero _ hZ0), ?_⟩
  rw [hterm, V.v_mul n5 (pow_ne_zero _ hZ0), V.v_mul n4 (pow_ne_zero _ hW0),
    V.v_mul n3 (pow_ne_zero _ hU0), V.v_mul n2 (pow_ne_zero _ hg0),
    V.v_mul n1 (pow_ne_zero _ hf0), V.v_mul hPf0 hPg0,
    V.v_pow, V.v_pow, V.v_pow, V.v_pow, V.v_pow,
    hPfv, hPgv, hf, hg, hUv, hWv, hZv]
  simp only [Term.Iv, Term.Lv, Term.wt]
  push_cast
  ring

end Val

private lemma ordGE_termV_core {k : ℕ} {f g : RatFunc 𝕜} {τ : 𝕜} {pf pg u w z : ℤ}
    (hf : RF.OrdGE τ 0 f) (hg : RF.OrdGE τ 0 g)
    (hPf : RF.OrdGE τ pf (Pat k f)) (hPg : RF.OrdGE τ pg (Pat k g))
    (hU : RF.OrdGE τ u (Uf k f)) (hW : RF.OrdGE τ w (Uf k g))
    (hZ : RF.OrdGE τ z (Zf k f g)) (t : Term) :
    RF.OrdGE τ (pf + pg + (t.c : ℤ) * u + (t.d : ℤ) * w + (t.e : ℤ) * z) (termV k f g t) := by
  have ha : RF.OrdGE τ 0 (f ^ t.a) := by simpa using hf.pow t.a
  have hb : RF.OrdGE τ 0 (g ^ t.b) := by simpa using hg.pow t.b
  have hc : RF.OrdGE τ ((t.c : ℤ) * u) (Uf k f ^ t.c) := hU.pow t.c
  have hd : RF.OrdGE τ ((t.d : ℤ) * w) (Uf k g ^ t.d) := hW.pow t.d
  have he : RF.OrdGE τ ((t.e : ℤ) * z) (Zf k f g ^ t.e) := hZ.pow t.e
  have hterm : termV k f g t
      = Pat k f * Pat k g * f ^ t.a * g ^ t.b * Uf k f ^ t.c * Uf k g ^ t.d * Zf k f g ^ t.e :=
    rfl
  rw [hterm]
  exact ((((((hPf.mul hPg).mul ha).mul hb).mul hc).mul hd).mul he).mono (le_of_eq (by ring))

private lemma ordGE_Uf_lone {k : ℕ} {f : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f)
    (hPf : 1 ≤ RF.ordAt τ (Pat k f)) (hPf0 : Pat k f ≠ 0) :
    RF.OrdGE τ (-1) (Uf k f) := by
  classical
  have hprod : Pat k f = ∏ i ∈ range k, (f - RatFunc.C (gv 𝕜 k i)) := rfl
  have hfac0 : ∀ i ∈ range k, f - RatFunc.C (gv 𝕜 k i) ≠ 0 := by
    rw [hprod] at hPf0
    exact Finset.prod_ne_zero_iff.mp hPf0
  have hsum : RF.ordAt τ (Pat k f) = ∑ i ∈ range k, RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i)) := by
    rw [hprod, ordAt_prod hfac0]

  have hfacreg : ∀ i ∈ range k, 0 ≤ RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i)) := by
    intro i hi
    exact (hf.sub (RF.OrdGE.C τ (gv 𝕜 k i))).resolve_left (hfac0 i hi)

  obtain ⟨i₀, hi₀, hi₀pos⟩ :
      ∃ i₀ ∈ range k, 1 ≤ RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i₀)) := by
    by_contra hcon
    push_neg at hcon
    have hzero : ∀ i ∈ range k, RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i)) = 0 := by
      intro i hi
      have := hcon i hi
      have := hfacreg i hi
      omega
    rw [hsum, Finset.sum_congr rfl hzero] at hPf
    simp at hPf

  have hgvne : ∀ i j : ℕ, i ≠ j → gv 𝕜 k i ≠ gv 𝕜 k j := by
    intro i j hij h
    rw [gv, gv, sub_left_inj] at h
    have h2 : (2 : 𝕜) ≠ 0 := by norm_num
    exact hij (Nat.cast_injective (mul_left_cancel₀ h2 h))
  have hother : ∀ j ∈ range k, j ≠ i₀ → RF.ordAt τ (f - RatFunc.C (gv 𝕜 k j)) = 0 := by
    intro j hj hne
    have hcne : gv 𝕜 k i₀ - gv 𝕜 k j ≠ 0 :=
      sub_ne_zero.mpr (hgvne i₀ j (Ne.symm hne))
    have hCne : (RatFunc.C (gv 𝕜 k i₀ - gv 𝕜 k j) : RatFunc 𝕜) ≠ 0 := by
      rw [← RatFunc.algebraMap_C]
      exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hcne)
    have hC0 : RF.ordAt τ (RatFunc.C (gv 𝕜 k i₀ - gv 𝕜 k j) : RatFunc 𝕜) = 0 :=
      RF.ordAt_C τ hcne
    have hlt : RF.ordAt τ (RatFunc.C (gv 𝕜 k i₀ - gv 𝕜 k j) : RatFunc 𝕜)
        < RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i₀)) := by rw [hC0]; omega
    have hadd := RF.ordAt_add_eq_of_lt τ hCne (hfac0 i₀ hi₀) hlt
    have hrw : (RatFunc.C (gv 𝕜 k i₀ - gv 𝕜 k j) : RatFunc 𝕜) + (f - RatFunc.C (gv 𝕜 k i₀))
        = f - RatFunc.C (gv 𝕜 k j) := by
      rw [map_sub]
      ring
    rw [hrw, hC0] at hadd
    exact hadd.2
  have hPeq : RF.ordAt τ (Pat k f) = RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i₀)) := by
    rw [hsum, Finset.sum_eq_single_of_mem i₀ hi₀ hother]

  have hdne : RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i₀)) ≠ 0 := by omega
  obtain ⟨hd0, hdv⟩ := RF.ordAt_deriv τ (hfac0 i₀ hi₀) hdne
  have hderiv : RF.deriv (f - RatFunc.C (gv 𝕜 k i₀)) = RF.deriv f := by
    rw [RF.deriv_sub, RF.deriv_C, sub_zero]
  rw [hderiv] at hd0 hdv
  refine Or.inr ?_
  rw [show Uf k f = RF.deriv f / Pat k f from rfl, RF.ordAt_div τ hd0 hPf0, hdv, hPeq]
  omega

theorem ordInf_termV {k m n : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n)
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ)) (hg : RF.ordInf g = -(n : ℤ)) (t : Term) :
    termV k f g t ≠ 0 ∧
      RF.ordInf (termV k f g t) = t.Iv k * (m : ℤ) + t.Lv k * (n : ℤ) + (t.wt : ℤ) := by
  obtain ⟨h1, h2⟩ := (valInf 𝕜).term hk hm hn hmn hf hg t
  refine ⟨h1, ?_⟩
  have h2' : RF.ordInf (termV k f g t)
      = t.Iv k * (m : ℤ) + t.Lv k * (n : ℤ) + 1 * (t.wt : ℤ) := h2
  rw [h2']
  ring

theorem ordAt_termV_pole {k m n : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n)
    {f g : RatFunc 𝕜} {τ : 𝕜} (hf : RF.ordAt τ f = -(m : ℤ)) (hg : RF.ordAt τ g = -(n : ℤ))
    (t : Term) :
    termV k f g t ≠ 0 ∧
      RF.ordAt τ (termV k f g t) = t.Iv k * (m : ℤ) + t.Lv k * (n : ℤ) - (t.wt : ℤ) := by
  obtain ⟨h1, h2⟩ := (valAt τ).term hk hm hn hmn hf hg t
  refine ⟨h1, ?_⟩
  have h2' : RF.ordAt τ (termV k f g t)
      = t.Iv k * (m : ℤ) + t.Lv k * (n : ℤ) + (-1) * (t.wt : ℤ) := h2
  rw [h2']
  ring

theorem ordGE_termV_regular {k : ℕ} {f g : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f)
    (hg : RF.OrdGE τ 0 g) (hPf : RF.ordAt τ (Pat k f) = 0) (hPg : RF.ordAt τ (Pat k g) = 0)
    (hPf0 : Pat k f ≠ 0) (hPg0 : Pat k g ≠ 0) (t : Term) : RF.OrdGE τ 0 (termV k f g t) := by
  have hU : RF.OrdGE τ 0 (Uf k f) :=
    ordGE_div_of_ordAt_zero_EqBPole (RF.OrdGE.deriv_regular hf) hPf hPf0
  have hW : RF.OrdGE τ 0 (Uf k g) :=
    ordGE_div_of_ordAt_zero_EqBPole (RF.OrdGE.deriv_regular hg) hPg hPg0
  have hZ : RF.OrdGE τ 0 (Zf k f g) := by
    have h1 : RF.OrdGE τ (0 + 0) (Uf k f * RF.deriv (Uf k g)) :=
      hU.mul (RF.OrdGE.deriv_regular hW)
    have h2 : RF.OrdGE τ (0 + 0) (RF.deriv (Uf k f) * Uf k g) :=
      (RF.OrdGE.deriv_regular hU).mul hW
    have h3 := h1.sub h2
    exact h3.mono (by norm_num)
  have hPfG : RF.OrdGE τ 0 (Pat k f) := Or.inr (le_of_eq hPf.symm)
  have hPgG : RF.OrdGE τ 0 (Pat k g) := Or.inr (le_of_eq hPg.symm)
  exact (ordGE_termV_core hf hg hPfG hPgG hU hW hZ t).mono (by simp)

theorem ordGE_termV_lone {k w : ℕ} {f g : RatFunc 𝕜} {τ : 𝕜} (hw : 1 ≤ w) (hf : RF.OrdGE τ 0 f)
    (hg : RF.OrdGE τ 0 g) (hPf : 1 ≤ RF.ordAt τ (Pat k f)) (hPg : RF.ordAt τ (Pat k g) = 0)
    (hPf0 : Pat k f ≠ 0) (hPg0 : Pat k g ≠ 0) {t : Term} (hwt : t.wt = w) :
    RF.OrdGE τ (1 - (w : ℤ)) (termV k f g t) := by
  have hU : RF.OrdGE τ (-1) (Uf k f) := ordGE_Uf_lone hf hPf hPf0
  have hW : RF.OrdGE τ 0 (Uf k g) :=
    ordGE_div_of_ordAt_zero_EqBPole (RF.OrdGE.deriv_regular hg) hPg hPg0
  have hZ : RF.OrdGE τ (-2) (Zf k f g) := by
    have h1 : RF.OrdGE τ (-2) (Uf k f * RF.deriv (Uf k g)) :=
      (hU.mul (RF.OrdGE.deriv_regular hW)).mono (by norm_num)
    have h2 : RF.OrdGE τ (-2) (RF.deriv (Uf k f) * Uf k g) :=
      (hU.of_deriv.mul hW).mono (by norm_num)
    exact h1.sub h2
  have hPfG : RF.OrdGE τ 1 (Pat k f) := Or.inr hPf
  have hPgG : RF.OrdGE τ 0 (Pat k g) := Or.inr (le_of_eq hPg.symm)
  refine (ordGE_termV_core hf hg hPfG hPgG hU hW hZ t).mono ?_
  simp only [Term.wt] at hwt
  omega

theorem ordGE_termV_lone' {k w : ℕ} {f g : RatFunc 𝕜} {τ : 𝕜} (hw : 1 ≤ w) (hf : RF.OrdGE τ 0 f)
    (hg : RF.OrdGE τ 0 g) (hPf : RF.ordAt τ (Pat k f) = 0) (hPg : 1 ≤ RF.ordAt τ (Pat k g))
    (hPf0 : Pat k f ≠ 0) (hPg0 : Pat k g ≠ 0) {t : Term} (hwt : t.wt = w) :
    RF.OrdGE τ (1 - (w : ℤ)) (termV k f g t) := by
  have hU : RF.OrdGE τ 0 (Uf k f) :=
    ordGE_div_of_ordAt_zero_EqBPole (RF.OrdGE.deriv_regular hf) hPf hPf0
  have hW : RF.OrdGE τ (-1) (Uf k g) := ordGE_Uf_lone hg hPg hPg0
  have hZ : RF.OrdGE τ (-2) (Zf k f g) := by
    have h1 : RF.OrdGE τ (-2) (Uf k f * RF.deriv (Uf k g)) :=
      (hU.mul hW.of_deriv).mono (by norm_num)
    have h2 : RF.OrdGE τ (-2) (RF.deriv (Uf k f) * Uf k g) :=
      (hU.of_deriv.mul hW).mono (by norm_num)
    exact h1.sub h2
  have hPfG : RF.OrdGE τ 0 (Pat k f) := Or.inr (le_of_eq hPf.symm)
  have hPgG : RF.OrdGE τ 1 (Pat k g) := Or.inr hPg
  refine (ordGE_termV_core hf hg hPfG hPgG hU hW hZ t).mono ?_
  simp only [Term.wt] at hwt
  omega

theorem ne_zero_of_unique_min_ordInf {ι : Type*} {s : Finset ι} (F : ι → RatFunc 𝕜) {x₀ : ι}
    (hx₀ : x₀ ∈ s) (h₀ : F x₀ ≠ 0)
    (hlt : ∀ x ∈ s, x ≠ x₀ → F x = 0 ∨ RF.ordInf (F x₀) < RF.ordInf (F x)) :
    (∑ x ∈ s, F x) ≠ 0 ∧ RF.ordInf (∑ x ∈ s, F x) = RF.ordInf (F x₀) := by
  classical
  have hsplit : ∑ x ∈ s, F x = F x₀ + ∑ x ∈ s.erase x₀, F x :=
    (Finset.add_sum_erase s F hx₀).symm
  have hrest : RF.InfGE (RF.ordInf (F x₀) + 1) (∑ x ∈ s.erase x₀, F x) := by
    refine RF.InfGE.sum ?_
    intro x hx
    rcases hlt x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx) with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  rcases eq_or_ne (∑ x ∈ s.erase x₀, F x) 0 with hz | hz
  · rw [hsplit, hz, add_zero]
    exact ⟨h₀, rfl⟩
  · have hge := hrest.resolve_left hz
    have hlt2 : RF.ordInf (F x₀) < RF.ordInf (∑ x ∈ s.erase x₀, F x) := by omega
    obtain ⟨hne, heq⟩ := RF.ordInf_add_eq_of_lt h₀ hz hlt2
    rw [hsplit]
    exact ⟨hne, heq⟩

end JSP773.EqB
end
end
