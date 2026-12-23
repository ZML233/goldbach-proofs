import Conjectures.Erdos.P931.Slopes02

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

/- DPresX -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

def muP (cA cB : 𝕜) (k ℓ e d i j : ℕ) : 𝕜 :=
  cA * e * dPg (fun n : ℕ => (n : 𝕜)) ℓ j / (cB * d * dPg (fun n : ℕ => (n : 𝕜)) k i)

def Cond3 (R : ℕ → ℕ → 𝕜[X]) (cA cB : 𝕜) (k ℓ A B w x y : ℕ) : Prop :=
  ∀ i < k, ∀ j < ℓ, ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
    (X - C (muP cA cB k ℓ e d i j)) ^ (w - (e * (x + a') + d * (y + b'))) ∣
      shift R (i : 𝕜) (j : 𝕜) A B a' b'

lemma muP_mul_eq {cA cB : 𝕜} (hcB : cB ≠ 0) {k ℓ e d i j : ℕ} (hd : 1 ≤ d) (hi : i + 1 < k) :
    muP cA cB k ℓ e d (i + 1) j * ((i : 𝕜) + 1)
      = muP cA cB k ℓ e d i j * ((i : 𝕜) - ((k : 𝕜) - 1)) := by
  have hd0 : (d : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : dPg (fun n : ℕ => (n : 𝕜)) k i ≠ 0 := dPg_int_ne_zero k i (by omega)
  have h2 : dPg (fun n : ℕ => (n : 𝕜)) k (i + 1) ≠ 0 := dPg_int_ne_zero k (i + 1) hi
  have hrat : ((i : 𝕜) - ((k : 𝕜) - 1)) * dPg (fun n : ℕ => (n : 𝕜)) k (i + 1)
      = ((i : 𝕜) + 1) * dPg (fun n : ℕ => (n : 𝕜)) k i := dPg_int_ratio k i hi
  have hDi : cB * (d : 𝕜) * dPg (fun n : ℕ => (n : 𝕜)) k i ≠ 0 :=
    mul_ne_zero (mul_ne_zero hcB hd0) h1
  have hDi1 : cB * (d : 𝕜) * dPg (fun n : ℕ => (n : 𝕜)) k (i + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hcB hd0) h2
  rw [muP, muP, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hDi1 hDi]
  linear_combination (-(cA * (e : 𝕜) * dPg (fun n : ℕ => (n : 𝕜)) ℓ j * cB * (d : 𝕜))) * hrat

lemma bu_zero : bu (0 : 𝕜) = (X : Biv 𝕜) := by simp [bu]

lemma algMap_biv (c : 𝕜) : algebraMap 𝕜 (Biv 𝕜) c = C (C c) := by
  simp [Polynomial.algebraMap_apply, Polynomial.algebraMap_eq]

def bL (μ₁ μ₂ c₁ : 𝕜) : Biv 𝕜 := X * C (X - C μ₂) + C (C c₁ * (X - C μ₁))

lemma bL_eq (μ₁ μ₂ c₁ c₂ : 𝕜) (hμ : μ₂ * c₂ = μ₁ * c₁) :
    bT * bu c₁ - C (C μ₂) * bu c₂ = bL μ₁ μ₂ c₁ := by
  have key : (C (C μ₂) : Biv 𝕜) * C (C c₂) = C (C μ₁) * C (C c₁) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hμ]
  simp only [bT, bu, bL, map_sub, map_mul]
  linear_combination -key

lemma WtE_bL (μ₁ μ₂ c₁ : 𝕜) {e : ℕ} (he : 1 ≤ e) : WtE (bL μ₁ μ₂ c₁) μ₁ 1 e := by
  intro s
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hc : (bL μ₁ μ₂ c₁).coeff 0 = C c₁ * (X - C μ₁) := by
      simp [bL, Polynomial.mul_coeff_zero]
    rw [show e * 0 = 0 from by ring, Nat.sub_zero, pow_one, hc]
    exact dvd_mul_left _ _
  · have hpos : 0 < e * s := Nat.mul_pos (by omega) hs
    rw [show 1 - e * s = 0 from by omega, pow_zero]
    exact one_dvd _

lemma subtr_wtE {R : ℕ → ℕ → 𝕜[X]} {cA cB : 𝕜} {k ℓ A B w x y : ℕ}
    (hT : Cond3 R cA cB k ℓ A B w x y) {i j e d b' h : ℕ}
    (hi : i < k) (hj : j < ℓ) (he : 1 ≤ e) (hd : 1 ≤ d) (hb' : b' < B) :
    WtE (subtr (fun a' => shift R (i : 𝕜) (j : 𝕜) A B a' b') A w h (i : 𝕜))
      (muP cA cB k ℓ e d i j) (w - (e * x + d * (y + b'))) e := by
  refine WtE_sum fun a' ha' => ?_
  rw [mem_range] at ha'
  have h1 : WtE (C (shift R (i : 𝕜) (j : 𝕜) A B a' b') : Biv 𝕜)
      (muP cA cB k ℓ e d i j) (w - (e * (x + a') + d * (y + b'))) e :=
    WtE_C (hT i hi j hj e d he hd a' ha' b' hb')
  refine WtE_mono (WtE_X_pow_mul
    (WtE_mul (WtE_zero (bu (i : 𝕜) ^ (w + h)) (muP cA cB k ℓ e d i j) e) h1) a') ?_
  have k1 : e * (x + a') = e * x + e * a' := by ring
  omega

lemma transl_wtE {R : ℕ → ℕ → 𝕜[X]} {cA cB : 𝕜} (hcB : cB ≠ 0) {k ℓ A B w x y : ℕ}
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hT : Cond3 R cA cB k ℓ A B w x y)
    {i j e d b' h : ℕ} (hi : i + 1 < k) (hj : j < ℓ) (he : 1 ≤ e) (hd : 1 ≤ d) (hb' : b' < B) :
    WtE (transl (fun a' => shift R ((i : 𝕜) + 1) (j : 𝕜) A B a' b') A w h
          ((i : 𝕜) - ((k : 𝕜) - 1)) ((i : 𝕜) + 1))
      (muP cA cB k ℓ e d i j) (w - (e * x + d * (y + b'))) e := by
  have hcast : ((i + 1 : ℕ) : 𝕜) = (i : 𝕜) + 1 := by push_cast; ring
  set μ₁ : 𝕜 := muP cA cB k ℓ e d i j with hμ₁
  set μ₂ : 𝕜 := muP cA cB k ℓ e d (i + 1) j with hμ₂
  set c₁ : 𝕜 := (i : 𝕜) - ((k : 𝕜) - 1) with hc₁
  set c₂ : 𝕜 := (i : 𝕜) + 1 with hc₂
  have hLeq : bT * bu c₁ - C (C μ₂) * bu c₂ = bL μ₁ μ₂ c₁ :=
    bL_eq μ₁ μ₂ c₁ c₂ (muP_mul_eq hcB hd hi)
  refine WtE_sum fun a' ha' => ?_
  rw [mem_range] at ha'
  obtain ⟨q, hq⟩ := hT (i + 1) hi j hj e d he hd a' ha' b' hb'
  rw [hcast, ← hμ₂] at hq
  set N := w - (e * (x + a') + d * (y + b')) with hN
  set Sh := shift R c₂ (j : 𝕜) A B a' b' with hSh
  obtain ⟨m, hm⟩ : ∃ m, w = N + m := ⟨w - N, by omega⟩
  have hqd : q.natDegree ≤ m := by
    by_cases h0 : Sh = 0
    · have hq0 : q = 0 := by
        have h1 := hq
        rw [h0] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ (X_sub_C_ne_zero μ₂))
      simp [hq0]
    · have hq0 : q ≠ 0 := by rintro rfl; simp [hq] at h0
      have hdeg : Sh.natDegree = N + q.natDegree := by
        rw [hq, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero μ₂)) hq0, natDegree_pow,
          natDegree_X_sub_C, mul_one]
      have hle := shift_natDegree_le hR c₂ (j : 𝕜) A B a' b'
      rw [← hSh] at hle
      omega
  have hhom : homA w Sh (bT * bu c₁) (bu c₂)
      = bL μ₁ μ₂ c₁ ^ N * homA m q (bT * bu c₁) (bu c₂) := by
    rw [hm, hq, homA_factor μ₂ hqd N, algMap_biv, hLeq]
  show WtE ((X : Biv 𝕜) ^ a' * (bu c₁ ^ h * homA w Sh (bT * bu c₁) (bu c₂))) μ₁ _ e
  rw [hhom]
  have hpow := WtE_pow (WtE_bL μ₁ μ₂ c₁ he) N
  rw [mul_one] at hpow
  have hz₁ : WtE (bu c₁ ^ h) μ₁ 0 e := WtE_zero _ _ _
  have hz₂ : WtE (homA m q (bT * bu c₁) (bu c₂)) μ₁ 0 e := WtE_zero _ _ _
  refine WtE_mono (WtE_X_pow_mul (WtE_mul hz₁ (WtE_mul hpow hz₂)) a') ?_
  have k1 : e * (x + a') = e * x + e * a' := by ring
  omega

lemma transl_wtE_last (R : ℕ → ℕ → 𝕜[X]) (cA cB : 𝕜) {k ℓ A B w x y : ℕ}
    {i j e d b' h : ℕ} (hik : i + 1 = k) (he : 1 ≤ e) (hd : 1 ≤ d)
    (hlast : w ≤ e * (x + h) + d * y) :
    WtE (transl (fun a' => shift R ((i : 𝕜) + 1) (j : 𝕜) A B a' b') A w h
          ((i : 𝕜) - ((k : 𝕜) - 1)) ((i : 𝕜) + 1))
      (muP cA cB k ℓ e d i j) (w - (e * x + d * (y + b'))) e := by
  have hc₁ : ((i : 𝕜) - ((k : 𝕜) - 1)) = 0 := by
    have hk : (k : 𝕜) = (i : 𝕜) + 1 := by rw [← hik]; push_cast; ring
    rw [hk]; ring
  set μ₁ : 𝕜 := muP cA cB k ℓ e d i j with hμ₁
  set c₂ : 𝕜 := (i : 𝕜) + 1 with hc₂
  refine WtE_sum fun a' ha' => ?_
  set Sh := shift R c₂ (j : 𝕜) A B a' b' with hSh
  show WtE ((X : Biv 𝕜) ^ a' * (bu ((i : 𝕜) - ((k : 𝕜) - 1)) ^ h *
      homA w Sh (bT * bu ((i : 𝕜) - ((k : 𝕜) - 1))) (bu c₂))) μ₁ _ e
  rw [hc₁, bu_zero]
  have hre : (X : Biv 𝕜) ^ a' * ((X : Biv 𝕜) ^ h * homA w Sh (bT * (X : Biv 𝕜)) (bu c₂))
      = X ^ (a' + h) * homA w Sh (bT * (X : Biv 𝕜)) (bu c₂) := by
    rw [pow_add]; ring
  rw [hre]
  refine WtE_mono (WtE_X_pow_mul (WtE_zero (homA w Sh (bT * (X : Biv 𝕜)) (bu c₂)) μ₁ e)
    (a' + h)) ?_
  have k1 : e * (a' + h) = e * a' + e * h := by ring
  have k2 : e * (x + h) = e * x + e * h := by ring
  have k3 : d * (y + b') = d * y + d * b' := by ring
  omega

theorem dxFam_cond3 {R : ℕ → ℕ → 𝕜[X]} {cA cB : 𝕜} (hcB : cB ≠ 0)
    {k ℓ A B w x y h Ag A'' : ℕ} (hAg : Ag + 1 = k)
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hA'' : A + w + h ≤ A'')
    (hlast : ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → w ≤ e * (x + h) + d * y)
    (hT : Cond3 R cA cB k ℓ A B w x y) :
    Cond3 (dxFam R Ag A w h) cA cB k ℓ A'' B w x y := by
  intro i hi j hj e d he hd a'' ha'' b' hb'
  have hAgc : ((Ag : ℕ) : 𝕜) = (k : 𝕜) - 1 := by
    have hk : (k : 𝕜) = (Ag : 𝕜) + 1 := by rw [← hAg]; push_cast; ring
    rw [hk]; ring
  have htr : WtE (transl (fun a' => shift R ((i : 𝕜) + 1) (j : 𝕜) A B a' b') A w h
        ((i : 𝕜) - ((k : 𝕜) - 1)) ((i : 𝕜) + 1))
      (muP cA cB k ℓ e d i j) (w - (e * x + d * (y + b'))) e := by
    rcases Nat.lt_or_ge (i + 1) k with hlt | hge
    · exact transl_wtE hcB hR hT hlt hj he hd hb'
    · exact transl_wtE_last R cA cB (by omega) he hd (hlast e d he hd)
  have hsub := subtr_wtE hT hi hj he hd (h := h) hb'
  have hall := WtE_sub htr hsub a''
  rw [← bexp_coeff R hA'' (i : 𝕜) (j : 𝕜) a'' b', bexp_eq R hR, hAgc]
  refine dvd_trans (pow_dvd_pow _ ?_) hall
  have k1 : e * (x + a'') = e * x + e * a'' := by ring
  omega

lemma cond3_iff {R : ℕ → ℕ → 𝕜[X]} {cA cB : 𝕜} {k ℓ A B w x y : ℕ} :
    Cond3 R cA cB k ℓ A B w x y ↔
      (∀ i < k, ∀ j < ℓ, ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
        (X - C (cA * e * dPg (fun n : ℕ => (n : 𝕜)) ℓ j /
            (cB * d * dPg (fun n : ℕ => (n : 𝕜)) k i))) ^ (w - (e * (x + a') + d * (y + b'))) ∣
          shift R ((fun n : ℕ => (n : 𝕜)) i) ((fun n : ℕ => (n : 𝕜)) j) A B a' b') :=
  Iff.rfl

lemma hlast_of_sub (w x y : ℕ) (hxy : x + y ≤ w) :
    ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → w ≤ e * (x + (w - x - y)) + d * y := by
  intro e d he hd
  have h1 : x + (w - x - y) = w - y := by omega
  rw [h1]
  calc w = (w - y) + y := by omega
    _ ≤ e * (w - y) + d * y :=
        Nat.add_le_add (Nat.le_mul_of_pos_left _ he) (Nat.le_mul_of_pos_left _ hd)

end JSP773.DSec1
end
end

/- DPresY -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

lemma muP_mul_eqY {cA cB : 𝕜} (hcB : cB ≠ 0) {k ℓ e d i j : ℕ} (hd : 1 ≤ d) (hi : i < k)
    (hj : j + 1 < ℓ) :
    muP cA cB k ℓ e d i (j + 1) * ((j : 𝕜) - ((ℓ : 𝕜) - 1))
      = muP cA cB k ℓ e d i j * ((j : 𝕜) + 1) := by
  have hd0 : (d : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : dPg (fun n : ℕ => (n : 𝕜)) k i ≠ 0 := dPg_int_ne_zero k i hi
  have hrat : ((j : 𝕜) - ((ℓ : 𝕜) - 1)) * dPg (fun n : ℕ => (n : 𝕜)) ℓ (j + 1)
      = ((j : 𝕜) + 1) * dPg (fun n : ℕ => (n : 𝕜)) ℓ j := dPg_int_ratio ℓ j hj
  have hD : cB * (d : 𝕜) * dPg (fun n : ℕ => (n : 𝕜)) k i ≠ 0 :=
    mul_ne_zero (mul_ne_zero hcB hd0) h1
  rw [muP, muP, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hD hD]
  linear_combination (cA * (e : 𝕜) * (cB * (d : 𝕜) * dPg (fun n : ℕ => (n : 𝕜)) k i)) * hrat

lemma subtrY_wtE {R : ℕ → ℕ → 𝕜[X]} {cA cB : 𝕜} {k ℓ A B w x y : ℕ}
    (hT : Cond3 R cA cB k ℓ A B w x y) {i j e d a' h : ℕ}
    (hi : i < k) (hj : j < ℓ) (he : 1 ≤ e) (hd : 1 ≤ d) (ha' : a' < A) :
    WtE (subtr (fun b' => shift R (i : 𝕜) (j : 𝕜) A B a' b') B w h (j : 𝕜))
      (muP cA cB k ℓ e d i j) (w - (e * (x + a') + d * y)) d := by
  refine WtE_sum fun b' hb' => ?_
  rw [mem_range] at hb'
  have h1 : WtE (C (shift R (i : 𝕜) (j : 𝕜) A B a' b') : Biv 𝕜)
      (muP cA cB k ℓ e d i j) (w - (e * (x + a') + d * (y + b'))) d :=
    WtE_C (hT i hi j hj e d he hd a' ha' b' hb')
  refine WtE_mono (WtE_X_pow_mul
    (WtE_mul (WtE_zero (bu (j : 𝕜) ^ (w + h)) (muP cA cB k ℓ e d i j) d) h1) b') ?_
  have k1 : d * (y + b') = d * y + d * b' := by ring
  omega

lemma translY_wtE {R : ℕ → ℕ → 𝕜[X]} {cA cB : 𝕜} (hcB : cB ≠ 0) {k ℓ A B w x y : ℕ}
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hT : Cond3 R cA cB k ℓ A B w x y)
    {i j e d a' h : ℕ} (hi : i < k) (hj : j + 1 < ℓ) (he : 1 ≤ e) (hd : 1 ≤ d) (ha' : a' < A) :
    WtE (translY (fun b' => shift R (i : 𝕜) ((j : 𝕜) + 1) A B a' b') B w h
          ((j : 𝕜) - ((ℓ : 𝕜) - 1)) ((j : 𝕜) + 1))
      (muP cA cB k ℓ e d i j) (w - (e * (x + a') + d * y)) d := by
  have hcast : ((j + 1 : ℕ) : 𝕜) = (j : 𝕜) + 1 := by push_cast; ring
  set μ₁ : 𝕜 := muP cA cB k ℓ e d i j with hμ₁
  set μ₂ : 𝕜 := muP cA cB k ℓ e d i (j + 1) with hμ₂
  set d₁ : 𝕜 := (j : 𝕜) - ((ℓ : 𝕜) - 1) with hd₁
  set d₂ : 𝕜 := (j : 𝕜) + 1 with hd₂
  have hLeq : bT * bu d₂ - C (C μ₂) * bu d₁ = bL μ₁ μ₂ d₂ :=
    bL_eq μ₁ μ₂ d₂ d₁ (muP_mul_eqY hcB hd hi hj)
  refine WtE_sum fun b' hb' => ?_
  rw [mem_range] at hb'
  obtain ⟨q, hq⟩ := hT i hi (j + 1) hj e d he hd a' ha' b' hb'
  rw [hcast, ← hμ₂] at hq
  set N := w - (e * (x + a') + d * (y + b')) with hN
  set Sh := shift R (i : 𝕜) d₂ A B a' b' with hSh
  obtain ⟨m, hm⟩ : ∃ m, w = N + m := ⟨w - N, by omega⟩
  have hqd : q.natDegree ≤ m := by
    by_cases h0 : Sh = 0
    · have hq0 : q = 0 := by
        have h1 := hq
        rw [h0] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ (X_sub_C_ne_zero μ₂))
      simp [hq0]
    · have hq0 : q ≠ 0 := by rintro rfl; simp [hq] at h0
      have hdeg : Sh.natDegree = N + q.natDegree := by
        rw [hq, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero μ₂)) hq0, natDegree_pow,
          natDegree_X_sub_C, mul_one]
      have hle := shift_natDegree_le hR (i : 𝕜) d₂ A B a' b'
      rw [← hSh] at hle
      omega
  have hhom : homA w Sh (bT * bu d₂) (bu d₁)
      = bL μ₁ μ₂ d₂ ^ N * homA m q (bT * bu d₂) (bu d₁) := by
    rw [hm, hq, homA_factor μ₂ hqd N, algMap_biv, hLeq]
  show WtE ((X : Biv 𝕜) ^ b' * (bu d₁ ^ h * homA w Sh (bT * bu d₂) (bu d₁))) μ₁ _ d
  rw [hhom]
  have hpow := WtE_pow (WtE_bL μ₁ μ₂ d₂ hd) N
  rw [mul_one] at hpow
  have hz₁ : WtE (bu d₁ ^ h) μ₁ 0 d := WtE_zero _ _ _
  have hz₂ : WtE (homA m q (bT * bu d₂) (bu d₁)) μ₁ 0 d := WtE_zero _ _ _
  refine WtE_mono (WtE_X_pow_mul (WtE_mul hz₁ (WtE_mul hpow hz₂)) b') ?_
  have k1 : d * (y + b') = d * y + d * b' := by ring
  omega

lemma translY_wtE_last (R : ℕ → ℕ → 𝕜[X]) (cA cB : 𝕜) {k ℓ A B w x y : ℕ}
    {i j e d a' h : ℕ} (hjl : j + 1 = ℓ) (he : 1 ≤ e) (hd : 1 ≤ d)
    (hlast : w ≤ e * x + d * (y + h)) :
    WtE (translY (fun b' => shift R (i : 𝕜) ((j : 𝕜) + 1) A B a' b') B w h
          ((j : 𝕜) - ((ℓ : 𝕜) - 1)) ((j : 𝕜) + 1))
      (muP cA cB k ℓ e d i j) (w - (e * (x + a') + d * y)) d := by
  have hd₁ : ((j : 𝕜) - ((ℓ : 𝕜) - 1)) = 0 := by
    have hl : (ℓ : 𝕜) = (j : 𝕜) + 1 := by rw [← hjl]; push_cast; ring
    rw [hl]; ring
  set μ₁ : 𝕜 := muP cA cB k ℓ e d i j with hμ₁
  set d₂ : 𝕜 := (j : 𝕜) + 1 with hd₂
  refine WtE_sum fun b' hb' => ?_
  set Sh := shift R (i : 𝕜) d₂ A B a' b' with hSh
  show WtE ((X : Biv 𝕜) ^ b' * (bu ((j : 𝕜) - ((ℓ : 𝕜) - 1)) ^ h *
      homA w Sh (bT * bu d₂) (bu ((j : 𝕜) - ((ℓ : 𝕜) - 1))))) μ₁ _ d
  rw [hd₁, bu_zero]
  have hre : (X : Biv 𝕜) ^ b' * ((X : Biv 𝕜) ^ h * homA w Sh (bT * bu d₂) (X : Biv 𝕜))
      = X ^ (b' + h) * homA w Sh (bT * bu d₂) (X : Biv 𝕜) := by
    rw [pow_add]; ring
  rw [hre]
  refine WtE_mono (WtE_X_pow_mul (WtE_zero (homA w Sh (bT * bu d₂) (X : Biv 𝕜)) μ₁ d)
    (b' + h)) ?_
  have k1 : d * (b' + h) = d * b' + d * h := by ring
  have k2 : d * (y + h) = d * y + d * h := by ring
  have k3 : e * (x + a') = e * x + e * a' := by ring
  omega

theorem dyFam_cond3 {R : ℕ → ℕ → 𝕜[X]} {cA cB : 𝕜} (hcB : cB ≠ 0)
    {k ℓ A B w x y h Bg B'' : ℕ} (hBg : Bg + 1 = ℓ)
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hB'' : B + w + h ≤ B'')
    (hlast : ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → w ≤ e * x + d * (y + h))
    (hT : Cond3 R cA cB k ℓ A B w x y) :
    Cond3 (dyFam R Bg B w h) cA cB k ℓ A B'' w x y := by
  intro i hi j hj e d he hd a' ha' b'' hb''
  have hBgc : ((Bg : ℕ) : 𝕜) = (ℓ : 𝕜) - 1 := by
    have hl : (ℓ : 𝕜) = (Bg : 𝕜) + 1 := by rw [← hBg]; push_cast; ring
    rw [hl]; ring
  have htr : WtE (translY (fun b' => shift R (i : 𝕜) ((j : 𝕜) + 1) A B a' b') B w h
        ((j : 𝕜) - ((ℓ : 𝕜) - 1)) ((j : 𝕜) + 1))
      (muP cA cB k ℓ e d i j) (w - (e * (x + a') + d * y)) d := by
    rcases Nat.lt_or_ge (j + 1) ℓ with hlt | hge
    · exact translY_wtE hcB hR hT hi hlt he hd ha'
    · exact translY_wtE_last R cA cB (by omega) he hd (hlast e d he hd)
  have hsub := subtrY_wtE hT hi hj he hd (h := h) ha'
  have hall := WtE_sub htr hsub b''
  rw [← bexpY_coeff R hB'' (i : 𝕜) (j : 𝕜) a' b'', bexpY_eq R hR, hBgc]
  refine dvd_trans (pow_dvd_pow _ ?_) hall
  have k1 : d * (y + b'') = d * y + d * b'' := by ring
  omega

lemma hlast_of_subY (w x y : ℕ) (hxy : x + y ≤ w) :
    ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → w ≤ e * x + d * (y + (w - x - y)) := by
  intro e d he hd
  have h1 : y + (w - x - y) = w - x := by omega
  rw [h1]
  calc w = x + (w - x) := by omega
    _ ≤ e * x + d * (w - x) :=
        Nat.add_le_add (Nat.le_mul_of_pos_left _ he) (Nat.le_mul_of_pos_left _ hd)

theorem step2 {R : ℕ → ℕ → 𝕜[X]} {cA cB : 𝕜} (hcB : cB ≠ 0)
    {k ℓ A B w x y Ag Bg A'' B'' : ℕ} (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hxy : x + y ≤ w)
    (hA'' : A + w + (w - x - y) ≤ A'') (hB'' : B + w + (w - x - y) ≤ B'')
    (hT : Cond3 R cA cB k ℓ A B w x y) :
    Cond3 (dyFam (dxFam R Ag A w (w - x - y)) Bg B w (w - x - y)) cA cB k ℓ A'' B'' w x y :=
  dyFam_cond3 hcB hBg (fun a b => dxFam_natDegree_le R Ag A w (w - x - y) a b) hB''
    (hlast_of_subY w x y hxy)
    (dxFam_cond3 hcB hAg hR hA'' (hlast_of_sub w x y hxy) hT)

end JSP773.DSec1
end
end

/- DCons1 -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset JSP773.Strict

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜] {xs ys : ℕ → 𝕜}

def alphaV (Ag : ℕ) (p : ℕ × ℕ × ℕ) : 𝕜 := (p.1 : 𝕜) - ((Ag : 𝕜) + 1) * p.2.2

def shiftK (Ag w h : ℕ) : 𝕜 := (w : 𝕜) - h * Ag

def dV (F : ℕ → ℕ → ℕ → 𝕜[X]) (w : ℕ) (f g α β : 𝕜[X]) (p : ℕ × ℕ × ℕ) : 𝕜 :=
  f.leadingCoeff ^ p.1 * g.leadingCoeff ^ p.2.1 *
    ((F 0 p.1 p.2.1).coeff p.2.2 * (α.leadingCoeff ^ p.2.2 * β.leadingCoeff ^ (w - p.2.2)))

lemma xwt_eq (Ag w h : ℕ) (p : ℕ × ℕ × ℕ) (i : ℕ) :
    (∏ t ∈ range i, (((p.1 : 𝕜) + t * ((w : 𝕜) + h - 1) - ((Ag : 𝕜) + 1) * p.2.2)
        + ((w : 𝕜) - h * Ag)))
      = ∏ t ∈ range i, (alphaV Ag p + (((w : 𝕜) + h - 1) * t + shiftK Ag w h)) := by
  refine prod_congr rfl fun t _ => ?_
  unfold alphaV shiftK
  ring

lemma group_sum_eq {f g : 𝕜[X]} {F : ℕ → ℕ → ℕ → 𝕜[X]} {Ag w h : ℕ} {A : ℕ → ℕ} {B : ℕ}
    (hF : ∀ i, F (i + 1) = dxFam (F i) Ag (A i) w h) (hwh : 1 ≤ w + h)
    {α β : 𝕜[X]} {k ℓ : ℕ} {E : ℕ → ℕ} {G : Finset (ℕ × ℕ × ℕ)} (i : ℕ)
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (hmaxcol : ∀ p ∈ G, ∀ j, ∀ a₁, p.1 + j * (w + h - 1) < a₁ → (F j a₁ p.2.1).coeff p.2.2 = 0)
    (hAcol : ∀ p ∈ G, ∀ j, p.1 + j * (w + h - 1) < A j)
    (hfil : (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ f.natDegree g.natDegree w p = E i)
      = G.image (fun p => (p.1 + i * (w + h - 1), p.2))) :
    ∑ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ f.natDegree g.natDegree w p = E i),
      (term (F i) w f g α β p).leadingCoeff
      = f.leadingCoeff ^ (i * (w + h - 1)) *
        ∑ p ∈ G, dV F w f g α β p *
          ∏ t ∈ range i, (alphaV Ag p + (((w : 𝕜) + h - 1) * t + shiftK Ag w h)) := by
  rw [hfil, sum_image, mul_sum]
  · refine sum_congr rfl fun p hp => ?_
    rw [leadingCoeff_term]
    have hco : (F i (p.1 + i * (w + h - 1)) p.2.1).coeff p.2.2
        = (∏ t ∈ range i, (((p.1 : 𝕜) + t * ((w : 𝕜) + h - 1) - ((Ag : 𝕜) + 1) * p.2.2)
            + ((w : 𝕜) - h * Ag))) * (F 0 p.1 p.2.1).coeff p.2.2 :=
      dx_iter_top hF (hr p hp) hwh (fun j => hmaxcol p hp j) (fun j => hAcol p hp j) i
    rw [hco, xwt_eq, pow_add, dV]
    ring
  · intro p _ q _ hpq
    obtain ⟨a₁, rest₁⟩ := p
    obtain ⟨a₂, rest₂⟩ := q
    simp only [Prod.mk.injEq] at hpq ⊢
    exact ⟨by omega, hpq.2⟩

theorem consequence_one {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ : ℕ}
    {F : ℕ → ℕ → ℕ → 𝕜[X]} {Ag w h x y : ℕ} {A : ℕ → ℕ} {B : ℕ}
    (hF : ∀ i, F (i + 1) = dxFam (F i) Ag (A i) w h) (hwh : 1 ≤ w + h)
    (hR : ∀ i a b, (F i a b).natDegree ≤ w)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxw : x ≤ w) (hyw : y ≤ w) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    (hT : ∀ i, Cond3 (F i) cA cB k ℓ (A i) B w x y)
    {E : ℕ → ℕ} {G : Finset (ℕ × ℕ × ℕ)} {s : ℕ} (hcard : G.card ≤ s)
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (hmaxcol : ∀ p ∈ G, ∀ j, ∀ a₁, p.1 + j * (w + h - 1) < a₁ → (F j a₁ p.2.1).coeff p.2.2 = 0)
    (hAcol : ∀ p ∈ G, ∀ j, p.1 + j * (w + h - 1) < A j)
    (hfil : ∀ i < s, (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ f.natDegree g.natDegree w p = E i)
      = G.image (fun p => (p.1 + i * (w + h - 1), p.2)))
    (hmaxE : ∀ i < s, ∀ p ∈ range (A i) ×ˢ (range B ×ˢ range (w + 1)),
      (F i p.1 p.2.1).coeff p.2.2 ≠ 0 → expo k ℓ f.natDegree g.natDegree w p ≤ E i)
    (hwit : ∀ i < s, ∃ p₀ ∈ range (A i) ×ˢ (range B ×ˢ range (w + 1)),
      (F i p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0 ∧
        expo k ℓ f.natDegree g.natDegree w p₀ = E i ∧
        0 < slack k ℓ f.natDegree g.natDegree w x y p₀)
    (hinj : ∀ p ∈ G, ∀ q ∈ G, (alphaV Ag p : 𝕜) = alphaV Ag q → p = q) :
    ∀ p ∈ G, (F 0 p.1 p.2.1).coeff p.2.2 = 0 := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have hxs : Set.InjOn (fun n : ℕ => (n : 𝕜)) (range k : Set ℕ) :=
    fun i _ j _ hij => Nat.cast_injective hij
  have hys : Set.InjOn (fun n : ℕ => (n : 𝕜)) (range ℓ : Set ℕ) :=
    fun i _ j _ hij => Nat.cast_injective hij
  have hα := alphaP_ne_zero (ys := fun n : ℕ => (n : 𝕜)) hf hg hcA ℓ
  have hβ := betaP_ne_zero (xs := fun n : ℕ => (n : 𝕜)) hf hg hcB k
  set αP := alphaP cA (fun n : ℕ => (n : 𝕜)) f g ℓ with hαdef
  set βP := betaP cB (fun n : ℕ => (n : 𝕜)) f g k with hβdef
  have hrel : ∀ i < s, ∑ p ∈ G, dV F w f g αP βP p *
      ∏ t ∈ range i, (alphaV Ag p + (((w : 𝕜) + h - 1) * t + shiftK Ag w h)) = 0 := by
    intro i hi
    obtain ⟨p₀, hp₀mem, hc₀, hE₀, hpos₀⟩ := hwit i hi
    have hzero : ∑ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ f.natDegree g.natDegree w p = E i),
        (term (F i) w f g αP βP p).leadingCoeff = 0 := by
      rw [hαdef, hβdef, ← phi_coeff_top (xs := fun n : ℕ => (n : 𝕜))
        (ys := fun n : ℕ => (n : 𝕜)) hf hg hcA hcB (F i) (A i) B w (hmaxE i hi)]
      exact least_slack_relation (A := A i) (B := B) hf hg hxs hys hcA hcB
        (fun a b => hR i a b) hx hy hxw hyw hlone (hT i) hp₀mem hc₀ hE₀ hpos₀ (hmaxE i hi)
    rw [group_sum_eq hF hwh i hr hmaxcol hAcol (hfil i hi)] at hzero
    have hpow : (f.leadingCoeff : 𝕜) ^ (i * (w + h - 1)) ≠ 0 :=
      pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf0)
    exact (mul_eq_zero.mp hzero).resolve_left hpow
  intro p hp
  have hd : dV F w f g αP βP p = 0 :=
    eq_zero_of_shift_relations_one (α := fun q => (alphaV Ag q : 𝕜))
      (d := fun q => dV F w f g αP βP q) (c := (w : 𝕜) + h - 1) (K := shiftK Ag w h)
      hcard hinj hrel p hp
  rw [dV] at hd
  have h1 : (f.leadingCoeff : 𝕜) ^ p.1 ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf0)
  have h2 : (g.leadingCoeff : 𝕜) ^ p.2.1 ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.mpr hg0)
  have h3 : (αP.leadingCoeff : 𝕜) ^ p.2.2 ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.mpr hα)
  have h4 : (βP.leadingCoeff : 𝕜) ^ (w - p.2.2) ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.mpr hβ)
  rcases mul_eq_zero.mp hd with h5 | h5
  · rcases mul_eq_zero.mp h5 with h6 | h6
    · exact absurd h6 h1
    · exact absurd h6 h2
  · rcases mul_eq_zero.mp h5 with h6 | h6
    · exact h6
    · rcases mul_eq_zero.mp h6 with h7 | h7
      · exact absurd h7 h3
      · exact absurd h7 h4

end JSP773.DSec1
end
end
