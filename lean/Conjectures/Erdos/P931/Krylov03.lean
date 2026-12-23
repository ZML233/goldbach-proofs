import Conjectures.Erdos.P931.Krylov02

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

/- DTwoPoleCore -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜]

def PhiH (R : ℕ → ℕ → 𝕜[X]) (A B w : ℕ) (f₀ f₁ g₀ g₁ α β : 𝕜[X]) : 𝕜[X] :=
  ∑ a ∈ range A, ∑ b ∈ range B,
    (f₀ ^ a * f₁ ^ (A - a)) * (g₀ ^ b * g₁ ^ (B - b)) * hom w (R a b) α β

lemma pow_expandH (u f₁ : 𝕜[X]) (t : 𝕜) {a A : ℕ} (ha : a < A) :
    (u + C t * f₁) ^ a * f₁ ^ (A - a)
      = ∑ a' ∈ range A, C ((a.choose a' : 𝕜) * t ^ (a - a')) * (u ^ a' * f₁ ^ (A - a')) := by
  rw [add_pow, Finset.sum_mul,
    Finset.sum_subset (range_subset_range.mpr (by omega : a + 1 ≤ A))]
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rcases Nat.lt_or_ge a i with hia | hia
    · simp [Nat.choose_eq_zero_of_lt hia]
    · have h : f₁ ^ (A - i) = f₁ ^ (a - i) * f₁ ^ (A - a) := by
        rw [← pow_add]; congr 1; omega
      rw [mul_pow, h]
      simp only [map_mul, map_pow, map_natCast]
      ring
  · intro i _ hi
    have : a < i := by simpa using hi
    simp [Nat.choose_eq_zero_of_lt this]

lemma PhiH_expand (R : ℕ → ℕ → 𝕜[X]) (A B w : ℕ) (u v f₁ g₁ : 𝕜[X]) (t₁ t₂ : 𝕜) (α β : 𝕜[X]) :
    PhiH R A B w (u + C t₁ * f₁) f₁ (v + C t₂ * g₁) g₁ α β =
      ∑ a' ∈ range A, ∑ b' ∈ range B, (u ^ a' * f₁ ^ (A - a')) * (v ^ b' * g₁ ^ (B - b')) *
        hom w (shift R t₁ t₂ A B a' b') α β := by
  unfold PhiH shift
  simp only [hom_finsum, hom_C_mul, Finset.mul_sum]
  have e1 : ∀ a ∈ range A, ∀ b ∈ range B,
      ((u + C t₁ * f₁) ^ a * f₁ ^ (A - a)) * ((v + C t₂ * g₁) ^ b * g₁ ^ (B - b)) *
          hom w (R a b) α β =
      ∑ a' ∈ range A, ∑ b' ∈ range B, (u ^ a' * f₁ ^ (A - a')) * (v ^ b' * g₁ ^ (B - b')) *
        (C ((a.choose a' : 𝕜) * t₁ ^ (a - a') * ((b.choose b' : 𝕜) * t₂ ^ (b - b'))) *
          hom w (R a b) α β) := by
    intro a ha b hb
    rw [pow_expandH u f₁ t₁ (mem_range.mp ha), pow_expandH v g₁ t₂ (mem_range.mp hb),
      sum_mul, sum_mul]
    refine sum_congr rfl fun a' _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun b' _ => ?_
    simp only [map_mul]; ring
  rw [sum_congr rfl fun a ha => sum_congr rfl fun b hb => e1 a ha b hb]
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
    arg 2; ext a'
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_comm]

theorem localH_dvd {R : ℕ → ℕ → 𝕜[X]} {A B w : ℕ} (hR : ∀ a b, (R a b).natDegree ≤ w)
    {P u v f₁ g₁ α β α' β' : 𝕜[X]} {t₁ t₂ μ : 𝕜} {e d s x y : ℕ}
    (hu : P ^ e ∣ u) (hv : P ^ d ∣ v) (hα : α = P ^ s * α') (hβ : β = P ^ s * β')
    (hμ : P ∣ α' - C μ * β')
    (hT : ∀ a' < A, ∀ b' < B,
      (X - C μ) ^ (w - (e * (x + a') + d * (y + b'))) ∣ shift R t₁ t₂ A B a' b') :
    P ^ (s * w + (w - (e * x + d * y))) ∣
      PhiH R A B w (u + C t₁ * f₁) f₁ (v + C t₂ * g₁) g₁ α β := by
  rw [PhiH_expand]
  refine dvd_sum fun a' ha' => dvd_sum fun b' hb' => ?_
  rw [mem_range] at ha' hb'
  set Sh := shift R t₁ t₂ A B a' b' with hSh
  set N := w - (e * (x + a') + d * (y + b')) with hN
  obtain ⟨S, hS⟩ := hT a' ha' b' hb'
  rw [← hSh, ← hN] at hS
  by_cases h0 : Sh = 0
  · rw [h0, hom_zero, mul_zero]; exact dvd_zero _
  have hS0 : S ≠ 0 := by rintro rfl; simp [hS] at h0
  have hdeg : Sh.natDegree = N + S.natDegree := by
    rw [hS, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero μ)) hS0, natDegree_pow, natDegree_X_sub_C,
      mul_one]
  have hShw := shift_natDegree_le hR t₁ t₂ A B a' b'
  rw [← hSh] at hShw
  have hNw : N ≤ w := by omega
  have hSd : S.natDegree ≤ w - N := by omega
  have hw : w = N + (w - N) := by omega
  have hhom : hom w Sh α β = (α - C μ * β) ^ N * hom (w - N) S α β := by
    rw [hS, ← hom_factor μ hSd N α β, ← hw]
  rw [hhom]
  have hlin : P ^ (s + 1) ∣ α - C μ * β := by
    rw [hα, hβ, show P ^ s * α' - C μ * (P ^ s * β') = P ^ s * (α' - C μ * β') by ring, pow_succ]
    exact mul_dvd_mul_left _ hμ
  have h1 : P ^ (e * a') ∣ u ^ a' * f₁ ^ (A - a') := by
    rw [pow_mul]; exact (pow_dvd_pow_of_dvd hu _).mul_right _
  have h2 : P ^ (d * b') ∣ v ^ b' * g₁ ^ (B - b') := by
    rw [pow_mul]; exact (pow_dvd_pow_of_dvd hv _).mul_right _
  have h3 : P ^ ((s + 1) * N) ∣ (α - C μ * β) ^ N := by rw [pow_mul]; exact pow_dvd_pow_of_dvd hlin _
  have h4 : P ^ (s * (w - N)) ∣ hom (w - N) S α β :=
    hom_dvd_pow (hα ▸ dvd_mul_right _ _) (hβ ▸ dvd_mul_right _ _) _ _
  have htot := mul_dvd_mul (mul_dvd_mul h1 h2) (mul_dvd_mul h3 h4)
  rw [← pow_add, ← pow_add, ← pow_add] at htot
  refine (pow_dvd_pow P ?_).trans htot
  have k1 : s * (w - N) + s * N = s * w := by rw [← mul_add, Nat.sub_add_cancel hNw]
  have k2 : (s + 1) * N = s * N + N := by ring
  have k3 : e * (x + a') = e * x + e * a' := by ring
  have k4 : d * (y + b') = d * y + d * b' := by ring
  rw [k2]; rw [k3, k4] at hN
  generalize s * (w - N) = p1 at *
  generalize s * N = p2 at *
  generalize s * w = p3 at *
  omega

end JSP773.DSec1
end
end

/- DTwoPole -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜] {xs ys : ℕ → 𝕜}

def derL (F : 𝕜[X]) (m : ℕ) : 𝕜[X] := X * derivative F - C (m : 𝕜) * F

def gridL (xs : ℕ → 𝕜) (F : 𝕜[X]) (m k : ℕ) : 𝕜[X] := ∏ i ∈ range k, (F - C (xs i) * X ^ m)

def alphaL (cA : 𝕜) (ys : ℕ → 𝕜) (F G : 𝕜[X]) (m n k ℓ : ℕ) : 𝕜[X] :=
  C cA * derL F m * gridL ys G n ℓ * X ^ (m * (k - 1))

def betaL (cB : 𝕜) (xs : ℕ → 𝕜) (F G : 𝕜[X]) (m n k ℓ : ℕ) : 𝕜[X] :=
  C cB * derL G n * gridL xs F m k * X ^ (n * (ℓ - 1))

def DenL (xs ys : ℕ → 𝕜) (F G : 𝕜[X]) (k ℓ m n w x y : ℕ) : 𝕜[X] :=
  gridL xs F m k ^ (w - x) * gridL ys G n ℓ ^ (w - y)

lemma factorL_ne_zero {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF0 : F.eval 0 ≠ 0) (c : 𝕜) :
    F - C c * X ^ m ≠ 0 := by
  intro h
  apply hF0
  have := congrArg (eval 0) h
  simpa [zero_pow (by omega : m ≠ 0)] using this

lemma gridL_ne_zero {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF0 : F.eval 0 ≠ 0) (xs : ℕ → 𝕜) (k : ℕ) :
    gridL xs F m k ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => factorL_ne_zero hm hF0 _

lemma eval_gridL_zero {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (xs : ℕ → 𝕜) (k : ℕ) :
    (gridL xs F m k).eval 0 = F.eval 0 ^ k := by
  rw [gridL, eval_prod]
  simp [zero_pow (by omega : m ≠ 0)]

lemma natDegree_factorL {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (c : 𝕜) :
    (F - C c * X ^ m).natDegree = 2 * m := by
  have h : (C c * X ^ m).natDegree < F.natDegree := by
    refine lt_of_le_of_lt ((natDegree_C_mul_le c _).trans (le_of_eq (natDegree_X_pow m))) ?_
    omega
  rw [natDegree_sub_eq_left_of_natDegree_lt h, hF]

lemma natDegree_gridL {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) (xs : ℕ → 𝕜) (k : ℕ) :
    (gridL xs F m k).natDegree = k * (2 * m) := by
  rw [gridL, natDegree_prod _ _ fun i _ => factorL_ne_zero hm hF0 _]
  simp [natDegree_factorL hm hF]

lemma gridL_split {F : 𝕜[X]} {m k i : ℕ} (hi : i < k) (xs : ℕ → 𝕜) :
    gridL xs F m k = (F - C (xs i) * X ^ m) * ∏ i' ∈ (range k).erase i, (F - C (xs i') * X ^ m) :=
  (mul_prod_erase _ (fun i' : ℕ => F - C (xs i') * X ^ m) (mem_range.mpr hi)).symm

lemma eval_restL {F : 𝕜[X]} {m k i : ℕ} (hi : i < k) {xs : ℕ → 𝕜} {τ : 𝕜}
    (h : F.eval τ = xs i * τ ^ m) :
    (∏ i' ∈ (range k).erase i, (F - C (xs i') * X ^ m)).eval τ = dPg xs k i * τ ^ (m * (k - 1)) := by
  rw [eval_prod]
  have e : ∀ i' ∈ (range k).erase i, (F - C (xs i') * X ^ m).eval τ = (xs i - xs i') * τ ^ m := by
    intro i' _; simp [h]; ring
  rw [prod_congr rfl e, prod_mul_distrib, prod_const, card_erase_of_mem (mem_range.mpr hi),
    card_range, dPg, ← pow_mul, mul_comm m (k - 1), pow_mul]

lemma eval_gridL_eq_zero_iff {F : 𝕜[X]} {m k : ℕ} {xs : ℕ → 𝕜} {τ : 𝕜} :
    (gridL xs F m k).eval τ = 0 ↔ ∃ i < k, (F - C (xs i) * X ^ m).eval τ = 0 := by
  rw [gridL, eval_prod, prod_eq_zero_iff]
  constructor
  · rintro ⟨i, hi, h⟩; exact ⟨i, mem_range.mp hi, h⟩
  · rintro ⟨i, hi, h⟩; exact ⟨i, mem_range.mpr hi, h⟩

lemma multL_grid_sum {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF0 : F.eval 0 ≠ 0) (xs : ℕ → 𝕜) (k : ℕ)
    (t : 𝕜) : rootMultiplicity t (gridL xs F m k) =
      ∑ i ∈ range k, rootMultiplicity t (F - C (xs i) * X ^ m) := by
  induction k with
  | zero => simp [gridL]
  | succ k ih =>
    rw [sum_range_succ, ← ih, gridL, prod_range_succ, rootMultiplicity_mul]
    · rfl
    · exact mul_ne_zero (gridL_ne_zero hm hF0 xs k) (factorL_ne_zero hm hF0 _)

lemma multL_grid_eq {F : 𝕜[X]} {m k : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) {xs : ℕ → 𝕜} (hxs : Set.InjOn xs (range k : Set ℕ)) {τ : 𝕜} (hτ : τ ≠ 0)
    {i : ℕ} (hi : i < k) (hfi : F.eval τ = xs i * τ ^ m) :
    rootMultiplicity τ (gridL xs F m k) = rootMultiplicity τ (F - C (xs i) * X ^ m) := by
  rw [multL_grid_sum hm hF0, sum_eq_single i]
  · intro i' hi' hne
    have hval : (F - C (xs i') * X ^ m).eval τ ≠ 0 := by
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, hfi]
      rw [show xs i * τ ^ m - xs i' * τ ^ m = (xs i - xs i') * τ ^ m by ring]
      exact mul_ne_zero (sub_ne_zero.mpr fun h =>
        hne (hxs (by simpa using hi') (by simpa using hi) h.symm)) (pow_ne_zero _ hτ)
    exact rootMultiplicity_eq_zero (by simpa [IsRoot] using hval)
  · intro h; exact absurd (mem_range.mpr hi) h

lemma multL_grid_zero {F : 𝕜[X]} {m k : ℕ} (hm : 1 ≤ m) (hF0 : F.eval 0 ≠ 0) {xs : ℕ → 𝕜} {τ : 𝕜}
    (h : (gridL xs F m k).eval τ ≠ 0) : rootMultiplicity τ (gridL xs F m k) = 0 :=
  rootMultiplicity_eq_zero (by simpa [IsRoot] using h)

lemma derL_sub {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (c : 𝕜) :
    X * derivative (F - C c * X ^ m) - C (m : 𝕜) * (F - C c * X ^ m) = derL F m := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [derL, derivative_sub, derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel]
  push_cast
  ring

lemma derL_of_factor {F u : 𝕜[X]} {τ c : 𝕜} {q m : ℕ} (hm : 1 ≤ m)
    (hu : F - C c * X ^ m = (X - C τ) ^ (q + 1) * u) :
    derL F m = (X - C τ) ^ q *
      (C ((q : 𝕜) + 1) * X * u + (X - C τ) * (X * derivative u - C (m : 𝕜) * u)) := by
  rw [← derL_sub hm c, hu, derivative_mul, derivative_pow, derivative_sub, derivative_X,
    derivative_C, sub_zero, mul_one]
  simp only [map_add, map_natCast, C_1, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
  ring

lemma natDegree_derL_le {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) :
    (derL F m).natDegree ≤ 2 * m := by
  have h1 : (X * derivative F).natDegree ≤ 2 * m := by
    have h2 : (derivative F).natDegree ≤ F.natDegree - 1 := natDegree_derivative_le F
    have h3 : (X * derivative F).natDegree ≤ (X : 𝕜[X]).natDegree + (derivative F).natDegree :=
      natDegree_mul_le
    rw [natDegree_X] at h3
    omega
  have h4 : (C (m : 𝕜) * F).natDegree ≤ 2 * m := by
    refine (natDegree_C_mul_le _ _).trans ?_
    omega
  exact (natDegree_sub_le _ _).trans (max_le h1 h4)

lemma coeff_derL {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) :
    (derL F m).coeff (2 * m) = (m : 𝕜) * F.leadingCoeff := by
  have h1 : (X * derivative F).coeff (2 * m) = (2 * m : ℕ) * F.coeff (2 * m) := by
    obtain ⟨t, ht⟩ : ∃ t, 2 * m = t + 1 := ⟨2 * m - 1, by omega⟩
    rw [ht, coeff_X_mul, coeff_derivative, ← ht]
    push_cast [ht]
    ring
  rw [derL, coeff_sub, h1, coeff_C_mul, leadingCoeff, hF]
  push_cast
  ring

lemma natDegree_derL {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (hF0 : F ≠ 0) :
    (derL F m).natDegree = 2 * m := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_derL_le hm hF) ?_
  rw [coeff_derL hm hF]
  exact mul_ne_zero (by exact_mod_cast (by omega : m ≠ 0)) (leadingCoeff_ne_zero.mpr hF0)

lemma derL_ne_zero {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (hF0 : F ≠ 0) :
    derL F m ≠ 0 := by
  intro h
  have := coeff_derL hm hF (F := F)
  rw [h, coeff_zero] at this
  exact (mul_ne_zero (by exact_mod_cast (by omega : m ≠ 0)) (leadingCoeff_ne_zero.mpr hF0))
    this.symm

lemma factor_root {p : 𝕜[X]} (hp : p ≠ 0) {τ : 𝕜} (hτ : p.eval τ = 0) :
    ∃ q u, rootMultiplicity τ p = q + 1 ∧ p = (X - C τ) ^ (q + 1) * u ∧ u.eval τ ≠ 0 := by
  obtain ⟨u, hu, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hp τ
  have hpos : 0 < rootMultiplicity τ p := (rootMultiplicity_pos hp).mpr (by simp [IsRoot, hτ])
  refine ⟨rootMultiplicity τ p - 1, u, by omega, ?_, ?_⟩
  · rw [Nat.sub_add_cancel hpos]; exact hu
  · rwa [dvd_iff_isRoot, IsRoot] at hnd

theorem commonL_dvd {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hxs : Set.InjOn xs (range k : Set ℕ))
    {cA cB : 𝕜} (hcB : cB ≠ 0) {R : ℕ → ℕ → 𝕜[X]} {A B w x y : ℕ}
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hxw : x ≤ w) (hyw : y ≤ w)
    {τ : 𝕜} {i j : ℕ} (hi : i < k) (hj : j < ℓ)
    (hfi : F.eval τ = xs i * τ ^ m) (hgj : G.eval τ = ys j * τ ^ n)
    (hT : ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
      (X - C (cA * e * dPg ys ℓ j / (cB * d * dPg xs k i))) ^ (w - (e * (x + a') + d * (y + b'))) ∣
        shift R (xs i) (ys j) A B a' b') :
    (X - C τ) ^ ((w - x) * rootMultiplicity τ (F - C (xs i) * X ^ m) +
        (w - y) * rootMultiplicity τ (G - C (ys j) * X ^ n)) ∣
      PhiH R A B w F (X ^ m) G (X ^ n)
        (alphaL cA ys F G m n k ℓ) (betaL cB xs F G m n k ℓ) := by
  have hFfac : (F - C (xs i) * X ^ m).eval τ = 0 := by simp [hfi]
  have hGfac : (G - C (ys j) * X ^ n).eval τ = 0 := by simp [hgj]
  obtain ⟨q, u, hq, hu, hu0⟩ := factor_root (factorL_ne_zero hm hF0 (xs i)) hFfac
  obtain ⟨q', v, hq', hv, hv0⟩ := factor_root (factorL_ne_zero hn hG0 (ys j)) hGfac
  rw [hq, hq']
  set P := X - C τ
  set Rg := ∏ j' ∈ (range ℓ).erase j, (G - C (ys j') * X ^ n)
  set Sf := ∏ i' ∈ (range k).erase i, (F - C (xs i') * X ^ m)
  set α' := C cA * (C ((q : 𝕜) + 1) * X * u + P * (X * derivative u - C (m : 𝕜) * u)) * v * Rg *
    X ^ (m * (k - 1))
  set β' := C cB * (C ((q' : 𝕜) + 1) * X * v + P * (X * derivative v - C (n : 𝕜) * v)) * u * Sf *
    X ^ (n * (ℓ - 1))
  have hα : alphaL cA ys F G m n k ℓ = P ^ (q + q' + 1) * α' := by
    rw [alphaL, derL_of_factor hm hu, gridL_split (F := G) (m := n) hj ys, hv]; ring
  have hβ : betaL cB xs F G m n k ℓ = P ^ (q + q' + 1) * β' := by
    rw [betaL, derL_of_factor hn hv, gridL_split (F := F) (m := m) hi xs, hu]; ring
  have hdPk : dPg xs k i ≠ 0 := dPg_ne_zero hxs hi
  have hq1 : ((q : 𝕜) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  have hq1' : ((q' : 𝕜) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q'
  have hμ : P ∣ α' - C (cA * ((q + 1 : ℕ) : 𝕜) * dPg ys ℓ j /
      (cB * ((q' + 1 : ℕ) : 𝕜) * dPg xs k i)) * β' := by
    rw [dvd_iff_isRoot, IsRoot]
    simp only [α', β', P, eval_sub, eval_mul, eval_C, eval_add, eval_X, eval_pow, sub_self,
      zero_mul, add_zero, Rg, Sf, eval_restL hj hgj, eval_restL hi hfi]
    push_cast
    field_simp
    ring
  have hfu : F = (F - C (xs i) * X ^ m) + C (xs i) * X ^ m := by ring
  have hgv : G = (G - C (ys j) * X ^ n) + C (ys j) * X ^ n := by ring
  have key := localH_dvd (P := P) (x := x) (y := y) (f₁ := X ^ m) (g₁ := X ^ n)
    hR ⟨u, hu⟩ ⟨v, hv⟩ hα hβ hμ (hT (q + 1) (q' + 1) (by omega) (by omega))
  rw [← hfu, ← hgv] at key
  refine (pow_dvd_pow P ?_).trans key
  have k1 : (w - x) * (q + 1) + x * (q + 1) = w * (q + 1) := by
    rw [← add_mul, Nat.sub_add_cancel hxw]
  have k2 : (w - y) * (q' + 1) + y * (q' + 1) = w * (q' + 1) := by
    rw [← add_mul, Nat.sub_add_cancel hyw]
  have k3 : (q + q' + 1) * w + w = w * (q + 1) + w * (q' + 1) := by ring
  have k4 : (q + 1) * x = x * (q + 1) := by ring
  have k5 : (q' + 1) * y = y * (q' + 1) := by ring
  rw [k4, k5]
  generalize (w - x) * (q + 1) = p1 at *
  generalize x * (q + 1) = p2 at *
  generalize w * (q + 1) = p3 at *
  generalize (w - y) * (q' + 1) = p4 at *
  generalize y * (q' + 1) = p5 at *
  generalize w * (q' + 1) = p6 at *
  generalize (q + q' + 1) * w = p7 at *
  omega

lemma rootMultiplicity_X_pow_zero (U : ℕ) : rootMultiplicity (0 : 𝕜) ((X : 𝕜[X]) ^ U) = U := by
  have h1 : rootMultiplicity (0 : 𝕜) (X : 𝕜[X]) = 1 := by
    simpa using rootMultiplicity_X_sub_C_self (x := (0 : 𝕜))
  rw [rootMultiplicity_pow' X_ne_zero, h1, mul_one]

lemma rootMultiplicity_X_pow_ne {τ : 𝕜} (hτ : τ ≠ 0) (U : ℕ) :
    rootMultiplicity τ ((X : 𝕜[X]) ^ U) = 0 :=
  rootMultiplicity_eq_zero (by simp [IsRoot, hτ])

theorem denL_dvd {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hxs : Set.InjOn xs (range k : Set ℕ)) (hys : Set.InjOn ys (range ℓ : Set ℕ))
    {cA cB : 𝕜} (hcB : cB ≠ 0) {R : ℕ → ℕ → 𝕜[X]} {A B w x y U : ℕ}
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hxw : x ≤ w) (hyw : y ≤ w)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 → ((gridL xs F m k).eval τ = 0 ↔ (gridL ys G n ℓ).eval τ = 0))
    (hXU : (X : 𝕜[X]) ^ U ∣ PhiH R A B w F (X ^ m) G (X ^ n)
      (alphaL cA ys F G m n k ℓ) (betaL cB xs F G m n k ℓ))
    (hT : ∀ i < k, ∀ j < ℓ, ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
      (X - C (cA * e * dPg ys ℓ j / (cB * d * dPg xs k i))) ^ (w - (e * (x + a') + d * (y + b'))) ∣
        shift R (xs i) (ys j) A B a' b') :
    DenL xs ys F G k ℓ m n w x y * X ^ U ∣ PhiH R A B w F (X ^ m) G (X ^ n)
      (alphaL cA ys F G m n k ℓ) (betaL cB xs F G m n k ℓ) := by
  set Φ := PhiH R A B w F (X ^ m) G (X ^ n)
    (alphaL cA ys F G m n k ℓ) (betaL cB xs F G m n k ℓ) with hΦ
  by_cases hq : Φ = 0
  · rw [hq]; exact dvd_zero _
  have hFg := gridL_ne_zero hm hF0 xs k
  have hGg := gridL_ne_zero hn hG0 ys ℓ
  have hDen : DenL xs ys F G k ℓ m n w x y ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hFg) (pow_ne_zero _ hGg)
  have hD : DenL xs ys F G k ℓ m n w x y * X ^ U ≠ 0 :=
    mul_ne_zero hDen (pow_ne_zero _ X_ne_zero)
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (p := DenL xs ys F G k ℓ m n w x y * X ^ U) IsAlgClosed.card_roots_eq_natDegree]
  rw [C_mul_dvd (leadingCoeff_ne_zero.mpr hD), Multiset.prod_X_sub_C_dvd_iff_le_roots hq,
    Multiset.le_iff_count]
  intro τ
  rw [count_roots, count_roots, le_rootMultiplicity_iff hq, rootMultiplicity_mul hD, DenL,
    rootMultiplicity_mul hDen, rootMultiplicity_pow' hFg, rootMultiplicity_pow' hGg]
  by_cases hz : τ = 0
  · subst hz
    rw [multL_grid_zero hm hF0 (xs := xs) (by rw [eval_gridL_zero hm]; exact pow_ne_zero _ hF0),
      multL_grid_zero hn hG0 (xs := ys) (by rw [eval_gridL_zero hn]; exact pow_ne_zero _ hG0),
      rootMultiplicity_X_pow_zero]
    simpa using hXU
  · rw [rootMultiplicity_X_pow_ne hz, add_zero]
    by_cases hfm : (gridL xs F m k).eval τ = 0
    · obtain ⟨i, hi, hfi⟩ := eval_gridL_eq_zero_iff.mp hfm
      obtain ⟨j, hj, hgj⟩ := eval_gridL_eq_zero_iff.mp ((hmatch τ hz).mp hfm)
      have hfi' : F.eval τ = xs i * τ ^ m := by
        have h := hfi
        simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at h
        exact eq_of_sub_eq_zero h
      have hgj' : G.eval τ = ys j * τ ^ n := by
        have h := hgj
        simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at h
        exact eq_of_sub_eq_zero h
      rw [multL_grid_eq hm hF hF0 hxs hz hi hfi', multL_grid_eq hn hG hG0 hys hz hj hgj']
      exact commonL_dvd hm hn hF0 hG0 hxs hcB hR hxw hyw hi hj hfi' hgj' (hT i hi j hj)
    · have hgm : (gridL ys G n ℓ).eval τ ≠ 0 := fun h => hfm ((hmatch τ hz).mpr h)
      rw [multL_grid_zero hm hF0 hfm, multL_grid_zero hn hG0 hgm]
      simp

def termH (R : ℕ → ℕ → 𝕜[X]) (A B w : ℕ) (f₀ f₁ g₀ g₁ α β : 𝕜[X]) (p : ℕ × ℕ × ℕ) : 𝕜[X] :=
  (f₀ ^ p.1 * f₁ ^ (A - p.1)) * (g₀ ^ p.2.1 * g₁ ^ (B - p.2.1)) *
    (C ((R p.1 p.2.1).coeff p.2.2) * α ^ p.2.2 * β ^ (w - p.2.2))

lemma phiH_eq_sum (R : ℕ → ℕ → 𝕜[X]) (A B w : ℕ) (f₀ f₁ g₀ g₁ α β : 𝕜[X]) :
    PhiH R A B w f₀ f₁ g₀ g₁ α β =
      ∑ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), termH R A B w f₀ f₁ g₀ g₁ α β p := by
  unfold PhiH
  rw [sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun b _ => ?_
  rw [hom_eq_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  rfl

lemma termH_eq_zero {R : ℕ → ℕ → 𝕜[X]} {A B w : ℕ} {f₀ f₁ g₀ g₁ α β : 𝕜[X]} {p : ℕ × ℕ × ℕ}
    (hc : (R p.1 p.2.1).coeff p.2.2 = 0) : termH R A B w f₀ f₁ g₀ g₁ α β p = 0 := by
  simp [termH, hc]

lemma termH_ne_zero {R : ℕ → ℕ → 𝕜[X]} {A B w : ℕ} {f₀ f₁ g₀ g₁ α β : 𝕜[X]} (hf₀ : f₀ ≠ 0)
    (hf₁ : f₁ ≠ 0) (hg₀ : g₀ ≠ 0) (hg₁ : g₁ ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) {p : ℕ × ℕ × ℕ}
    (hc : (R p.1 p.2.1).coeff p.2.2 ≠ 0) : termH R A B w f₀ f₁ g₀ g₁ α β p ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hf₀) (pow_ne_zero _ hf₁))
      (mul_ne_zero (pow_ne_zero _ hg₀) (pow_ne_zero _ hg₁)))
    (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ hα)) (pow_ne_zero _ hβ))

lemma natDegree_termH {R : ℕ → ℕ → 𝕜[X]} {A B w : ℕ} {f₀ f₁ g₀ g₁ α β : 𝕜[X]} (hf₀ : f₀ ≠ 0)
    (hf₁ : f₁ ≠ 0) (hg₀ : g₀ ≠ 0) (hg₁ : g₁ ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) {p : ℕ × ℕ × ℕ}
    (hc : (R p.1 p.2.1).coeff p.2.2 ≠ 0) :
    (termH R A B w f₀ f₁ g₀ g₁ α β p).natDegree =
      p.1 * f₀.natDegree + (A - p.1) * f₁.natDegree +
        (p.2.1 * g₀.natDegree + (B - p.2.1) * g₁.natDegree) +
        (p.2.2 * α.natDegree + (w - p.2.2) * β.natDegree) := by
  rw [termH,
    natDegree_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hf₀) (pow_ne_zero _ hf₁))
      (mul_ne_zero (pow_ne_zero _ hg₀) (pow_ne_zero _ hg₁)))
      (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ hα)) (pow_ne_zero _ hβ)),
    natDegree_mul (mul_ne_zero (pow_ne_zero _ hf₀) (pow_ne_zero _ hf₁))
      (mul_ne_zero (pow_ne_zero _ hg₀) (pow_ne_zero _ hg₁)),
    natDegree_mul (pow_ne_zero _ hf₀) (pow_ne_zero _ hf₁),
    natDegree_mul (pow_ne_zero _ hg₀) (pow_ne_zero _ hg₁),
    natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ hα)) (pow_ne_zero _ hβ),
    natDegree_C_mul hc]
  simp only [natDegree_pow]

lemma natDegree_alphaL {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n) (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    {cA : 𝕜} (hcA : cA ≠ 0) :
    (alphaL cA ys F G m n k ℓ).natDegree = 2 * m + ℓ * (2 * n) + m * (k - 1) := by
  have hFne : F ≠ 0 := fun h => hF0 (by simp [h])
  rw [alphaL, natDegree_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hcA)
      (derL_ne_zero hm hF hFne)) (gridL_ne_zero hn hG0 ys ℓ)) (pow_ne_zero _ (X_ne_zero (R := 𝕜))),
    natDegree_mul (mul_ne_zero (C_ne_zero.mpr hcA) (derL_ne_zero hm hF hFne))
      (gridL_ne_zero hn hG0 ys ℓ), natDegree_C_mul hcA, natDegree_derL hm hF hFne,
    natDegree_gridL hn hG hG0, natDegree_X_pow]

lemma natDegree_betaL {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n) (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    {cB : 𝕜} (hcB : cB ≠ 0) :
    (betaL cB xs F G m n k ℓ).natDegree = 2 * n + k * (2 * m) + n * (ℓ - 1) := by
  have hGne : G ≠ 0 := fun h => hG0 (by simp [h])
  rw [betaL, natDegree_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hcB)
      (derL_ne_zero hn hG hGne)) (gridL_ne_zero hm hF0 xs k)) (pow_ne_zero _ (X_ne_zero (R := 𝕜))),
    natDegree_mul (mul_ne_zero (C_ne_zero.mpr hcB) (derL_ne_zero hn hG hGne))
      (gridL_ne_zero hm hF0 xs k), natDegree_C_mul hcB, natDegree_derL hn hG hGne,
    natDegree_gridL hm hF hF0, natDegree_X_pow]

lemma alphaL_ne_zero {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) {cA : 𝕜} (hcA : cA ≠ 0) :
    alphaL cA ys F G m n k ℓ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hcA)
    (derL_ne_zero hm hF (fun h => hF0 (by simp [h])))) (gridL_ne_zero hn hG0 ys ℓ))
    (pow_ne_zero _ (X_ne_zero (R := 𝕜)))

lemma betaL_ne_zero {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hG : G.natDegree = 2 * n) (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) {cB : 𝕜} (hcB : cB ≠ 0) :
    betaL cB xs F G m n k ℓ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hcB)
    (derL_ne_zero hn hG (fun h => hG0 (by simp [h])))) (gridL_ne_zero hm hF0 xs k))
    (pow_ne_zero _ (X_ne_zero (R := 𝕜)))

lemma natDegree_DenL {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n) (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (w x y : ℕ) :
    (DenL xs ys F G k ℓ m n w x y).natDegree = (w - x) * (k * (2 * m)) + (w - y) * (ℓ * (2 * n)) := by
  rw [DenL, natDegree_mul (pow_ne_zero _ (gridL_ne_zero hm hF0 xs k))
      (pow_ne_zero _ (gridL_ne_zero hn hG0 ys ℓ)), natDegree_pow, natDegree_pow,
    natDegree_gridL hm hF hF0, natDegree_gridL hn hG hG0]

def expoH (k ℓ m n A B w : ℕ) (p : ℕ × ℕ × ℕ) : ℕ :=
  p.1 * (2 * m) + (A - p.1) * m + (p.2.1 * (2 * n) + (B - p.2.1) * n) +
    (p.2.2 * (2 * m + ℓ * (2 * n) + m * (k - 1)) +
      (w - p.2.2) * (2 * n + k * (2 * m) + n * (ℓ - 1)))

lemma valX_identityH {k ℓ m n A B w x y U : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ ℓ)
    (hU : U = m * A + n * B + m * k * x + n * ℓ * y) {p : ℕ × ℕ × ℕ} (ha : p.1 < A) (hb : p.2.1 < B)
    (hr : p.2.2 ≤ w) :
    ((m * (A - p.1) + n * (B - p.2.1) + m * (k - 1) * p.2.2 +
        n * (ℓ - 1) * (w - p.2.2) : ℕ) : ℤ) = U + slack k ℓ m n w x y p := by
  simp only [slack, hU]
  push_cast [Nat.cast_sub ha.le, Nat.cast_sub hb.le, Nat.cast_sub hr, Nat.cast_sub hk,
    Nat.cast_sub hl]
  ring

lemma slack_identityH {k ℓ m n A B w x y U : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ ℓ)
    (hxw : x ≤ w) (hyw : y ≤ w) (hU : U = m * A + n * B + m * k * x + n * ℓ * y)
    {p : ℕ × ℕ × ℕ} (ha : p.1 < A) (hb : p.2.1 < B) (hr : p.2.2 ≤ w) :
    ((expoH k ℓ m n A B w p : ℕ) : ℤ) + slack k ℓ m n w x y p =
      (((w - x) * (k * (2 * m)) + (w - y) * (ℓ * (2 * n)) + U : ℕ) : ℤ) := by
  simp only [expoH, slack, hU]
  push_cast [Nat.cast_sub ha.le, Nat.cast_sub hb.le, Nat.cast_sub hr, Nat.cast_sub hxw,
    Nat.cast_sub hyw, Nat.cast_sub hk, Nat.cast_sub hl]
  ring

lemma X_pow_dvd_termH {F G : 𝕜[X]} {k ℓ m n : ℕ} {cA cB : 𝕜} {R : ℕ → ℕ → 𝕜[X]} {A B w x y U : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (hU : U = m * A + n * B + m * k * x + n * ℓ * y)
    {p : ℕ × ℕ × ℕ} (ha : p.1 < A) (hb : p.2.1 < B) (hr : p.2.2 ≤ w)
    (hs : 0 ≤ slack k ℓ m n w x y p) :
    (X : 𝕜[X]) ^ U ∣ termH R A B w F (X ^ m) G (X ^ n)
      (alphaL cA ys F G m n k ℓ) (betaL cB xs F G m n k ℓ) p := by
  have d1 : (X : 𝕜[X]) ^ (m * (A - p.1)) ∣ F ^ p.1 * (X ^ m) ^ (A - p.1) := by
    rw [← pow_mul]; exact dvd_mul_left _ _
  have d2 : (X : 𝕜[X]) ^ (n * (B - p.2.1)) ∣ G ^ p.2.1 * (X ^ n) ^ (B - p.2.1) := by
    rw [← pow_mul]; exact dvd_mul_left _ _
  have d3 : (X : 𝕜[X]) ^ (m * (k - 1) * p.2.2) ∣
      C ((R p.1 p.2.1).coeff p.2.2) * alphaL cA ys F G m n k ℓ ^ p.2.2 := by
    rw [pow_mul]
    exact ((pow_dvd_pow_of_dvd (by rw [alphaL]; exact dvd_mul_left _ _) _)).mul_left _
  have d4 : (X : 𝕜[X]) ^ (n * (ℓ - 1) * (w - p.2.2)) ∣
      betaL cB xs F G m n k ℓ ^ (w - p.2.2) := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (by rw [betaL]; exact dvd_mul_left _ _) _
  have htot := mul_dvd_mul (mul_dvd_mul d1 d2) (mul_dvd_mul d3 d4)
  rw [← pow_add, ← pow_add, ← pow_add] at htot
  refine (pow_dvd_pow X ?_).trans htot
  have hid := valX_identityH (m := m) (n := n) (x := x) (y := y) hk hl hU ha hb hr
  have hge : (U : ℤ) ≤ ((m * (A - p.1) + n * (B - p.2.1) + m * (k - 1) * p.2.2 +
      n * (ℓ - 1) * (w - p.2.2) : ℕ) : ℤ) := by rw [hid]; linarith
  have hge' : U ≤ m * (A - p.1) + n * (B - p.2.1) + m * (k - 1) * p.2.2 +
      n * (ℓ - 1) * (w - p.2.2) := by exact_mod_cast hge
  omega

lemma X_pow_dvd_PhiH {F G : 𝕜[X]} {k ℓ m n : ℕ} {cA cB : 𝕜} {R : ℕ → ℕ → 𝕜[X]} {A B w x y U : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (hU : U = m * A + n * B + m * k * x + n * ℓ * y)
    (hs : ∀ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      0 ≤ slack k ℓ m n w x y p) :
    (X : 𝕜[X]) ^ U ∣ PhiH R A B w F (X ^ m) G (X ^ n)
      (alphaL cA ys F G m n k ℓ) (betaL cB xs F G m n k ℓ) := by
  rw [phiH_eq_sum]
  refine dvd_sum fun p hp => ?_
  by_cases hc : (R p.1 p.2.1).coeff p.2.2 = 0
  · rw [termH_eq_zero hc]; exact dvd_zero _
  · simp only [mem_product, mem_range] at hp
    exact X_pow_dvd_termH hk hl hU hp.1 hp.2.1 (by omega) (hs p (by simp [mem_product, mem_range]; omega) hc)

theorem no_unique_least_slack_two {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hxs : Set.InjOn xs (range k : Set ℕ)) (hys : Set.InjOn ys (range ℓ : Set ℕ))
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {R : ℕ → ℕ → 𝕜[X]} {A B w x y : ℕ}
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hxw : x ≤ w) (hyw : y ≤ w)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 → ((gridL xs F m k).eval τ = 0 ↔ (gridL ys G n ℓ).eval τ = 0))
    (hT : ∀ i < k, ∀ j < ℓ, ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
      (X - C (cA * e * dPg ys ℓ j / (cB * d * dPg xs k i))) ^ (w - (e * (x + a') + d * (y + b'))) ∣
        shift R (xs i) (ys j) A B a' b')
    (hpos : ∀ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      0 < slack k ℓ m n w x y p)
    {p₀ : ℕ × ℕ × ℕ} (hp₀ : p₀ ∈ range A ×ˢ (range B ×ˢ range (w + 1)))
    (hc₀ : (R p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0)
    (huniq : ∀ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), p ≠ p₀ →
      (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
        slack k ℓ m n w x y p₀ < slack k ℓ m n w x y p) :
    False := by
  have hFne : F ≠ 0 := fun h => hF0 (by simp [h])
  have hGne : G ≠ 0 := fun h => hG0 (by simp [h])
  set S := range A ×ˢ (range B ×ˢ range (w + 1)) with hS
  set α := alphaL cA ys F G m n k ℓ with hαdef
  set β := betaL cB xs F G m n k ℓ with hβdef
  set U := m * A + n * B + m * k * x + n * ℓ * y with hU
  set Φ := PhiH R A B w F (X ^ m) G (X ^ n) α β with hΦdef
  have hαne : α ≠ 0 := alphaL_ne_zero hm hn hF hF0 hG0 hcA
  have hβne : β ≠ 0 := betaL_ne_zero hm hn hG hF0 hG0 hcB
  have hXm : (X : 𝕜[X]) ^ m ≠ 0 := pow_ne_zero _ X_ne_zero
  have hXn : (X : 𝕜[X]) ^ n ≠ 0 := pow_ne_zero _ X_ne_zero
  have hrange : ∀ p ∈ S, p.1 < A ∧ p.2.1 < B ∧ p.2.2 ≤ w := fun p hp => by
    simp only [hS, mem_product, mem_range] at hp; omega

  have hdegt : ∀ p ∈ S, (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      (termH R A B w F (X ^ m) G (X ^ n) α β p).natDegree = expoH k ℓ m n A B w p := by
    intro p _ hc
    rw [natDegree_termH hFne hXm hGne hXn hαne hβne hc, hF, hG, natDegree_X_pow, natDegree_X_pow,
      hαdef, hβdef, natDegree_alphaL hm hn hF hG hF0 hG0 hcA,
      natDegree_betaL hm hn hF hG hF0 hG0 hcB, expoH]
  obtain ⟨E₀, hE₀⟩ : ∃ E, E = expoH k ℓ m n A B w p₀ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (w - x) * (k * (2 * m)) + (w - y) * (ℓ * (2 * n)) + U := ⟨_, rfl⟩
  have hid : ∀ p ∈ S, ((expoH k ℓ m n A B w p : ℕ) : ℤ) + slack k ℓ m n w x y p = (D : ℤ) := by
    intro p hp
    obtain ⟨ha, hb, hr⟩ := hrange p hp
    rw [hD]
    exact slack_identityH hk hl hxw hyw hU ha hb hr
  have hlt : ∀ p ∈ S, p ≠ p₀ → (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      expoH k ℓ m n A B w p < E₀ := by
    intro p hp hne hc
    have h1 := hid p hp; have h2 := hid p₀ hp₀; have h3 := huniq p hp hne hc
    rw [← hE₀] at h2; push_cast at h1 h2; omega
  have hcoeff : Φ.coeff E₀ ≠ 0 := by
    rw [hΦdef, phiH_eq_sum, finsetSum_coeff, ← hS, sum_eq_single p₀]
    · rw [hE₀, ← hdegt p₀ hp₀ hc₀, coeff_natDegree, leadingCoeff_ne_zero]
      exact termH_ne_zero hFne hXm hGne hXn hαne hβne hc₀
    · intro p hp hne
      by_cases hc : (R p.1 p.2.1).coeff p.2.2 = 0
      · rw [termH_eq_zero hc, coeff_zero]
      · apply coeff_eq_zero_of_natDegree_lt
        rw [hdegt p hp hc]
        exact hlt p hp hne hc
    · exact fun h => absurd hp₀ h
  have hdegle : Φ.natDegree ≤ E₀ := by
    rw [hΦdef, phiH_eq_sum, ← hS]
    refine natDegree_sum_le_of_forall_le _ _ fun p hp => ?_
    by_cases hc : (R p.1 p.2.1).coeff p.2.2 = 0
    · rw [termH_eq_zero hc, natDegree_zero]; exact Nat.zero_le _
    · rw [hdegt p hp hc]
      by_cases hpp : p = p₀
      · rw [hpp, hE₀]
      · exact (hlt p hp hpp hc).le
  have hdeg : Φ.natDegree = E₀ := natDegree_eq_of_le_of_coeff_ne_zero hdegle hcoeff
  have hΦ : Φ ≠ 0 := by intro h; rw [h, coeff_zero] at hcoeff; exact hcoeff rfl
  have hXU : (X : 𝕜[X]) ^ U ∣ Φ := by
    rw [hΦdef]
    exact X_pow_dvd_PhiH hk hl hU fun p hp hc => le_of_lt (hpos p hp hc)
  have hdvd := denL_dvd hm hn hF hG hF0 hG0 hxs hys hcB hR hxw hyw hmatch hXU hT
  have hDne : DenL xs ys F G k ℓ m n w x y * X ^ U ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (gridL_ne_zero hm hF0 xs k))
      (pow_ne_zero _ (gridL_ne_zero hn hG0 ys ℓ))) (pow_ne_zero _ X_ne_zero)
  have hDenne : DenL xs ys F G k ℓ m n w x y ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (gridL_ne_zero hm hF0 xs k))
      (pow_ne_zero _ (gridL_ne_zero hn hG0 ys ℓ))
  have hle := natDegree_le_of_dvd hdvd hΦ
  rw [natDegree_mul hDenne (pow_ne_zero _ (X_ne_zero (R := 𝕜))),
    natDegree_DenL hm hn hF hG hF0 hG0, natDegree_X_pow, hdeg, ← hD] at hle
  have h2 := hid p₀ hp₀
  have h3 := hpos p₀ hp₀ hc₀
  rw [← hE₀] at h2
  push_cast at h2
  omega

end JSP773.DSec1
end
end

/- DTwoPoleBridge -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

theorem no_relation_peilin_two {F G : 𝕜[X]} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    {Cols : Finset (ℕ × ℕ × ℕ)} {c : ℕ × ℕ × ℕ → 𝕜} {K L u v w x y A B : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxw : x ≤ w) (hyw : y ≤ w)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (pg K) F m (K + 1)).eval τ = 0 ↔ (gridL (pg L) G n (L + 1)).eval τ = 0))
    (hw : ∀ p ∈ Cols, p.1 ≤ w) (hA : ∀ p ∈ Cols, p.2.1 < A) (hB : ∀ p ∈ Cols, p.2.2 < B)
    (hparX : ∀ p ∈ Cols, (p.2.1 + K * p.1) % 2 = u % 2)
    (hparY : ∀ p ∈ Cols, (p.2.2 + L * (w - p.1)) % 2 = v % 2)
    (hrep : ∀ i j, i + j < w - x - y → ∀ t ≤ K, t < (K + 2 - (u + i) % 2) / 2 →
      ∀ s ≤ L, s < (L + 2 - (v + j) % 2) / 2 →
        rowsOK Cols c w x y (Wg K t) (pg K t) (Wg L s) (pg L s) i j)
    (hpos : ∀ p ∈ Cols, c p ≠ 0 → 0 < slackT K L m n w x y p)
    {p₀ : ℕ × ℕ × ℕ} (hp₀ : p₀ ∈ Cols) (hc₀ : c p₀ ≠ 0)
    (huniq : ∀ p ∈ Cols, p ≠ p₀ → c p ≠ 0 →
      slackT K L m n w x y p₀ < slackT K L m n w x y p) :
    False := by
  have hT := hT_of_rows (𝕜 := 𝕜) hx hy hw hA hB hparX hparY hrep
  obtain ⟨r₀, a₀, b₀⟩ := p₀
  have hmem : ∀ q ∈ range A ×ˢ (range B ×ˢ range (w + 1)),
      (Rof Cols c q.1 q.2.1).coeff q.2.2 ≠ 0 →
        (q.2.2, q.1, q.2.1) ∈ Cols ∧ c (q.2.2, q.1, q.2.1) ≠ 0 := by
    intro q _ hq
    rw [Rof_coeff_eq] at hq
    split_ifs at hq with hm'
    · exact ⟨hm', hq⟩
    · exact absurd rfl hq
  refine no_unique_least_slack_two (xs := pg K) (ys := pg L) (k := K + 1) (ℓ := L + 1) hm hn
    (by omega) (by omega) hF hG hF0 hG0 (pg_injOn K _) (pg_injOn L _) (cW_ne_zero K)
    (cW_ne_zero L) (R := Rof Cols c) (A := A) (B := B) (Rof_natDegree hw) hxw hyw hmatch hT ?_
    (p₀ := (a₀, b₀, r₀)) ?_ ?_ ?_
  · intro q hq hc
    obtain ⟨hm', hc'⟩ := hmem q hq hc
    obtain ⟨a, b, r⟩ := q
    rw [slack_eq_slackT]; exact hpos _ hm' hc'
  · simp only [mem_product, mem_range]
    exact ⟨hA _ hp₀, hB _ hp₀, by have := hw _ hp₀; simp only at this; omega⟩
  · rw [Rof_coeff_eq, if_pos hp₀]; exact hc₀
  · intro q hq hne hc
    obtain ⟨hm', hc'⟩ := hmem q hq hc
    obtain ⟨a, b, r⟩ := q
    rw [slack_eq_slackT, slack_eq_slackT]
    refine huniq _ hm' ?_ hc'
    intro he; apply hne; simp only [Prod.mk.injEq] at he ⊢; omega

end JSP773.DSec1
end
end

/- DTwoPoleGrid -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

def glev (i : ℕ) : 𝕜 := -((i : 𝕜) + 1)

lemma glev_injOn (k : ℕ) : Set.InjOn (glev (𝕜 := 𝕜)) (range k : Set ℕ) := by
  intro a _ b _ h
  simp only [glev, neg_inj, add_left_inj, Nat.cast_inj] at h
  exact h

lemma eval_gridL_glev (F : 𝕜[X]) (m k : ℕ) (τ : 𝕜) :
    (gridL glev F m k).eval τ = ∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m) := by
  induction k with
  | zero => simp [gridL]
  | succ k ih =>
    rw [gridL, prod_range_succ, eval_mul, ← gridL, ih,
      Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1)]
    simp only [glev, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    push_cast
    ring

theorem hmatch_of_prod {F G : 𝕜[X]} {k ℓ m n : ℕ}
    (h : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
      (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0)) :
    ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL glev F m k).eval τ = 0 ↔ (gridL glev G n ℓ).eval τ = 0) := by
  intro τ hτ
  rw [eval_gridL_glev, eval_gridL_glev]
  exact h τ hτ

end JSP773.DSec1
end
end

/- DTwoPoleChange -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

def toPg (F : 𝕜[X]) (m k : ℕ) : 𝕜[X] := C (-2 : 𝕜) * F - C ((k : 𝕜) + 1) * X ^ m

lemma eval_gridL_toPg (F : 𝕜[X]) (m k : ℕ) (τ : 𝕜) :
    (gridL (pg (k - 1)) (toPg F m k) m k).eval τ = (-2 : 𝕜) ^ k * (gridL glev F m k).eval τ := by
  rw [gridL, gridL, eval_prod, eval_prod, show (-2 : 𝕜) ^ k = ∏ _i ∈ range k, (-2 : 𝕜) by simp,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have hk : 1 ≤ k := by have := mem_range.mp hi; omega
  simp only [toPg, pg, glev, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  push_cast [Nat.cast_sub hk]
  ring

lemma hmatch_pg {F G : 𝕜[X]} {k ℓ m n : ℕ}
    (h : ∀ τ : 𝕜, τ ≠ 0 → ((gridL glev F m k).eval τ = 0 ↔ (gridL glev G n ℓ).eval τ = 0)) :
    ∀ τ : 𝕜, τ ≠ 0 → ((gridL (pg (k - 1)) (toPg F m k) m k).eval τ = 0 ↔
      (gridL (pg (ℓ - 1)) (toPg G n ℓ) n ℓ).eval τ = 0) := by
  intro τ hτ
  rw [eval_gridL_toPg, eval_gridL_toPg, mul_eq_zero, mul_eq_zero]
  simp only [pow_eq_zero_iff', neg_eq_zero, two_ne_zero, false_and, false_or]
  exact h τ hτ

lemma toPg_natDegree {F : 𝕜[X]} {m k : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) :
    (toPg F m k).natDegree = 2 * m := by
  have h1 : (C (-2 : 𝕜) * F).natDegree = 2 * m := by
    rw [natDegree_C_mul (by norm_num), hF]
  have h2 : (C ((k : 𝕜) + 1) * X ^ m).natDegree < (C (-2 : 𝕜) * F).natDegree := by
    rw [h1]; exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le m)) (by omega)
  rw [toPg, natDegree_sub_eq_left_of_natDegree_lt h2, h1]

lemma toPg_eval_zero {F : 𝕜[X]} {m k : ℕ} (hm : 1 ≤ m) (hF0 : F.eval 0 ≠ 0) :
    (toPg F m k).eval 0 ≠ 0 := by
  simp [toPg, zero_pow (by omega : m ≠ 0), hF0]

lemma hmatch_pg_of_prod {F G : 𝕜[X]} {k ℓ m n : ℕ}
    (h : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m) = 0) ↔
      (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n) = 0))) :
    ∀ τ : 𝕜, τ ≠ 0 → ((gridL (pg (k - 1)) (toPg F m k) m k).eval τ = 0 ↔
      (gridL (pg (ℓ - 1)) (toPg G n ℓ) n ℓ).eval τ = 0) :=
  hmatch_pg (hmatch_of_prod h)

def toInt (F : 𝕜[X]) (m : ℕ) : 𝕜[X] := C (-1 : 𝕜) * F - X ^ m

lemma eval_gridL_toInt (F : 𝕜[X]) (m k : ℕ) (τ : 𝕜) :
    (gridL (fun t : ℕ => (t : 𝕜)) (toInt F m) m k).eval τ
      = (-1 : 𝕜) ^ k * (gridL glev F m k).eval τ := by
  rw [gridL, gridL, eval_prod, eval_prod, show (-1 : 𝕜) ^ k = ∏ _i ∈ range k, (-1 : 𝕜) by simp,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [toInt, glev, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  push_cast
  ring

lemma hmatch_int {F G : 𝕜[X]} {k ℓ m n : ℕ}
    (h : ∀ τ : 𝕜, τ ≠ 0 → ((gridL glev F m k).eval τ = 0 ↔ (gridL glev G n ℓ).eval τ = 0)) :
    ∀ τ : 𝕜, τ ≠ 0 → ((gridL (fun t : ℕ => (t : 𝕜)) (toInt F m) m k).eval τ = 0 ↔
      (gridL (fun t : ℕ => (t : 𝕜)) (toInt G n) n ℓ).eval τ = 0) := by
  intro τ hτ
  rw [eval_gridL_toInt, eval_gridL_toInt, mul_eq_zero, mul_eq_zero]
  simp only [pow_eq_zero_iff', neg_eq_zero, one_ne_zero, false_and, false_or]
  exact h τ hτ

lemma toInt_natDegree {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) :
    (toInt F m).natDegree = 2 * m := by
  have h1 : (C (-1 : 𝕜) * F).natDegree = 2 * m := by
    rw [natDegree_C_mul (by norm_num), hF]
  have h2 : ((X : 𝕜[X]) ^ m).natDegree < (C (-1 : 𝕜) * F).natDegree := by
    rw [h1, natDegree_X_pow]; omega
  rw [toInt, natDegree_sub_eq_left_of_natDegree_lt h2, h1]

lemma toInt_eval_zero {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF0 : F.eval 0 ≠ 0) :
    (toInt F m).eval 0 ≠ 0 := by
  simp [toInt, zero_pow (by omega : m ≠ 0), hF0]

lemma hmatch_int_of_prod {F G : 𝕜[X]} {k ℓ m n : ℕ}
    (h : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m) = 0) ↔
      (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n) = 0))) :
    ∀ τ : 𝕜, τ ≠ 0 → ((gridL (fun t : ℕ => (t : 𝕜)) (toInt F m) m k).eval τ = 0 ↔
      (gridL (fun t : ℕ => (t : 𝕜)) (toInt G n) n ℓ).eval τ = 0) :=
  hmatch_int (hmatch_of_prod h)

lemma int_injOn (k : ℕ) : Set.InjOn (fun t : ℕ => (t : 𝕜)) (range k : Set ℕ) :=
  fun i _ j _ hij => Nat.cast_injective hij

end JSP773.DSec1
end
end

/- DPeilinGen -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

def PeilinExcl (𝕜 : Type*) [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]
    (K L m n : ℕ) : Prop :=
  ∀ (Cols : Finset (ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ → 𝕜) (u v w x y A B : ℕ),
    1 ≤ x → 1 ≤ y → x ≤ w → y ≤ w →
    (∀ p ∈ Cols, p.1 ≤ w) → (∀ p ∈ Cols, p.2.1 < A) → (∀ p ∈ Cols, p.2.2 < B) →
    (∀ p ∈ Cols, (p.2.1 + K * p.1) % 2 = u % 2) →
    (∀ p ∈ Cols, (p.2.2 + L * (w - p.1)) % 2 = v % 2) →
    (∀ i j, i + j < w - x - y → ∀ t ≤ K, t < (K + 2 - (u + i) % 2) / 2 →
      ∀ s ≤ L, s < (L + 2 - (v + j) % 2) / 2 →
        rowsOK Cols c w x y (Wg K t) (pg K t) (Wg L s) (pg L s) i j) →
    (∀ p ∈ Cols, c p ≠ 0 → 0 < slackT K L m n w x y p) →
    ∀ p₀ : ℕ × ℕ × ℕ, p₀ ∈ Cols → c p₀ ≠ 0 →
    (∀ p ∈ Cols, p ≠ p₀ → c p ≠ 0 →
      slackT K L m n w x y p₀ < slackT K L m n w x y p) →
    False

theorem peilinExcl_of_lone {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {K L : ℕ} {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (pg K) f (K + 1) ∧ τ ∉ marksP (pg L) g (L + 1)) ∨
      (τ ∈ marksP (pg L) g (L + 1) ∧ τ ∉ marksP (pg K) f (K + 1)) → τ = tstar) :
    PeilinExcl 𝕜 K L f.natDegree g.natDegree := by
  intro Cols c u v w x y A B hx hy hxw hyw hw hA hB hparX hparY hrep hpos p₀ hp₀ hc₀ huniq
  exact no_relation_peilin hf hg hx hy hxw hyw hlone hw hA hB hparX hparY hrep hpos hp₀ hc₀ huniq

theorem peilinExcl_two {F G : 𝕜[X]} {K L m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (pg K) F m (K + 1)).eval τ = 0 ↔ (gridL (pg L) G n (L + 1)).eval τ = 0)) :
    PeilinExcl 𝕜 K L m n := by
  intro Cols c u v w x y A B hx hy hxw hyw hw hA hB hparX hparY hrep hpos p₀ hp₀ hc₀ huniq
  exact no_relation_peilin_two hm hn hF hG hF0 hG0 hx hy hxw hyw hmatch hw hA hB hparX hparY
    hrep hpos hp₀ hc₀ huniq

theorem peilinExcl_two_of_prod {F G : 𝕜[X]} {k ℓ m n : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ ℓ)
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hprod : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
      (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0)) :
    PeilinExcl 𝕜 (k - 1) (ℓ - 1) m n := by
  refine peilinExcl_two (F := toPg F m k) (G := toPg G n ℓ) hm hn
    (toPg_natDegree (k := k) hm hF) (toPg_natDegree (k := ℓ) hn hG)
    (toPg_eval_zero (k := k) hm hF0) (toPg_eval_zero (k := ℓ) hn hG0) ?_
  rw [show k - 1 + 1 = k by omega, show ℓ - 1 + 1 = ℓ by omega]
  exact hmatch_pg_of_prod hprod

end JSP773.DSec1
end
end

/- KryRecord -/
section
namespace JSP773.Kry
open JSP773.Comp Finset

open JSP773.DCheck

open JSP773.DChain JSP773.DSec1

def headerOK (R : Rec) (t : ℕ × ℕ × ℕ) : Bool :=
  let (r,a,b) := t
  decide ((1 ≤ R.k) ∧
    (1 ≤ R.l) ∧
    (R.k - 1 ≤ prime) ∧
    (R.l - 1 ≤ prime) ∧
    (1 ≤ R.x) ∧
    (1 ≤ R.y) ∧
    (R.x ≤ R.w) ∧
    (R.y ≤ R.w) ∧
    (0 < R.Ld) ∧
    (0 < R.Hd) ∧
    (r ≤ R.w) ∧
    ((a + (R.k - 1) * r) % 2 = R.u % 2) ∧
    ((b + (R.l - 1) * (R.w - r)) % 2 = R.v % 2) ∧
    (R.I = ((r : ℤ) - R.x) * ((R.k : ℤ) - 1) - R.x - a) ∧
    (R.J = ((R.w : ℤ) - r - R.y) * ((R.l : ℤ) - 1) - R.y - b) ∧
    (0 ≤ R.I * R.Ld + R.J * R.Ln) ∧
    (0 ≤ R.I * R.Hd + R.J * R.Hn) ∧
    (0 < (R.I * R.Ld + R.J * R.Ln) * R.Hd + (R.I * R.Hd + R.J * R.Hn) * R.Ld) ∧
    (R.op = false → 0 < R.I * R.Ld + R.J * R.Ln))


structure Test where
  recd : Rec
  spec : Col
  ls : List Power
  h : ℕ
  piv : ℕ

def run (a : Test) : Bool :=
  headerOK a.recd a.spec && valid a.recd a.ls a.h a.piv

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

theorem exclude {a : Test} (hs : run a = true) {m n : ℕ} (hf : 1 ≤ m)
    (hpoly : PeilinExcl 𝕜 (a.recd.k-1) (a.recd.l-1) m n)
    (hcov : (recLink a.recd).covers m n) : False := by
  obtain ⟨R,⟨r,a,b⟩,ls,h,piv⟩ := a
  obtain ⟨hρL,hρH,hedge⟩ := recLink_covers_imp hcov
  simp only [run,Bool.and_eq_true] at hs
  obtain ⟨ok,hc⟩ := hs
  obtain ⟨hcert,hcol⟩ := validated hc
  simp only [headerOK,decide_eq_true_eq] at ok
  obtain ⟨hk,hl,hK,hL,hx,hy,hxw,hyw,hLd,hHd,hr,hpa,hpb,hI,hJ,hs1,hs2,hs3,hs4⟩ := ok
  obtain ⟨xs,hxs⟩ := build_rows (𝕜:=𝕜) hcert (r,a,b)
  set Cols := tabCols (r, a, b) (powers ls)
  set c := tabC (r, a, b) (powers ls) xs
  have hk' : ((R.k - 1 : ℕ) : ℤ) = (R.k : ℤ) - 1 := by push_cast [Nat.cast_sub hk]; ring
  have hl' : ((R.l - 1 : ℕ) : ℤ) = (R.l : ℤ) - 1 := by push_cast [Nat.cast_sub hl]; ring
  have hslack : ∀ p : ℕ × ℕ × ℕ, slackT (R.k - 1) (R.l - 1) m n R.w R.x R.y p =
      (m * R.I + n * R.J) + (m * dX R p + n * dY R p) := by
    intro p; simp only [slackT, dX, dY, hk', hl']; ring
  have hm : (0 : ℤ) < m := by exact_mod_cast hf
  have hedge' : ∀ Δ E : ℤ, (R.op = false → 0 < Δ * R.Ld + E * R.Ln) →
      (R.Ln : ℤ) * m = n * R.Ld → 0 < Δ * R.Ld + E * R.Ln := by
    intro Δ E h he
    cases hop : R.op
    · exact h hop
    · exact absurd he (hedge hop)
  have hs0 : 0 < (m : ℤ) * R.I + n * R.J :=
    endpoint_pos (by exact_mod_cast hLd) (by exact_mod_cast hHd) hm hρH hρL hs1 hs2 hs3
      (hedge' _ _ hs4)
  have hcolpos : ∀ p ∈ powers ls, 0 < (m : ℤ) * dX R p + n * dY R p := by
    intro p hp
    obtain ⟨-, -, -, h1, h2, h3, h4⟩ := hcol _ hp
    exact endpoint_pos (by exact_mod_cast hLd) (by exact_mod_cast hHd) hm hρH hρL h1 h2 h3
      (hedge' _ _ h4)
  have hnmem : (r, a, b) ∉ powers ls := by
    intro hp
    obtain ⟨-, -, -, -, -, h3, -⟩ := hcol _ hp
    have e1 : dX R (r, a, b) = 0 := by simp only [dX, hI]; ring
    have e2 : dY R (r, a, b) = 0 := by simp only [dY, hJ]; ring
    rw [e1, e2] at h3; simp at h3
  have hc0 : c (r, a, b) = 1 := by
    simp only [c, tabC, if_true, add_eq_left]
    refine sum_eq_zero fun k hk => ?_
    rw [if_neg]
    intro he
    rw [List.getD_eq_getElem _ _ (mem_range.mp hk)] at he
    exact hnmem (he ▸ List.getElem_mem _)
  have hmemC : ∀ p ∈ Cols, p = (r, a, b) ∨ p ∈ powers ls := by
    intro p hp
    rcases mem_insert.mp hp with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_toFinset.mp h)
  refine hpoly Cols c R.u R.v R.w R.x R.y
    (Cols.sup (fun p => p.2.1) + 1) (Cols.sup (fun p => p.2.2) + 1)
    hx hy hxw hyw ?_ ?_ ?_ ?_ ?_ hxs ?_ (r,a,b) (mem_insert_self _ _)
    (by rw [hc0]; exact one_ne_zero) ?_
  · intro p hp
    rcases hmemC p hp with rfl | h
    · exact hr
    · exact (hcol _ h).1
  · intro p hp; exact Nat.lt_succ_of_le (le_sup (f := fun p => p.2.1) hp)
  · intro p hp; exact Nat.lt_succ_of_le (le_sup (f := fun p => p.2.2) hp)
  · intro p hp
    rcases hmemC p hp with rfl | h
    · exact hpa
    · exact (hcol _ h).2.1
  · intro p hp
    rcases hmemC p hp with rfl | h
    · exact hpb
    · exact (hcol _ h).2.2.1
  · intro p hp _
    rw [hslack]
    rcases hmemC p hp with rfl | h
    · have e1 : dX R (r, a, b) = 0 := by simp only [dX, hI]; ring
      have e2 : dY R (r, a, b) = 0 := by simp only [dY, hJ]; ring
      rw [e1, e2]; linarith
    · linarith [hcolpos p h]
  · intro p hp hne _
    rw [hslack, hslack]
    rcases hmemC p hp with h | h
    · exact absurd h hne
    · have e1 : dX R (r, a, b) = 0 := by simp only [dX, hI]; ring
      have e2 : dY R (r, a, b) = 0 := by simp only [dY, hJ]; ring
      rw [e1, e2]; linarith [hcolpos p h]

end JSP773.Kry
end
