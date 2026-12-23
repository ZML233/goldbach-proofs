import Conjectures.Erdos.P931.Krylov01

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

/- DGlobal -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset JSP773.Strict

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜] {xs ys : ℕ → 𝕜}

def alphaP (cA : 𝕜) (ys : ℕ → 𝕜) (f g : 𝕜[X]) (ℓ : ℕ) : 𝕜[X] := C cA * derivative f * gridP ys g ℓ
def betaP (cB : 𝕜) (xs : ℕ → 𝕜) (f g : 𝕜[X]) (k : ℕ) : 𝕜[X] := C cB * derivative g * gridP xs f k
def Den (xs ys : ℕ → 𝕜) (f g : 𝕜[X]) (k ℓ w x y : ℕ) : 𝕜[X] :=
  gridP xs f k ^ (w - x) * gridP ys g ℓ ^ (w - y)

lemma rootMultiplicity_pow' {p : 𝕜[X]} (hp : p ≠ 0) (t : 𝕜) (n : ℕ) :
    rootMultiplicity t (p ^ n) = n * rootMultiplicity t p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp), ih]; ring

lemma derivative_of_factor {f u : 𝕜[X]} {τ v : 𝕜} {q : ℕ}
    (hu : f - C v = (X - C τ) ^ (q + 1) * u) :
    derivative f = (X - C τ) ^ q * (C ((q : 𝕜) + 1) * u + (X - C τ) * derivative u) := by
  have hf : f = (X - C τ) ^ (q + 1) * u + C v := by rw [← hu]; ring
  rw [hf, derivative_add, derivative_C, add_zero, derivative_mul, derivative_pow,
    derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
  simp only [map_add, map_natCast, C_1, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
  ring

lemma factor_at {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) {τ v : 𝕜} (hτ : f.eval τ = v) :
    ∃ q u, rootMultiplicity τ (f - C v) = q + 1 ∧ f - C v = (X - C τ) ^ (q + 1) * u ∧ u.eval τ ≠ 0 := by
  obtain ⟨u, hu, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (sub_C_ne_zero hf v) τ
  have hpos : 0 < rootMultiplicity τ (f - C v) :=
    (rootMultiplicity_pos (sub_C_ne_zero hf v)).mpr (by simp [IsRoot, hτ])
  refine ⟨rootMultiplicity τ (f - C v) - 1, u, by omega, ?_, ?_⟩
  · rw [Nat.sub_add_cancel hpos]; exact hu
  · rwa [dvd_iff_isRoot, IsRoot] at hnd

theorem common_dvd {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {k ℓ : ℕ}
    (hxs : Set.InjOn xs (range k : Set ℕ))
    {cA cB : 𝕜} (hcB : cB ≠ 0) {R : ℕ → ℕ → 𝕜[X]} {A B w x y : ℕ}
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hxw : x ≤ w) (hyw : y ≤ w)
    {τ : 𝕜} {i j : ℕ} (hi : i < k) (hj : j < ℓ) (hfi : f.eval τ = xs i) (hgj : g.eval τ = ys j)
    (hT : ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
      (X - C (cA * e * dPg ys ℓ j / (cB * d * dPg xs k i))) ^ (w - (e * (x + a') + d * (y + b'))) ∣
        shift R (xs i) (ys j) A B a' b') :
    (X - C τ) ^ ((w - x) * rootMultiplicity τ (f - C (xs i)) +
        (w - y) * rootMultiplicity τ (g - C (ys j))) ∣
      Phi R A B w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k) := by
  obtain ⟨q, u, hq, hu, hu0⟩ := factor_at hf hfi
  obtain ⟨q', v, hq', hv, hv0⟩ := factor_at hg hgj
  rw [hq, hq']
  set P := X - C τ
  set Rg := ∏ j' ∈ (range ℓ).erase j, (g - C (ys j'))
  set Sf := ∏ i' ∈ (range k).erase i, (f - C (xs i'))
  set α' := C cA * (C ((q : 𝕜) + 1) * u + P * derivative u) * v * Rg
  set β' := C cB * (C ((q' : 𝕜) + 1) * v + P * derivative v) * u * Sf
  have hα : alphaP cA ys f g ℓ = P ^ (q + q' + 1) * α' := by
    rw [alphaP, derivative_of_factor hu, gridP_split hj, hv]; ring
  have hβ : betaP cB xs f g k = P ^ (q + q' + 1) * β' := by
    rw [betaP, derivative_of_factor hv, gridP_split hi, hu]; ring
  have hdPk : dPg xs k i ≠ 0 := dPg_ne_zero hxs hi
  have hq1 : ((q : 𝕜) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  have hq1' : ((q' : 𝕜) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q'
  have hμ : P ∣ α' - C (cA * ((q + 1 : ℕ) : 𝕜) * dPg ys ℓ j / (cB * ((q' + 1 : ℕ) : 𝕜) * dPg xs k i)) * β' := by
    rw [dvd_iff_isRoot, IsRoot]
    simp only [α', β', P, eval_sub, eval_mul, eval_C, eval_add, eval_X, sub_self, zero_mul, add_zero, Rg, Sf, eval_restP hgj, eval_restP hfi]
    push_cast
    field_simp
    ring
  have hfu : f = (f - C (xs i)) + C (xs i) := by ring
  have hgv : g = (g - C (ys j)) + C (ys j) := by ring
  have key := local_dvd (P := P) (x := x) (y := y) hR ⟨u, hu⟩ ⟨v, hv⟩
    hα hβ hμ (hT (q + 1) (q' + 1) (by omega) (by omega))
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

lemma phi_dvd_of {R : ℕ → ℕ → 𝕜[X]} {A B w : ℕ} {f g α β P : 𝕜[X]} {s : ℕ}
    (hα : P ^ s ∣ α) (hβ : P ^ s ∣ β) : P ^ (s * w) ∣ Phi R A B w f g α β :=
  dvd_sum fun _ _ => dvd_sum fun _ _ => Dvd.dvd.mul_left (hom_dvd_pow hα hβ _ _) _

lemma lone_arith {e w x : ℕ} (he : 1 ≤ e) (hx : 1 ≤ x) (hxw : x ≤ w) :
    (w - x) * e ≤ (w - 1) + (e - 1) * w := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + (x' + 1) := ⟨w - (x' + 1), by omega⟩
  have h1 : w' + (x' + 1) - (x' + 1) = w' := by omega
  have h2 : w' + (x' + 1) - 1 = w' + x' := by omega
  rw [h1, h2, Nat.add_sub_cancel]
  nlinarith

theorem lone_f_dvd {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) {k ℓ : ℕ} {cA cB : 𝕜}
    (hxs : Set.InjOn xs (range k : Set ℕ))
    {R : ℕ → ℕ → 𝕜[X]} {A B w x : ℕ} (hx : 1 ≤ x) (hxw : x ≤ w) {τ : 𝕜} (hτ : τ ∈ marksP xs f k) :
    (X - C τ) ^ ((w - x) * rootMultiplicity τ (gridP xs f k)) ∣
      (X - C τ) ^ (w - 1) * Phi R A B w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k) := by
  set e := rootMultiplicity τ (gridP xs f k) with he
  have he' : e = rootMultiplicity τ (derivative f) + 1 := by rw [he, mult_gridP hxs hf, if_pos hτ]
  have h1 : (X - C τ) ^ (e - 1) ∣ alphaP cA ys f g ℓ := by
    rw [he', Nat.add_sub_cancel, alphaP, mul_comm (C cA), mul_assoc]
    exact Dvd.dvd.mul_right (pow_rootMultiplicity_dvd _ _) _
  have h2 : (X - C τ) ^ (e - 1) ∣ betaP cB xs f g k := by
    rw [betaP]
    exact Dvd.dvd.mul_left ((pow_dvd_pow _ (Nat.sub_le e 1)).trans (pow_rootMultiplicity_dvd _ _)) _
  refine (pow_dvd_pow _ (lone_arith (by omega) hx hxw)).trans ?_
  rw [pow_add]
  exact mul_dvd_mul_left _ (phi_dvd_of h1 h2)

theorem lone_g_dvd {f g : 𝕜[X]} (hg : 1 ≤ g.natDegree) {k ℓ : ℕ} {cA cB : 𝕜}
    (hys : Set.InjOn ys (range ℓ : Set ℕ))
    {R : ℕ → ℕ → 𝕜[X]} {A B w y : ℕ} (hy : 1 ≤ y) (hyw : y ≤ w) {τ : 𝕜} (hτ : τ ∈ marksP ys g ℓ) :
    (X - C τ) ^ ((w - y) * rootMultiplicity τ (gridP ys g ℓ)) ∣
      (X - C τ) ^ (w - 1) * Phi R A B w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k) := by
  set e := rootMultiplicity τ (gridP ys g ℓ) with he
  have he' : e = rootMultiplicity τ (derivative g) + 1 := by rw [he, mult_gridP hys hg, if_pos hτ]
  have h1 : (X - C τ) ^ (e - 1) ∣ alphaP cA ys f g ℓ := by
    rw [alphaP]
    exact Dvd.dvd.mul_left ((pow_dvd_pow _ (Nat.sub_le e 1)).trans (pow_rootMultiplicity_dvd _ _)) _
  have h2 : (X - C τ) ^ (e - 1) ∣ betaP cB xs f g k := by
    rw [he', Nat.add_sub_cancel, betaP, mul_comm (C cB), mul_assoc]
    exact Dvd.dvd.mul_right (pow_rootMultiplicity_dvd _ _) _
  refine (pow_dvd_pow _ (lone_arith (by omega) hy hyw)).trans ?_
  rw [pow_add]
  exact mul_dvd_mul_left _ (phi_dvd_of h1 h2)

theorem den_dvd {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {k ℓ : ℕ}
    (hxs : Set.InjOn xs (range k : Set ℕ)) (hys : Set.InjOn ys (range ℓ : Set ℕ))
    {cA cB : 𝕜} (hcB : cB ≠ 0) {R : ℕ → ℕ → 𝕜[X]} {A B w x y : ℕ}
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxw : x ≤ w) (hyw : y ≤ w)
    {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP xs f k ∧ τ ∉ marksP ys g ℓ) ∨ (τ ∈ marksP ys g ℓ ∧ τ ∉ marksP xs f k) → τ = tstar)
    (hT : ∀ i < k, ∀ j < ℓ, ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
      (X - C (cA * e * dPg ys ℓ j / (cB * d * dPg xs k i))) ^ (w - (e * (x + a') + d * (y + b'))) ∣
        shift R (xs i) (ys j) A B a' b') :
    Den xs ys f g k ℓ w x y ∣
      (X - C tstar) ^ (w - 1) * Phi R A B w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k) := by
  set q := (X - C tstar) ^ (w - 1) * Phi R A B w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k)
  by_cases hq : q = 0
  · rw [hq]; exact dvd_zero _
  have hF := gridP_ne_zero (xs := xs) hf k
  have hG := gridP_ne_zero (xs := ys) hg ℓ
  have hD : Den xs ys f g k ℓ w x y ≠ 0 := mul_ne_zero (pow_ne_zero _ hF) (pow_ne_zero _ hG)
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (p := Den xs ys f g k ℓ w x y) IsAlgClosed.card_roots_eq_natDegree]
  rw [C_mul_dvd (leadingCoeff_ne_zero.mpr hD), Multiset.prod_X_sub_C_dvd_iff_le_roots hq,
    Multiset.le_iff_count]
  intro τ
  rw [count_roots, count_roots, le_rootMultiplicity_iff hq, Den,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hF) (pow_ne_zero _ hG)),
    rootMultiplicity_pow' hF, rootMultiplicity_pow' hG]
  by_cases hfm : τ ∈ marksP xs f k <;> by_cases hgm : τ ∈ marksP ys g ℓ
  · obtain ⟨i, hi, hfi⟩ := (mem_marksP hf).mp hfm
    obtain ⟨j, hj, hgj⟩ := (mem_marksP hg).mp hgm
    have e1 : rootMultiplicity τ (gridP xs f k) = rootMultiplicity τ (f - C (xs i)) := by
      rw [mult_gridP hxs hf, if_pos hfm, mult_sub_C hf, if_pos hfi]
    have e2 : rootMultiplicity τ (gridP ys g ℓ) = rootMultiplicity τ (g - C (ys j)) := by
      rw [mult_gridP hys hg, if_pos hgm, mult_sub_C hg, if_pos hgj]
    rw [e1, e2]
    exact Dvd.dvd.mul_left (common_dvd hf hg hxs hcB hR hxw hyw hi hj hfi hgj (hT i hi j hj)) _
  · have h0 : rootMultiplicity τ (gridP ys g ℓ) = 0 := by rw [mult_gridP hys hg, if_neg hgm]
    rw [h0, mul_zero, add_zero]
    have := hlone τ (Or.inl ⟨hfm, hgm⟩); subst this
    exact lone_f_dvd hf hxs hx hxw hfm
  · have h0 : rootMultiplicity τ (gridP xs f k) = 0 := by rw [mult_gridP hxs hf, if_neg hfm]
    rw [h0, mul_zero, zero_add]
    have := hlone τ (Or.inr ⟨hgm, hfm⟩); subst this
    exact lone_g_dvd hg hys hy hyw hgm
  · rw [mult_gridP hxs hf, if_neg hfm, mult_gridP hys hg, if_neg hgm]; simp

def term (R : ℕ → ℕ → 𝕜[X]) (w : ℕ) (f g α β : 𝕜[X]) (p : ℕ × ℕ × ℕ) : 𝕜[X] :=
  f ^ p.1 * g ^ p.2.1 * (C ((R p.1 p.2.1).coeff p.2.2) * α ^ p.2.2 * β ^ (w - p.2.2))

lemma phi_eq_sum (R : ℕ → ℕ → 𝕜[X]) (A B w : ℕ) (f g α β : 𝕜[X]) :
    Phi R A B w f g α β = ∑ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), term R w f g α β p := by
  unfold Phi
  rw [sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun b _ => ?_
  rw [hom_eq_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  rfl

lemma natDegree_alphaP {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {cA : 𝕜}
    (hcA : cA ≠ 0) (ℓ : ℕ) :
    (alphaP cA ys f g ℓ).natDegree = (f.natDegree - 1) + ℓ * g.natDegree := by
  rw [alphaP, mul_assoc, natDegree_C_mul hcA,
    natDegree_mul (derivative_ne_zero' hf) (gridP_ne_zero (xs := ys) hg ℓ), natDegree_derivative,
    natDegree_gridP hg]

lemma natDegree_betaP {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {cB : 𝕜}
    (hcB : cB ≠ 0) (k : ℕ) :
    (betaP cB xs f g k).natDegree = (g.natDegree - 1) + k * f.natDegree := by
  rw [betaP, mul_assoc, natDegree_C_mul hcB,
    natDegree_mul (derivative_ne_zero' hg) (gridP_ne_zero (xs := xs) hf k), natDegree_derivative,
    natDegree_gridP hf]

lemma alphaP_ne_zero {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {cA : 𝕜}
    (hcA : cA ≠ 0) (ℓ : ℕ) : alphaP cA ys f g ℓ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hcA) (derivative_ne_zero' hf)) (gridP_ne_zero (xs := ys) hg ℓ)

lemma betaP_ne_zero {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {cB : 𝕜}
    (hcB : cB ≠ 0) (k : ℕ) : betaP cB xs f g k ≠ 0 :=
  mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hcB) (derivative_ne_zero' hg)) (gridP_ne_zero (xs := xs) hf k)

def expo (k ℓ m n w : ℕ) (p : ℕ × ℕ × ℕ) : ℕ :=
  p.1 * m + p.2.1 * n + p.2.2 * ((m - 1) + ℓ * n) + (w - p.2.2) * ((n - 1) + k * m)

def slack (k ℓ m n w x y : ℕ) (p : ℕ × ℕ × ℕ) : ℤ :=
  m * (((p.2.2 : ℤ) - x) * ((k : ℤ) - 1) - x - p.1) +
    n * (((w : ℤ) - p.2.2 - y) * ((ℓ : ℤ) - 1) - y - p.2.1)

lemma natDegree_term {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {cA cB : 𝕜}
    (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ : ℕ} (R : ℕ → ℕ → 𝕜[X]) (w : ℕ) (p : ℕ × ℕ × ℕ)
    (hc : (R p.1 p.2.1).coeff p.2.2 ≠ 0) :
    (term R w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k) p).natDegree =
      expo k ℓ f.natDegree g.natDegree w p := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have hα := alphaP_ne_zero (ys := ys) hf hg hcA ℓ
  have hβ := betaP_ne_zero (xs := xs) hf hg hcB k
  rw [term, mul_assoc (C _), natDegree_mul (mul_ne_zero (pow_ne_zero _ hf0) (pow_ne_zero _ hg0))
      (mul_ne_zero (C_ne_zero.mpr hc) (mul_ne_zero (pow_ne_zero _ hα) (pow_ne_zero _ hβ))),
    natDegree_mul (pow_ne_zero _ hf0) (pow_ne_zero _ hg0), natDegree_C_mul hc,
    natDegree_mul (pow_ne_zero _ hα) (pow_ne_zero _ hβ), natDegree_pow, natDegree_pow,
    natDegree_pow, natDegree_pow, natDegree_alphaP hf hg hcA, natDegree_betaP hf hg hcB, expo]
  ring

lemma natDegree_den {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) (k ℓ w x y : ℕ) :
    (Den xs ys f g k ℓ w x y).natDegree = (w - x) * (k * f.natDegree) + (w - y) * (ℓ * g.natDegree) := by
  rw [Den, natDegree_mul (pow_ne_zero _ (gridP_ne_zero (xs := xs) hf k)) (pow_ne_zero _ (gridP_ne_zero (xs := ys) hg ℓ)),
    natDegree_pow, natDegree_pow, natDegree_gridP hf, natDegree_gridP hg]

lemma slack_identity {k ℓ m n w x y : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hxw : x ≤ w) (hyw : y ≤ w) {p : ℕ × ℕ × ℕ} (hr : p.2.2 ≤ w) :
    ((expo k ℓ m n w p + w : ℕ) : ℤ) + slack k ℓ m n w x y p =
      (((w - x) * (k * m) + (w - y) * (ℓ * n) : ℕ) : ℤ) := by
  simp only [expo, slack]
  push_cast [Nat.cast_sub hm, Nat.cast_sub hn, Nat.cast_sub hr, Nat.cast_sub hxw, Nat.cast_sub hyw]
  ring

lemma term_ne_zero {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {cA cB : 𝕜}
    (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ : ℕ} (R : ℕ → ℕ → 𝕜[X]) (w : ℕ) (p : ℕ × ℕ × ℕ)
    (hc : (R p.1 p.2.1).coeff p.2.2 ≠ 0) :
    term R w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k) p ≠ 0 := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hf0) (pow_ne_zero _ hg0))
    (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ (alphaP_ne_zero (ys := ys) hf hg hcA ℓ)))
      (pow_ne_zero _ (betaP_ne_zero (xs := xs) hf hg hcB k)))

lemma term_eq_zero {R : ℕ → ℕ → 𝕜[X]} {w : ℕ} {f g α β : 𝕜[X]} {p : ℕ × ℕ × ℕ}
    (hc : (R p.1 p.2.1).coeff p.2.2 = 0) : term R w f g α β p = 0 := by
  simp [term, hc]

theorem no_unique_least_slack {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {k ℓ : ℕ}
    (hxs : Set.InjOn xs (range k : Set ℕ)) (hys : Set.InjOn ys (range ℓ : Set ℕ))
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {R : ℕ → ℕ → 𝕜[X]} {A B w x y : ℕ}
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxw : x ≤ w) (hyw : y ≤ w)
    {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP xs f k ∧ τ ∉ marksP ys g ℓ) ∨ (τ ∈ marksP ys g ℓ ∧ τ ∉ marksP xs f k) → τ = tstar)
    (hT : ∀ i < k, ∀ j < ℓ, ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
      (X - C (cA * e * dPg ys ℓ j / (cB * d * dPg xs k i))) ^ (w - (e * (x + a') + d * (y + b'))) ∣
        shift R (xs i) (ys j) A B a' b')
    (hpos : ∀ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      0 < slack k ℓ f.natDegree g.natDegree w x y p)
    {p₀ : ℕ × ℕ × ℕ} (hp₀ : p₀ ∈ range A ×ˢ (range B ×ˢ range (w + 1)))
    (hc₀ : (R p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0)
    (huniq : ∀ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), p ≠ p₀ →
      (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
        slack k ℓ f.natDegree g.natDegree w x y p₀ < slack k ℓ f.natDegree g.natDegree w x y p) :
    False := by
  set S := range A ×ˢ (range B ×ˢ range (w + 1))
  set α := alphaP cA ys f g ℓ
  set β := betaP cB xs f g k
  obtain ⟨E₀, hE₀⟩ : ∃ E, E = expo k ℓ f.natDegree g.natDegree w p₀ := ⟨_, rfl⟩
  have hr : ∀ p ∈ S, p.2.2 ≤ w := fun p hp => by
    simp only [S, mem_product, mem_range] at hp; omega
  obtain ⟨D, hD⟩ : ∃ D, D = (w - x) * (k * f.natDegree) + (w - y) * (ℓ * g.natDegree) := ⟨_, rfl⟩
  have hid : ∀ p ∈ S, ((expo k ℓ f.natDegree g.natDegree w p + w : ℕ) : ℤ) +
      slack k ℓ f.natDegree g.natDegree w x y p = (D : ℤ) := fun p hp => hD ▸
    slack_identity hf hg hxw hyw (hr p hp)
  have hlt : ∀ p ∈ S, p ≠ p₀ → (R p.1 p.2.1).coeff p.2.2 ≠ 0 → expo k ℓ f.natDegree g.natDegree w p < E₀ := by
    intro p hp hne hc
    have h1 := hid p hp; have h2 := hid p₀ hp₀; have h3 := huniq p hp hne hc
    rw [← hE₀] at h2; push_cast at h1 h2; omega
  have hcoeff : (Phi R A B w f g α β).coeff E₀ ≠ 0 := by
    rw [phi_eq_sum, finsetSum_coeff, sum_eq_single p₀]
    · have hd := natDegree_term (xs := xs) (ys := ys) (k := k) (ℓ := ℓ) hf hg hcA hcB R w p₀ hc₀
      rw [hE₀, ← hd, coeff_natDegree, leadingCoeff_ne_zero]
      exact term_ne_zero (xs := xs) (ys := ys) hf hg hcA hcB R w p₀ hc₀
    · intro p hp hne
      by_cases hc : (R p.1 p.2.1).coeff p.2.2 = 0
      · rw [term_eq_zero hc, coeff_zero]
      · apply coeff_eq_zero_of_natDegree_lt
        rw [natDegree_term (xs := xs) (ys := ys) hf hg hcA hcB R w p hc]
        exact hlt p hp hne hc
    · exact fun h => absurd hp₀ h
  have hdegle : (Phi R A B w f g α β).natDegree ≤ E₀ := by
    rw [phi_eq_sum]
    refine natDegree_sum_le_of_forall_le _ _ fun p hp => ?_
    by_cases hc : (R p.1 p.2.1).coeff p.2.2 = 0
    · rw [term_eq_zero hc, natDegree_zero]; exact Nat.zero_le _
    · rw [natDegree_term (xs := xs) (ys := ys) hf hg hcA hcB R w p hc]
      by_cases hpp : p = p₀
      · rw [hpp, hE₀]
      · exact (hlt p hp hpp hc).le
  have hdeg : (Phi R A B w f g α β).natDegree = E₀ :=
    natDegree_eq_of_le_of_coeff_ne_zero hdegle hcoeff
  have hΦ : Phi R A B w f g α β ≠ 0 := by
    intro h; rw [h, coeff_zero] at hcoeff; exact hcoeff rfl
  have hq : (X - C tstar) ^ (w - 1) * Phi R A B w f g α β ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hΦ
  have hdvd := den_dvd hf hg hxs hys hcB hR hx hy hxw hyw hlone hT
  have hle := natDegree_le_of_dvd hdvd hq
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hΦ, natDegree_pow, natDegree_X_sub_C,
    mul_one, hdeg, natDegree_den hf hg, ← hD] at hle
  have h2 := hid p₀ hp₀
  have h3 := hpos p₀ hp₀ hc₀
  rw [← hE₀] at h2
  push_cast at h2
  omega

theorem taylor_of_coprime {cA cB Dl Dk : 𝕜} {R : ℕ → ℕ → 𝕜[X]} {A B w x y : ℕ} {t₁ t₂ : 𝕜}
    (h : ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → Nat.Coprime e d → ∀ a' < A, ∀ b' < B,
      (X - C (cA * e * Dl / (cB * d * Dk))) ^ (w - (e * (x + a') + d * (y + b'))) ∣
        shift R t₁ t₂ A B a' b') :
    ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
      (X - C (cA * e * Dl / (cB * d * Dk))) ^ (w - (e * (x + a') + d * (y + b'))) ∣
        shift R t₁ t₂ A B a' b' := by
  intro e d he hd a' ha' b' hb'
  set g := Nat.gcd e d with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ he
  obtain ⟨e', he'⟩ := Nat.gcd_dvd_left e d
  obtain ⟨d', hd'⟩ := Nat.gcd_dvd_right e d
  rw [← hg] at he' hd'
  have he1 : 1 ≤ e' := by
    rcases Nat.eq_zero_or_pos e' with h0 | h0
    · rw [h0, mul_zero] at he'; omega
    · exact h0
  have hd1 : 1 ≤ d' := by
    rcases Nat.eq_zero_or_pos d' with h0 | h0
    · rw [h0, mul_zero] at hd'; omega
    · exact h0
  have hcop : Nat.Coprime e' d' := by
    have := Nat.coprime_div_gcd_div_gcd (m := e) (n := d) hg0
    rwa [← hg, he', hd', Nat.mul_div_cancel_left _ hg0, Nat.mul_div_cancel_left _ hg0] at this
  have key := h e' d' he1 hd1 hcop a' ha' b' hb'
  have hlam : cA * (e : 𝕜) * Dl / (cB * d * Dk) = cA * e' * Dl / (cB * d' * Dk) := by
    rw [he', hd']; push_cast
    have : (g : 𝕜) ≠ 0 := by exact_mod_cast hg0.ne'
    by_cases hB : cB * d' * Dk = 0
    · have : cB * ((g : 𝕜) * d') * Dk = 0 := by
        rw [show cB * ((g : 𝕜) * d') * Dk = g * (cB * d' * Dk) by ring, hB, mul_zero]
      rw [this, hB, div_zero, div_zero]
    · rw [show cA * ((g : 𝕜) * e') * Dl = g * (cA * e' * Dl) by ring,
        show cB * ((g : 𝕜) * d') * Dk = g * (cB * d' * Dk) by ring, mul_div_mul_left _ _ this]
  rw [hlam]
  refine (pow_dvd_pow _ ?_).trans key
  rw [he', hd']
  have : e' * (x + a') + d' * (y + b') ≤ g * e' * (x + a') + g * d' * (y + b') := by
    have h1 : e' * (x + a') ≤ g * e' * (x + a') := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hg0
    have h2 : d' * (y + b') ≤ g * d' * (y + b') := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hg0
    omega
  omega

end JSP773.DSec1
end
end

/- DRows -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜]

def rowval (w : ℕ) (S : 𝕜[X]) (μ : 𝕜) (s : ℕ) : 𝕜 :=
  ∑ r ∈ range (w + 1), S.coeff r * (r.choose s : 𝕜) * μ ^ r

lemma dvd_of_taylor_coeff {S : 𝕜[X]} {μ : 𝕜} {N : ℕ}
    (h : ∀ s < N, (taylor μ S).coeff s = 0) : (X - C μ) ^ N ∣ S := by
  obtain ⟨Q, hQ⟩ := (X_pow_dvd_iff).mpr h
  have := congrArg (taylor (-μ)) hQ
  rw [taylor_taylor, neg_add_cancel, taylor_zero', taylor_mul, taylor_X_pow, map_neg,
    ← sub_eq_add_neg, LinearMap.id_apply] at this
  rw [this]; exact dvd_mul_right _ _

lemma rowval_eq {w : ℕ} {S : 𝕜[X]} (hS : S.natDegree ≤ w) (μ : 𝕜) (s : ℕ) :
    rowval w S μ s = μ ^ s * (taylor μ S).coeff s := by
  rw [taylor_coeff, hasseDeriv_apply, eval_sum,
    sum_over_range' _ (fun n => by simp) (w + 1) (by omega), mul_sum, rowval]
  refine sum_congr rfl fun r _ => ?_
  rw [eval_monomial]
  rcases lt_or_ge r s with hrs | hrs
  · simp [Nat.choose_eq_zero_of_lt hrs]
  · rw [show μ ^ r = μ ^ s * μ ^ (r - s) by rw [← pow_add, Nat.add_sub_cancel' hrs]]; ring

theorem dvd_of_rowval {w : ℕ} {S : 𝕜[X]} (hS : S.natDegree ≤ w) {μ : 𝕜} (hμ : μ ≠ 0) {N : ℕ}
    (h : ∀ s < N, rowval w S μ s = 0) : (X - C μ) ^ N ∣ S := by
  refine dvd_of_taylor_coeff fun s hs => ?_
  have := h s hs
  rw [rowval_eq hS] at this
  exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hμ)

theorem eq_zero_of_coeffs {w : ℕ} {S : 𝕜[X]} (hS : S.natDegree ≤ w)
    (h : ∀ r < w + 1, S.coeff r = 0) : S = 0 := by
  ext r
  rcases lt_or_ge r (w + 1) with hr | hr
  · exact h r hr
  · rw [coeff_zero]; exact coeff_eq_zero_of_natDegree_lt (by omega)

end JSP773.DSec1
end
end

/- DCoef -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜]

def Rof (Cols : Finset (ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ → 𝕜) (a b : ℕ) : 𝕜[X] :=
  ∑ p ∈ Cols, if p.2.1 = a ∧ p.2.2 = b then monomial p.1 (c p) else 0

lemma Rof_natDegree {Cols : Finset (ℕ × ℕ × ℕ)} {c : ℕ × ℕ × ℕ → 𝕜} {w : ℕ}
    (h : ∀ p ∈ Cols, p.1 ≤ w) (a b : ℕ) : (Rof Cols c a b).natDegree ≤ w := by
  refine natDegree_sum_le_of_forall_le _ _ fun p hp => ?_
  split_ifs
  · exact (natDegree_monomial_le _).trans (h p hp)
  · simp

lemma Rof_coeff (Cols : Finset (ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ → 𝕜) (a b r : ℕ) :
    (Rof Cols c a b).coeff r = ∑ p ∈ Cols, if p = (r, a, b) then c p else 0 := by
  rw [Rof, finsetSum_coeff]
  refine sum_congr rfl fun p _ => ?_
  obtain ⟨p1, p2, p3⟩ := p
  by_cases h : p2 = a ∧ p3 = b
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self, ite_true, coeff_monomial_apply, Prod.mk.injEq, and_true]
  · rw [if_neg h, coeff_zero, if_neg]
    intro he; simp only [Prod.mk.injEq] at he; exact h ⟨he.2.1, he.2.2⟩

lemma shift_Rof_coeff {Cols : Finset (ℕ × ℕ × ℕ)} {c : ℕ × ℕ × ℕ → 𝕜} {A B : ℕ}
    (hA : ∀ p ∈ Cols, p.2.1 < A) (hB : ∀ p ∈ Cols, p.2.2 < B) (t₁ t₂ : 𝕜) (i j r : ℕ) :
    (shift (Rof Cols c) t₁ t₂ A B i j).coeff r =
      ∑ p ∈ Cols, if p.1 = r then
        (p.2.1.choose i : 𝕜) * t₁ ^ (p.2.1 - i) * ((p.2.2.choose j : 𝕜) * t₂ ^ (p.2.2 - j)) * c p
        else 0 := by
  simp only [shift, finsetSum_coeff, coeff_C_mul, Rof_coeff, mul_sum, mul_ite, mul_zero]
  conv_lhs => arg 2; ext a; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨p1, p2, p3⟩ := p
  have h2 := hA _ hp; have h3 := hB _ hp
  simp only at h2 h3 ⊢
  by_cases h1 : p1 = r
  · subst h1
    simp only [Prod.mk.injEq, true_and, ite_and, if_true]
    rw [sum_eq_single_of_mem p2 (mem_range.2 h2), sum_eq_single_of_mem p3 (mem_range.2 h3)]
    · simp
    · intro b _ hb; rw [if_pos rfl, if_neg (Ne.symm hb)]
    · intro a _ ha; exact sum_eq_zero fun b _ => if_neg (Ne.symm ha)
  · rw [if_neg h1]
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
    rw [if_neg]; intro he; simp only [Prod.mk.injEq] at he; exact h1 he.1

def entryG (W X Z Y : 𝕜) (w i j : ℕ) (κ : ℕ → 𝕜) (p : ℕ × ℕ × ℕ) : 𝕜 :=
  W ^ p.1 * X ^ (p.2.1 - i) * (p.2.1.choose i : 𝕜) *
    (Z ^ (w - p.1) * Y ^ (p.2.2 - j) * (p.2.2.choose j : 𝕜)) * κ p.1

def consK (w s : ℕ) (e d : 𝕜) (r : ℕ) : 𝕜 := (r.choose s : 𝕜) * e ^ r * d ^ (w - r)

def capK (r₀ r : ℕ) : 𝕜 := if r = r₀ then 1 else 0

section table

variable {Cols : Finset (ℕ × ℕ × ℕ)} {c : ℕ × ℕ × ℕ → 𝕜} {A B w : ℕ}

theorem rowval_entry (hw : ∀ p ∈ Cols, p.1 ≤ w) (hA : ∀ p ∈ Cols, p.2.1 < A)
    (hB : ∀ p ∈ Cols, p.2.2 < B) {W X Z Y e d : 𝕜} (hd : d ≠ 0) (hZ : Z ≠ 0) (i j s : ℕ) :
    (d * Z) ^ w * rowval w (shift (Rof Cols c) X Y A B i j) (e * W / (d * Z)) s =
      ∑ p ∈ Cols, c p * entryG W X Z Y w i j (consK w s e d) p := by
  have hdZ : d * Z ≠ 0 := mul_ne_zero hd hZ
  simp only [rowval, shift_Rof_coeff hA hB, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_eq_single_of_mem p.1 (mem_range.2 (by have := hw p hp; omega))]
  · rw [if_pos rfl, entryG, consK]
    have hr := hw p hp
    obtain ⟨m, hm⟩ : ∃ m, w = p.1 + m := ⟨w - p.1, by omega⟩
    rw [show w - p.1 = m by omega, hm, div_pow, pow_add]
    field_simp
    ring
  · intro r _ hr; rw [if_neg (Ne.symm hr)]; simp

theorem coeff_entry (hA : ∀ p ∈ Cols, p.2.1 < A) (hB : ∀ p ∈ Cols, p.2.2 < B)
    (W X Z Y : 𝕜) (i j r : ℕ) :
    W ^ r * Z ^ (w - r) * (shift (Rof Cols c) X Y A B i j).coeff r =
      ∑ p ∈ Cols, c p * entryG W X Z Y w i j (capK r) p := by
  rw [shift_Rof_coeff hA hB, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : p.1 = r
  · rw [if_pos h, entryG, capK, if_pos h, h]; ring
  · rw [if_neg h, entryG, capK, if_neg h]; ring

end table

lemma entryG_reflX {K u : ℕ} (W X Z Y : 𝕜) (w i j : ℕ) (κ : ℕ → 𝕜) (p : ℕ × ℕ × ℕ)
    (hp : (p.2.1 + K * p.1) % 2 = u % 2) :
    entryG ((-1) ^ K * W) (-X) Z Y w i j κ p = (-1) ^ (u + i) * entryG W X Z Y w i j κ p := by
  rcases lt_or_ge p.2.1 i with hi | hi
  · simp [entryG, Nat.choose_eq_zero_of_lt hi]
  · have hs : ((-1 : 𝕜) ^ K) ^ p.1 * (-1) ^ (p.2.1 - i) = (-1) ^ (u + i) := by
      rw [← pow_mul, ← pow_add, neg_one_pow_eq_pow_mod_two (n := K * p.1 + _),
        neg_one_pow_eq_pow_mod_two (n := u + i)]
      congr 1
      generalize K * p.1 = m at hp ⊢
      omega
    rw [entryG, entryG, mul_pow, neg_pow X, ← hs]; ring

lemma entryG_reflY {L v : ℕ} (W X Z Y : 𝕜) (w i j : ℕ) (κ : ℕ → 𝕜) (p : ℕ × ℕ × ℕ)
    (hp : (p.2.2 + L * (w - p.1)) % 2 = v % 2) :
    entryG W X ((-1) ^ L * Z) (-Y) w i j κ p = (-1) ^ (v + j) * entryG W X Z Y w i j κ p := by
  rcases lt_or_ge p.2.2 j with hj | hj
  · simp [entryG, Nat.choose_eq_zero_of_lt hj]
  · have hs : ((-1 : 𝕜) ^ L) ^ (w - p.1) * (-1) ^ (p.2.2 - j) = (-1) ^ (v + j) := by
      rw [← pow_mul, ← pow_add, neg_one_pow_eq_pow_mod_two (n := L * (w - p.1) + _),
        neg_one_pow_eq_pow_mod_two (n := v + j)]
      congr 1
      generalize L * (w - p.1) = m at hp ⊢
      omega
    rw [entryG, entryG, mul_pow, neg_pow Y, ← hs]; ring

lemma entryG_centralX {K u : ℕ} (hK : K % 2 = 0) (W Z Y : 𝕜) (w i j : ℕ) (κ : ℕ → 𝕜)
    (p : ℕ × ℕ × ℕ) (hp : (p.2.1 + K * p.1) % 2 = u % 2) (hu : (u + i) % 2 = 1) :
    entryG W 0 Z Y w i j κ p = 0 := by
  have hK' : (K * p.1) % 2 = 0 := by rw [Nat.mul_mod, hK, zero_mul, Nat.zero_mod]
  rcases lt_trichotomy p.2.1 i with h | h | h
  · simp [entryG, Nat.choose_eq_zero_of_lt h]
  · exfalso; omega
  · simp [entryG, zero_pow (show p.2.1 - i ≠ 0 by omega)]

lemma entryG_centralY {L v : ℕ} (hL : L % 2 = 0) (W X Z : 𝕜) (w i j : ℕ) (κ : ℕ → 𝕜)
    (p : ℕ × ℕ × ℕ) (hp : (p.2.2 + L * (w - p.1)) % 2 = v % 2) (hv : (v + j) % 2 = 1) :
    entryG W X Z 0 w i j κ p = 0 := by
  have hL' : (L * (w - p.1)) % 2 = 0 := by rw [Nat.mul_mod, hL, zero_mul, Nat.zero_mod]
  rcases lt_trichotomy p.2.2 j with h | h | h
  · simp [entryG, Nat.choose_eq_zero_of_lt h]
  · exfalso; omega
  · simp [entryG, zero_pow (show p.2.2 - j ≠ 0 by omega)]

end JSP773.DSec1
end
end

/- DPeilin -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset JSP773.Strict

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

def pg (K : ℕ) (t : ℕ) : 𝕜 := 2 * (t : 𝕜) - K

def cW (K : ℕ) : 𝕜 := (-2) ^ K * (K.factorial : 𝕜)

lemma pg_injOn (K k : ℕ) : Set.InjOn (pg (𝕜 := 𝕜) K) (range k : Set ℕ) := by
  intro a _ b _ h
  simp only [pg] at h
  have : (a : 𝕜) = b := by linear_combination h / 2
  exact_mod_cast this

lemma pg_refl {K t : ℕ} (ht : t ≤ K) : pg (𝕜 := 𝕜) K (K - t) = -pg K t := by
  simp only [pg]; rw [Nat.cast_sub ht]; ring

lemma dP_signed_aux (i d : ℕ) : (dP (i + 1 + d) i : ℚ) = i.factorial * ((-1) ^ d * d.factorial) := by
  induction d with
  | zero => simp [dP_self]
  | succ d ih =>
    rw [← add_assoc, dP_succ (by omega), ih, Nat.factorial_succ]
    push_cast; ring

lemma dP_signed {K t : ℕ} (ht : t ≤ K) :
    (dP (K + 1) t : 𝕜) = t.factorial * ((-1) ^ (K - t) * (K - t).factorial) := by
  obtain ⟨d, rfl⟩ : ∃ d, K = t + d := ⟨K - t, by omega⟩
  rw [← dP_cast, show t + d + 1 = t + 1 + d by omega, dP_signed_aux, show t + d - t = d by omega]
  push_cast; ring

lemma dPg_pg {K t : ℕ} (ht : t ≤ K) :
    dPg (pg (𝕜 := 𝕜) K) (K + 1) t = 2 ^ K * (t.factorial * ((-1) ^ (K - t) * (K - t).factorial)) := by
  rw [← dP_signed ht, dPg, dP]
  have : ∀ t' ∈ (range (K + 1)).erase t, pg (𝕜 := 𝕜) K t - pg K t' = 2 * ((t : 𝕜) - t') :=
    fun t' _ => by simp only [pg]; ring
  rw [prod_congr rfl this, prod_mul_distrib, prod_const, card_erase_of_mem (mem_range.2 (by omega)),
    card_range, Nat.add_sub_cancel]

theorem W_pg {K t : ℕ} (ht : t ≤ K) :
    cW K / dPg (pg (𝕜 := 𝕜) K) (K + 1) t = (-1) ^ t * (K.choose t : 𝕜) := by
  rw [dPg_pg ht, cW]
  have h1 : (t.factorial : 𝕜) ≠ 0 := by exact_mod_cast t.factorial_ne_zero
  have h2 : ((K - t).factorial : 𝕜) ≠ 0 := by exact_mod_cast (K - t).factorial_ne_zero
  have hc : (K.choose t : 𝕜) * t.factorial * (K - t).factorial = K.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial ht
  have hs : ((-1 : 𝕜) ^ (K - t)) * (-1) ^ (K - t) = 1 := by
    rw [← mul_pow]; simp
  have hK : (-1 : 𝕜) ^ K = (-1) ^ t * (-1) ^ (K - t) := by
    rw [← pow_add, Nat.add_sub_cancel' ht]
  rw [div_eq_iff (by simp [h1, h2]), neg_pow, hK, ← hc]
  ring

lemma W_refl {K t : ℕ} (ht : t ≤ K) :
    cW K / dPg (pg (𝕜 := 𝕜) K) (K + 1) (K - t) = (-1) ^ K * (cW K / dPg (pg (𝕜 := 𝕜) K) (K + 1) t) := by
  rw [W_pg (Nat.sub_le K t), W_pg ht, Nat.choose_symm ht]
  have hK : (-1 : 𝕜) ^ K = (-1) ^ t * (-1) ^ (K - t) := by
    rw [← pow_add, Nat.add_sub_cancel' ht]
  have ht2 : ((-1 : 𝕜) ^ t) * (-1) ^ t = 1 := by rw [← mul_pow]; simp
  rw [hK]; linear_combination -((-1 : 𝕜) ^ (K - t) * ↑(K.choose t)) * ht2

lemma W_ne_zero {K t : ℕ} (ht : t ≤ K) : cW K / dPg (pg (𝕜 := 𝕜) K) (K + 1) t ≠ 0 := by
  rw [W_pg ht]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast (Nat.choose_pos ht).ne')

lemma level_cover {K t pp : ℕ} (ht : t ≤ K) (hpp : pp ≤ 1) :
    t < (K + 2 - pp) / 2 ∨ (K - t < (K + 2 - pp) / 2 ∧ t ≤ K) ∨ (2 * t = K ∧ pp = 1) := by
  omega

def Wg (K t : ℕ) : 𝕜 := cW K / dPg (pg (𝕜 := 𝕜) K) (K + 1) t

def rowsOK (Cols : Finset (ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ → 𝕜) (w x y : ℕ) (W X Z Y : 𝕜) (i j : ℕ) :
    Prop :=
  (∀ e d : ℕ, 1 ≤ e → 1 ≤ d → e < w → d < w → Nat.Coprime e d →
      ∀ hh < w - ((x + i) * e + (y + j) * d),
        ∑ p ∈ Cols, c p * entryG W X Z Y w i j (consK w hh (e : 𝕜) (d : 𝕜)) p = 0) ∨
    (∀ r < w + 1, ∑ p ∈ Cols, c p * entryG W X Z Y w i j (capK r) p = 0)

section rows

variable {Cols : Finset (ℕ × ℕ × ℕ)} {c : ℕ × ℕ × ℕ → 𝕜} {w x y : ℕ}

lemma sum_reflX {K u : ℕ} (hpar : ∀ p ∈ Cols, (p.2.1 + K * p.1) % 2 = u % 2)
    (W X Z Y : 𝕜) (i j : ℕ) (κ : ℕ → 𝕜) :
    ∑ p ∈ Cols, c p * entryG ((-1) ^ K * W) (-X) Z Y w i j κ p =
      (-1) ^ (u + i) * ∑ p ∈ Cols, c p * entryG W X Z Y w i j κ p := by
  rw [mul_sum]; refine sum_congr rfl fun p hp => ?_
  rw [entryG_reflX W X Z Y w i j κ p (hpar p hp)]; ring

lemma sum_reflY {L v : ℕ} (hpar : ∀ p ∈ Cols, (p.2.2 + L * (w - p.1)) % 2 = v % 2)
    (W X Z Y : 𝕜) (i j : ℕ) (κ : ℕ → 𝕜) :
    ∑ p ∈ Cols, c p * entryG W X ((-1) ^ L * Z) (-Y) w i j κ p =
      (-1) ^ (v + j) * ∑ p ∈ Cols, c p * entryG W X Z Y w i j κ p := by
  rw [mul_sum]; refine sum_congr rfl fun p hp => ?_
  rw [entryG_reflY W X Z Y w i j κ p (hpar p hp)]; ring

lemma rowsOK_reflX {K u : ℕ} (hpar : ∀ p ∈ Cols, (p.2.1 + K * p.1) % 2 = u % 2)
    {W X Z Y : 𝕜} {i j : ℕ} (h : rowsOK Cols c w x y W X Z Y i j) :
    rowsOK Cols c w x y ((-1) ^ K * W) (-X) Z Y i j := by
  rcases h with h | h
  · exact Or.inl fun e d he hd hew hdw hc hh hhh => by
      rw [sum_reflX hpar, h e d he hd hew hdw hc hh hhh, mul_zero]
  · exact Or.inr fun r hr => by rw [sum_reflX hpar, h r hr, mul_zero]

lemma rowsOK_reflY {L v : ℕ} (hpar : ∀ p ∈ Cols, (p.2.2 + L * (w - p.1)) % 2 = v % 2)
    {W X Z Y : 𝕜} {i j : ℕ} (h : rowsOK Cols c w x y W X Z Y i j) :
    rowsOK Cols c w x y W X ((-1) ^ L * Z) (-Y) i j := by
  rcases h with h | h
  · exact Or.inl fun e d he hd hew hdw hc hh hhh => by
      rw [sum_reflY hpar, h e d he hd hew hdw hc hh hhh, mul_zero]
  · exact Or.inr fun r hr => by rw [sum_reflY hpar, h r hr, mul_zero]

lemma rowsOK_centralX {K u : ℕ} (hK : K % 2 = 0) (hpar : ∀ p ∈ Cols, (p.2.1 + K * p.1) % 2 = u % 2)
    {i : ℕ} (hu : (u + i) % 2 = 1) (W Z Y : 𝕜) (j : ℕ) : rowsOK Cols c w x y W 0 Z Y i j :=
  Or.inr fun r _ => sum_eq_zero fun p hp => by
    rw [entryG_centralX hK W Z Y w i j _ p (hpar p hp) hu, mul_zero]

lemma rowsOK_centralY {L v : ℕ} (hL : L % 2 = 0)
    (hpar : ∀ p ∈ Cols, (p.2.2 + L * (w - p.1)) % 2 = v % 2)
    {j : ℕ} (hv : (v + j) % 2 = 1) (W X Z : 𝕜) (i : ℕ) : rowsOK Cols c w x y W X Z 0 i j :=
  Or.inr fun r _ => sum_eq_zero fun p hp => by
    rw [entryG_centralY hL W X Z w i j _ p (hpar p hp) hv, mul_zero]

theorem rowsOK_all {K L u v : ℕ} (hparX : ∀ p ∈ Cols, (p.2.1 + K * p.1) % 2 = u % 2)
    (hparY : ∀ p ∈ Cols, (p.2.2 + L * (w - p.1)) % 2 = v % 2) {i j : ℕ}
    (hrep : ∀ t ≤ K, t < (K + 2 - (u + i) % 2) / 2 → ∀ s ≤ L, s < (L + 2 - (v + j) % 2) / 2 →
      rowsOK Cols c w x y (Wg K t) (pg K t) (Wg L s) (pg L s) i j)
    {t s : ℕ} (ht : t ≤ K) (hs : s ≤ L) :
    rowsOK Cols c w x y (Wg K t) (pg K t) (Wg L s) (pg L s) i j := by

  have hY : ∀ t' ≤ K, t' < (K + 2 - (u + i) % 2) / 2 →
      rowsOK Cols c w x y (Wg K t') (pg K t') (Wg L s) (pg L s) i j := by
    intro t' ht' hrt
    rcases level_cover hs (pp := (v + j) % 2) (by omega) with h | ⟨h, -⟩ | ⟨h, hp⟩
    · exact hrep t' ht' hrt s hs h
    · have := rowsOK_reflY (L := L) hparY (hrep t' ht' hrt (L - s) (Nat.sub_le _ _) h)
      have e1 : (-1) ^ L * Wg (𝕜 := 𝕜) L (L - s) = Wg L s := by
        rw [Wg, W_refl hs, ← mul_assoc, ← mul_pow]; simp [Wg]
      rwa [e1, pg_refl hs, neg_neg] at this
    · have h0 : pg (𝕜 := 𝕜) L s = 0 := by
        simp only [pg]; have : (2 * s : 𝕜) = L := by exact_mod_cast h
        rw [← this]; ring
      rw [h0]; exact rowsOK_centralY (by omega) hparY hp _ _ _ _
  rcases level_cover ht (pp := (u + i) % 2) (by omega) with h | ⟨h, -⟩ | ⟨h, hp⟩
  · exact hY t ht h
  · have := rowsOK_reflX (K := K) hparX (hY (K - t) (Nat.sub_le _ _) h)
    have e1 : (-1) ^ K * Wg (𝕜 := 𝕜) K (K - t) = Wg K t := by
      rw [Wg, W_refl ht, ← mul_assoc, ← mul_pow]; simp [Wg]
    rwa [e1, pg_refl ht, neg_neg] at this
  · have h0 : pg (𝕜 := 𝕜) K t = 0 := by
      simp only [pg]; have : (2 * t : 𝕜) = K := by exact_mod_cast h
      rw [← this]; ring
    rw [h0]; exact rowsOK_centralX (by omega) hparX hp _ _ _ _

end rows

end JSP773.DSec1
end
end

/- DBridge -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

theorem hT_of_rows {Cols : Finset (ℕ × ℕ × ℕ)} {c : ℕ × ℕ × ℕ → 𝕜} {K L u v w x y A B : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hw : ∀ p ∈ Cols, p.1 ≤ w) (hA : ∀ p ∈ Cols, p.2.1 < A) (hB : ∀ p ∈ Cols, p.2.2 < B)
    (hparX : ∀ p ∈ Cols, (p.2.1 + K * p.1) % 2 = u % 2)
    (hparY : ∀ p ∈ Cols, (p.2.2 + L * (w - p.1)) % 2 = v % 2)
    (hrep : ∀ i j, i + j < w - x - y → ∀ t ≤ K, t < (K + 2 - (u + i) % 2) / 2 →
      ∀ s ≤ L, s < (L + 2 - (v + j) % 2) / 2 →
        rowsOK Cols c w x y (Wg K t) (pg K t) (Wg L s) (pg L s) i j) :
    ∀ i < K + 1, ∀ j < L + 1, ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
      (X - C (cW K * e * dPg (pg (𝕜 := 𝕜) L) (L + 1) j / (cW L * d * dPg (pg (𝕜 := 𝕜) K) (K + 1) i))) ^
          (w - (e * (x + a') + d * (y + b'))) ∣
        shift (Rof Cols c) (pg K i) (pg L j) A B a' b' := by
  intro i hi j hj
  apply taylor_of_coprime
  intro e d he hd hcop a' ha' b' hb'
  obtain ⟨N, hN⟩ : ∃ N, N = w - (e * (x + a') + d * (y + b')) := ⟨_, rfl⟩
  rw [← hN]
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · rw [h0, pow_zero]; exact one_dvd _
  have h1 : x + a' ≤ e * (x + a') := Nat.le_mul_of_pos_left _ he
  have h2 : y + b' ≤ d * (y + b') := Nat.le_mul_of_pos_left _ hd
  have h3 : e ≤ e * (x + a') := Nat.le_mul_of_pos_right _ (by omega)
  have h4 : d ≤ d * (y + b') := Nat.le_mul_of_pos_right _ (by omega)
  have hab : a' + b' < w - x - y := by omega
  have hrow := rowsOK_all (𝕜 := 𝕜) (x := x) (y := y) hparX hparY (hrep a' b' hab)
    (t := i) (s := j) (by omega) (by omega)
  have hR : ∀ a b, (Rof Cols c a b).natDegree ≤ w := Rof_natDegree hw
  have hSdeg := shift_natDegree_le hR (pg K i) (pg L j) A B a' b'
  have hW : Wg (𝕜 := 𝕜) K i ≠ 0 := W_ne_zero (by omega)
  have hZ : Wg (𝕜 := 𝕜) L j ≠ 0 := W_ne_zero (by omega)
  rcases hrow with h | h
  · have hd' : (d : 𝕜) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have he' : (e : 𝕜) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
    have hDk : dPg (pg (𝕜 := 𝕜) K) (K + 1) i ≠ 0 := by
      intro h0; apply hW; rw [Wg, h0, div_zero]
    have hDl : dPg (pg (𝕜 := 𝕜) L) (L + 1) j ≠ 0 := by
      intro h0; apply hZ; rw [Wg, h0, div_zero]
    have hcK : cW (𝕜 := 𝕜) K ≠ 0 := by
      intro h0; apply hW; rw [Wg, h0, zero_div]
    have hcL : cW (𝕜 := 𝕜) L ≠ 0 := by
      intro h0; apply hZ; rw [Wg, h0, zero_div]
    have hlam : cW K * e * dPg (pg (𝕜 := 𝕜) L) (L + 1) j / (cW L * d * dPg (pg (𝕜 := 𝕜) K) (K + 1) i)
        = (e : 𝕜) * Wg K i / (d * Wg L j) := by
      simp only [Wg]; field_simp
    rw [hlam]
    refine dvd_of_rowval hSdeg (div_ne_zero (mul_ne_zero he' hW) (mul_ne_zero hd' hZ)) fun hh hhN => ?_
    have hE := rowval_entry (c := c) hw hA hB (W := Wg K i) (X := pg K i) (Z := Wg L j) (Y := pg L j)
      (e := (e : 𝕜)) hd' hZ a' b' hh
    have hNeq : w - ((x + a') * e + (y + b') * d) = N := by
      rw [hN, Nat.mul_comm (x + a'), Nat.mul_comm (y + b')]
    rw [h e d he hd (by omega) (by omega) hcop hh (by omega)] at hE
    exact (mul_eq_zero.mp hE).resolve_left (pow_ne_zero _ (mul_ne_zero hd' hZ))
  · have hS0 : shift (Rof Cols c) (pg K i) (pg L j) A B a' b' = 0 := by
      refine eq_zero_of_coeffs hSdeg fun r hr => ?_
      have hE := coeff_entry (c := c) (w := w) hA hB (Wg K i) (pg K i) (Wg L j) (pg L j) a' b' r
      rw [h r hr] at hE
      exact (mul_eq_zero.mp hE).resolve_left (mul_ne_zero (pow_ne_zero _ hW) (pow_ne_zero _ hZ))
    rw [hS0]; exact dvd_zero _

lemma Rof_coeff_eq (Cols : Finset (ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ → 𝕜) (a b r : ℕ) :
    (Rof Cols c a b).coeff r = if (r, a, b) ∈ Cols then c (r, a, b) else 0 := by
  rw [Rof_coeff]
  simp_rw [show ∀ p : ℕ × ℕ × ℕ, (if p = (r, a, b) then c p else 0) =
      if (r, a, b) = p then c (r, a, b) else 0 from fun p => by
    by_cases h : p = (r, a, b)
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]]
  rw [sum_ite_eq]

def slackT (K L m n w x y : ℕ) (p : ℕ × ℕ × ℕ) : ℤ :=
  m * (((p.1 : ℤ) - x) * K - x - p.2.1) + n * (((w : ℤ) - p.1 - y) * L - y - p.2.2)

lemma slack_eq_slackT (K L m n w x y a b r : ℕ) :
    slack (K + 1) (L + 1) m n w x y (a, b, r) = slackT K L m n w x y (r, a, b) := by
  simp only [slack, slackT]; push_cast; ring

lemma cW_ne_zero (K : ℕ) : cW (𝕜 := 𝕜) K ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast K.factorial_ne_zero)

theorem no_relation_peilin {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {Cols : Finset (ℕ × ℕ × ℕ)} {c : ℕ × ℕ × ℕ → 𝕜} {K L u v w x y A B : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxw : x ≤ w) (hyw : y ≤ w) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (pg K) f (K + 1) ∧ τ ∉ marksP (pg L) g (L + 1)) ∨
      (τ ∈ marksP (pg L) g (L + 1) ∧ τ ∉ marksP (pg K) f (K + 1)) → τ = tstar)
    (hw : ∀ p ∈ Cols, p.1 ≤ w) (hA : ∀ p ∈ Cols, p.2.1 < A) (hB : ∀ p ∈ Cols, p.2.2 < B)
    (hparX : ∀ p ∈ Cols, (p.2.1 + K * p.1) % 2 = u % 2)
    (hparY : ∀ p ∈ Cols, (p.2.2 + L * (w - p.1)) % 2 = v % 2)
    (hrep : ∀ i j, i + j < w - x - y → ∀ t ≤ K, t < (K + 2 - (u + i) % 2) / 2 →
      ∀ s ≤ L, s < (L + 2 - (v + j) % 2) / 2 →
        rowsOK Cols c w x y (Wg K t) (pg K t) (Wg L s) (pg L s) i j)
    (hpos : ∀ p ∈ Cols, c p ≠ 0 → 0 < slackT K L f.natDegree g.natDegree w x y p)
    {p₀ : ℕ × ℕ × ℕ} (hp₀ : p₀ ∈ Cols) (hc₀ : c p₀ ≠ 0)
    (huniq : ∀ p ∈ Cols, p ≠ p₀ → c p ≠ 0 →
      slackT K L f.natDegree g.natDegree w x y p₀ < slackT K L f.natDegree g.natDegree w x y p) :
    False := by
  have hT := hT_of_rows (𝕜 := 𝕜) hx hy hw hA hB hparX hparY hrep
  obtain ⟨r₀, a₀, b₀⟩ := p₀
  have hmem : ∀ q ∈ range A ×ˢ (range B ×ˢ range (w + 1)),
      (Rof Cols c q.1 q.2.1).coeff q.2.2 ≠ 0 → (q.2.2, q.1, q.2.1) ∈ Cols ∧ c (q.2.2, q.1, q.2.1) ≠ 0 := by
    intro q _ hq
    rw [Rof_coeff_eq] at hq
    split_ifs at hq with hm
    · exact ⟨hm, hq⟩
    · exact absurd rfl hq
  refine no_unique_least_slack (xs := pg K) (ys := pg L) (k := K + 1) (ℓ := L + 1) hf hg
    (pg_injOn K _) (pg_injOn L _) (cW_ne_zero K) (cW_ne_zero L) (R := Rof Cols c) (A := A) (B := B)
    (Rof_natDegree hw) hx hy hxw hyw hlone hT ?_ (p₀ := (a₀, b₀, r₀)) ?_ ?_ ?_
  · intro q hq hc
    obtain ⟨hm, hc'⟩ := hmem q hq hc
    obtain ⟨a, b, r⟩ := q
    rw [slack_eq_slackT]; exact hpos _ hm hc'
  · simp only [mem_product, mem_range]
    exact ⟨hA _ hp₀, hB _ hp₀, by have := hw _ hp₀; simp only at this; omega⟩
  · rw [Rof_coeff_eq, if_pos hp₀]; exact hc₀
  · intro q hq hne hc
    obtain ⟨hm, hc'⟩ := hmem q hq hc
    obtain ⟨a, b, r⟩ := q
    rw [slack_eq_slackT, slack_eq_slackT]
    refine huniq _ hm ?_ hc'
    intro he; apply hne; simp only [Prod.mk.injEq] at he ⊢; omega

end JSP773.DSec1
end
end

/- DRel -/
section
namespace JSP773.DCheck

open JSP773.Comp

open Finset JSP773.DSec1

lemma binom_succ (n k : ℕ) : binom n (k + 1) = binom n k * (n - k) / (k + 1) := by
  simp only [binom, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  induction k with
  | zero => simp [binom]
  | succ k ih =>
    rw [binom_succ, ih]
    exact Nat.div_eq_of_eq_mul_left (by omega) (Nat.choose_succ_right_eq n k).symm

def kZ (w : ℕ) : Kind → ℕ → ℤ
  | .cons uu vv hh, d => (d.choose hh : ℤ) * (uu : ℤ) ^ d * (vv : ℤ) ^ (w - d)
  | .cap r, d => if d = r then 1 else 0

def entZ (R : Rec) (D : ℕ × ℕ × Kind × ℕ × ℕ) (p : ℕ × ℕ × ℕ) : ℤ :=
  ((-1) ^ D.2.2.2.1 * ((R.k - 1).choose D.2.2.2.1 : ℤ)) ^ p.1 *
      (2 * (D.2.2.2.1 : ℤ) - (R.k - 1 : ℕ)) ^ (p.2.1 - D.1) * (p.2.1.choose D.1 : ℤ) *
    (((-1) ^ D.2.2.2.2 * ((R.l - 1).choose D.2.2.2.2 : ℤ)) ^ (R.w - p.1) *
      (2 * (D.2.2.2.2 : ℤ) - (R.l - 1 : ℕ)) ^ (p.2.2 - D.2.1) * (p.2.2.choose D.2.1 : ℤ)) *
    kZ R.w D.2.2.1 p.1

lemma pw_cast (b e : ℕ) : ((pw b e : ℕ) : ZMod P) = (b : ZMod P) ^ e := by
  simp [pw, ZMod.natCast_mod]

lemma Xn_cast {K t : ℕ} (hK : K ≤ P) : ((Xn K t : ℕ) : ZMod P) = 2 * (t : ZMod P) - (K : ZMod P) := by
  rw [Xn, ZMod.natCast_mod, Nat.cast_sub (by omega)]
  push_cast; rw [ZMod.natCast_self]; ring

lemma Wn_cast (K t : ℕ) : ((Wn K t : ℕ) : ZMod P) = (-1) ^ t * (K.choose t : ZMod P) := by
  have hlt : binom K t % P ≤ P := (Nat.mod_lt _ (by decide : 0 < P)).le
  unfold Wn
  split_ifs with h
  · rw [ZMod.natCast_mod, Nat.cast_sub hlt, ZMod.natCast_self, ZMod.natCast_mod, binom_eq,
      Odd.neg_one_pow (Nat.odd_iff.mpr h)]
    ring
  · rw [ZMod.natCast_mod, binom_eq, Even.neg_one_pow (Nat.even_iff.mpr (by omega))]
    ring

lemma kap_cast (w : ℕ) (κ : Kind) (d : ℕ) : ((kap w κ d : ℕ) : ZMod P) = ((kZ w κ d : ℤ) : ZMod P) := by
  cases κ with
  | cons uu vv hh => simp [kap, kZ, ZMod.natCast_mod, pw_cast, binom_eq]
  | cap r => simp only [kap, kZ]; split_ifs <;> simp

theorem entN_cast {R : Rec} (hK : R.k - 1 ≤ P) (hL : R.l - 1 ≤ P) (D : ℕ × ℕ × Kind × ℕ × ℕ)
    (p : ℕ × ℕ × ℕ) : ((entN R D p : ℕ) : ZMod P) = ((entZ R D p : ℤ) : ZMod P) := by
  simp only [entN, ZMod.natCast_mod, Nat.cast_mul, pw_cast, Xn_cast hK, Xn_cast hL, Wn_cast,
    binom_eq, kap_cast, entZ]
  push_cast
  ring

section field

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

def kK (w : ℕ) : Kind → ℕ → 𝕜
  | .cons uu vv hh => consK w hh (uu : 𝕜) (vv : 𝕜)
  | .cap r => capK r

lemma kZ_cast (w : ℕ) (κ : Kind) (d : ℕ) : ((kZ w κ d : ℤ) : 𝕜) = kK w κ d := by
  cases κ with
  | cons uu vv hh => simp [kZ, kK, consK]
  | cap r => simp only [kZ, kK, capK]; split_ifs <;> simp

theorem entZ_cast {R : Rec} {D : ℕ × ℕ × Kind × ℕ × ℕ} (ht : D.2.2.2.1 ≤ R.k - 1)
    (hs : D.2.2.2.2 ≤ R.l - 1) (p : ℕ × ℕ × ℕ) :
    ((entZ R D p : ℤ) : 𝕜) = entryG (Wg (R.k - 1) D.2.2.2.1) (pg (R.k - 1) D.2.2.2.1)
      (Wg (R.l - 1) D.2.2.2.2) (pg (R.l - 1) D.2.2.2.2) R.w D.1 D.2.1 (kK R.w D.2.2.1) p := by
  rw [Wg, Wg, W_pg ht, W_pg hs, entZ, entryG, pg, pg]
  push_cast
  rw [kZ_cast]

lemma mem_descs {R : Rec} {i j t s : ℕ} {κ : Kind} (hij : i + j < R.w - R.x - R.y)
    (hκ : κ ∈ consRows R.w R.x R.y i j) (ht : t < (R.k - 1 + 2 - (R.u + i) % 2) / 2)
    (hs : s < (R.l - 1 + 2 - (R.v + j) % 2) / 2) : (i, j, κ, t, s) ∈ descs R := by
  simp only [descs, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨i, by omega, j, by omega, κ, hκ, t, ht, s, hs, rfl⟩

lemma descs_bounds {R : Rec} {D : ℕ × ℕ × Kind × ℕ × ℕ} (h : D ∈ descs R) :
    D.2.2.2.1 ≤ R.k - 1 ∧ D.2.2.2.2 ≤ R.l - 1 := by
  obtain ⟨i, j, κ, t, s⟩ := D
  simp only [descs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨_, _, _, _, _, _, t', ht, s', hs, rfl, rfl, rfl, rfl, rfl⟩ := h
  dsimp only; constructor <;> omega

theorem exists_mulVec_eq {r c P : ℕ} (hP : 2 ≤ P) (M : Matrix (Fin r) (Fin c) ℤ)
    (N : Matrix (Fin c) (Fin r) ℤ)
    (h : ∀ i j, (((M * N) i j : ℤ) : ZMod P) = (1 : Matrix (Fin r) (Fin r) (ZMod P)) i j)
    (b : Fin r → 𝕜) : ∃ x : Fin c → 𝕜, (M.map (Int.cast : ℤ → 𝕜)).mulVec x = b := by
  have hfact : Fact (1 < P) := ⟨by omega⟩
  have hdet : (M * N).det ≠ 0 := by
    intro h0
    have : (Int.castRingHom (ZMod P)).mapMatrix (M * N) = 1 := by ext i j; simpa using h i j
    have h1 := congrArg Matrix.det this
    rw [Matrix.det_one, ← RingHom.map_det, h0, map_zero] at h1
    exact zero_ne_one h1
  set G := (Int.castRingHom 𝕜).mapMatrix (M * N)
  have hG : IsUnit G.det := by
    rw [isUnit_iff_ne_zero, ← RingHom.map_det]
    simpa using hdet
  refine ⟨(N.map (Int.cast : ℤ → 𝕜)).mulVec (G⁻¹.mulVec b), ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hMN : M.map (Int.cast : ℤ → 𝕜) * N.map (Int.cast : ℤ → 𝕜) = G := by
    simp only [G, RingHom.mapMatrix_apply]
    rw [Matrix.map_mul]; rfl
  rw [hMN, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]

theorem cert_solve {R : Rec} {S : ℕ} {np qp : List ℕ} (h : CertOK R S np qp)
    (hK : R.k - 1 ≤ P) (hL : R.l - 1 ≤ P) (b : ℕ → 𝕜) :
    ∃ x : ℕ → 𝕜, ∀ idx < (descs R).length,
      ∑ k ∈ range (cols R).length,
        ((entZ R ((descs R).getD idx dD) ((cols R).getD k (0, 0, 0)) : ℤ) : 𝕜) * x k = b idx := by
  obtain ⟨hlen, -, hrow⟩ := certOK_sound h
  set r := (descs R).length
  set c := (cols R).length
  let M : Matrix (Fin r) (Fin c) ℤ := fun i k => entZ R ((descs R).getD i dD) ((cols R).getD k (0, 0, 0))
  let N : Matrix (Fin c) (Fin r) ℤ := fun k j => (dig S (np.getD k 0) j : ℤ)
  have hMN : ∀ i j, (((M * N) i j : ℤ) : ZMod P) = (1 : Matrix (Fin r) (Fin r) (ZMod P)) i j := by
    intro i j
    have hi : (i : ℕ) < qp.length := hlen ▸ i.2
    have hj : (j : ℕ) < qp.length := hlen ▸ j.2
    have e := congrArg (fun n : ℕ => (n : ZMod P)) (hrow i hi j hj)
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, entN_cast hK hL] at e
    rw [Matrix.mul_apply, Int.cast_sum]
    rw [← Fin.sum_univ_eq_sum_range
      (fun k => ((entZ R ((descs R).getD i dD) ((cols R).getD k (0, 0, 0)) : ℤ) : ZMod P) *
        ((dig S (np.getD k 0) j : ℕ) : ZMod P)) c] at e
    simp only [M, N, Int.cast_mul, Int.cast_natCast]
    rw [e, Matrix.one_apply]
    have : ((P : ℕ) : ZMod P) = 0 := ZMod.natCast_self P
    rw [this, zero_mul, add_zero]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (fun h => hij (Fin.ext h.symm)), if_neg hij]; simp
  obtain ⟨x, hx⟩ := exists_mulVec_eq (𝕜 := 𝕜) (by decide : 2 ≤ P) M N hMN (fun i => b i)
  refine ⟨fun k => if hk : k < c then x ⟨k, hk⟩ else 0, fun idx hidx => ?_⟩
  have := congrFun hx ⟨idx, hidx⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M] at this
  rw [← this, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Fin.is_lt, dite_true, Fin.eta]; rfl

def tabCols (spec : ℕ × ℕ × ℕ) (cl : List (ℕ × ℕ × ℕ)) : Finset (ℕ × ℕ × ℕ) := insert spec cl.toFinset

def tabC (spec : ℕ × ℕ × ℕ) (cl : List (ℕ × ℕ × ℕ)) (x : ℕ → 𝕜) (p : ℕ × ℕ × ℕ) : 𝕜 :=
  (if p = spec then 1 else 0) + ∑ k ∈ range cl.length, if cl.getD k (0, 0, 0) = p then x k else 0

lemma getD_mem_tabCols (spec : ℕ × ℕ × ℕ) {cl : List (ℕ × ℕ × ℕ)} {k : ℕ} (hk : k < cl.length) :
    cl.getD k (0, 0, 0) ∈ tabCols spec cl := by
  rw [List.getD_eq_getElem _ _ hk]
  exact mem_insert_of_mem (List.mem_toFinset.mpr (List.getElem_mem hk))

lemma sum_tab (spec : ℕ × ℕ × ℕ) (cl : List (ℕ × ℕ × ℕ)) (x : ℕ → 𝕜) (F : ℕ × ℕ × ℕ → 𝕜) :
    ∑ p ∈ tabCols spec cl, tabC spec cl x p * F p =
      F spec + ∑ k ∈ range cl.length, x k * F (cl.getD k (0, 0, 0)) := by
  simp only [tabC, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_mul]
  rw [sum_ite_eq' (tabCols spec cl), if_pos (show spec ∈ tabCols spec cl from mem_insert_self _ _), sum_comm]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [sum_ite_eq, if_pos (getD_mem_tabCols spec (mem_range.mp hk))]

lemma consRows_cases (w x y i j : ℕ) :
    consRows w x y i j = (List.range (w + 1)).map Kind.cap ∨
      consRows w x y i j = (coprimePairs w).flatMap fun pr =>
        (List.range (w - (x + i) * pr.1 - (y + j) * pr.2)).map fun hh => Kind.cons pr.1 pr.2 hh := by
  unfold consRows
  dsimp only
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem cert_rows {R : Rec} {S : ℕ} {np qp : List ℕ} (h : CertOK R S np qp)
    (hK : R.k - 1 ≤ P) (hL : R.l - 1 ≤ P) (spec : ℕ × ℕ × ℕ) :
    ∃ x : ℕ → 𝕜, ∀ i j, i + j < R.w - R.x - R.y →
      ∀ t ≤ R.k - 1, t < (R.k - 1 + 2 - (R.u + i) % 2) / 2 →
      ∀ s ≤ R.l - 1, s < (R.l - 1 + 2 - (R.v + j) % 2) / 2 →
        rowsOK (tabCols spec (cols R)) (tabC spec (cols R) x) R.w R.x R.y
          (Wg (R.k - 1) t) (pg (R.k - 1) t) (Wg (R.l - 1) s) (pg (R.l - 1) s) i j := by
  obtain ⟨x, hx⟩ := cert_solve (𝕜 := 𝕜) h hK hL
    (fun idx => -((entZ R ((descs R).getD idx dD) spec : ℤ) : 𝕜))
  refine ⟨x, ?_⟩
  have hD : ∀ D ∈ descs R, ∑ p ∈ tabCols spec (cols R), tabC spec (cols R) x p *
      entryG (Wg (R.k - 1) D.2.2.2.1) (pg (R.k - 1) D.2.2.2.1) (Wg (R.l - 1) D.2.2.2.2)
        (pg (R.l - 1) D.2.2.2.2) R.w D.1 D.2.1 (kK R.w D.2.2.1) p = 0 := by
    intro D hDm
    obtain ⟨hb1, hb2⟩ := descs_bounds hDm
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hDm
    have e := hx idx hidx
    rw [List.getD_eq_getElem _ _ hidx] at e
    rw [sum_tab, ← entZ_cast hb1 hb2]
    have : ∑ k ∈ range (cols R).length, x k * entryG (Wg (R.k - 1) (descs R)[idx].2.2.2.1)
        (pg (R.k - 1) (descs R)[idx].2.2.2.1) (Wg (R.l - 1) (descs R)[idx].2.2.2.2)
        (pg (R.l - 1) (descs R)[idx].2.2.2.2) R.w (descs R)[idx].1 (descs R)[idx].2.1
        (kK R.w (descs R)[idx].2.2.1) ((cols R).getD k (0, 0, 0)) =
        ∑ k ∈ range (cols R).length,
          ((entZ R (descs R)[idx] ((cols R).getD k (0, 0, 0)) : ℤ) : 𝕜) * x k := by
      refine sum_congr rfl fun k _ => ?_
      rw [entZ_cast hb1 hb2, mul_comm]
    rw [this, e]; ring
  intro i j hij t _ ht s _ hs
  rcases consRows_cases R.w R.x R.y i j with hc | hc
  · right
    intro r hr
    exact hD (i, j, Kind.cap r, t, s) (mem_descs hij (by rw [hc]; exact List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩) ht hs)
  · left
    intro e d he hd hew hdw hcop hh hhh
    refine hD (i, j, Kind.cons e d hh, t, s) (mem_descs hij ?_ ht hs)
    rw [hc, List.mem_flatMap]
    refine ⟨(e, d), ?_, List.mem_map.mpr ⟨hh, List.mem_range.mpr ?_, rfl⟩⟩
    · simp only [coprimePairs, List.mem_flatMap, List.mem_range, List.mem_filterMap]
      refine ⟨e, hew, d, hdw, ?_⟩
      rw [if_pos ⟨he, hd, hcop⟩]
    · rw [Nat.sub_sub]; exact hhh

end field

end JSP773.DCheck
end

/- KryEval -/
section
namespace JSP773.Kry
open JSP773.Comp Finset

open Polynomial JSP773.DCheck

variable {x i a b h K : ℕ}

theorem prime_pos : 0<prime := by decide
instance primeFact : Fact (Nat.Prime prime) := ⟨by unfold prime; norm_num⟩

lemma bc_eq (K t : ℕ) : bc K t = binom K t := by
  induction t with
  | zero => simp [bc,binom]
  | succ t ih => rw [bc,ih,binom_succ]

lemma xval_cast (hK : K ≤ prime) (t : ℕ) :
    ((xval K t : ℕ) : F) = 2 * (t : F) - K := by
  rw [xval,ZMod.natCast_mod,Nat.cast_sub (by omega)]
  push_cast
  rw [ZMod.natCast_self]; ring

lemma qw_cast (K t : ℕ) : (qw K t : F) = (-1)^t * (K.choose t : F) := by
  have hlt : binom K t % prime ≤ prime := (Nat.mod_lt _ prime_pos).le
  rw [qw,bc_eq]
  split_ifs with h
  · rw [ZMod.natCast_mod,Nat.cast_sub hlt,ZMod.natCast_self,ZMod.natCast_mod,binom_eq,
      Odd.neg_one_pow (Nat.odd_iff.mpr h)];ring
  · rw [ZMod.natCast_mod,binom_eq,Even.neg_one_pow (Nat.even_iff.mpr (by omega))];ring

lemma col_cast (w : ℕ) (κ : Kind) (r : ℕ) : (colK w κ r : F) = (kZ w κ r : F) := by
  cases κ with
  | cons uu vv hh => simp [colK, kZ, ZMod.natCast_mod, binom_eq]
  | cap r => simp only [colK, kZ]; split_ifs <;> simp

def ev (z : F) (a i : ℕ) : F := z^(a-i) * a.choose i

lemma ev_add (z : F) (a b i : ℕ) :
    ev z (a+b) i = ∑ j ∈ range (i+1), ev z b (i-j) * ev z a j := by
  unfold ev
  rw [←Polynomial.coeff_X_add_C_pow,pow_add,Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro j hj
  rw [Polynomial.coeff_X_add_C_pow,Polynomial.coeff_X_add_C_pow,mul_comm]

lemma ev_succ (z : F) (a : ℕ) (i : ℕ) :
    ev z (a+1) i = z * ev z a i + if i=0 then 0 else ev z a (i-1) := by
  unfold ev
  rw [←Polynomial.coeff_X_add_C_pow,pow_succ,mul_add,Polynomial.coeff_add,Polynomial.coeff_mul_C,
      Polynomial.coeff_X_add_C_pow]
  cases i with
  | zero => simp [mul_comm]
  | succ i => simp [Polynomial.coeff_mul_X, Polynomial.coeff_X_add_C_pow];ring

lemma ev_zero (z : F) (a : ℕ) : ev z a 0 = z^a := by simp [ev]

lemma ev_one (z : F) (a : ℕ) : ev z a 1 = z^(a-1) * a := by simp [ev]

lemma slot_cast (x a i : ℕ) : (slotSum x a i : F) = ev (x:F) a i := by
  rw [slotSum,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,binom_eq,mul_comm,ev]

lemma slot_le (x a i : ℕ) : slotSum x a i ≤ prime := (Nat.mod_lt _ prime_pos).le

end JSP773.Kry
end

/- KryGeom -/
section
namespace JSP773.Kry
open JSP773.Comp Finset

variable {x y a b i n k h : ℕ}

lemma join_cell (hx : x < baseN^n) (y i : ℕ) :
    cell (x + (y <<< (width*n))) i = if i<n then cell x i else cell y (i-n) := by
  have hh (j : ℕ) : cell x j + cell (y <<< (width*n)) j =
      if j<n then cell x j else cell y (j-n) := by
    rw [cell_shift_bits]
    by_cases h : j<n
    · rw [if_pos h,if_neg (by omega),add_zero]
    · rw [if_neg h,if_pos (by omega),cell_tail hx _ (by omega),zero_add]
  rw [cell_add,hh]
  intro j
  rw [hh];split <;> apply cell_bound

lemma join_atMost (hx : x < baseN^n) (hx' : AtMost x b) (hy : AtMost y b) :
    AtMost (x + (y <<< (width*n))) b := by
  intro i;rw [join_cell hx];split
  · exact hx' _
  · exact hy _

lemma join_bound (hx : x < baseN^n) (hy : y < baseN^k) :
    x + (y <<< (width*n)) < baseN^(n+k) := by
  apply empty_bound
  intro i hi
  rw [join_cell hx,if_neg (by omega),cell_tail hy _ (by omega)]

lemma sumList (u : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map u).sum = ∑ j ∈ range n, u j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,←ih,List.range_succ,List.map_append,List.sum_append]
    simp

lemma mix_sum {d : ℕ} (hd : d ≤ 4096) (u v : ℕ → ℕ) (hu : ∀ j<d, u j ≤ prime)
    (hv : ∀ j<d, Tiny (v j)) (k : ℕ) :
    readF (((List.range d).map fun j => u j * v j).sum) k =
      ∑ j ∈ range d, (u j : F) * readF (v j) k := by
  have hle (j : ℕ) (hj : j<d) := (hv j hj).bnd.scale (hu j hj) (by decide)
  have hh (t : ℕ) : (∑ j ∈ range d, cell (u j * v j) t) < baseN := by
    apply lt_of_le_of_lt (sum_le_sum (g:=fun _ => prime*(3*prime))
      fun j hj => hle j (mem_range.mp hj) t)
    rw [sum_const,card_range,smul_eq_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hd) (by decide)
  rw [sumList,readF,cell_sum _ _ hh,Nat.cast_sum]
  apply sum_congr rfl
  intro j hj
  rw [cell_times (hu j (mem_range.mp hj)) (hv j (mem_range.mp hj)).bnd (by decide),Nat.cast_mul]
  rfl

structure Sequence (x a i n y : ℕ) : Prop where
  tiny : Tiny y
  size : y < baseN^n
  elem : ∀ k<n, readF y k = ev (x:F) (a+2*k) i

lemma geom_seq (x a h i : ℕ) (hi : i < 4096) :
    Sequence x a i (2^h) (geom x a h i) := by
  induction h generalizing i with
  | zero =>
    rw [geom,pow_zero]
    have hs := slot_le x a i
    have hl : slotSum x a i < baseN := lt_of_le_of_lt hs (by decide)
    constructor
    · intro j
      by_cases hj : j=0
      · rw [hj,cell_zero,Nat.mod_eq_of_lt hl];omega
      · rw [cell_tail (n:=1) (by simpa using hl) j (by omega)];omega
    · simpa using hl
    · intro k hk
      rw [show k=0 by omega,readF,cell_zero,Nat.mod_eq_of_lt hl,slot_cast];simp
  | succ h ih =>
    let n := 2^h
    let u := fun j => slotSum x (2*n) (i-j)
    let v := fun j => geom x a h j
    let z := ((List.range (i+1)).map fun j => u j * v j).sum
    have hy := ih i hi
    rw [geom,pow_succ,Nat.mul_two]
    refine ⟨join_atMost hy.size hy.tiny.bnd (norm_tiny n z).bnd,join_bound hy.size (norm_bound n z),?_⟩
    intro k hk
    change readF (v i + (norm n z <<< (width*n))) k = _
    rw [readF,join_cell hy.size]
    split
    · next hkn => exact hy.elem k hkn
    · next hkn =>
      have hk' : k-n < n := by unfold n at *;omega
      change readF (norm n z) (k-n) = _
      rw [read_norm hk',mix_sum (d:=i+1) (by omega) u v (fun _ _ => slot_le _ _ _)
        (fun j hj => (ih j (by omega)).tiny),show a+2*k=a+2*(k-n)+2*n by unfold n at *;omega,
        ev_add]
      exact sum_congr rfl fun j hj => congrArg₂ (· * ·) (slot_cast _ _ _)
        ((ih j (by have := mem_range.mp hj;omega)).elem _ hk')

end JSP773.Kry
end

/- KryGeoFast -/
section
namespace JSP773.Kry
open JSP773.Comp Finset

open JSP773.DCheck

variable {x y a b i n k h : ℕ}

lemma geo0_eq (x h : ℕ) : geo0 x h = geom x 0 h 0 := by
  induction h with
  | zero => simp [geo0,geom,slotSum,binom_eq];rfl
  | succ h ih =>
    rw [geo0,geom,ih]
    simp [List.range_succ,slotSum,binom_eq]

lemma geo1_eq (x h : ℕ) : geo1 x h = geom x 0 h 1 := by
  induction h with
  | zero => simp [geo1,geom,slotSum,binom_eq]
  | succ h ih =>
    rw [geo1,geom,ih,geo0_eq]
    simp [List.range_succ,slotSum,binom_eq,add_comm]

lemma times_seq (x h : ℕ) (hx : x ≤ prime) :
    Sequence x 1 0 (2^h) (norm (2^h) (x * geo0 x h)) := by
  rw [geo0_eq]
  have ht := geom_seq x 0 h 0 (by decide)
  refine ⟨norm_tiny _ _,norm_bound _ _,?_⟩
  intro i hi
  rw [read_norm hi,readF,cell_times hx ht.tiny.bnd (by decide),Nat.cast_mul]
  change (x:F) * readF _ _ = _
  rw [ht.elem _ hi,add_comm 1,ev_succ,if_pos rfl,zero_add,add_zero]

lemma times_add_seq (x h : ℕ) (hx : x ≤ prime) :
    Sequence x 1 1 (2^h) (norm (2^h) (geo0 x h + x * geo1 x h)) := by
  rw [geo0_eq,geo1_eq]
  have ht := geom_seq x 0 h 0 (by decide)
  have hu := geom_seq x 0 h 1 (by decide)
  refine ⟨norm_tiny _ _,norm_bound _ _,?_⟩
  intro i hi
  rw [read_norm hi,readF,cell_pair ht.tiny.bnd (hu.tiny.bnd.scale hx (by decide)) (by decide),
    cell_times hx hu.tiny.bnd (by decide),Nat.cast_add,Nat.cast_mul]
  change readF _ _ + (x:F) * readF _ _ = _
  rw [ht.elem _ hi,hu.elem _ hi,add_comm 1,ev_succ,if_neg (by decide),zero_add,add_comm]

lemma qgeo_seq (x a h i : ℕ) (hi : i<4096) (hx : x ≤ prime) :
    Sequence x a i (2^h) (qgeo x a h i) := by
  unfold qgeo
  split_ifs with ha h0 h1 ha' h0 h1
  · subst a i;rw [geo0_eq];exact geom_seq _ _ _ _ hi
  · subst a i;rw [geo1_eq];exact geom_seq _ _ _ _ hi
  · exact geom_seq _ _ _ _ hi
  · subst a i;exact times_seq _ _ hx
  · subst a i;exact times_add_seq _ _ hx
  · exact geom_seq _ _ _ _ hi
  · exact geom_seq _ _ _ _ hi

end JSP773.Kry
end

/- KrySparse -/
section
namespace JSP773.Kry
open JSP773.Comp Finset

structure Spaced (n d m : ℕ) : Prop where
  low : AtMost m (4*prime)
  gap : ∀ i, cell m i ≠ 0 → ∃ j < d, i = n*j

structure Frame (n d m : ℕ) : Prop where
  gap : ∀ i, cell m i ≠ 0 → ∃ j < d, i = n*j
  one : ∀ j < d, cell m (n*j) = 1

variable {m n d i j s r : ℕ}

lemma Frame.bits (hm : Frame n d m) : AtMost m 1 := by
  intro i
  by_cases hz : cell m i = 0
  · omega
  obtain ⟨j,hj,rfl⟩ := hm.gap i hz
  exact (hm.one j hj).le

lemma frame_valid (hn : 0<n) (d : ℕ) : Frame n d (bmask (n*d) / bmask n) := by
  have hb : 2 ≤ baseN^n := by
    apply base_two.trans
    simpa using Nat.pow_le_pow_right base_pos hn
  rw [mask_as,mask_as,pow_mul,←Nat.geomSum_eq hb]
  have he (i : ℕ) : ∑ j ∈ range d, cell ((baseN^n)^j) i =
      if i/n < d then cell ((baseN^n)^(i/n)) i else 0 := by
    have zero (k : ℕ) (hne : k ≠ i/n) : cell ((baseN^n)^k) i = 0 := by
      rw [←pow_mul,cell_single,if_neg]
      intro h
      rw [h,Nat.mul_div_right _ hn] at hne
      contradiction
    split
    · next h => exact sum_eq_single_of_mem _ (mem_range.mpr h) (fun k _ hk => zero k hk)
    · next h =>
      exact sum_eq_zero (fun k hk => zero k (fun e => h (e ▸ mem_range.mp hk)))
  have hsum : ∀ i, ∑ j ∈ range d, cell ((baseN^n)^j) i < baseN := by
    intro i
    rw [he]
    split
    · exact cell_bound _ _
    · exact base_pos
  constructor
  · intro i hi
    rw [cell_sum _ _ hsum,he] at hi
    split at hi
    · next h =>
      rw [←pow_mul,cell_single] at hi
      refine ⟨_,h,?_⟩
      split at hi
      · assumption
      · contradiction
    · contradiction
  · intro j hj
    rw [cell_sum _ _ hsum,he,Nat.mul_div_right _ hn,if_pos hj,←pow_mul,cell_single,if_pos rfl]

lemma Frame.mask_cell (hm : Frame n d m) (a : ℕ) (ha : a < baseN) (i : ℕ) :
    cell (a*m) i = a * cell m i :=
  cell_times (le_refl a) hm.bits (by simpa using ha) i

lemma Frame.mask_le (hm : Frame n d m) (a : ℕ) (ha : a < baseN) :
    AtMost (a*m) a := by
  intro i
  rw [hm.mask_cell a ha]
  simpa using Nat.mul_le_mul_left a (hm.bits i)

lemma Frame.take (hm : Frame n d m) (hj : j < d) (hn : 0<n) (a : ℕ) (ha : a < baseN) :
    takeSlot n (a*m) j = a := by
  apply cell_eq
  intro i
  rw [cell_take]
  by_cases hi : i = 0
  · subst i
    rw [if_pos hn,add_zero,hm.mask_cell _ ha,hm.one _ hj,mul_one,cell_zero,Nat.mod_eq_of_lt ha]
  · rw [cell_tail (show a < baseN^1 by simpa using ha) i (by omega)]
    split
    · next hin =>
      rw [hm.mask_cell _ ha]
      suffices cell m (n*j+i) = 0 by rw [this,mul_zero]
      by_contra he
      obtain ⟨k,hk,heq⟩ := hm.gap _ he
      have e := congrArg (· % n) heq
      simp only [add_comm (n*j),Nat.add_mul_mod_self_left,Nat.mul_mod_right,Nat.mod_eq_of_lt hin] at e
      contradiction
    · rfl

lemma spaced_take (hs : Spaced n d s) (j : ℕ) (hn : 0<n) :
    takeSlot n s j = cell s (n*j) := by
  apply cell_eq
  intro i
  rw [cell_take]
  rcases i with _ | i
  · rw [if_pos hn,add_zero,cell_zero,Nat.mod_eq_of_lt (cell_bound _ _)]
  rw [cell_tail (show cell s (n*j)<baseN^1 by simpa using cell_bound s (n*j)) _ (by omega)]
  split
  · next hi =>
    by_contra he
    obtain ⟨k,hk,heq⟩ := hs.gap _ he
    have e := congrArg (· % n) heq
    simp only [add_comm (n*j),Nat.add_mul_mod_self_left,Nat.mul_mod_right,Nat.mod_eq_of_lt hi] at e
    omega
  · rfl

lemma value_info (hm : Frame n d m) (s r : ℕ) :
    Spaced n d (value n m s r) ∧ Tiny (value n m s r) := by
  have hu := hm.mask_le prime (by decide)
  have hg : ∀ i, cell (value n m s r) i ≠ 0 → ∃ j < d, i = n*j := by
    intro i hi
    apply hm.gap
    intro h
    have e : cell (prime*m) i = 0 := by rw [hm.mask_cell _ (by decide),h,mul_zero]
    exact hi (band_zero hu e _)
  have ht : Tiny (value n m s r) := by
    intro i
    by_cases hz : cell (value n m s r) i = 0
    · rw [hz]; exact Nat.zero_le _
    obtain ⟨j,hj,rfl⟩ := hg i hz
    have e : cell (prime*m) (n*j) = prime := by rw [hm.mask_cell _ (by decide),hm.one j hj,mul_one]
    rw [value,band_one hu e]
    exact mix_bound _
  exact ⟨⟨ht.four,hg⟩,ht⟩

lemma value_read (hm : Frame n d m) (hn : n ≤ 4096) (hs : Tiny s)
    (hr : Tiny r) (hl : r < baseN^n) (hj : j < d) :
    readF (value n m s r) (n*j) = dotF n s r j := by
  have hu := hm.mask_le prime (by decide)
  have e : cell (prime*m) (n*j) = prime := by rw [hm.mask_cell _ (by decide),hm.one j hj,mul_one]
  rw [readF,value,band_one hu e,mix_read (cell_bound _ _),cell_shr,←dot_read hn hs hr hl]
  rfl

lemma gap_product (hn : n ≤ 4096) (hs : Spaced n d s) (hr : Tiny r)
    (hl : r < baseN^n) (j : ℕ) (hi : i < n) :
    cell (s*r) (n*j+i) = cell s (n*j) * cell r i := by
  rw [conv_eq hn hs.low hr.four hl,cellConv,sum_eq_single_of_mem i (mem_range.mpr hi)]
  · rw [if_pos (by omega),Nat.add_sub_cancel,mul_comm]
  · intro k hk hne
    have hk' := mem_range.mp hk
    split
    · next hu =>
      apply mul_eq_zero_of_right
      by_contra he
      obtain ⟨z,hz,eq⟩ := hs.gap _ he
      have e := congrArg (· % n) (show i+n*j = k+n*z by omega)
      rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hk'] at e
      exact hne e.symm
    · rfl

lemma gap_product_le (hn : n ≤ 4096) (h₀ : 0<n) (hs : Spaced n d s) (hr : Tiny r)
    (hl : r < baseN^n) : AtMost (s*r) (4*prime*(3*prime)) := by
  intro k
  have e := Nat.div_add_mod k n
  rw [← e,gap_product hn hs hr hl _ (Nat.mod_lt _ h₀)]
  exact Nat.mul_le_mul (hs.low _) (hr _)

end JSP773.Kry
end

/- KryOuter -/
section
namespace JSP773.Kry
open JSP773.Comp Finset

variable {m n d i j k s r x a θ b : ℕ}

lemma complement (hm : Frame n d m) (s r : ℕ) :
    Spaced n d (4*prime*m-value n m s r) ∧
    ∀ j < d, readF (4*prime*m-value n m s r) (n*j) = -readF (value n m s r) (n*j) := by
  obtain ⟨hv,ht⟩ := value_info hm s r
  have hle : ∀ i, cell (value n m s r) i ≤ cell (4*prime*m) i := by
    intro i
    by_cases hz : cell (value n m s r) i = 0
    · omega
    obtain ⟨l,hl,rfl⟩ := hv.gap i hz
    rw [hm.mask_cell _ (by decide),hm.one l hl,mul_one]
    exact hv.low _
  constructor
  · constructor
    · intro i;rw [cell_sub hle]
      exact (Nat.sub_le _ _).trans (hm.mask_le _ (by decide) _)
    · intro i he
      rw [cell_sub hle,hm.mask_cell _ (by decide)] at he
      apply hm.gap
      intro hz;rw [hz,mul_zero,Nat.zero_sub] at he;contradiction
  · intro j hj
    rw [readF,readF,cell_sub hle,Nat.cast_sub (hle _),hm.mask_cell _ (by decide),
      hm.one j hj,mul_one,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_sub]

def plane (n m s r k : ℕ) : ℕ :=
  takeSlot n (value n m s r) k * s + (4*prime*m - value n m s r) * takeSlot n s k

def maxPlane : ℕ := 3*prime*(3*prime)+4*prime*(3*prime)

lemma plane_info (hm : Frame n d m) (h₀ : 0<n) (hn : n ≤ 4096) (hs : Tiny s)
    (hr : Tiny r) (hl : r < baseN^n) (hk : k < d) :
    AtMost (plane n m s r k) maxPlane ∧
    ∀ j < d, ∀ i < n, readF (plane n m s r k) (n*j+i) =
      dotF n s r k * readF s (n*j+i) - dotF n s r j * readF s (n*k+i) := by
  obtain ⟨hv,ht⟩ := value_info hm s r
  obtain ⟨hcomp,hneg⟩ := complement hm s r
  have hc := take_tiny hs n k
  have he := take_bound s n k
  have hv0 : takeSlot n (value n m s r) k ≤ 3*prime := by
    rw [spaced_take hv k h₀]; exact ht _
  have h1 := hs.bnd.scale hv0 (by decide)
  have h2 := gap_product_le hn h₀ hcomp hc he
  refine ⟨h1.add h2 (by decide),?_⟩
  intro j hj i hi
  rw [readF,plane,cell_pair h1 h2 (by decide),cell_times hv0 hs.bnd (by decide),
    gap_product hn hcomp hc he j hi,spaced_take hv k h₀,cell_take,if_pos hi,
    Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  change readF (value n m s r) (n*k) * readF s (n*j+i) +
      readF (4*prime*m-value n m s r) (n*j) * readF s (n*k+i) = _
  rw [hneg _ hj,value_read hm hn hs hr hl hk,value_read hm hn hs hr hl hj,neg_mul,sub_eq_add_neg]

def turn (x θ : ℕ) : ℕ := (x >>> width) + (prime-θ)*x
def maxTurn : ℕ := 3*prime+prime*(3*prime)

lemma cell_turn_shift (x i : ℕ) : cell (x >>> width) i = cell x (1+i) := by
  simpa using cell_shr x 1 i

lemma turn_info (hx : Tiny x) (hl : x < baseN^n) (hθ : θ ≤ prime) :
    AtMost (turn x θ) maxTurn ∧ turn x θ < baseN^n ∧
    ∀ i, readF (turn x θ) i = readF x (1+i) - (θ:F) * readF x i := by
  have h1 : AtMost (x >>> width) (3*prime) := by simpa using hx.bnd.shr 1
  have hv : prime-θ ≤ prime := Nat.sub_le _ _
  have h2 := hx.bnd.scale hv (by decide)
  have hu (i : ℕ) : cell (turn x θ) i = cell x (1+i) + (prime-θ)*cell x i := by
    rw [turn,cell_pair h1 h2 (by decide),cell_turn_shift,cell_times hv hx.bnd (by decide)]
  refine ⟨h1.add h2 (by decide),empty_bound ?_,?_⟩
  · intro i hi
    rw [hu,cell_tail hl _ hi,cell_tail hl _ (by omega),mul_zero,add_zero]
  · intro i
    simp only [readF,hu,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hθ,ZMod.natCast_self,
      zero_add,neg_mul,sub_eq_add_neg]

lemma at_block (hl : x < baseN^n) (j k : ℕ) (hi : i<n) :
    cell (x <<< (width*n*k)) (n*j+i) = if j=k then cell x i else 0 := by
  rw [mul_assoc width,cell_shift_bits]
  rcases lt_trichotomy j k with h | rfl | h
  · have hh : n*j+n ≤ n*k := by simpa [Nat.mul_add] using Nat.mul_le_mul_left n (show j+1 ≤ k from h)
    rw [if_neg (by omega),if_neg (by omega)]
  · rw [if_pos (by omega),if_pos rfl,Nat.add_sub_cancel_left]
  · have hh : n*k+n ≤ n*j := by simpa [Nat.mul_add] using Nat.mul_le_mul_left n (show k+1 ≤ j from h)
    rw [if_pos (by omega),if_neg (by omega),cell_tail hl _ (by omega)]

def legalTurn (x b : ℕ) : Bool :=
   (x &&& (bmask 1 * b)) == prime * (((x + 3*b) >>> 17) &&& (3*b))

lemma legal_at (hb : AtMost b 1) (hk : legalTurn x b = true)
    (hi : cell b i = 1) : readF x i = 0 := by
  let h := ((x + 3*b) >>> 17) &&& (3*b)
  have hh : AtMost h 3 := by
    intro j
    dsimp [h]
    rw [cell_and,cell_times (le_refl 3) hb (by decide)]
    exact Nat.and_le_right.trans (by simpa using Nat.mul_le_mul_left 3 (hb j))
  have he : x &&& (bmask 1 * b) = prime * h := beq_iff_eq.mp hk
  have e := congrArg (fun z => cell z i) he
  rw [cell_and,cell_times (le_refl (bmask 1)) hb (by decide),hi,mul_one,mask_as,pow_one,
    baseN,Nat.and_two_pow_sub_one_eq_mod,←show baseN = 2^width from rfl,Nat.mod_eq_of_lt (cell_bound _ _),
    cell_times (le_refl prime) hh (by decide)] at e
  rw [readF,e,Nat.cast_mul,ZMod.natCast_self,zero_mul]

end JSP773.Kry
end

/- KryStep -/
section
namespace JSP773.Kry
open JSP773.Comp Finset

variable {m n d i j k s r x a θ b p : ℕ}

def vec (n s j i : ℕ) : F := readF s (n*j+(n-1-i))
def liftX (f : ℕ → F) (i : ℕ) : F := if i=0 then 0 else f (i-1)

lemma vec_slot (hi : i<n) (s j : ℕ) :
    readF (takeSlot n s j) (n-1-i) = vec n s j i := by
  rw [readF,cell_take,if_pos (by omega)];rfl

lemma vec_shift (hi : i<n) (s j : ℕ) :
    readF (takeSlot n s j) (1+(n-1-i)) = liftX (vec n s j) i := by
  unfold liftX
  split
  · next h => rw [readF,cell_take,if_neg (by omega),Nat.cast_zero]
  · next h =>
    rw [show 1+(n-1-i) = n-1-(i-1) by omega,vec_slot (by omega)]

lemma update_ok (hm : Frame n d m) (h₀ : 0<n) (hn : n ≤ 4096) (hs : Tiny s)
    (hr : Tiny r) (hl : r < baseN^n) (hu : (update n d m b s r p θ).2 = true) :
    p/2 < d ∧ dotF n s r (p/2) ≠ 0 ∧
    (p % 2=1 → legalTurn (takeSlot n s (p/2)) b = true) := by
  simp only [update,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',beq_eq_false_iff_ne,
    Bool.or_eq_true] at hu
  obtain ⟨⟨hk,hne⟩,he⟩ := hu
  refine ⟨hk,?_,?_⟩
  · rw [←value_read hm hn hs hr hl hk,readF,ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
    rw [spaced_take (value_info hm s r).1 _ h₀] at hne
    exact hne
  · intro hv
    exact he.resolve_left (by simp [hv])

lemma update_tiny (n d m b s r p θ : ℕ) :
    Tiny (update n d m b s r p θ).1 := norm_tiny _ _

lemma update_vec (hm : Frame n d m) (h₀ : 0<n) (hn : n ≤ 4096) (hs : Tiny s)
    (hr : Tiny r) (hl : r < baseN^n) (hk : p/2 < d) (hθ : θ ≤ prime)
    (hj : j<d) (hi : i<n) (b : ℕ) :
    vec n (update n d m b s r p θ).1 j i =
      dotF n s r (p/2) * vec n s j i - dotF n s r j * vec n s (p/2) i +
      if p % 2=1 ∧ j=p/2 then liftX (vec n s j) i - (θ:F) * vec n s j i else 0 := by
  obtain ⟨hB,he⟩ := plane_info hm h₀ hn hs hr hl hk
  have hi' : n-1-i < n := by omega
  have hn' : n*j+(n-1-i) < n*d := by
    have hb : n*j+n ≤ n*d := by simpa [Nat.mul_add] using Nat.mul_le_mul_left n (show j+1 ≤ d from hj)
    omega
  let y := turn (takeSlot n s (p/2)) θ
  let z := plane n m s r (p/2)
  change readF (norm (n*d) (if (p % 2==1) then z + (y <<< (width*n*(p/2))) else z)) (n*j+(n-1-i)) = _
  simp only [read_norm hn',beq_iff_eq]
  by_cases hp : p % 2=1
  · rw [if_pos hp]
    obtain ⟨hT,ht,hturn⟩ := turn_info (take_tiny hs n (p/2)) (take_bound _ _ _) hθ
    have hT' : AtMost (y <<< (width*n*(p/2))) maxTurn := by
      rw [mul_assoc width]; exact hT.shl _
    rw [readF,cell_pair hB hT' (by decide),Nat.cast_add,at_block ht _ _ hi']
    change readF (plane n m s r (p/2)) _ + _ = _
    rw [he _ hj _ hi']
    by_cases hjp : j=p/2
    · subst j
      rw [if_pos rfl,if_pos ⟨hp,rfl⟩]
      change _ + readF (turn _ _) _ = _
      rw [hturn,vec_shift hi,vec_slot hi];rfl
    · rw [if_neg hjp,if_neg (by simp [hjp]),Nat.cast_zero];rfl
  · rw [if_neg hp,if_neg (by simp [hp]),add_zero];exact he _ hj _ hi'

end JSP773.Kry
end

/- KryCols -/
section
namespace JSP773.Kry
open JSP773.Comp Finset

abbrev Col := ℕ × ℕ × ℕ

def slab (v : Power) : List Col := (List.range v.n).map (fun i => (v.r,v.a+2*i,v.b))
def powers (ls : List Power) : List Col := ls.flatMap slab
def more (p : Col) : Col := (p.1,p.2.1+2,p.2.2)

lemma len_slab (v : Power) : (slab v).length = v.n := by simp [slab]
lemma len_powers (ls : List Power) : (powers ls).length = (ls.map Power.n).sum := by
  simp [powers,List.length_flatMap,len_slab]

lemma powers_cons (v : Power) (ls : List Power) : powers (v::ls) = slab v ++ powers ls := by
  simp [powers]
lemma len_cons (v : Power) (ls : List Power) :
    (powers (v::ls)).length = v.n + (powers ls).length := by
  rw [powers_cons,List.length_append,len_slab]

variable {ls : List Power} {v : Power} {i n h : ℕ}

lemma get_first (hi : i<v.n) (ls : List Power) :
    (powers (v::ls)).getD i (0,0,0) = (v.r,v.a+2*i,v.b) := by
  have hs : i < (slab v).length := by rwa [len_slab]
  rw [powers_cons,List.getD_append _ _ _ _ hs,List.getD_eq_getElem _ _ hs]
  simp [slab]

lemma get_rest (hi : v.n ≤ i) (ls : List Power) :
    (powers (v::ls)).getD i (0,0,0) = (powers ls).getD (i-v.n) (0,0,0) := by
  rw [powers_cons,List.getD_append_right _ _ _ _ (by rwa [len_slab]),len_slab]

def Ends (ls : List Power) := borders (powers ls).length ls

lemma ends_cells (h : ∀ v∈ls, 0<v.n) (i : ℕ) :
    cell (Ends ls) i ≤ 1 ∧ ((powers ls).length ≤ i → cell (Ends ls) i = 0) := by
  induction ls generalizing i with
  | nil => simp [Ends,powers,borders,cell]
  | cons v ls ih =>
    obtain ⟨hv,hvs⟩ := List.forall_mem_cons.mp h
    specialize ih hvs
    have he : Ends (v::ls) = baseN^(powers ls).length + Ends ls := by
      rw [Ends,borders,len_cons,Nat.add_sub_cancel_left,Nat.shiftLeft_eq,one_mul,←base_exp];rfl
    rw [he,add_comm,show baseN ^ (powers ls).length = 1 <<< (width*(powers ls).length) by
      rw [Nat.shiftLeft_eq,one_mul,base_exp]]
    have hb : Ends ls < baseN^(powers ls).length := by
      apply empty_bound;intro j hj
      exact (ih j).2 hj
    rw [join_cell hb,len_cons]
    split
    · exact ⟨(ih i).1,by omega⟩
    · by_cases hs : i = (powers ls).length
      · rw [hs,Nat.sub_self,cell_zero,Nat.mod_eq_of_lt (by decide)]
        exact ⟨le_rfl,by omega⟩
      · rw [cell_tail (n:=1) (x:=1) (by decide) _ (by omega)]
        simp

lemma ends_cons (h : ∀ v∈ls, 0<v.n) (i : ℕ) (v : Power) :
    cell (Ends (v::ls)) i = (if i=(powers ls).length then 1 else 0) + cell (Ends ls) i := by
  have he : Ends (v::ls) = baseN^(powers ls).length + Ends ls := by
    rw [Ends,borders,len_cons,Nat.add_sub_cancel_left,Nat.shiftLeft_eq,one_mul,←base_exp];rfl
  rw [he,cell_add,cell_single]
  intro j
  have := (ends_cells h j).1
  have : 2 < baseN := by decide
  rw [cell_single];split <;> omega

lemma ongoing (h : ∀ v∈ls, 0<v.n) (hi : i < (powers ls).length)
    (he : cell (Ends ls) ((powers ls).length-1-i) ≠ 1) :
    i+1 < (powers ls).length ∧
      (powers ls).getD (i+1) (0,0,0) = more ((powers ls).getD i (0,0,0)) := by
  induction ls generalizing i with
  | nil => simp [powers] at hi
  | cons v ls ih =>
    obtain ⟨hv,hvs⟩ := List.forall_mem_cons.mp h
    rw [len_cons] at hi ⊢
    rw [ends_cons hvs,len_cons] at he
    by_cases hi' : i<v.n
    · have hu : i+1 < v.n := by
        by_contra h₀
        rw [if_pos (by omega),(ends_cells hvs _).2 (by omega),add_zero] at he
        contradiction
      rw [get_first hu,get_first hi',more,Nat.mul_add]
      simp [Nat.add_assoc,show i+1<v.n+(powers ls).length by omega]
    · rw [if_neg (by omega),zero_add,show v.n+(powers ls).length-1-i =
          (powers ls).length-1-(i-v.n) by omega] at he
      obtain ⟨hlt,hh⟩ := ih hvs (by omega) he
      rw [get_rest (v:=v) (i:=i+1) (by omega),get_rest (v:=v) (i:=i) (by omega),
        show i+1-v.n=i-v.n+1 by omega]
      exact ⟨by omega,hh⟩

end JSP773.Kry
end

/- KryRow -/
section
namespace JSP773.Kry
open JSP773.Comp Finset

open JSP773.DCheck

def xe (R : Rec) (D : Desc) : F := 2*(D.2.2.2.1:F) - ↑(R.k-1)
def ye (R : Rec) (D : Desc) : F := 2*(D.2.2.2.2:F) - ↑(R.l-1)

def wt (R : Rec) (D : Desc) (p : Col) : F :=
  ((-1)^D.2.2.2.1 * ((R.k-1).choose D.2.2.2.1 : F))^p.1 *
    (((-1)^D.2.2.2.2 * ((R.l-1).choose D.2.2.2.2 : F))^(R.w-p.1) *
      ev (ye R D) p.2.2 D.2.1) * (kZ R.w D.2.2.1 p.1 : F)

def elt (R : Rec) (D : Desc) (p : Col) : F := wt R D p * ev (xe R D) p.2.1 D.1

lemma elt_eq (R : Rec) (D : Desc) (p : Col) : elt R D p = (entZ R D p : F) := by
  simp only [elt,wt,xe,ye,ev,entZ]
  push_cast
  ring

def weight (R : Rec) (d : Desc) (v : Power) : ℕ :=
  qw (R.k-1) d.2.2.2.1 ^ v.r *
    layerW (R.l-1) R.w d.2.1 d.2.2.2.2 d.2.2.1 v.b v.r % prime

variable {R : Rec} {D : Desc} {ls : List Power} {v : Power} {x y i n h : ℕ}

lemma weight_cast (hk : R.k-1 ≤ prime) (hl : R.l-1 ≤ prime) (D : Desc) (v : Power) (a : ℕ) :
    (weight R D v : F) = wt R D (v.r,a,v.b) := by
  simp only [weight,layerW,wt,ye,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,qw_cast,
    col_cast,slot_cast,xval_cast hl]
  ring

lemma cut_scale (hx : Tiny x) (hy : y ≤ prime) (n : ℕ) :
    y * (x &&& bmask n) < baseN^n ∧
    ∀ i<n, readF (y * (x &&& bmask n)) i = (y:F) * readF x i := by
  rw [bmask,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,←base_exp]
  have he : x % baseN^n < baseN^n := Nat.mod_lt _ (pow_pos base_pos _)
  have ht : Tiny (x % baseN^n) := by
    intro i
    by_cases hi : i<n
    · rw [cell_mod _ _ _ hi];exact hx _
    · rw [cell_tail he _ (by omega)];omega
  constructor
  · apply empty_bound
    intro j hj
    rw [cell_times hy ht.bnd (by decide),cell_tail he _ hj,mul_zero]
  · intro i hi
    rw [readF,cell_times hy ht.bnd (by decide),cell_mod _ _ _ hi,Nat.cast_mul];rfl

lemma row_cons (R : Rec) (D : Desc) (v : Power) (ls : List Power) (h : ℕ) :
    qrow R h (v::ls) D =
      weight R D v * (qgeo (xval (R.k-1) D.2.2.2.1) v.a h D.1 &&& bmask v.n) +
        (qrow R h ls D <<< (width*v.n)) := by
  obtain ⟨i,j,κ,t,s⟩ := D
  cases v
  rw [qrow,rowAux,qrow];rfl

lemma row_eval (hk : R.k-1 ≤ prime) (hl : R.l-1 ≤ prime) (hd : D.1 < 4096)
    (hs : ∀ v∈ls, v.n ≤ 2^h) (hi : i < (powers ls).length) :
    readF (qrow R h ls D) i = elt R D ((powers ls).getD i (0,0,0)) := by
  induction ls generalizing i with
  | nil => simp [powers] at hi
  | cons v ls ih =>
    obtain ⟨hv,hvs⟩ := List.forall_mem_cons.mp hs
    rw [len_cons] at hi
    have ht := qgeo_seq (xval (R.k-1) D.2.2.2.1) v.a h D.1 hd (Nat.mod_lt _ prime_pos).le
    have hw : weight R D v ≤ prime := (Nat.mod_lt _ prime_pos).le
    obtain ⟨hb,he⟩ := cut_scale ht.tiny hw v.n
    rw [row_cons,readF,join_cell hb]
    split
    · next hi' =>
      rw [get_first hi',elt]
      exact (he i hi').trans (congrArg₂ (· * ·) (weight_cast hk hl _ _ _)
        (by rw [ht.elem _ (hi'.trans_le hv),xval_cast hk];rfl))
    · next hi' =>
      rw [get_rest (v:=v) (i:=i) (by omega)]
      exact ih hvs (by omega)

def act (R : Rec) (ls : List Power) (D : Desc) (f : ℕ → F) : F :=
  ∑ i ∈ range (powers ls).length, elt R D ((powers ls).getD i (0,0,0)) * f i

lemma dot_eq (hk : R.k-1 ≤ prime) (hl : R.l-1 ≤ prime) (hd : D.1 < 4096)
    (hs : ∀ v∈ls, v.n ≤ 2^h) (s j : ℕ) :
    dotF (powers ls).length s (norm (powers ls).length (qrow R h ls D)) j =
      act R ls D (vec (powers ls).length s j) := by
  apply sum_congr rfl
  intro i hi
  rw [read_norm (mem_range.mp hi),row_eval hk hl hd hs (mem_range.mp hi)];rfl

end JSP773.Kry
end

/- KryMove -/
section
namespace JSP773.Kry
open JSP773.Comp Finset

variable {R : Rec} {D : Desc} {ls : List Power} {f g : ℕ → F} {s j : ℕ}

lemma act_same (he : ∀ i < (powers ls).length, f i = g i) (R : Rec) (D : Desc) :
    act R ls D f = act R ls D g :=
  sum_congr rfl fun i hi => congrArg (_ * ·) (he i (mem_range.mp hi))

lemma act_sub (R : Rec) (ls : List Power) (D : Desc) (f g : ℕ → F) :
    act R ls D (fun i => f i - g i) = act R ls D f - act R ls D g := by
  simp only [act,mul_sub,sum_sub_distrib]

lemma act_add (R : Rec) (ls : List Power) (D : Desc) (f g : ℕ → F) :
    act R ls D (fun i => f i + g i) = act R ls D f + act R ls D g := by
  simp only [act,mul_add,sum_add_distrib]

lemma act_scale (R : Rec) (ls : List Power) (D : Desc) (a : F) (f : ℕ → F) :
    act R ls D (fun i => a * f i) = a * act R ls D f := by
  simp only [act,mul_sum]
  apply sum_congr rfl;intros;ring

lemma act_zero (R : Rec) (ls : List Power) (D : Desc) :
    act R ls D (fun _ => 0) = 0 := by simp [act]

def Interior (ls : List Power) (f : ℕ → F) : Prop :=
  ∀ i < (powers ls).length, f i ≠ 0 →
    i+1 < (powers ls).length ∧ (powers ls).getD (i+1) (0,0,0) = more ((powers ls).getD i (0,0,0))

lemma legal_interior (hs : ∀ v∈ls, 0<v.n)
    (hl : legalTurn (takeSlot (powers ls).length s j) (Ends ls) = true) :
    Interior ls (vec (powers ls).length s j) := by
  intro i hi hne
  apply ongoing hs hi
  intro he
  exact hne ((vec_slot hi s j).symm.trans (legal_at (fun t => (ends_cells hs t).1) hl he))

lemma act_shift (hf : Interior ls f) (R : Rec) (D : Desc) :
    act R ls D (liftX f) =
      ∑ i ∈ range (powers ls).length, elt R D (more ((powers ls).getD i (0,0,0))) * f i := by
  let N := (powers ls).length
  let q := fun i => elt R D ((powers ls).getD i (0,0,0)) * liftX f i
  have htail : liftX f N = 0 := by
    unfold liftX;split
    · rfl
    · next hn =>
      by_contra hh
      have : N-1+1 < N := (hf (N-1) (by change N-1<N;omega) hh).1
      omega
  have he : act R ls D (liftX f) = ∑ i ∈ range (N+1), q i := by
    rw [sum_range_succ,show q N=0 by simp [q,htail],add_zero];rfl
  rw [he,sum_range_succ',show q 0=0 by simp [q,liftX],add_zero]
  apply sum_congr rfl
  intro i hi
  simp only [q,liftX,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
  by_cases hz : f i = 0
  · rw [hz,mul_zero,mul_zero]
  · rw [(hf i (mem_range.mp hi) hz).2]

lemma ev_step₁ (z : F) (a : ℕ) :
    ev z (a+2) 1 = z^2 * ev z a 1 + 2*z * ev z a 0 := by
  simp only [show a+2=a+1+1 by omega,ev_succ z (a+1),ev_succ z a,one_ne_zero,if_false,if_true, Nat.sub_self];ring

lemma ev_step₂ (z : F) (a i : ℕ) :
    ev z (a+2) (i+2) = z^2 * ev z a (i+2) + 2*z * ev z a (i+1) + ev z a i := by
  rw [ev_succ z (a+1)];simp only [ev_succ z a,Nat.succ_ne_zero,if_false,show i+2-1=i+1 by omega,Nat.add_sub_cancel];ring

def DescAt (i : ℕ) (D : Desc) : Desc := (i,D.2)

lemma act_shift₀ (hf : Interior ls f) (R : Rec) (D : Desc) :
    act R ls (DescAt 0 D) (liftX f) = xe R D ^ 2 * act R ls (DescAt 0 D) f := by
  rw [act_shift hf,act,mul_sum]
  apply sum_congr rfl
  intro i hi
  simp only [elt,more,DescAt,ev_zero,pow_add]
  simp only [wt,xe,ye];ring

lemma act_shift₁ (hf : Interior ls f) (R : Rec) (D : Desc) :
    act R ls (DescAt 1 D) (liftX f) =
      xe R D ^ 2 * act R ls (DescAt 1 D) f + 2 * xe R D * act R ls (DescAt 0 D) f := by
  rw [act_shift hf,act,act,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  simp only [elt,more,DescAt,ev_step₁,wt,xe,ye];ring

lemma act_shift₂ (hf : Interior ls f) (R : Rec) (D : Desc) (i : ℕ) :
    act R ls (DescAt (i+2) D) (liftX f) =
      xe R D ^ 2 * act R ls (DescAt (i+2) D) f + 2 * xe R D * act R ls (DescAt (i+1) D) f +
        act R ls (DescAt i D) f := by
  rw [act_shift hf,act,act,act,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  simp only [elt,more,DescAt,ev_step₂,wt,xe,ye];ring

end JSP773.Kry
end

/- KryOrder -/
section
namespace JSP773.Kry
open JSP773.Comp Finset

open JSP773.DCheck
variable {R : Rec} {i i' j t s : ℕ} {κ : Kind} {D : Desc}

def raws (R : Rec) (i j : ℕ) :=
  (coprimePairs R.w).flatMap fun pr =>
    (List.range (R.w - (R.x + i) * pr.1 - (R.y + j) * pr.2)).map fun hh => Kind.cons pr.1 pr.2 hh

lemma raw_mono (R : Rec) (j : ℕ) (hi : i' ≤ i) : (raws R i j).Sublist (raws R i' j) := by
  unfold raws
  induction coprimePairs R.w with
  | nil => simp
  | cons pr tail ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    apply List.Sublist.append _ ih
    apply List.Sublist.map
    apply List.range_sublist.mpr
    have := Nat.mul_le_mul_right pr.1 (Nat.add_le_add_left hi R.x)
    omega

lemma cons_mono (hi : i' ≤ i) (hk : κ ∈ consRows R.w R.x R.y i j) :
    κ ∈ consRows R.w R.x R.y i' j ∨
      ∀ r≤R.w, Kind.cap r ∈ consRows R.w R.x R.y i' j := by
  have hm := raw_mono R j hi
  by_cases hh : R.w < (raws R i' j).length
  · right
    intro r hr
    unfold raws at hh
    rw [consRows,if_pos hh,List.mem_map]
    exact ⟨r,List.mem_range.mpr (by omega),rfl⟩
  · left
    have hh' := not_lt.mpr (hm.length_le.trans (not_lt.mp hh))
    unfold raws at hh hh'
    rw [consRows,if_neg hh'] at hk
    rw [consRows,if_neg hh]
    exact hm.subset hk

lemma parts (hd : (i,j,κ,t,s) ∈ descs R) :
    i+j<R.w-R.x-R.y ∧ κ ∈ consRows R.w R.x R.y i j ∧
    t < (R.k-1+2-(R.u+i) % 2)/2 ∧ s < (R.l-1+2-(R.v+j) % 2)/2 := by
  simp only [descs,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq] at hd
  obtain ⟨_,_,_,_,_,_,t',ht,s',hs,rfl,rfl,rfl,rfl,rfl⟩ := hd
  exact ⟨by omega,by assumption,ht,hs⟩

lemma desc_small (hw : R.w ≤ 4096) (hd : D∈descs R) : D.1<4096 := by
  obtain ⟨i,j,κ,t,s⟩ := D
  have := (parts hd).1
  dsimp only;omega

def sameIdx (R : Rec) (i : ℕ) : List Desc :=
  (List.range (R.w-R.x-R.y-i)).flatMap fun j =>
    (consRows R.w R.x R.y i j).flatMap fun κ =>
      (List.range ((R.k-1+2-(R.u+i) % 2)/2)).flatMap fun t =>
        (List.range ((R.l-1+2-(R.v+j) % 2)/2)).map fun s => (i,j,κ,t,s)

lemma sameIdx_fst (hd : D ∈ sameIdx R i) : D.1=i := by
  simp only [sameIdx,List.mem_flatMap,List.mem_map] at hd
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := hd;rfl

lemma desc_sort (R : Rec) : (descs R).Pairwise (fun D E => D.1 ≤ E.1) := by
  change ((List.range (R.w-R.x-R.y)).flatMap (sameIdx R)).Pairwise _
  rw [List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_iff_getElem]
    intro _ _ ha hb _
    exact le_of_eq ((sameIdx_fst (List.getElem_mem ha)).trans (sameIdx_fst (List.getElem_mem hb)).symm)
  · apply List.pairwise_le_range.imp
    intro i j hij d hd e he
    exact (sameIdx_fst hd).le.trans (hij.trans (sameIdx_fst he).ge)

lemma earlier {P T : List Desc} {D E : Desc} (h : P++D::T=descs R) (he : E∈descs R)
    (hlt : E.1<D.1) : E∈P := by
  have hr := desc_sort R
  rw [←h,List.pairwise_append,List.pairwise_cons] at hr
  rw [←h,List.mem_append,List.mem_cons] at he
  rcases he with he | rfl | ht
  · exact he
  · exact False.elim (lt_irrefl _ hlt)
  · exact False.elim (hlt.not_ge (hr.2.1.1 _ ht))

lemma past_le {P T : List Desc} {D E : Desc} (h : P++D::T=descs R)
    (he : E ∈ P ++ [D]) : E.1≤D.1 := by
  have hr := desc_sort R
  rw [←h,List.pairwise_append] at hr
  rw [List.mem_append,List.mem_singleton] at he
  rcases he with he | rfl
  · exact hr.2.2 _ he _ (List.mem_cons_self)
  · exact le_rfl

end JSP773.Kry
end

/- KryCap -/
section
namespace JSP773.Kry
open JSP773.Comp Finset

open JSP773.DCheck
variable {R : Rec} {ls : List Power} {f : ℕ → F} {κ : Kind}
variable {i u j t s : ℕ} {D : Desc}

lemma elt_cap (R : Rec) (κ : Kind) (p : Col) (hp : p.1 ≤ R.w) (i j t s : ℕ) :
    elt R (i,j,κ,t,s) p = ∑ r ∈ range (R.w+1),
      (kZ R.w κ r:F) * elt R (i,j,.cap r,t,s) p := by
  rw [sum_eq_single p.1]
  · simp only [elt,wt,xe,ye,kZ,if_true,Int.cast_one]
    ring
  · intro r _ hr
    simp [elt,wt,kZ,hr.symm]
  · exact fun he => False.elim (he (mem_range.mpr (by omega)))

lemma span_cap (hp : ∀ p∈powers ls, p.1 ≤ R.w)
    (hc : ∀ r≤R.w, act R ls (i,j,.cap r,t,s) f = 0) (κ : Kind) :
    act R ls (i,j,κ,t,s) f = 0 := by
  have he : act R ls (i,j,κ,t,s) f = ∑ r ∈ range (R.w+1),
      (kZ R.w κ r:F) * act R ls (i,j,.cap r,t,s) f := by
    simp only [act,mul_sum]
    rw [sum_comm (s:=range (R.w+1))]
    apply sum_congr rfl
    intro a ha
    have hh : (powers ls).getD a (0,0,0) ∈ powers ls := by
      rw [List.getD_eq_getElem _ _ (mem_range.mp ha)]
      exact List.getElem_mem _
    rw [elt_cap R κ _ (hp _ hh),sum_mul]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [he]
  apply sum_eq_zero
  intro r hr
  rw [hc r (Nat.le_of_lt_succ (mem_range.mp hr)),mul_zero]

def Prev (R : Rec) (ls : List Power) (D : Desc) (f : ℕ → F) :=
  ∀ E ∈ descs R, E.1 < D.1 → act R ls E f = 0

lemma lower_zero (hp : ∀ p∈powers ls, p.1 ≤ R.w) (hd : (i,j,κ,t,s) ∈ descs R)
    (hv : Prev R ls (i,j,κ,t,s) f) (hu : u < i)
    (ht : t < (R.k-1+2-(R.u+u) % 2)/2) : act R ls (u,j,κ,t,s) f = 0 := by
  obtain ⟨hij,hκ,_,hs⟩ := parts hd
  rcases cons_mono hu.le hκ with h | h
  · exact hv _ (mem_descs (by omega) h ht hs) hu
  · apply span_cap hp _ κ
    exact fun r hr => hv _ (mem_descs (by omega) (h r hr) ht hs) hu

lemma lower_weighted (hp : ∀ p∈powers ls, p.1 ≤ R.w) (hd : (i,j,κ,t,s) ∈ descs R)
    (hv : Prev R ls (i,j,κ,t,s) f) (hu : u < i) :
    2 * xe R (i,j,κ,t,s) * act R ls (u,j,κ,t,s) f = 0 := by
  by_cases ht : t < (R.k-1+2-(R.u+u) % 2)/2
  · rw [lower_zero hp hd hv hu ht,mul_zero]
  · have h := (parts hd).2.2.1
    have hh : R.k-1=2*t := by omega
    simp [xe,hh]

lemma act_reuse (hp : ∀ p∈powers ls, p.1 ≤ R.w) (hd : D ∈ descs R)
    (hv : Prev R ls D f) (hf : Interior ls f) :
    act R ls D (liftX f) = xe R D ^ 2 * act R ls D f := by
  obtain ⟨i,j,κ,t,s⟩ := D
  match i with
  | 0 => exact act_shift₀ hf R (0,j,κ,t,s)
  | 1 =>
    have he := act_shift₁ hf R (1,j,κ,t,s)
    simp only [DescAt] at he
    rw [lower_weighted hp hd hv (by decide : 0<1),add_zero] at he
    exact he
  | i+2 =>
    have he := act_shift₂ hf R (i+2,j,κ,t,s) i
    have hh := (parts hd).2.2.1
    simp only [DescAt] at he
    rw [lower_weighted hp hd hv (by omega : i+1 < i+2),add_zero,
      lower_zero hp hd hv (by omega : i < i+2) (by omega),add_zero] at he
    exact he

end JSP773.Kry
end

/- KryKill -/
section
namespace JSP773.Kry
open JSP773.Comp Finset

variable {R : Rec} {ls : List Power} {f g : ℕ → F} {D E : Desc}
variable {P T : List Desc} {s j h m r p θ : ℕ}

def Supply (R : Rec) (ls : List Power) (P : List Desc) : Prop :=
  ∀ b : ℕ → F, ∃ f : ℕ → F, ∀ i < P.length, act R ls (P.getD i dD) f = b i

lemma supply_nil (R : Rec) (ls : List Power) : Supply R ls [] := by
  intro b
  exact ⟨fun _ => 0,by simp⟩

lemma supply_next (hp : Supply R ls P) (hf : ∀ E∈P, act R ls E f = 0)
    (hn : act R ls D f ≠ 0) : Supply R ls (P++[D]) := by
  intro b
  obtain ⟨g,hg⟩ := hp b
  let c := (b P.length - act R ls D g)/act R ls D f
  refine ⟨fun i => g i + c * f i,fun i hi => ?_⟩
  rw [act_add,act_scale]
  rw [List.length_append,List.length_singleton] at hi
  by_cases h : i<P.length
  · have he : P.getD i dD ∈ P := by
      rw [List.getD_eq_getElem _ _ h]
      exact List.getElem_mem _
    rw [List.getD_append _ _ _ _ h,hg _ h,hf _ he,mul_zero,add_zero]
  · rw [show i=P.length by omega,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self,
      show [D].getD 0 dD = D by rfl]
    unfold c
    rw [div_mul_cancel₀ _ hn];ring

def Quiet (R : Rec) (ls : List Power) (P : List Desc) (s : ℕ) :=
  ∀ j < ls.length, ∀ E∈P, act R ls E (vec (powers ls).length s j) = 0

lemma killed (hpre : P++D::T=descs R) (hp : ∀ p∈powers ls, p.1 ≤ R.w)
    (hf : ∀ E∈P, act R ls E f = 0) (hg : ∀ E∈P, act R ls E g = 0)
    (he : E ∈ P++[D]) (a : Prop) [Decidable a] (hi : a → Interior ls g) :
    act R ls E (fun i => act R ls D g * f i - act R ls D f * g i +
      if a then liftX g i - (xe R D)^2 * g i else 0) = 0 := by
  have he' : E∈descs R := by
    rw [←hpre,List.mem_append,List.mem_cons]
    rw [List.mem_append,List.mem_singleton] at he
    exact he.imp_right Or.inl
  have h0 : Prev R ls E g := fun u hu hu' =>
    hg _ (earlier hpre hu (hu'.trans_le (past_le hpre he)))
  rw [act_add,act_sub,act_scale,act_scale]
  have ha : act R ls D g * act R ls E f - act R ls D f * act R ls E g = 0 := by
    rw [List.mem_append,List.mem_singleton] at he
    rcases he with he|rfl
    · rw [hf _ he,hg _ he,mul_zero,mul_zero,sub_zero]
    · ring
  rw [ha,zero_add]
  by_cases ht : a
  · simp only [if_pos ht]
    rw [act_sub,act_scale,act_reuse hp he' h0 (hi ht)]
    rw [List.mem_append,List.mem_singleton] at he
    rcases he with he|rfl
    · rw [hg _ he,mul_zero,mul_zero,sub_zero]
    · rw [sub_self]
  · simp only [if_neg ht,act_zero]

structure Fit (R : Rec) (ls : List Power) (h : ℕ) : Prop where
  hk : R.k-1 ≤ prime
  hl : R.l-1 ≤ prime
  hw : R.w ≤ 4096
  h₀ : 0 < (powers ls).length
  hn : (powers ls).length ≤ 4096
  hs : ∀ v∈ls, 0<v.n
  hh : ∀ v∈ls, v.n ≤ 2^h
  hp : ∀ p∈powers ls, p.1 ≤ R.w

def ray (R : Rec) (D : Desc) := xval (R.k-1) D.2.2.2.1 ^ 2 % prime
def lineN (R : Rec) (ls : List Power) (h : ℕ) (D : Desc) :=
    norm (powers ls).length (qrow R h ls D)

lemma ray_cast (hk : R.k-1 ≤ prime) (D : Desc) : (ray R D : F) = xe R D ^ 2 := by
  rw [ray,ZMod.natCast_mod,Nat.cast_pow,xval_cast hk];rfl

lemma kill_next (hpre : P++D::T=descs R) (hc : Fit R ls h)
    (hm : Frame (powers ls).length ls.length m) (hs : Tiny s)
    (hq : Quiet R ls P s) (ha : Supply R ls P)
    (hu : (update (powers ls).length ls.length m (Ends ls) s
      (lineN R ls h D) p (ray R D)).2 = true) :
    Supply R ls (P++[D]) ∧ Quiet R ls (P++[D]) (update (powers ls).length ls.length m
      (Ends ls) s (lineN R ls h D) p (ray R D)).1 := by
  have hd : D∈descs R := by rw [←hpre];simp
  have he (j : ℕ) := dot_eq hc.hk hc.hl (desc_small hc.hw hd) hc.hh s j
  have ht : Tiny (lineN R ls h D) := norm_tiny _ _
  have hl : lineN R ls h D < baseN^(powers ls).length := norm_bound _ _
  obtain ⟨hk,hne,hleg⟩ := update_ok hm hc.h₀ hc.hn hs ht hl hu
  refine ⟨supply_next ha (hq _ hk) ?_,?_⟩
  · rw [←he]
    exact hne
  intro j hj E hE
  refine Eq.trans (act_same ?_ R E) (killed hpre hc.hp (hq _ hj) (hq _ hk) hE
    (p % 2=1 ∧ j=p/2) (fun z => legal_interior hc.hs (hleg z.1)))
  intro i hi
  rw [update_vec hm hc.h₀ hc.hn hs ht hl hk (show ray R D ≤ prime from (Nat.mod_lt _ prime_pos).le) hj hi,ray_cast hc.hk,
    ←he,←he]
  by_cases hje : p % 2=1 ∧ j=p/2
  · rw [if_pos hje,if_pos hje,hje.2];rfl
  · rw [if_neg hje,if_neg hje];rfl

end JSP773.Kry
end

/- KryFull -/
section
namespace JSP773.Kry
open JSP773.Comp Finset

variable {R : Rec} {ls : List Power} {h m s p : ℕ} {P T : List Desc}

lemma run_sound (hpre : P++T=descs R) (hc : Fit R ls h)
    (hm : Frame (powers ls).length ls.length m) (hs : Tiny s)
    (hq : Quiet R ls P s) (ha : Supply R ls P)
    (hu : quickFrom R ls (powers ls).length ls.length m (Ends ls) h T s p = true) :
    Supply R ls (descs R) := by
  induction T generalizing P s p with
  | nil => rw [←hpre,List.append_nil];exact ha
  | cons D T ih =>
    rw [quickFrom] at hu
    obtain ⟨hstep,ht⟩ := Bool.and_eq_true_iff.mp hu
    obtain ⟨ha',hq'⟩ := kill_next (p:=p % 128) hpre hc hm hs hq ha hstep
    exact ih (P:=P++[D]) (by simpa using hpre) (update_tiny _ _ _ _ _ _ _ _) hq' ha' ht

theorem quick_sound (hc : Fit R ls h) (hu : quickAll R ls h p = true) :
    Supply R ls (descs R) := by
  simp only [quickAll,←len_powers] at hu
  exact run_sound (P:=[]) rfl hc (frame_valid hc.h₀ _) (norm_tiny _ _)
    (by intro j hj D hd;contradiction) (supply_nil _ _) hu

open JSP773.DCheck JSP773.DSec1
variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

theorem solve (hu : Supply R ls (descs R)) (b : ℕ → 𝕜) :
    ∃ x : ℕ → 𝕜, ∀ idx < (descs R).length,
      ∑ k ∈ range (powers ls).length,
        ((entZ R ((descs R).getD idx dD) ((powers ls).getD k (0,0,0)) : ℤ) : 𝕜) * x k = b idx := by
  set r := (descs R).length
  set c := (powers ls).length
  have hb (j : Fin r) := hu (fun i => if i=j.val then 1 else 0)
  choose sol hsol using hb
  let M : Matrix (Fin r) (Fin c) ℤ := fun i k => entZ R ((descs R).getD i dD) ((powers ls).getD k (0,0,0))
  let N : Matrix (Fin c) (Fin r) ℤ := fun k j => ((sol j k).val : ℤ)
  have hMN : ∀ i j, (((M * N) i j : ℤ) : F) = (1 : Matrix (Fin r) (Fin r) F) i j := by
    intro i j
    have e := hsol j i i.2
    simp only [act,elt_eq] at e
    rw [Matrix.mul_apply,Int.cast_sum]
    rw [← Fin.sum_univ_eq_sum_range
      (fun k => ((entZ R ((descs R).getD i dD) ((powers ls).getD k (0,0,0)) : ℤ) : F) *
        sol j k) c] at e
    simp only [M,N,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
    rw [e,Matrix.one_apply]
    by_cases hij : i = j
    · subst j;simp
    · rw [if_neg (fun h => hij (Fin.ext h)),if_neg hij]
  obtain ⟨x, hx⟩ := exists_mulVec_eq (𝕜 := 𝕜) (by decide : 2 ≤ prime) M N hMN (fun i => b i)
  refine ⟨fun k => if hk : k < c then x ⟨k, hk⟩ else 0, fun idx hidx => ?_⟩
  have := congrFun hx ⟨idx, hidx⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M] at this
  rw [← this, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Fin.is_lt, dite_true, Fin.eta]; rfl

theorem build_rows (h : Supply R ls (descs R)) (spec : ℕ × ℕ × ℕ) :
    ∃ x : ℕ → 𝕜, ∀ i j, i + j < R.w - R.x - R.y →
      ∀ t ≤ R.k - 1, t < (R.k - 1 + 2 - (R.u + i) % 2) / 2 →
      ∀ s ≤ R.l - 1, s < (R.l - 1 + 2 - (R.v + j) % 2) / 2 →
        rowsOK (tabCols spec (powers ls)) (tabC spec (powers ls) x) R.w R.x R.y
          (Wg (R.k - 1) t) (pg (R.k - 1) t) (Wg (R.l - 1) s) (pg (R.l - 1) s) i j := by
  obtain ⟨x, hx⟩ := solve (𝕜 := 𝕜) h
    (fun idx => -((entZ R ((descs R).getD idx dD) spec : ℤ) : 𝕜))
  refine ⟨x, ?_⟩
  have hD : ∀ D ∈ descs R, ∑ p ∈ tabCols spec (powers ls), tabC spec (powers ls) x p *
      entryG (Wg (R.k - 1) D.2.2.2.1) (pg (R.k - 1) D.2.2.2.1) (Wg (R.l - 1) D.2.2.2.2)
        (pg (R.l - 1) D.2.2.2.2) R.w D.1 D.2.1 (kK R.w D.2.2.1) p = 0 := by
    intro D hDm
    obtain ⟨hb1, hb2⟩ := descs_bounds hDm
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hDm
    have e := hx idx hidx
    rw [List.getD_eq_getElem _ _ hidx] at e
    rw [sum_tab, ← entZ_cast hb1 hb2]
    have : ∑ k ∈ range (powers ls).length, x k * entryG (Wg (R.k - 1) (descs R)[idx].2.2.2.1)
        (pg (R.k - 1) (descs R)[idx].2.2.2.1) (Wg (R.l - 1) (descs R)[idx].2.2.2.2)
        (pg (R.l - 1) (descs R)[idx].2.2.2.2) R.w (descs R)[idx].1 (descs R)[idx].2.1
        (kK R.w (descs R)[idx].2.2.1) ((powers ls).getD k (0, 0, 0)) =
        ∑ k ∈ range (powers ls).length,
          ((entZ R (descs R)[idx] ((powers ls).getD k (0, 0, 0)) : ℤ) : 𝕜) * x k := by
      refine sum_congr rfl fun k _ => ?_
      rw [entZ_cast hb1 hb2, mul_comm]
    rw [this, e]; ring
  intro i j hij t _ ht s _ hs
  rcases consRows_cases R.w R.x R.y i j with hc | hc
  · right
    intro r hr
    exact hD (i, j, Kind.cap r, t, s) (mem_descs hij (by rw [hc]; exact List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩) ht hs)
  · left
    intro e d he hd hew hdw hcop hh hhh
    refine hD (i, j, Kind.cons e d hh, t, s) (mem_descs hij ?_ ht hs)
    rw [hc, List.mem_flatMap]
    refine ⟨(e, d), ?_, List.mem_map.mpr ⟨hh, List.mem_range.mpr ?_, rfl⟩⟩
    · simp only [coprimePairs, List.mem_flatMap, List.mem_range, List.mem_filterMap]
      refine ⟨e, hew, d, hdw, ?_⟩
      rw [if_pos ⟨he, hd, hcop⟩]
    · rw [Nat.sub_sub]; exact hhh

end JSP773.Kry
end

/- DRecord -/
section
namespace JSP773.DCheck

open JSP773.Comp

open Finset Polynomial JSP773.DSec1

lemma endpoint_pos {Δ E m n Ln Ld Hn Hd : ℤ} (hLd : 0 < Ld) (hHd : 0 < Hd) (hm : 0 < m)
    (hα : n * Hd < Hn * m) (hβ : Ln * m ≤ n * Ld) (hlf : 0 ≤ Δ * Ld + E * Ln)
    (hrt : 0 ≤ Δ * Hd + E * Hn) (hsum : 0 < (Δ * Ld + E * Ln) * Hd + (Δ * Hd + E * Hn) * Ld)
    (hedge : Ln * m = n * Ld → 0 < Δ * Ld + E * Ln) : 0 < m * Δ + n * E := by
  have hD0 : 0 < Hn * Ld - Ln * Hd := by nlinarith
  have hid : (m * Δ + n * E) * (Hn * Ld - Ln * Hd) =
      (Δ * Ld + E * Ln) * (Hn * m - n * Hd) + (Δ * Hd + E * Hn) * (n * Ld - Ln * m) := by ring
  have hR : 0 < (Δ * Ld + E * Ln) * (Hn * m - n * Hd) + (Δ * Hd + E * Hn) * (n * Ld - Ln * m) := by
    rcases eq_or_lt_of_le hβ with hb | hb
    · have := hedge hb
      have h1 : 0 < (Δ * Ld + E * Ln) * (Hn * m - n * Hd) := mul_pos this (by linarith)
      have h2 : 0 ≤ (Δ * Hd + E * Hn) * (n * Ld - Ln * m) := mul_nonneg hrt (by linarith)
      linarith
    · have h1 : 0 ≤ (Δ * Ld + E * Ln) * (Hn * m - n * Hd) := mul_nonneg hlf (by linarith)
      have h2 : 0 ≤ (Δ * Hd + E * Hn) * (n * Ld - Ln * m) := mul_nonneg hrt (by linarith)
      rcases eq_or_lt_of_le hlf with h0 | h0
      · have hr0 : 0 < Δ * Hd + E * Hn := by
          rw [← h0] at hsum; nlinarith
        have := mul_pos hr0 (show 0 < n * Ld - Ln * m by linarith)
        linarith
      · have := mul_pos h0 (show 0 < Hn * m - n * Hd by linarith)
        linarith
  rw [← hid] at hR
  exact pos_of_mul_pos_left hR hD0.le

lemma mem_stepList {s x : ℕ} {hi : ℤ} (h : x ∈ stepList s hi) : ∃ t, x = s + 2 * t := by
  unfold stepList at h
  split_ifs at h
  · simp at h
  · obtain ⟨t, -, rfl⟩ := List.mem_map.mp h; exact ⟨t, rfl⟩

def dX (R : Rec) (p : ℕ × ℕ × ℕ) : ℤ := ((p.1 : ℤ) - R.x) * ((R.k : ℤ) - 1) - R.x - R.I - p.2.1
def dY (R : Rec) (p : ℕ × ℕ × ℕ) : ℤ :=
  ((R.w : ℤ) - p.1 - R.y) * ((R.l : ℤ) - 1) - R.y - R.J - p.2.2

lemma mem_cols {R : Rec} (hk : 1 ≤ R.k) (hl : 1 ≤ R.l) {p : ℕ × ℕ × ℕ} (hp : p ∈ cols R) :
    p.1 ≤ R.w ∧ (p.2.1 + (R.k - 1) * p.1) % 2 = R.u % 2 ∧
    (p.2.2 + (R.l - 1) * (R.w - p.1)) % 2 = R.v % 2 ∧
    0 ≤ dX R p * R.Ld + dY R p * R.Ln ∧ 0 ≤ dX R p * R.Hd + dY R p * R.Hn ∧
    0 < (dX R p * R.Ld + dY R p * R.Ln) * R.Hd + (dX R p * R.Hd + dY R p * R.Hn) * R.Ld ∧
    (R.op = false → 0 < dX R p * R.Ld + dY R p * R.Ln) := by
  simp only [cols, List.mem_flatMap, List.mem_range, List.mem_filterMap] at hp
  obtain ⟨d, hd, h, hh, g, hg, hif⟩ := hp
  split_ifs at hif with hc
  obtain rfl := Option.some_inj.mp hif
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  obtain ⟨t1, rfl⟩ := mem_stepList hg
  obtain ⟨t2, rfl⟩ := mem_stepList hh
  dsimp only at *
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have eA : ((R.k : ℤ) - 1) * d = (((R.k - 1) * d : ℕ) : ℤ) := by push_cast [Nat.cast_sub hk]; ring
    rw [eA]
    generalize (R.k - 1) * d = z; omega
  · have eB : ((R.l : ℤ) - 1) * ((R.w : ℤ) - d) = (((R.l - 1) * (R.w - d) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hl, Nat.cast_sub (show d ≤ R.w by omega)]; ring
    rw [eB]
    generalize (R.l - 1) * (R.w - d) = z; omega
  · simp only [dX, dY]
    refine ⟨by linarith, by linarith, by linarith, fun hop => ?_⟩
    rcases h4 with h4 | h4
    · rw [hop] at h4; exact absurd h4 (by decide)
    · exact h4

section field

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

theorem record_no_relation {R : Rec} {S : ℕ} {np qp : List ℕ} (hcert : CertOK R S np qp)
    (hk : 1 ≤ R.k) (hl : 1 ≤ R.l) (hK : R.k - 1 ≤ P) (hL : R.l - 1 ≤ P)
    (hx : 1 ≤ R.x) (hy : 1 ≤ R.y) (hxw : R.x ≤ R.w) (hyw : R.y ≤ R.w)
    (hLd : 0 < R.Ld) (hHd : 0 < R.Hd)
    {r a b : ℕ} (hr : r ≤ R.w) (hpa : (a + (R.k - 1) * r) % 2 = R.u % 2)
    (hpb : (b + (R.l - 1) * (R.w - r)) % 2 = R.v % 2)
    (hI : R.I = ((r : ℤ) - R.x) * ((R.k : ℤ) - 1) - R.x - a)
    (hJ : R.J = ((R.w : ℤ) - r - R.y) * ((R.l : ℤ) - 1) - R.y - b)
    (hs1 : 0 ≤ R.I * R.Ld + R.J * R.Ln) (hs2 : 0 ≤ R.I * R.Hd + R.J * R.Hn)
    (hs3 : 0 < (R.I * R.Ld + R.J * R.Ln) * R.Hd + (R.I * R.Hd + R.J * R.Hn) * R.Ld)
    (hs4 : R.op = false → 0 < R.I * R.Ld + R.J * R.Ln)
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (pg (R.k - 1)) f (R.k - 1 + 1) ∧ τ ∉ marksP (pg (R.l - 1)) g (R.l - 1 + 1)) ∨
      (τ ∈ marksP (pg (R.l - 1)) g (R.l - 1 + 1) ∧ τ ∉ marksP (pg (R.k - 1)) f (R.k - 1 + 1)) → τ = tstar)
    (hρL : (R.Ln : ℤ) * f.natDegree ≤ g.natDegree * R.Ld)
    (hρH : (g.natDegree : ℤ) * R.Hd < R.Hn * f.natDegree)
    (hedge : R.op = true → (R.Ln : ℤ) * f.natDegree ≠ g.natDegree * R.Ld) : False := by
  set m := f.natDegree
  set n := g.natDegree
  obtain ⟨xs, hxs⟩ := cert_rows (𝕜 := 𝕜) hcert hK hL (r, a, b)
  set Cols := tabCols (r, a, b) (cols R)
  set c := tabC (r, a, b) (cols R) xs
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
  have hcolpos : ∀ p ∈ cols R, 0 < (m : ℤ) * dX R p + n * dY R p := by
    intro p hp
    obtain ⟨-, -, -, h1, h2, h3, h4⟩ := mem_cols hk hl hp
    exact endpoint_pos (by exact_mod_cast hLd) (by exact_mod_cast hHd) hm hρH hρL h1 h2 h3
      (hedge' _ _ h4)
  have hnmem : (r, a, b) ∉ cols R := by
    intro hp
    obtain ⟨-, -, -, -, -, h3, -⟩ := mem_cols hk hl hp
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
  have hmemC : ∀ p ∈ Cols, p = (r, a, b) ∨ p ∈ cols R := by
    intro p hp
    rcases mem_insert.mp hp with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_toFinset.mp h)
  refine no_relation_peilin (K := R.k - 1) (L := R.l - 1) (u := R.u) (v := R.v)
    (A := Cols.sup (fun p => p.2.1) + 1) (B := Cols.sup (fun p => p.2.2) + 1) hf hg hx hy hxw hyw
    hlone ?_ ?_ ?_ ?_ ?_ hxs ?_ (p₀ := (r, a, b)) (mem_insert_self _ _) (by rw [hc0]; exact one_ne_zero) ?_
  · intro p hp
    rcases hmemC p hp with rfl | h
    · exact hr
    · exact (mem_cols hk hl h).1
  · intro p hp; exact Nat.lt_succ_of_le (le_sup (f := fun p => p.2.1) hp)
  · intro p hp; exact Nat.lt_succ_of_le (le_sup (f := fun p => p.2.2) hp)
  · intro p hp
    rcases hmemC p hp with rfl | h
    · exact hpa
    · exact (mem_cols hk hl h).2.1
  · intro p hp
    rcases hmemC p hp with rfl | h
    · exact hpb
    · exact (mem_cols hk hl h).2.2.1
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

end field

end JSP773.DCheck
end

/- KryFit -/
section
namespace JSP773.Kry
open JSP773.Comp Finset

open JSP773.DCheck

def layerOK (R : Rec) (h : ℕ) (v : Power) : Bool :=
  let p : Col := (v.r,v.a+2*(v.n-1),v.b)
  decide (0<v.n ∧ v.n ≤ 2^h ∧
    p.1 ≤ R.w ∧ (p.2.1 + (R.k - 1) * p.1) % 2 = R.u % 2 ∧
    (p.2.2 + (R.l - 1) * (R.w - p.1)) % 2 = R.v % 2 ∧
    0 ≤ dX R p * R.Ld + dY R p * R.Ln ∧ 0 ≤ dX R p * R.Hd + dY R p * R.Hn ∧
    0 < (dX R p * R.Ld + dY R p * R.Ln) * R.Hd + (dX R p * R.Hd + dY R p * R.Hn) * R.Ld ∧
    (R.op = false → 0 < dX R p * R.Ld + dY R p * R.Ln))

def columnOK (R : Rec) (p : Col) : Prop :=
    p.1 ≤ R.w ∧ (p.2.1 + (R.k - 1) * p.1) % 2 = R.u % 2 ∧
    (p.2.2 + (R.l - 1) * (R.w - p.1)) % 2 = R.v % 2 ∧
    0 ≤ dX R p * R.Ld + dY R p * R.Ln ∧ 0 ≤ dX R p * R.Hd + dY R p * R.Hn ∧
    0 < (dX R p * R.Ld + dY R p * R.Ln) * R.Hd + (dX R p * R.Hd + dY R p * R.Hn) * R.Ld ∧
    (R.op = false → 0 < dX R p * R.Ld + dY R p * R.Ln)

variable {R : Rec} {ls : List Power} {v : Power} {h piv : ℕ}

lemma layer_mono (hh : layerOK R h v = true) {p : Col} (hp : p ∈ slab v) :
    columnOK R p := by
  simp only [layerOK,decide_eq_true_eq] at hh
  obtain ⟨h₀,hv,hr,ha,hb,hl,hu,hs,he⟩ := hh
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hi' := List.mem_range.mp hi
  set p : Col := (v.r,v.a+2*i,v.b)
  set q : Col := (v.r,v.a+2*(v.n-1),v.b)
  have hd : dX R q ≤ dX R p := by simp only [dX,p,q];omega
  have hy : dY R q = dY R p := rfl
  have hl' : dX R q * R.Ld + dY R q * R.Ln ≤ dX R p * R.Ld + dY R p * R.Ln := add_le_add (mul_le_mul_of_nonneg_right hd (by positivity)) (le_of_eq (by rw [hy]))
  have hu' : dX R q * R.Hd + dY R q * R.Hn ≤ dX R p * R.Hd + dY R p * R.Hn := add_le_add (mul_le_mul_of_nonneg_right hd (by positivity)) (le_of_eq (by rw [hy]))
  refine ⟨hr,?_,hb,hl.trans hl',hu.trans hu',lt_of_lt_of_le hs ?_,
    fun z => (he z).trans_le hl'⟩
  · simp only [p] at *
    omega
  · exact add_le_add (mul_le_mul_of_nonneg_right hl' (by positivity))
      (mul_le_mul_of_nonneg_right hu' (by positivity))

lemma layer_all (ha : ls.all (layerOK R h) = true) (p : Col) (hp : p ∈ powers ls) :
    columnOK R p := by
  obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hp
  exact layer_mono (List.all_eq_true.mp ha _ hv) hp

def valid (R : Rec) (ls : List Power) (h piv : ℕ) : Bool :=
  let n := (ls.map Power.n).sum
  decide (R.k-1 ≤ prime ∧ R.l-1 ≤ prime ∧ R.w ≤ 4096 ∧ 0<n ∧ n ≤ 4096) &&
    ls.all (layerOK R h) && quickAll R ls h piv

theorem validated (hc : valid R ls h piv = true) :
    Supply R ls (descs R) ∧ ∀ p∈powers ls, columnOK R p := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,←len_powers] at hc
  obtain ⟨⟨⟨hk,hl,hw,h₀,hn⟩,ha⟩,hu⟩ := hc
  have hv (v) (hz : v ∈ ls) := List.all_eq_true.mp ha v hz
  simp only [layerOK,decide_eq_true_eq] at hv
  exact ⟨quick_sound ⟨hk,hl,hw,h₀,hn,fun v z => (hv v z).1,fun v z => (hv v z).2.1,
    fun p hp => (layer_all ha _ hp).1⟩ hu,layer_all ha⟩

end JSP773.Kry
end

/- DChain -/
section
namespace JSP773.DChain

inductive Kind where
  | pt
  | closed
  | open_
deriving DecidableEq, Repr

structure Link where
  kind : Kind
  aN : Int
  aD : Int
  bN : Int
  bD : Int
deriving DecidableEq, Repr

def Link.covers (L : Link) (q p : Int) : Prop :=
  match L.kind with
  | .pt     => p * L.aD = L.aN * q
  | .closed => L.aN * q ≤ p * L.aD ∧ p * L.bD < L.bN * q
  | .open_  => L.aN * q < p * L.aD ∧ p * L.bD < L.bN * q

instance (L : Link) (q p : Int) : Decidable (L.covers q p) := by
  unfold Link.covers
  split <;> infer_instance

def needStrict : Kind → Bool
  | .pt     => false
  | .closed => false
  | .open_  => true

abbrev Pos := Int × Int × Bool

def Link.next (L : Link) : Pos :=
  match L.kind with
  | .pt => (L.aN, L.aD, true)
  | _   => (L.bN, L.bD, false)

def ChainOK : Pos → List Link → Bool
  | _, [] => true
  | c, L :: ls =>
      (L.aN == c.1 && L.aD == c.2.1 && (c.2.2 == needStrict L.kind)) && ChainOK L.next ls

def finish : Pos → List Link → Pos
  | c, [] => c
  | _, L :: ls => finish L.next ls

def Pos.below : Pos → Int → Int → Prop
  | (aN, aD, true), q, p => aN * q < p * aD
  | (aN, aD, false), q, p => aN * q ≤ p * aD

@[simp] theorem below_true {aN aD q p : Int} :
    Pos.below (aN, aD, true) q p = (aN * q < p * aD) := rfl

@[simp] theorem below_false {aN aD q p : Int} :
    Pos.below (aN, aD, false) q p = (aN * q ≤ p * aD) := rfl

theorem chain_covers {q p : Int} : ∀ (c : Pos) (ch : List Link),
    ChainOK c ch = true → c.below q p →
    p * (finish c ch).2.1 < (finish c ch).1 * q → ∃ L ∈ ch, L.covers q p := by
  intro c ch
  induction ch generalizing c with
  | nil =>
    obtain ⟨cN, cD, cS⟩ := c
    intro _ hlo hhi
    cases cS <;> simp only [finish, below_true, below_false] at hlo hhi <;> omega
  | cons L ls ih =>
    obtain ⟨cN, cD, cS⟩ := c
    intro hok hlo hhi
    simp only [ChainOK, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨ha1, ha2⟩, hstr⟩, htl⟩ := hok
    simp only [finish] at hhi
    subst ha1; subst ha2; subst hstr
    cases hk : L.kind with
    | pt =>
      simp only [hk, needStrict, below_false] at hlo
      rcases eq_or_lt_of_le hlo with heq | hlt
      · exact ⟨L, List.mem_cons_self .., by simp only [Link.covers, hk]; omega⟩
      · obtain ⟨L', hL', hc⟩ := ih L.next htl
          (by simp only [Link.next, hk, below_true]; exact hlt)
          (by simpa only [Link.next, hk] using hhi)
        exact ⟨L', List.mem_cons_of_mem _ hL', hc⟩
    | closed =>
      simp only [hk, needStrict, below_false] at hlo
      by_cases hb : p * L.bD < L.bN * q
      · exact ⟨L, List.mem_cons_self .., by simp only [Link.covers, hk]; exact ⟨hlo, hb⟩⟩
      · obtain ⟨L', hL', hc⟩ := ih L.next htl
          (by simp only [Link.next, hk, below_false]; omega)
          (by simpa only [Link.next, hk] using hhi)
        exact ⟨L', List.mem_cons_of_mem _ hL', hc⟩
    | open_ =>
      simp only [hk, needStrict, below_true] at hlo
      by_cases hb : p * L.bD < L.bN * q
      · exact ⟨L, List.mem_cons_self .., by simp only [Link.covers, hk]; exact ⟨hlo, hb⟩⟩
      · obtain ⟨L', hL', hc⟩ := ih L.next htl
          (by simp only [Link.next, hk, below_false]; omega)
          (by simpa only [Link.next, hk] using hhi)
        exact ⟨L', List.mem_cons_of_mem _ hL', hc⟩

theorem pair_excluded {q p : Int} {c : Pos} {ch : List Link}
    (hok : ChainOK c ch = true) (hlo : c.below q p)
    (hhi : p * (finish c ch).2.1 < (finish c ch).1 * q)
    (hlink : ∀ L ∈ ch, L.covers q p → False) : False := by
  obtain ⟨L, hL, hc⟩ := chain_covers c ch hok hlo hhi
  exact hlink L hL hc

end JSP773.DChain
end

/- DSmallId -/
section
namespace JSP773.DChain

open JSP773.Comp

open Polynomial Finset JSP773.DSec1

def recLink (R : Rec) : Link :=
  ⟨if R.op then .open_ else .closed, R.Ln, R.Ld, R.Hn, R.Hd⟩

theorem recLink_covers_imp {R : Rec} {q p : Int} (h : (recLink R).covers q p) :
    (R.Ln : Int) * q ≤ p * R.Ld ∧ p * R.Hd < R.Hn * q ∧
      (R.op = true → (R.Ln : Int) * q ≠ p * R.Ld) := by
  cases hop : R.op
  · simp only [recLink, hop, Link.covers] at h
    exact ⟨h.1, h.2, by simp⟩
  · simp only [recLink, hop, Link.covers] at h
    exact ⟨h.1.le, h.2, fun _ => ne_of_lt h.1⟩

structure SRow where
  d : Nat
  a : Nat
  b : Nat
  c : Int
deriving DecidableEq, Repr

structure SHead where
  k : Nat
  l : Nat
  w : Nat
  o : Nat
  x : Nat
  y : Nat
  s : Nat
  t0 : Nat
  aN : Int
  aD : Int
  bN : Int
  bD : Int
  op : Bool
  pt : Bool
  I : Int
  J : Int
deriving DecidableEq, Repr

structure SRec extends SHead where
  rows : List SRow
deriving Repr

def srecLink (R : SHead) : Link :=
  ⟨if R.pt then .pt else if R.op then .open_ else .closed, R.aN, R.aD, R.bN, R.bD⟩

@[simp] theorem srecLink_kind_pt {R : SHead} (h : R.pt = true) : (srecLink R).kind = .pt := by
  simp [srecLink, h]

@[simp] theorem srecLink_kind_open {R : SHead} (hp : R.pt = false) (h : R.op = true) :
    (srecLink R).kind = .open_ := by simp [srecLink, hp, h]

@[simp] theorem srecLink_kind_closed {R : SHead} (hp : R.pt = false) (h : R.op = false) :
    (srecLink R).kind = .closed := by simp [srecLink, hp, h]

theorem srecLink_covers_pt {R : SHead} (h : R.pt = true) {q p : Int}
    (hc : (srecLink R).covers q p) : p * R.aD = R.aN * q := by
  simpa [Link.covers, srecLink, h] using hc

theorem srecLink_covers_iv {R : SHead} (h : R.pt = false) {q p : Int}
    (hc : (srecLink R).covers q p) :
    R.aN * q ≤ p * R.aD ∧ p * R.bD < R.bN * q ∧ (R.op = true → R.aN * q ≠ p * R.aD) := by
  cases hop : R.op
  · simp only [Link.covers, srecLink, h, hop, if_false, Bool.false_eq_true] at hc
    exact ⟨hc.1, hc.2, by simp⟩
  · simp only [Link.covers, srecLink, h, hop, if_true, if_false, Bool.false_eq_true] at hc
    exact ⟨hc.1.le, hc.2, fun _ => ne_of_lt hc.1⟩

section field

variable (𝕜 : Type*) [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

def SmallIdExcl (R : SHead) : Prop :=
  ∀ {f g : 𝕜[X]}, 1 ≤ f.natDegree → 1 ≤ g.natDegree → ∀ {tstar : 𝕜},
    (∀ τ, (τ ∈ marksP (pg (R.k - 1)) f (R.k - 1 + 1) ∧
            τ ∉ marksP (pg (R.l - 1)) g (R.l - 1 + 1)) ∨
          (τ ∈ marksP (pg (R.l - 1)) g (R.l - 1 + 1) ∧
            τ ∉ marksP (pg (R.k - 1)) f (R.k - 1 + 1)) → τ = tstar) →
    (srecLink R).covers f.natDegree g.natDegree →
    False

def RankExcl (R : Rec) : Prop :=
  ∀ {f g : 𝕜[X]}, 1 ≤ f.natDegree → 1 ≤ g.natDegree → ∀ {tstar : 𝕜},
    (∀ τ, (τ ∈ marksP (pg (R.k - 1)) f (R.k - 1 + 1) ∧
            τ ∉ marksP (pg (R.l - 1)) g (R.l - 1 + 1)) ∨
          (τ ∈ marksP (pg (R.l - 1)) g (R.l - 1 + 1) ∧
            τ ∉ marksP (pg (R.k - 1)) f (R.k - 1 + 1)) → τ = tstar) →
    (recLink R).covers f.natDegree g.natDegree →
    False

variable {𝕜}

theorem rankExcl_of_open {R : Rec} (hop : R.op = true)
    (h : ∀ {f g : 𝕜[X]}, 1 ≤ f.natDegree → 1 ≤ g.natDegree → ∀ {tstar : 𝕜},
      (∀ τ, (τ ∈ marksP (pg (R.k - 1)) f (R.k - 1 + 1) ∧
              τ ∉ marksP (pg (R.l - 1)) g (R.l - 1 + 1)) ∨
            (τ ∈ marksP (pg (R.l - 1)) g (R.l - 1 + 1) ∧
              τ ∉ marksP (pg (R.k - 1)) f (R.k - 1 + 1)) → τ = tstar) →
      ((R.Ln : Int) * f.natDegree ≤ (g.natDegree : Int) * R.Ld) →
      ((g.natDegree : Int) * R.Hd < R.Hn * f.natDegree) →
      ((R.Ln : Int) * f.natDegree ≠ (g.natDegree : Int) * R.Ld) → False) :
    RankExcl 𝕜 R := by
  intro f g hf hg tstar hlone hcov
  obtain ⟨h1, h2, h3⟩ := recLink_covers_imp hcov
  exact h hf hg hlone h1 h2 (h3 hop)

theorem rankExcl_of_closed {R : Rec}
    (h : ∀ {f g : 𝕜[X]}, 1 ≤ f.natDegree → 1 ≤ g.natDegree → ∀ {tstar : 𝕜},
      (∀ τ, (τ ∈ marksP (pg (R.k - 1)) f (R.k - 1 + 1) ∧
              τ ∉ marksP (pg (R.l - 1)) g (R.l - 1 + 1)) ∨
            (τ ∈ marksP (pg (R.l - 1)) g (R.l - 1 + 1) ∧
              τ ∉ marksP (pg (R.k - 1)) f (R.k - 1 + 1)) → τ = tstar) →
      ((R.Ln : Int) * f.natDegree ≤ (g.natDegree : Int) * R.Ld) →
      ((g.natDegree : Int) * R.Hd < R.Hn * f.natDegree) → False) :
    RankExcl 𝕜 R := by
  intro f g hf hg tstar hlone hcov
  obtain ⟨h1, h2, -⟩ := recLink_covers_imp hcov
  exact h hf hg hlone h1 h2

theorem rank_no_relation {R : Rec} (hR : RankExcl 𝕜 R)
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (pg (R.k - 1)) f (R.k - 1 + 1) ∧
            τ ∉ marksP (pg (R.l - 1)) g (R.l - 1 + 1)) ∨
          (τ ∈ marksP (pg (R.l - 1)) g (R.l - 1 + 1) ∧
            τ ∉ marksP (pg (R.k - 1)) f (R.k - 1 + 1)) → τ = tstar)
    (hcov : (recLink R).covers f.natDegree g.natDegree) : False :=
  hR hf hg hlone hcov

theorem smallId_no_relation {R : SHead} (hR : SmallIdExcl 𝕜 R)
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (pg (R.k - 1)) f (R.k - 1 + 1) ∧
            τ ∉ marksP (pg (R.l - 1)) g (R.l - 1 + 1)) ∨
          (τ ∈ marksP (pg (R.l - 1)) g (R.l - 1 + 1) ∧
            τ ∉ marksP (pg (R.k - 1)) f (R.k - 1 + 1)) → τ = tstar)
    (hcov : (srecLink R).covers f.natDegree g.natDegree) : False :=
  hR hf hg hlone hcov

end field

end JSP773.DChain
end
