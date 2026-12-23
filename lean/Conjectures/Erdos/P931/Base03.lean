import Conjectures.Erdos.P931.Base02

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

/- EqBRatFunc -/
section
noncomputable section

namespace JSP773.RF

open Polynomial

variable {F : Type*} [Field F]

abbrev ofPoly (p : F[X]) : RatFunc F := algebraMap F[X] (RatFunc F) p

def deriv (h : RatFunc F) : RatFunc F :=
  ofPoly (derivative h.num * h.denom - h.num * derivative h.denom) / ofPoly h.denom ^ 2

private theorem ofPoly_ne_zero {p : F[X]} (hp : p ≠ 0) : ofPoly p ≠ (0 : RatFunc F) :=
  RatFunc.algebraMap_ne_zero hp

private theorem ofPoly_denom_ne_zero (f : RatFunc F) : ofPoly f.denom ≠ (0 : RatFunc F) :=
  RatFunc.algebraMap_ne_zero f.denom_ne_zero

private theorem ofPoly_zero : ofPoly (0 : F[X]) = (0 : RatFunc F) := map_zero _

private theorem ofPoly_one : ofPoly (1 : F[X]) = (1 : RatFunc F) := map_one _

private theorem ofPoly_add (p q : F[X]) : ofPoly (p + q) = ofPoly p + ofPoly q := map_add _ _ _

private theorem ofPoly_sub (p q : F[X]) : ofPoly (p - q) = ofPoly p - ofPoly q := map_sub _ _ _

private theorem ofPoly_mul (p q : F[X]) : ofPoly (p * q) = ofPoly p * ofPoly q := map_mul _ _ _

private theorem ofPoly_neg (p : F[X]) : ofPoly (-p) = -ofPoly p := map_neg _ _

private theorem ofPoly_pow (p : F[X]) (n : ℕ) : ofPoly (p ^ n) = ofPoly p ^ n := map_pow _ _ _

private theorem ofPoly_C (c : F) : ofPoly (Polynomial.C c) = (RatFunc.C c : RatFunc F) :=
  RatFunc.algebraMap_C c

private theorem ofPoly_X : ofPoly (Polynomial.X : F[X]) = (RatFunc.X : RatFunc F) :=
  RatFunc.algebraMap_X

private theorem exists_repr (f : RatFunc F) : ∃ p q : F[X], q ≠ 0 ∧ f = ofPoly p / ofPoly q :=
  ⟨f.num, f.denom, f.denom_ne_zero, (RatFunc.num_div_denom f).symm⟩

private theorem X_sub_C_eq (τ : F) :
    (RatFunc.X - RatFunc.C τ : RatFunc F) = ofPoly (Polynomial.X - Polynomial.C τ) := by
  rw [ofPoly_sub, ofPoly_X, ofPoly_C]

private theorem X_sub_C_ne_zero' (τ : F) : (RatFunc.X - RatFunc.C τ : RatFunc F) ≠ 0 := by
  rw [X_sub_C_eq]; exact ofPoly_ne_zero (Polynomial.X_sub_C_ne_zero τ)

private theorem add_eq_div (f g : RatFunc F) :
    f + g = ofPoly (f.num * g.denom + f.denom * g.num) / ofPoly (f.denom * g.denom) :=
  (RatFunc.num_mul_eq_mul_denom_iff (mul_ne_zero f.denom_ne_zero g.denom_ne_zero)).mp
    (RatFunc.num_denom_add f g)

private theorem mul_eq_div (f g : RatFunc F) :
    f * g = ofPoly (f.num * g.num) / ofPoly (f.denom * g.denom) :=
  (RatFunc.num_mul_eq_mul_denom_iff (mul_ne_zero f.denom_ne_zero g.denom_ne_zero)).mp
    (RatFunc.num_denom_mul f g)

theorem deriv_div (p : F[X]) {q : F[X]} (hq : q ≠ 0) :
    deriv (ofPoly p / ofPoly q) =
      ofPoly (derivative p * q - p * derivative q) / ofPoly q ^ 2 := by
  set f : RatFunc F := ofPoly p / ofPoly q with hf
  have H : f.num * q = p * f.denom := (RatFunc.num_mul_eq_mul_denom_iff hq).mpr hf
  have H' := congrArg Polynomial.derivative H
  rw [Polynomial.derivative_mul, Polynomial.derivative_mul] at H'
  rw [deriv, div_eq_div_iff (pow_ne_zero 2 (ofPoly_denom_ne_zero f))
      (pow_ne_zero 2 (ofPoly_ne_zero hq)),
    ← map_pow, ← map_pow, ← map_mul, ← map_mul]
  refine congrArg (algebraMap F[X] (RatFunc F)) ?_
  linear_combination (f.denom * q) * H'
    - (derivative f.denom * q + f.denom * derivative q) * H

theorem deriv_ofPoly (p : F[X]) : deriv (ofPoly p) = ofPoly (derivative p) := by
  have h := deriv_div p (q := (1 : F[X])) one_ne_zero
  simpa using h

@[simp] theorem deriv_zero : deriv (0 : RatFunc F) = 0 := by
  simpa using deriv_ofPoly (0 : F[X])

@[simp] theorem deriv_one : deriv (1 : RatFunc F) = 0 := by
  simpa using deriv_ofPoly (1 : F[X])

@[simp] theorem deriv_C (c : F) : deriv (RatFunc.C c) = 0 := by
  have h := deriv_ofPoly (Polynomial.C c)
  rw [ofPoly_C, Polynomial.derivative_C, ofPoly_zero] at h
  exact h

@[simp] theorem deriv_X : deriv (RatFunc.X : RatFunc F) = 1 := by
  have h := deriv_ofPoly (Polynomial.X : F[X])
  rw [ofPoly_X, Polynomial.derivative_X, ofPoly_one] at h
  exact h

theorem deriv_add (f g : RatFunc F) : deriv (f + g) = deriv f + deriv g := by
  obtain ⟨a, b, hb, rfl⟩ := exists_repr f
  obtain ⟨c, d, hd, rfl⟩ := exists_repr g
  have hb' : ofPoly b ≠ (0 : RatFunc F) := ofPoly_ne_zero hb
  have hd' : ofPoly d ≠ (0 : RatFunc F) := ofPoly_ne_zero hd
  rw [div_add_div _ _ hb' hd']
  simp only [← map_mul, ← map_add]
  rw [deriv_div _ (mul_ne_zero hb hd), deriv_div _ hb, deriv_div _ hd]
  simp only [Polynomial.derivative_mul, map_add, map_sub, map_mul]
  field_simp
  ring

theorem deriv_neg (f : RatFunc F) : deriv (-f) = -deriv f := by
  obtain ⟨a, b, hb, rfl⟩ := exists_repr f
  have hb' : ofPoly b ≠ (0 : RatFunc F) := ofPoly_ne_zero hb
  rw [← neg_div]
  simp only [← map_neg]
  rw [deriv_div _ hb, deriv_div _ hb, ← neg_div]
  simp only [map_neg, map_sub, map_mul, neg_mul]
  ring_nf

theorem deriv_sub (f g : RatFunc F) : deriv (f - g) = deriv f - deriv g := by
  rw [sub_eq_add_neg, deriv_add, deriv_neg, sub_eq_add_neg]

theorem deriv_mul (f g : RatFunc F) : deriv (f * g) = deriv f * g + f * deriv g := by
  obtain ⟨a, b, hb, rfl⟩ := exists_repr f
  obtain ⟨c, d, hd, rfl⟩ := exists_repr g
  have hb' : ofPoly b ≠ (0 : RatFunc F) := ofPoly_ne_zero hb
  have hd' : ofPoly d ≠ (0 : RatFunc F) := ofPoly_ne_zero hd
  rw [div_mul_div_comm]
  simp only [← map_mul]
  rw [deriv_div _ (mul_ne_zero hb hd), deriv_div _ hb, deriv_div _ hd]
  simp only [Polynomial.derivative_mul, map_add, map_sub, map_mul]
  field_simp
  ring

theorem deriv_C_mul (c : F) (f : RatFunc F) : deriv (RatFunc.C c * f) = RatFunc.C c * deriv f := by
  rw [deriv_mul, deriv_C, zero_mul, zero_add]

theorem deriv_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc F) :
    deriv (∑ i ∈ s, f i) = ∑ i ∈ s, deriv (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, deriv_add, ih]

theorem deriv_pow (f : RatFunc F) (n : ℕ) :
    deriv (f ^ n) = (n : RatFunc F) * f ^ (n - 1) * deriv f := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, deriv_mul, ih]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hfm : f ^ (m - 1) * f = f ^ m := by
        rw [← pow_succ]
        congr 1
        omega
      simp only [Nat.add_sub_cancel]
      push_cast
      linear_combination ((m : RatFunc F) * deriv f) * hfm

theorem deriv_inv (f : RatFunc F) : deriv f⁻¹ = -deriv f / f ^ 2 := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · have hinv : f * f⁻¹ = 1 := mul_inv_cancel₀ hf
    have h : deriv f * f⁻¹ + f * deriv f⁻¹ = 0 := by
      rw [← deriv_mul, hinv, deriv_one]
    rw [eq_div_iff (pow_ne_zero 2 hf)]
    linear_combination f * h - deriv f * hinv

theorem deriv_div' (f g : RatFunc F) (hg : g ≠ 0) :
    deriv (f / g) = (deriv f * g - f * deriv g) / g ^ 2 := by
  rw [div_eq_mul_inv, deriv_mul, deriv_inv]
  field_simp
  ring

theorem deriv_zpow (f : RatFunc F) (hf : f ≠ 0) (n : ℤ) :
    deriv (f ^ n) = (n : RatFunc F) * f ^ (n - 1) * deriv f := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [zpow_natCast, deriv_pow]
      have h1 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
      rw [h1, zpow_natCast]
      simp
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hp1 : f ^ ((k : ℕ) + 1) ≠ 0 := pow_ne_zero _ hf
      have hp2 : f ^ ((k : ℕ) + 2) ≠ 0 := pow_ne_zero _ hf
      rw [zpow_neg, zpow_natCast, deriv_inv, deriv_pow]
      have h2 : -((k + 1 : ℕ) : ℤ) - 1 = -(((k + 2 : ℕ) : ℤ)) := by push_cast; ring
      rw [h2, zpow_neg, zpow_natCast]
      simp only [Nat.add_sub_cancel]
      rw [div_eq_iff (pow_ne_zero 2 hp1)]
      field_simp
      push_cast
      ring

def derivation : Derivation F (RatFunc F) (RatFunc F) where
  toFun := deriv
  map_add' := deriv_add
  map_smul' := by
    intro c f
    simp only [RingHom.id_apply, RatFunc.smul_eq_C_mul]
    exact deriv_C_mul c f
  map_one_eq_zero' := deriv_one
  leibniz' := by
    intro f g
    simp only [smul_eq_mul]
    show deriv (f * g) = f * deriv g + g * deriv f
    rw [deriv_mul]
    ring

@[simp] theorem derivation_apply (h : RatFunc F) : derivation h = deriv h := rfl

def ordAt (τ : F) (h : RatFunc F) : ℤ :=
  (h.num.rootMultiplicity τ : ℤ) - (h.denom.rootMultiplicity τ : ℤ)

private theorem rm_one (τ : F) : (1 : F[X]).rootMultiplicity τ = 0 :=
  Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot])

private theorem rm_neg (τ : F) (p : F[X]) : (-p).rootMultiplicity τ = p.rootMultiplicity τ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  refine le_antisymm ?_ ?_
  · exact (Polynomial.le_rootMultiplicity_iff hp).2
      (dvd_neg.1 (Polynomial.pow_rootMultiplicity_dvd (-p) τ))
  · exact (Polynomial.le_rootMultiplicity_iff (neg_ne_zero.2 hp)).2
      (dvd_neg.2 (Polynomial.pow_rootMultiplicity_dvd p τ))

private theorem rm_pow (τ : F) {p : F[X]} (hp : p ≠ 0) (n : ℕ) :
    (p ^ n).rootMultiplicity τ = n * p.rootMultiplicity τ := by
  induction n with
  | zero => simp [rm_one]
  | succ k ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hp) hp), ih]
    ring

private theorem rm_add_ge (τ : F) {P Q : F[X]} (hPQ : P + Q ≠ 0) :
    min (P.rootMultiplicity τ) (Q.rootMultiplicity τ) ≤ (P + Q).rootMultiplicity τ := by
  refine (Polynomial.le_rootMultiplicity_iff hPQ).2 (dvd_add ?_ ?_)
  · exact dvd_trans (pow_dvd_pow _ (min_le_left _ _)) (Polynomial.pow_rootMultiplicity_dvd P τ)
  · exact dvd_trans (pow_dvd_pow _ (min_le_right _ _)) (Polynomial.pow_rootMultiplicity_dvd Q τ)

private theorem rm_add_eq_of_lt (τ : F) {P Q : F[X]} (hP : P ≠ 0)
    (h : P.rootMultiplicity τ < Q.rootMultiplicity τ) :
    P + Q ≠ 0 ∧ (P + Q).rootMultiplicity τ = P.rootMultiplicity τ := by
  have hPQ : P + Q ≠ 0 := by
    intro h0
    have hQ : Q = -P := by linear_combination h0
    rw [hQ, rm_neg] at h
    exact lt_irrefl _ h
  refine ⟨hPQ, le_antisymm ?_ ?_⟩
  · by_contra hc
    rw [not_le] at hc
    have h1 : (Polynomial.X - Polynomial.C τ) ^ (P.rootMultiplicity τ + 1) ∣ P + Q :=
      dvd_trans (pow_dvd_pow _ hc) (Polynomial.pow_rootMultiplicity_dvd _ τ)
    have h2 : (Polynomial.X - Polynomial.C τ) ^ (P.rootMultiplicity τ + 1) ∣ Q :=
      dvd_trans (pow_dvd_pow _ h) (Polynomial.pow_rootMultiplicity_dvd _ τ)
    exact Polynomial.pow_rootMultiplicity_not_dvd hP τ (by simpa using dvd_sub h1 h2)
  · have := rm_add_ge τ hPQ
    omega

private theorem rm_num_or_denom_eq_zero (f : RatFunc F) (τ : F) (hf : f ≠ 0) :
    f.num.rootMultiplicity τ = 0 ∨ f.denom.rootMultiplicity τ = 0 := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨h1, h2⟩ := hc
  have hda : (Polynomial.X - Polynomial.C τ) ∣ f.num := by
    rw [Polynomial.dvd_iff_isRoot]
    exact (Polynomial.rootMultiplicity_pos (RatFunc.num_ne_zero hf)).1 (Nat.pos_of_ne_zero h1)
  have hdb : (Polynomial.X - Polynomial.C τ) ∣ f.denom := by
    rw [Polynomial.dvd_iff_isRoot]
    exact (Polynomial.rootMultiplicity_pos f.denom_ne_zero).1 (Nat.pos_of_ne_zero h2)
  exact Polynomial.not_isUnit_X_sub_C τ ((RatFunc.isCoprime_num_denom f).isUnit_of_dvd' hda hdb)

theorem ordAt_div_poly (τ : F) {p q : F[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ordAt τ (ofPoly p / ofPoly q) = (p.rootMultiplicity τ : ℤ) - (q.rootMultiplicity τ : ℤ) := by
  set f : RatFunc F := ofPoly p / ofPoly q with hf
  have hfne : f ≠ 0 := div_ne_zero (ofPoly_ne_zero hp) (ofPoly_ne_zero hq)
  have hnum : f.num ≠ 0 := RatFunc.num_ne_zero hfne
  have hden : f.denom ≠ 0 := f.denom_ne_zero
  have H : f.num * q = p * f.denom := (RatFunc.num_mul_eq_mul_denom_iff hq).mpr hf
  have H2 := congrArg (Polynomial.rootMultiplicity τ) H
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hnum hq),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hp hden)] at H2
  unfold ordAt
  omega

private theorem ordAt_zero' (τ : F) : ordAt τ (0 : RatFunc F) = 0 := by
  unfold ordAt
  simp [rm_one]

private theorem ordAt_one' (τ : F) : ordAt τ (1 : RatFunc F) = 0 := by
  unfold ordAt
  simp [rm_one]

theorem ordAt_ofPoly (τ : F) {p : F[X]} (hp : p ≠ 0) :
    ordAt τ (ofPoly p) = (p.rootMultiplicity τ : ℤ) := by
  have h : (ofPoly p : RatFunc F) = ofPoly p / ofPoly (1 : F[X]) := by simp
  rw [h, ordAt_div_poly τ hp one_ne_zero, rm_one]
  simp

theorem ordAt_C (τ : F) {c : F} (hc : c ≠ 0) : ordAt τ (RatFunc.C c) = 0 := by
  have h : (RatFunc.C c : RatFunc F) = ofPoly (Polynomial.C c) := (RatFunc.algebraMap_C c).symm
  rw [h, ordAt_ofPoly τ (Polynomial.C_ne_zero.mpr hc),
    Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot, hc])]
  simp

theorem ordAt_X_sub_C (τ : F) : ordAt τ (RatFunc.X - RatFunc.C τ) = 1 := by
  rw [X_sub_C_eq, ordAt_ofPoly τ (Polynomial.X_sub_C_ne_zero τ),
    Polynomial.rootMultiplicity_X_sub_C_self]
  simp

theorem ordAt_X_sub_C_ne {τ σ : F} (h : τ ≠ σ) : ordAt τ (RatFunc.X - RatFunc.C σ) = 0 := by
  rw [X_sub_C_eq, ordAt_ofPoly τ (Polynomial.X_sub_C_ne_zero σ),
    Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot, sub_eq_zero, h])]
  simp

theorem ordAt_mul (τ : F) {f g : RatFunc F} (hf : f ≠ 0) (hg : g ≠ 0) :
    ordAt τ (f * g) = ordAt τ f + ordAt τ g := by
  have ha : f.num ≠ 0 := RatFunc.num_ne_zero hf
  have hc : g.num ≠ 0 := RatFunc.num_ne_zero hg
  have hb : f.denom ≠ 0 := f.denom_ne_zero
  have hd : g.denom ≠ 0 := g.denom_ne_zero
  rw [mul_eq_div f g, ordAt_div_poly τ (mul_ne_zero ha hc) (mul_ne_zero hb hd),
    Polynomial.rootMultiplicity_mul (mul_ne_zero ha hc),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hb hd)]
  unfold ordAt
  push_cast
  ring

theorem ordAt_inv (τ : F) (f : RatFunc F) : ordAt τ f⁻¹ = -ordAt τ f := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [inv_zero, ordAt_zero']
    simp
  · have ha : f.num ≠ 0 := RatFunc.num_ne_zero hf
    conv_lhs => rw [← RatFunc.num_div_denom f]
    rw [inv_div, ordAt_div_poly τ f.denom_ne_zero ha]
    unfold ordAt
    ring

theorem ordAt_div (τ : F) {f g : RatFunc F} (hf : f ≠ 0) (hg : g ≠ 0) :
    ordAt τ (f / g) = ordAt τ f - ordAt τ g := by
  rw [div_eq_mul_inv, ordAt_mul τ hf (inv_ne_zero hg), ordAt_inv]
  ring

theorem ordAt_pow (τ : F) (f : RatFunc F) (n : ℕ) : ordAt τ (f ^ n) = n * ordAt τ f := by
  rcases eq_or_ne f 0 with rfl | hf
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ordAt_one']
    · rw [zero_pow hn.ne', ordAt_zero']
      ring
  · induction n with
    | zero => simp [ordAt_one']
    | succ m ih =>
      rw [pow_succ, ordAt_mul τ (pow_ne_zero m hf) hf, ih]
      push_cast
      ring

theorem ordAt_zpow (τ : F) (f : RatFunc F) (n : ℤ) : ordAt τ (f ^ n) = n * ordAt τ f := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, ordAt_pow]
  · rw [zpow_neg, zpow_natCast, ordAt_inv, ordAt_pow]
    ring

theorem ordAt_neg (τ : F) (f : RatFunc F) : ordAt τ (-f) = ordAt τ f := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [neg_zero]
  · have ha : f.num ≠ 0 := RatFunc.num_ne_zero hf
    conv_lhs => rw [← RatFunc.num_div_denom f, ← neg_div]
    rw [← map_neg, ordAt_div_poly τ (neg_ne_zero.2 ha) f.denom_ne_zero, rm_neg]
    rfl

theorem ordAt_add_ge (τ : F) {f g : RatFunc F} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    min (ordAt τ f) (ordAt τ g) ≤ ordAt τ (f + g) := by
  have ha : f.num ≠ 0 := RatFunc.num_ne_zero hf
  have hc : g.num ≠ 0 := RatFunc.num_ne_zero hg
  have hb : f.denom ≠ 0 := f.denom_ne_zero
  have hd : g.denom ≠ 0 := g.denom_ne_zero
  have hrep := add_eq_div f g
  have hnum : f.num * g.denom + f.denom * g.num ≠ 0 := by
    intro h0
    rw [h0, ofPoly_zero, zero_div] at hrep
    exact hfg hrep
  have hmin := rm_add_ge τ (P := f.num * g.denom) (Q := f.denom * g.num) hnum
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero ha hd),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hb hc)] at hmin
  rw [hrep, ordAt_div_poly τ hnum (mul_ne_zero hb hd),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hb hd)]
  unfold ordAt
  omega

theorem ordAt_add_eq_of_lt (τ : F) {f g : RatFunc F} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : ordAt τ f < ordAt τ g) : f + g ≠ 0 ∧ ordAt τ (f + g) = ordAt τ f := by
  have ha : f.num ≠ 0 := RatFunc.num_ne_zero hf
  have hc : g.num ≠ 0 := RatFunc.num_ne_zero hg
  have hb : f.denom ≠ 0 := f.denom_ne_zero
  have hd : g.denom ≠ 0 := g.denom_ne_zero
  have hrep := add_eq_div f g
  have hlt : (f.num * g.denom).rootMultiplicity τ < (f.denom * g.num).rootMultiplicity τ := by
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero ha hd),
      Polynomial.rootMultiplicity_mul (mul_ne_zero hb hc)]
    unfold ordAt at h
    omega
  obtain ⟨hne, heq⟩ := rm_add_eq_of_lt τ (mul_ne_zero ha hd) hlt
  constructor
  · rw [hrep]
    exact div_ne_zero (ofPoly_ne_zero hne) (ofPoly_ne_zero (mul_ne_zero hb hd))
  · rw [hrep, ordAt_div_poly τ hne (mul_ne_zero hb hd), heq,
      Polynomial.rootMultiplicity_mul (mul_ne_zero ha hd),
      Polynomial.rootMultiplicity_mul (mul_ne_zero hb hd)]
    unfold ordAt
    push_cast
    ring

theorem finite_ordAt_ne_zero (f : RatFunc F) : {τ : F | ordAt τ f ≠ 0}.Finite := by
  rcases eq_or_ne f 0 with rfl | hf
  · have h : {τ : F | ordAt τ (0 : RatFunc F) ≠ 0} = ∅ := by
      ext τ
      simp [ordAt_zero']
    rw [h]
    exact Set.finite_empty
  · have ha : f.num ≠ 0 := RatFunc.num_ne_zero hf
    have hb : f.denom ≠ 0 := f.denom_ne_zero
    refine Set.Finite.subset ((Polynomial.finite_setOfPred_isRoot ha).union
      (Polynomial.finite_setOfPred_isRoot hb)) ?_
    intro τ hτ
    simp only [Set.mem_ofPred_eq] at hτ
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hcon
    exact hτ (by
      unfold ordAt
      rw [Polynomial.rootMultiplicity_eq_zero hcon.1, Polynomial.rootMultiplicity_eq_zero hcon.2]
      simp)

def OrdGE (τ : F) (n : ℤ) (h : RatFunc F) : Prop := h = 0 ∨ n ≤ ordAt τ h

theorem OrdGE.mono {τ : F} {n n' : ℤ} {h : RatFunc F} (hh : OrdGE τ n h) (hn : n' ≤ n) :
    OrdGE τ n' h := by
  rcases hh with h0 | h0
  · exact Or.inl h0
  · exact Or.inr (le_trans hn h0)

theorem OrdGE.add {τ : F} {n : ℤ} {f g : RatFunc F} (hf : OrdGE τ n f) (hg : OrdGE τ n g) :
    OrdGE τ n (f + g) := by
  rcases eq_or_ne f 0 with rfl | hfne
  · simpa using hg
  rcases eq_or_ne g 0 with rfl | hgne
  · simpa using hf
  rcases eq_or_ne (f + g) 0 with h0 | h0
  · exact Or.inl h0
  refine Or.inr ?_
  have h1 := hf.resolve_left hfne
  have h2 := hg.resolve_left hgne
  have h3 := ordAt_add_ge τ hfne hgne h0
  omega

theorem OrdGE.neg {τ : F} {n : ℤ} {f : RatFunc F} (hf : OrdGE τ n f) : OrdGE τ n (-f) := by
  rcases eq_or_ne f 0 with rfl | hfne
  · exact Or.inl (by simp)
  · exact Or.inr (by rw [ordAt_neg]; exact hf.resolve_left hfne)

theorem OrdGE.sub {τ : F} {n : ℤ} {f g : RatFunc F} (hf : OrdGE τ n f) (hg : OrdGE τ n g) :
    OrdGE τ n (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem OrdGE.sum {ι : Type*} {τ : F} {n : ℤ} {s : Finset ι} {f : ι → RatFunc F}
    (hf : ∀ i ∈ s, OrdGE τ n (f i)) : OrdGE τ n (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact Or.inl (by simp)
  | cons i s hi ih =>
    rw [Finset.sum_cons]
    exact (hf i (Finset.mem_cons_self i s)).add
      (ih fun j hj => hf j (Finset.mem_cons_of_mem hj))

theorem OrdGE.mul {τ : F} {a b : ℤ} {f g : RatFunc F} (hf : OrdGE τ a f) (hg : OrdGE τ b g) :
    OrdGE τ (a + b) (f * g) := by
  rcases eq_or_ne f 0 with rfl | hfne
  · exact Or.inl (by simp)
  rcases eq_or_ne g 0 with rfl | hgne
  · exact Or.inl (by simp)
  refine Or.inr ?_
  rw [ordAt_mul τ hfne hgne]
  exact add_le_add (hf.resolve_left hfne) (hg.resolve_left hgne)

theorem OrdGE.pow {τ : F} {a : ℤ} {f : RatFunc F} (hf : OrdGE τ a f) (n : ℕ) :
    OrdGE τ (n * a) (f ^ n) := by
  rcases eq_or_ne f 0 with rfl | hfne
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inr (by simp [ordAt_one'])
    · exact Or.inl (zero_pow hn.ne')
  · refine Or.inr ?_
    rw [ordAt_pow]
    exact mul_le_mul_of_nonneg_left (hf.resolve_left hfne) (Int.natCast_nonneg n)

theorem OrdGE.C (τ : F) (c : F) : OrdGE τ 0 (RatFunc.C c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact Or.inl (by simp)
  · exact Or.inr (by rw [ordAt_C τ hc])

theorem OrdGE.ofPoly (τ : F) (p : F[X]) : OrdGE τ 0 (ofPoly p) := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact Or.inl (by simp)
  · exact Or.inr (by rw [ordAt_ofPoly τ hp]; exact Int.natCast_nonneg _)

theorem OrdGE.of_deriv {τ : F} {n : ℤ} {f : RatFunc F} (hf : OrdGE τ n f) :
    OrdGE τ (n - 1) (deriv f) := by
  rcases eq_or_ne f 0 with rfl | hfne
  · exact Or.inl (by simp)
  rcases eq_or_ne (deriv f) 0 with h0 | h0
  · exact Or.inl h0
  refine Or.inr ?_
  have hord := hf.resolve_left hfne
  have ha : f.num ≠ 0 := RatFunc.num_ne_zero hfne
  have hb : f.denom ≠ 0 := f.denom_ne_zero
  have hP : derivative f.num * f.denom - f.num * derivative f.denom ≠ 0 := by
    intro hc
    exact h0 (by rw [deriv, hc, ofPoly_zero, zero_div])
  have hdrep : deriv f
      = JSP773.RF.ofPoly (derivative f.num * f.denom - f.num * derivative f.denom)
        / JSP773.RF.ofPoly (f.denom ^ 2) := by
    rw [deriv, ofPoly_pow]
  have hdvd : (Polynomial.X - Polynomial.C τ) ^
      (f.num.rootMultiplicity τ + f.denom.rootMultiplicity τ - 1)
      ∣ derivative f.num * f.denom - f.num * derivative f.denom := by
    refine dvd_sub ?_ ?_
    · refine dvd_trans (pow_dvd_pow _ (by omega : f.num.rootMultiplicity τ
        + f.denom.rootMultiplicity τ - 1 ≤ (f.num.rootMultiplicity τ - 1)
          + f.denom.rootMultiplicity τ)) ?_
      rw [pow_add]
      exact mul_dvd_mul
        (Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd
          (Polynomial.pow_rootMultiplicity_dvd f.num τ))
        (Polynomial.pow_rootMultiplicity_dvd f.denom τ)
    · refine dvd_trans (pow_dvd_pow _ (by omega : f.num.rootMultiplicity τ
        + f.denom.rootMultiplicity τ - 1 ≤ f.num.rootMultiplicity τ
          + (f.denom.rootMultiplicity τ - 1))) ?_
      rw [pow_add]
      exact mul_dvd_mul (Polynomial.pow_rootMultiplicity_dvd f.num τ)
        (Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd
          (Polynomial.pow_rootMultiplicity_dvd f.denom τ))
  have hle := (Polynomial.le_rootMultiplicity_iff hP).2 hdvd
  rw [hdrep, ordAt_div_poly τ hP (pow_ne_zero 2 hb), rm_pow τ hb 2]
  unfold ordAt at hord
  omega

theorem OrdGE.deriv_regular {τ : F} {f : RatFunc F} (hf : OrdGE τ 0 f) : OrdGE τ 0 (deriv f) := by
  rcases eq_or_ne f 0 with rfl | hfne
  · exact Or.inl (by simp)
  rcases eq_or_ne (deriv f) 0 with h0 | h0
  · exact Or.inl h0
  refine Or.inr ?_
  have hord := hf.resolve_left hfne
  have hb : f.denom ≠ 0 := f.denom_ne_zero
  have hb0 : f.denom.rootMultiplicity τ = 0 := by
    rcases rm_num_or_denom_eq_zero f τ hfne with h | h
    · unfold ordAt at hord; omega
    · exact h
  have hP : derivative f.num * f.denom - f.num * derivative f.denom ≠ 0 := by
    intro hc
    exact h0 (by rw [deriv, hc, ofPoly_zero, zero_div])
  have hdrep : deriv f
      = JSP773.RF.ofPoly (derivative f.num * f.denom - f.num * derivative f.denom)
        / JSP773.RF.ofPoly (f.denom ^ 2) := by
    rw [deriv, ofPoly_pow]
  rw [hdrep, ordAt_div_poly τ hP (pow_ne_zero 2 hb), rm_pow τ hb 2, hb0]
  simp

open scoped IsDomain in
private theorem derivative_ne_zero_of_isRoot [CharZero F] {τ : F} {p : F[X]} (hp : p ≠ 0)
    (hroot : p.IsRoot τ) : derivative p ≠ 0 := by
  rw [Ne, Polynomial.derivative_eq_zero]
  intro h0
  have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
  rw [hC, Polynomial.IsRoot, Polynomial.eval_C] at hroot
  exact hp (by rw [hC, hroot, map_zero])

theorem ordAt_deriv [CharZero F] (τ : F) {f : RatFunc F} (hf : f ≠ 0) (h : ordAt τ f ≠ 0) :
    deriv f ≠ 0 ∧ ordAt τ (deriv f) = ordAt τ f - 1 := by
  have ha : f.num ≠ 0 := RatFunc.num_ne_zero hf
  have hb : f.denom ≠ 0 := f.denom_ne_zero
  have h' : f.num.rootMultiplicity τ ≠ f.denom.rootMultiplicity τ := by
    unfold ordAt at h
    omega
  have key : derivative f.num * f.denom - f.num * derivative f.denom ≠ 0 ∧
      (derivative f.num * f.denom - f.num * derivative f.denom).rootMultiplicity τ
        = f.num.rootMultiplicity τ + f.denom.rootMultiplicity τ - 1 := by
    rcases rm_num_or_denom_eq_zero f τ hf with hα | hβ
    · have hβpos : 0 < f.denom.rootMultiplicity τ := by omega
      have hbroot : f.denom.IsRoot τ := (Polynomial.rootMultiplicity_pos hb).1 hβpos
      have hbd : derivative f.denom ≠ 0 := derivative_ne_zero_of_isRoot hb hbroot
      have hmul : (f.num * derivative f.denom).rootMultiplicity τ
          = f.denom.rootMultiplicity τ - 1 := by
        rw [Polynomial.rootMultiplicity_mul (mul_ne_zero ha hbd), hα,
          Polynomial.derivative_rootMultiplicity_of_root hbroot]
        omega
      rcases eq_or_ne (derivative f.num) 0 with h0 | h0
      · rw [h0, zero_mul, zero_sub]
        exact ⟨neg_ne_zero.2 (mul_ne_zero ha hbd), by rw [rm_neg, hmul, hα]; omega⟩
      · have hlt : (-(f.num * derivative f.denom)).rootMultiplicity τ
            < (derivative f.num * f.denom).rootMultiplicity τ := by
          rw [rm_neg, Polynomial.rootMultiplicity_mul (mul_ne_zero h0 hb), hmul]
          omega
        obtain ⟨hne, heq⟩ := rm_add_eq_of_lt τ (neg_ne_zero.2 (mul_ne_zero ha hbd)) hlt
        rw [show -(f.num * derivative f.denom) + derivative f.num * f.denom
            = derivative f.num * f.denom - f.num * derivative f.denom from by ring] at hne heq
        exact ⟨hne, by rw [heq, rm_neg, hmul, hα]; omega⟩
    · have hαpos : 0 < f.num.rootMultiplicity τ := by omega
      have haroot : f.num.IsRoot τ := (Polynomial.rootMultiplicity_pos ha).1 hαpos
      have had : derivative f.num ≠ 0 := derivative_ne_zero_of_isRoot ha haroot
      have hmul : (derivative f.num * f.denom).rootMultiplicity τ
          = f.num.rootMultiplicity τ - 1 := by
        rw [Polynomial.rootMultiplicity_mul (mul_ne_zero had hb), hβ,
          Polynomial.derivative_rootMultiplicity_of_root haroot]
        omega
      rcases eq_or_ne (derivative f.denom) 0 with h0 | h0
      · rw [h0, mul_zero, sub_zero]
        exact ⟨mul_ne_zero had hb, by rw [hmul, hβ]; omega⟩
      · have hlt : (derivative f.num * f.denom).rootMultiplicity τ
            < (-(f.num * derivative f.denom)).rootMultiplicity τ := by
          rw [rm_neg, Polynomial.rootMultiplicity_mul (mul_ne_zero ha h0), hmul]
          omega
        obtain ⟨hne, heq⟩ := rm_add_eq_of_lt τ (mul_ne_zero had hb) hlt
        rw [show derivative f.num * f.denom + -(f.num * derivative f.denom)
            = derivative f.num * f.denom - f.num * derivative f.denom from by ring] at hne heq
        exact ⟨hne, by rw [heq, hmul, hβ]; omega⟩
  obtain ⟨hP, hrm⟩ := key
  have hdrep : deriv f
      = ofPoly (derivative f.num * f.denom - f.num * derivative f.denom)
        / ofPoly (f.denom ^ 2) := by
    rw [deriv, ofPoly_pow]
  refine ⟨?_, ?_⟩
  · rw [hdrep]
    exact div_ne_zero (ofPoly_ne_zero hP) (ofPoly_ne_zero (pow_ne_zero 2 hb))
  · rw [hdrep, ordAt_div_poly τ hP (pow_ne_zero 2 hb), hrm, rm_pow τ hb 2]
    unfold ordAt
    omega

private theorem exists_uniformizer (τ : F) {f : RatFunc F} (hf : f ≠ 0) :
    ∃ g : RatFunc F, g ≠ 0 ∧ ordAt τ g = 0 ∧
      f = (RatFunc.X - RatFunc.C τ) ^ (ordAt τ f) * g := by
  have hu : (RatFunc.X - RatFunc.C τ : RatFunc F) ≠ 0 := X_sub_C_ne_zero' τ
  have hup : ((RatFunc.X - RatFunc.C τ : RatFunc F)) ^ (ordAt τ f) ≠ 0 := zpow_ne_zero _ hu
  refine ⟨f / (RatFunc.X - RatFunc.C τ) ^ (ordAt τ f), div_ne_zero hf hup, ?_, ?_⟩
  · rw [ordAt_div τ hf hup, ordAt_zpow, ordAt_X_sub_C]
    ring
  · rw [mul_comm, div_mul_cancel₀ _ hup]

theorem OrdGE.logDeriv (τ : F) {f : RatFunc F} (hf : f ≠ 0) :
    OrdGE τ 0 (deriv f / f - RatFunc.C ((ordAt τ f : ℤ) : F) / (RatFunc.X - RatFunc.C τ)) := by
  obtain ⟨g, hg, hg0, hrep⟩ := exists_uniformizer τ hf
  set k : ℤ := ordAt τ f with hk
  have hu : (RatFunc.X - RatFunc.C τ : RatFunc F) ≠ 0 := X_sub_C_ne_zero' τ
  have hup : ((RatFunc.X - RatFunc.C τ : RatFunc F)) ^ k ≠ 0 := zpow_ne_zero _ hu
  have hCcast : (RatFunc.C ((k : ℤ) : F) : RatFunc F) = ((k : ℤ) : RatFunc F) := by
    rw [← map_intCast (RatFunc.C (K := F)) k]
  have hderiv_u : deriv (RatFunc.X - RatFunc.C τ : RatFunc F) = 1 := by
    rw [deriv_sub, deriv_X, deriv_C, sub_zero]
  have hfd : deriv f
      = ((k : ℤ) : RatFunc F)
          * (RatFunc.X - RatFunc.C τ) ^ (k - 1) * g
        + (RatFunc.X - RatFunc.C τ) ^ k * deriv g := by
    conv_lhs => rw [hrep]
    rw [deriv_mul, deriv_zpow _ hu, hderiv_u, mul_one]
  have hval : deriv f / f - RatFunc.C ((k : ℤ) : F) / (RatFunc.X - RatFunc.C τ)
      = deriv g / g := by
    rw [hfd, hCcast, zpow_sub₀ hu, zpow_one]
    conv_lhs => rw [hrep]
    field_simp
    ring
  rw [hval]
  rcases eq_or_ne (deriv g) 0 with h0 | h0
  · exact Or.inl (by rw [h0, zero_div])
  · refine Or.inr ?_
    rw [ordAt_div τ h0 hg, hg0, sub_zero]
    exact (OrdGE.deriv_regular (τ := τ) (f := g) (Or.inr hg0.ge)).resolve_left h0

theorem ordAt_ofPoly_sub_C_pos {τ c : F} {p : F[X]} (hp : p ≠ Polynomial.C c) :
    0 < ordAt τ (ofPoly p - RatFunc.C c) ↔ p.eval τ = c := by
  have h1 : (ofPoly p - RatFunc.C c : RatFunc F) = ofPoly (p - Polynomial.C c) := by
    rw [ofPoly_sub, ofPoly_C]
  have h2 : p - Polynomial.C c ≠ 0 := sub_ne_zero.mpr hp
  rw [h1, ordAt_ofPoly τ h2]
  constructor
  · intro hlt
    have hpos : 0 < (p - Polynomial.C c).rootMultiplicity τ := by exact_mod_cast hlt
    have hroot := (Polynomial.rootMultiplicity_pos h2).1 hpos
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hroot
    exact hroot
  · intro hev
    have hroot : (p - Polynomial.C c).IsRoot τ := by
      rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, hev, sub_self]
    exact_mod_cast (Polynomial.rootMultiplicity_pos h2).2 hroot

def ordInf (h : RatFunc F) : ℤ := -h.intDegree

theorem ordInf_ofPoly (p : F[X]) : ordInf (ofPoly p) = -(p.natDegree : ℤ) := by
  rw [ordInf, RatFunc.intDegree_polynomial]

theorem ordInf_div_poly {p q : F[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ordInf (ofPoly p / ofPoly q) = (q.natDegree : ℤ) - (p.natDegree : ℤ) := by
  rw [ordInf, RatFunc.intDegree_div (ofPoly_ne_zero hp) (ofPoly_ne_zero hq),
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  ring

theorem ordInf_mul {f g : RatFunc F} (hf : f ≠ 0) (hg : g ≠ 0) :
    ordInf (f * g) = ordInf f + ordInf g := by
  rw [ordInf, ordInf, ordInf, RatFunc.intDegree_mul hf hg]
  ring

theorem ordInf_inv (f : RatFunc F) : ordInf f⁻¹ = -ordInf f := by
  rw [ordInf, ordInf, RatFunc.intDegree_inv]

theorem ordInf_div {f g : RatFunc F} (hf : f ≠ 0) (hg : g ≠ 0) :
    ordInf (f / g) = ordInf f - ordInf g := by
  rw [div_eq_mul_inv, ordInf_mul hf (inv_ne_zero hg), ordInf_inv]
  ring

private theorem ordInf_zero' : ordInf (0 : RatFunc F) = 0 := by
  rw [ordInf, RatFunc.intDegree_zero, neg_zero]

private theorem ordInf_one' : ordInf (1 : RatFunc F) = 0 := by
  rw [ordInf, RatFunc.intDegree_one, neg_zero]

theorem ordInf_pow (f : RatFunc F) (n : ℕ) : ordInf (f ^ n) = n * ordInf f := by
  rcases eq_or_ne f 0 with rfl | hf
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ordInf_one']
    · rw [zero_pow hn.ne', ordInf_zero']
      ring
  · induction n with
    | zero => simp [ordInf_one']
    | succ m ih =>
      rw [pow_succ, ordInf_mul (pow_ne_zero m hf) hf, ih]
      push_cast
      ring

private theorem ordInf_zpow' {f : RatFunc F} (_hf : f ≠ 0) (n : ℤ) :
    ordInf (f ^ n) = n * ordInf f := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, ordInf_pow]
  · rw [zpow_neg, zpow_natCast, ordInf_inv, ordInf_pow]
    ring

theorem ordInf_neg (f : RatFunc F) : ordInf (-f) = ordInf f := by
  rw [ordInf, ordInf, RatFunc.intDegree_neg]

theorem ordInf_add_ge {f g : RatFunc F} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    min (ordInf f) (ordInf g) ≤ ordInf (f + g) := by
  have h := RatFunc.intDegree_add_le hfg
  unfold ordInf
  omega

theorem ordInf_add_eq_of_lt {f g : RatFunc F} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : ordInf f < ordInf g) : f + g ≠ 0 ∧ ordInf (f + g) = ordInf f := by
  have hfg : f + g ≠ 0 := by
    intro h0
    have hgf : g = -f := by linear_combination h0
    rw [hgf, ordInf_neg] at h
    exact lt_irrefl _ h
  refine ⟨hfg, ?_⟩
  have h1 := RatFunc.intDegree_add_le hfg
  have h2 : (f + g) + (-g) = f := by ring
  have h3 := RatFunc.intDegree_add_le (x := f + g) (y := -g) (by rw [h2]; exact hf)
  rw [h2, RatFunc.intDegree_neg] at h3
  unfold ordInf at h ⊢
  omega

def InfGE (n : ℤ) (h : RatFunc F) : Prop := h = 0 ∨ n ≤ ordInf h

theorem InfGE.mono {n n' : ℤ} {h : RatFunc F} (hh : InfGE n h) (hn : n' ≤ n) : InfGE n' h := by
  rcases hh with h0 | h0
  · exact Or.inl h0
  · exact Or.inr (le_trans hn h0)

theorem InfGE.add {n : ℤ} {f g : RatFunc F} (hf : InfGE n f) (hg : InfGE n g) :
    InfGE n (f + g) := by
  rcases eq_or_ne f 0 with rfl | hfne
  · simpa using hg
  rcases eq_or_ne g 0 with rfl | hgne
  · simpa using hf
  rcases eq_or_ne (f + g) 0 with h0 | h0
  · exact Or.inl h0
  refine Or.inr ?_
  have h1 := hf.resolve_left hfne
  have h2 := hg.resolve_left hgne
  have h3 := ordInf_add_ge hfne hgne h0
  omega

theorem InfGE.neg {n : ℤ} {f : RatFunc F} (hf : InfGE n f) : InfGE n (-f) := by
  rcases eq_or_ne f 0 with rfl | hfne
  · exact Or.inl (by simp)
  · exact Or.inr (by rw [ordInf_neg]; exact hf.resolve_left hfne)

theorem InfGE.sub {n : ℤ} {f g : RatFunc F} (hf : InfGE n f) (hg : InfGE n g) :
    InfGE n (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem InfGE.sum {ι : Type*} {n : ℤ} {s : Finset ι} {f : ι → RatFunc F}
    (hf : ∀ i ∈ s, InfGE n (f i)) : InfGE n (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact Or.inl (by simp)
  | cons i s hi ih =>
    rw [Finset.sum_cons]
    exact (hf i (Finset.mem_cons_self i s)).add
      (ih fun j hj => hf j (Finset.mem_cons_of_mem hj))

theorem InfGE.mul {a b : ℤ} {f g : RatFunc F} (hf : InfGE a f) (hg : InfGE b g) :
    InfGE (a + b) (f * g) := by
  rcases eq_or_ne f 0 with rfl | hfne
  · exact Or.inl (by simp)
  rcases eq_or_ne g 0 with rfl | hgne
  · exact Or.inl (by simp)
  refine Or.inr ?_
  rw [ordInf_mul hfne hgne]
  exact add_le_add (hf.resolve_left hfne) (hg.resolve_left hgne)

theorem InfGE.pow {a : ℤ} {f : RatFunc F} (hf : InfGE a f) (n : ℕ) : InfGE (n * a) (f ^ n) := by
  rcases eq_or_ne f 0 with rfl | hfne
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inr (by simp [ordInf_one'])
    · exact Or.inl (zero_pow hn.ne')
  · refine Or.inr ?_
    rw [ordInf_pow]
    exact mul_le_mul_of_nonneg_left (hf.resolve_left hfne) (Int.natCast_nonneg n)

theorem InfGE.of_deriv {n : ℤ} {f : RatFunc F} (hf : InfGE n f) : InfGE (n + 1) (deriv f) := by
  rcases eq_or_ne f 0 with rfl | hfne
  · exact Or.inl (by simp)
  rcases eq_or_ne (deriv f) 0 with h0 | h0
  · exact Or.inl h0
  refine Or.inr ?_
  have hord := hf.resolve_left hfne
  have ha : f.num ≠ 0 := RatFunc.num_ne_zero hfne
  have hb : f.denom ≠ 0 := f.denom_ne_zero
  have hP : derivative f.num * f.denom - f.num * derivative f.denom ≠ 0 := by
    intro hc
    exact h0 (by rw [deriv, hc, ofPoly_zero, zero_div])
  have hdrep : deriv f
      = JSP773.RF.ofPoly (derivative f.num * f.denom - f.num * derivative f.denom)
        / JSP773.RF.ofPoly (f.denom ^ 2) := by
    rw [deriv, ofPoly_pow]
  have hw : Polynomial.wronskian f.denom f.num
      = derivative f.num * f.denom - f.num * derivative f.denom := by
    unfold Polynomial.wronskian
    ring
  have hlt : (derivative f.num * f.denom - f.num * derivative f.denom).natDegree
      < f.denom.natDegree + f.num.natDegree := by
    have hh := Polynomial.natDegree_wronskian_lt_add (a := f.denom) (b := f.num) (by rw [hw]; exact hP)
    rwa [hw] at hh
  rw [hdrep, ordInf_div_poly hP (pow_ne_zero 2 hb), Polynomial.natDegree_pow]
  unfold ordInf RatFunc.intDegree at hord
  omega

open scoped IsDomain in
private theorem coeff_derivative_mul_eq [CharZero F] (a b : F[X]) :
    (derivative a * b).coeff (a.natDegree + b.natDegree - 1)
      = a.leadingCoeff * (a.natDegree : F) * b.leadingCoeff := by
  rcases Nat.eq_zero_or_pos a.natDegree with hA | hA
  · rw [Polynomial.derivative_eq_zero.2 hA, zero_mul, Polynomial.coeff_zero, hA]
    simp
  · have h1 : (derivative a).natDegree = a.natDegree - 1 := Polynomial.natDegree_derivative a
    have h2 : a.natDegree - 1 + b.natDegree = a.natDegree + b.natDegree - 1 := by omega
    rw [← h2, ← h1, Polynomial.coeff_mul_degree_add_degree, Polynomial.leadingCoeff_derivative]

open scoped IsDomain in
private theorem coeff_mul_derivative_eq [CharZero F] (a b : F[X]) :
    (a * derivative b).coeff (a.natDegree + b.natDegree - 1)
      = a.leadingCoeff * (b.natDegree : F) * b.leadingCoeff := by
  rcases Nat.eq_zero_or_pos b.natDegree with hB | hB
  · rw [Polynomial.derivative_eq_zero.2 hB, mul_zero, Polynomial.coeff_zero, hB]
    simp
  · have h1 : (derivative b).natDegree = b.natDegree - 1 := Polynomial.natDegree_derivative b
    have h2 : a.natDegree + (b.natDegree - 1) = a.natDegree + b.natDegree - 1 := by omega
    rw [← h2, ← h1, Polynomial.coeff_mul_degree_add_degree, Polynomial.leadingCoeff_derivative]
    ring

theorem ordInf_deriv [CharZero F] {f : RatFunc F} (hf : f ≠ 0) (h : ordInf f ≠ 0) :
    deriv f ≠ 0 ∧ ordInf (deriv f) = ordInf f + 1 := by
  have ha : f.num ≠ 0 := RatFunc.num_ne_zero hf
  have hb : f.denom ≠ 0 := f.denom_ne_zero
  have hAB : f.num.natDegree ≠ f.denom.natDegree := by
    intro heq
    apply h
    unfold ordInf RatFunc.intDegree
    rw [heq]
    ring
  have hcoeff : (derivative f.num * f.denom - f.num * derivative f.denom).coeff
        (f.num.natDegree + f.denom.natDegree - 1)
      = ((f.num.natDegree : F) - (f.denom.natDegree : F))
        * (f.num.leadingCoeff * f.denom.leadingCoeff) := by
    rw [Polynomial.coeff_sub, coeff_derivative_mul_eq, coeff_mul_derivative_eq]
    ring
  have hne : ((f.num.natDegree : F) - (f.denom.natDegree : F))
      * (f.num.leadingCoeff * f.denom.leadingCoeff) ≠ 0 := by
    refine mul_ne_zero (sub_ne_zero.mpr ?_) (mul_ne_zero
      (Polynomial.leadingCoeff_ne_zero.mpr ha) (Polynomial.leadingCoeff_ne_zero.mpr hb))
    exact fun hc => hAB (Nat.cast_injective hc)
  have hP : derivative f.num * f.denom - f.num * derivative f.denom ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact hne hcoeff.symm
  have hle : f.num.natDegree + f.denom.natDegree - 1
      ≤ (derivative f.num * f.denom - f.num * derivative f.denom).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact hne)
  have hw : Polynomial.wronskian f.denom f.num
      = derivative f.num * f.denom - f.num * derivative f.denom := by
    unfold Polynomial.wronskian
    ring
  have hlt : (derivative f.num * f.denom - f.num * derivative f.denom).natDegree
      < f.denom.natDegree + f.num.natDegree := by
    have hh := Polynomial.natDegree_wronskian_lt_add (a := f.denom) (b := f.num)
      (by rw [hw]; exact hP)
    rwa [hw] at hh
  have hdrep : deriv f
      = ofPoly (derivative f.num * f.denom - f.num * derivative f.denom)
        / ofPoly (f.denom ^ 2) := by
    rw [deriv, ofPoly_pow]
  refine ⟨?_, ?_⟩
  · rw [hdrep]
    exact div_ne_zero (ofPoly_ne_zero hP) (ofPoly_ne_zero (pow_ne_zero 2 hb))
  · rw [hdrep, ordInf_div_poly hP (pow_ne_zero 2 hb), Polynomial.natDegree_pow]
    unfold ordInf RatFunc.intDegree
    omega

theorem exists_ofPoly_of_regular [IsAlgClosed F] {h : RatFunc F} (hreg : ∀ τ, OrdGE τ 0 h) :
    ∃ p : F[X], h = ofPoly p := by
  rcases eq_or_ne h 0 with rfl | hne
  · exact ⟨0, by simp⟩
  have hb : h.denom.natDegree = 0 := by
    by_contra hdeg
    obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_root h.denom
      (fun hd => hdeg (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd)))
    have hpos : 0 < h.denom.rootMultiplicity τ :=
      (Polynomial.rootMultiplicity_pos h.denom_ne_zero).2 hτ
    have hord := (hreg τ).resolve_left hne
    rcases rm_num_or_denom_eq_zero h τ hne with h1 | h1
    · unfold ordAt at hord; omega
    · omega
  have hden1 : h.denom = 1 := Polynomial.eq_one_of_monic_natDegree_zero (RatFunc.monic_denom h) hb
  refine ⟨h.num, ?_⟩
  conv_lhs => rw [← RatFunc.num_div_denom h]
  rw [hden1, map_one, div_one]

private theorem ordInf_X_sub_C' (δ : F) : ordInf (RatFunc.X - RatFunc.C δ : RatFunc F) = -1 := by
  rw [X_sub_C_eq, ordInf_ofPoly, Polynomial.natDegree_X_sub_C]
  simp

private theorem eq_zero_of_orders_aux [IsAlgClosed F] (h : RatFunc F) (δ : F) (a : ℤ)
    (hfin : ∀ τ, τ ≠ δ → OrdGE τ 0 h) (hδ : OrdGE δ (-a) h) (hinf : InfGE (a + 1) h) :
    h = 0 := by
  by_contra hne
  have hu : (RatFunc.X - RatFunc.C δ : RatFunc F) ≠ 0 := X_sub_C_ne_zero' δ
  have hup : ((RatFunc.X - RatFunc.C δ : RatFunc F)) ^ a ≠ 0 := zpow_ne_zero _ hu
  have hg : h * (RatFunc.X - RatFunc.C δ) ^ a ≠ 0 := mul_ne_zero hne hup
  have hreg : ∀ τ, OrdGE τ 0 (h * (RatFunc.X - RatFunc.C δ) ^ a) := by
    intro τ
    refine Or.inr ?_
    rw [ordAt_mul τ hne hup, ordAt_zpow]
    rcases eq_or_ne τ δ with rfl | hτ
    · rw [ordAt_X_sub_C]
      have := hδ.resolve_left hne
      omega
    · rw [ordAt_X_sub_C_ne hτ]
      have := (hfin τ hτ).resolve_left hne
      omega
  obtain ⟨p, hp⟩ := exists_ofPoly_of_regular hreg
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, ofPoly_zero] at hp
    exact hg hp
  have hginf : ordInf (h * (RatFunc.X - RatFunc.C δ) ^ a) = ordInf h - a := by
    rw [ordInf_mul hne hup, ordInf_zpow' hu, ordInf_X_sub_C']
    ring
  have h1 := hinf.resolve_left hne
  rw [hp, ordInf_ofPoly] at hginf
  omega

theorem eq_zero_of_orders [IsAlgClosed F] (h : RatFunc F) (δ : F) (e : ℕ)
    (hfin : ∀ τ, τ ≠ δ → OrdGE τ 0 h) (hδ : OrdGE δ (-(e : ℤ)) h)
    (hinf : InfGE ((e : ℤ) + 1) h) : h = 0 := by
  exact eq_zero_of_orders_aux h δ (e : ℤ) hfin hδ hinf

theorem eq_zero_of_orders_two [IsAlgClosed F] (h : RatFunc F) (a : ℤ)
    (hfin : ∀ τ, τ ≠ 0 → OrdGE τ 0 h) (h0 : OrdGE 0 (-a) h) (hinf : InfGE (a + 1) h) :
    h = 0 := by
  exact eq_zero_of_orders_aux h 0 a hfin h0 hinf

end JSP773.RF
end
end

/- TriC2Jet -/
section
noncomputable section

namespace JSP773.TriC2

open Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

private lemma xs_ne_zero (τ : 𝕜) : (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ≠ 0 := by
  intro h
  have h1 : (RatFunc.X : RatFunc 𝕜) = RatFunc.C τ := by linear_combination h
  have h2 := congrArg RF.ordInf h1
  rw [show (RatFunc.X : RatFunc 𝕜) = RF.ofPoly Polynomial.X from (RatFunc.algebraMap_X).symm,
    show (RatFunc.C τ : RatFunc 𝕜) = RF.ofPoly (Polynomial.C τ) from (RatFunc.algebraMap_C τ).symm,
    RF.ordInf_ofPoly, RF.ordInf_ofPoly, Polynomial.natDegree_X, Polynomial.natDegree_C] at h2
  simp at h2

private lemma C_ne_zero' {c : 𝕜} (hc : c ≠ 0) : (RatFunc.C c : RatFunc 𝕜) ≠ 0 := by
  rw [show (RatFunc.C c : RatFunc 𝕜) = RF.ofPoly (Polynomial.C c) from (RatFunc.algebraMap_C c).symm]
  exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.2 hc)

private lemma ordGE_C_mul {τ : 𝕜} {a : ℤ} {x : RatFunc 𝕜} (c : 𝕜) (hx : RF.OrdGE τ a x) :
    RF.OrdGE τ a (RatFunc.C c * x) := by
  simpa using (RF.OrdGE.C τ c).mul hx

private lemma infGE_C_mul {a : ℤ} {x : RatFunc 𝕜} (c : 𝕜) (hx : RF.InfGE a x) :
    RF.InfGE a (RatFunc.C c * x) := by
  have h0 : RF.InfGE 0 (RatFunc.C c : RatFunc 𝕜) := by
    rcases eq_or_ne c 0 with rfl | hc
    · exact Or.inl (by simp)
    · refine Or.inr ?_
      rw [show (RatFunc.C c : RatFunc 𝕜) = RF.ofPoly (Polynomial.C c) from
        (RatFunc.algebraMap_C c).symm, RF.ordInf_ofPoly, Polynomial.natDegree_C]
      simp
  simpa using h0.mul hx

private lemma C_two' : (2 : RatFunc 𝕜) = RatFunc.C 2 := by
  rw [show ((2 : 𝕜)) = ((2 : ℕ) : 𝕜) from by norm_num, map_natCast]
  norm_num

private lemma ordInf_C' (c : 𝕜) : RF.ordInf (RatFunc.C c : RatFunc 𝕜) = 0 := by
  rw [show (RatFunc.C c : RatFunc 𝕜) = RF.ofPoly (Polynomial.C c) from
    (RatFunc.algebraMap_C c).symm, RF.ordInf_ofPoly, Polynomial.natDegree_C]
  simp

private lemma ordGE_two {τ : 𝕜} : RF.OrdGE τ 0 (2 : RatFunc 𝕜) := by
  rw [C_two']; exact RF.OrdGE.C τ 2

private lemma ordGE_xpow (τ : 𝕜) (i : ℕ) :
    RF.OrdGE τ (i : ℤ) ((RatFunc.X - RatFunc.C τ) ^ i : RatFunc 𝕜) := by
  have h : RF.OrdGE τ 1 (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) :=
    Or.inr (le_of_eq (RF.ordAt_X_sub_C τ).symm)
  simpa using h.pow i

private lemma ordGE_iter_deriv {τ : 𝕜} {e : RatFunc 𝕜} (he : RF.OrdGE τ 0 e) (j : ℕ) :
    RF.OrdGE τ 0 (RF.deriv^[j] e) := by
  induction j with
  | zero => simpa using he
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.deriv_regular

private lemma ordGE_iter_deriv_drop {τ : 𝕜} {a : ℤ} {e : RatFunc 𝕜} (he : RF.OrdGE τ a e) (j : ℕ) :
    RF.OrdGE τ (a - j) (RF.deriv^[j] e) := by
  induction j with
  | zero => simpa using he
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := ih.of_deriv
    refine this.mono ?_
    push_cast
    ring_nf
    omega

private lemma infGE_iter_deriv {a : ℤ} {e : RatFunc 𝕜} (he : RF.InfGE a e) (j : ℕ) :
    RF.InfGE (a + j) (RF.deriv^[j] e) := by
  induction j with
  | zero => simpa using he
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := ih.of_deriv
    refine this.mono ?_
    push_cast
    ring_nf
    omega

private lemma deriv_iter_add (a b : RatFunc 𝕜) (j : ℕ) :
    RF.deriv^[j] (a + b) = RF.deriv^[j] a + RF.deriv^[j] b := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, RF.deriv_add]

private lemma deriv_iter_C_mul (c : 𝕜) (a : RatFunc 𝕜) (j : ℕ) :
    RF.deriv^[j] (RatFunc.C c * a) = RatFunc.C c * RF.deriv^[j] a := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, RF.deriv_C_mul]

private lemma deriv_iter_xinv (τ : 𝕜) (j : ℕ) :
    RF.deriv^[j] ((RatFunc.X - RatFunc.C τ : RatFunc 𝕜)⁻¹)
      = RatFunc.C (((-1) ^ j * (j.factorial : ℤ) : ℤ) : 𝕜)
        * (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ^ (-(j : ℤ) - 1) := by
  have hx : (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ≠ 0 := xs_ne_zero τ
  induction j with
  | zero =>
    rw [Function.iterate_zero_apply]
    norm_num
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, RF.deriv_C_mul, RF.deriv_zpow _ hx,
      RF.deriv_sub, RF.deriv_X, RF.deriv_C, sub_zero, mul_one]
    have hcast : ((-(k : ℤ) - 1 : ℤ) : RatFunc 𝕜)
        = RatFunc.C (((-(k : ℤ) - 1 : ℤ) : 𝕜)) := by
      rw [← map_intCast (RatFunc.C (K := 𝕜))]
    rw [hcast, show (-(k : ℤ) - 1 - 1 : ℤ) = (-((k : ℕ) + 1 : ℤ) - 1 : ℤ) from by push_cast; ring]
    rw [← mul_assoc, ← map_mul]
    congr 2
    push_cast [Nat.factorial_succ]
    ring

def ell (f : RatFunc 𝕜) : RatFunc 𝕜 := 2 * RF.deriv f / (f * (f ^ 2 - 1))

def jet (f : RatFunc 𝕜) (i : ℕ) : RatFunc 𝕜 :=
  RF.deriv^[i - 1] (ell f) * RatFunc.C ((((i - 1).factorial : ℕ) : 𝕜))⁻¹

lemma ell_eq_sum {f : RatFunc 𝕜} (h0 : f ≠ 0) (h1 : f - 1 ≠ 0) (h2 : f + 1 ≠ 0) :
    ell f = RF.deriv f / (f - 1) + RF.deriv f / (f + 1) - 2 * (RF.deriv f / f) := by
  have hw : f ^ 2 - 1 = (f - 1) * (f + 1) := by ring
  rw [ell, hw]
  field_simp
  ring

def Res (f : RatFunc 𝕜) (τ : 𝕜) (N : ℤ) : Prop :=
  RF.OrdGE τ 0 (ell f - RatFunc.C ((N : ℤ) : 𝕜) * (RatFunc.X - RatFunc.C τ)⁻¹)

theorem res_of (τ : 𝕜) {f : RatFunc 𝕜} (h0 : f ≠ 0) (h1 : f - 1 ≠ 0) (h2 : f + 1 ≠ 0) :
    Res f τ (RF.ordAt τ (f - 1) + RF.ordAt τ (f + 1) - 2 * RF.ordAt τ f) := by
  have e1 := RF.OrdGE.logDeriv τ h1
  have e2 := RF.OrdGE.logDeriv τ h2
  have e0 := RF.OrdGE.logDeriv τ h0
  have hd1 : RF.deriv (f - 1) = RF.deriv f := by rw [RF.deriv_sub, RF.deriv_one, sub_zero]
  have hd2 : RF.deriv (f + 1) = RF.deriv f := by rw [RF.deriv_add, RF.deriv_one, add_zero]
  rw [hd1] at e1
  rw [hd2] at e2
  set a := RF.ordAt τ (f - 1)
  set b := RF.ordAt τ (f + 1)
  set c := RF.ordAt τ f
  have hx : (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ≠ 0 := xs_ne_zero τ
  have hC : RatFunc.C (((a + b - 2 * c : ℤ)) : 𝕜)
      = RatFunc.C ((a : ℤ) : 𝕜) + RatFunc.C ((b : ℤ) : 𝕜) - 2 * RatFunc.C ((c : ℤ) : 𝕜) := by
    rw [map_intCast (RatFunc.C (K := 𝕜)) (a + b - 2 * c), map_intCast (RatFunc.C (K := 𝕜)) a,
      map_intCast (RatFunc.C (K := 𝕜)) b, map_intCast (RatFunc.C (K := 𝕜)) c]
    push_cast
    ring
  have key : ell f - (RatFunc.C ((a : ℤ) : 𝕜) + RatFunc.C ((b : ℤ) : 𝕜)
        - 2 * RatFunc.C ((c : ℤ) : 𝕜)) * (RatFunc.X - RatFunc.C τ)⁻¹
      = (RF.deriv f / (f - 1) - RatFunc.C ((a : ℤ) : 𝕜) / (RatFunc.X - RatFunc.C τ))
        + (RF.deriv f / (f + 1) - RatFunc.C ((b : ℤ) : 𝕜) / (RatFunc.X - RatFunc.C τ))
        - 2 * (RF.deriv f / f - RatFunc.C ((c : ℤ) : 𝕜) / (RatFunc.X - RatFunc.C τ)) := by
    rw [ell_eq_sum h0 h1 h2]
    field_simp
    ring
  rw [Res, hC, key]
  have h2' : RF.OrdGE τ 0
      (2 * (RF.deriv f / f - RatFunc.C ((c : ℤ) : 𝕜) / (RatFunc.X - RatFunc.C τ))) := by
    simpa using ordGE_two.mul e0
  exact (e1.add e2).sub h2'

theorem Res.ordGE_neg_one {f : RatFunc 𝕜} {τ : 𝕜} {N : ℤ} (h : Res f τ N) :
    RF.OrdGE τ (-1) (ell f) := by
  have hx : (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ≠ 0 := xs_ne_zero τ
  have hinv : RF.OrdGE τ (-1) ((RatFunc.X - RatFunc.C τ : RatFunc 𝕜)⁻¹) :=
    Or.inr (by rw [RF.ordAt_inv, RF.ordAt_X_sub_C])
  have hstep := (h.mono (show (-1 : ℤ) ≤ 0 by norm_num)).add
    (ordGE_C_mul (((N : ℤ) : 𝕜)) hinv)
  simpa using hstep

theorem Res.ordGE_zero {f : RatFunc 𝕜} {τ : 𝕜} (h : Res f τ 0) : RF.OrdGE τ 0 (ell f) := by
  rw [Res] at h
  simpa using h

theorem jet_at_mark {f : RatFunc 𝕜} {τ : 𝕜} {N : ℤ} (h : Res f τ N) {i : ℕ} (hi : 1 ≤ i) :
    RF.OrdGE τ (i : ℤ) ((RatFunc.X - RatFunc.C τ) ^ i * jet f i
      - RatFunc.C (((N * (-1) ^ (i - 1) : ℤ) : 𝕜))) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  set x : RatFunc 𝕜 := RatFunc.X - RatFunc.C τ with hxdef
  have hx : x ≠ 0 := xs_ne_zero τ
  set e : RatFunc 𝕜 := ell f - RatFunc.C ((N : ℤ) : 𝕜) * x⁻¹ with hedef
  have he : RF.OrdGE τ 0 e := h
  have hsplit : ell f = RatFunc.C ((N : ℤ) : 𝕜) * x⁻¹ + e := by rw [hedef]; ring
  have hfac : ((j.factorial : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)

  have hjet : (x : RatFunc 𝕜) ^ (j + 1) * jet f (j + 1)
      = RatFunc.C (((N * (-1) ^ j : ℤ) : 𝕜))
        + x ^ (j + 1) * RF.deriv^[j] e * RatFunc.C ((j.factorial : 𝕜))⁻¹ := by
    rw [jet, Nat.add_sub_cancel, hsplit, deriv_iter_add, deriv_iter_C_mul, deriv_iter_xinv]
    have hzp : (x : RatFunc 𝕜) ^ (j + 1) * (x ^ (-(j : ℤ) - 1)) = 1 := by
      rw [← zpow_natCast x (j + 1), ← zpow_add₀ hx]
      norm_num
    have hcc : RatFunc.C (((-1 : ℤ) ^ j * (j.factorial : ℤ) : ℤ) : 𝕜)
        * RatFunc.C ((j.factorial : 𝕜))⁻¹ = RatFunc.C (((-1 : ℤ) ^ j : ℤ) : 𝕜) := by
      rw [← map_mul]
      congr 1
      push_cast
      field_simp
    calc (x : RatFunc 𝕜) ^ (j + 1)
            * ((RatFunc.C ((N : ℤ) : 𝕜) * (RatFunc.C (((-1 : ℤ) ^ j * (j.factorial : ℤ) : ℤ) : 𝕜)
              * x ^ (-(j : ℤ) - 1)) + RF.deriv^[j] e) * RatFunc.C ((j.factorial : 𝕜))⁻¹)
        = RatFunc.C ((N : ℤ) : 𝕜)
            * (RatFunc.C (((-1 : ℤ) ^ j * (j.factorial : ℤ) : ℤ) : 𝕜)
              * RatFunc.C ((j.factorial : 𝕜))⁻¹)
            * ((x : RatFunc 𝕜) ^ (j + 1) * x ^ (-(j : ℤ) - 1))
          + x ^ (j + 1) * RF.deriv^[j] e * RatFunc.C ((j.factorial : 𝕜))⁻¹ := by ring
      _ = _ := by
          rw [hzp, hcc, mul_one, ← map_mul]
          congr 2
          push_cast
          ring
  rw [hjet, Nat.add_sub_cancel]
  have hreg : RF.OrdGE τ ((j : ℤ) + 1)
      ((x : RatFunc 𝕜) ^ (j + 1) * RF.deriv^[j] e * RatFunc.C ((j.factorial : 𝕜))⁻¹) := by
    have h1 : RF.OrdGE τ ((j : ℤ) + 1) ((x : RatFunc 𝕜) ^ (j + 1) * RF.deriv^[j] e) := by
      have := (ordGE_xpow τ (j + 1)).mul (ordGE_iter_deriv he j)
      simpa using this
    rw [mul_comm]
    exact (ordGE_C_mul _ h1).mono (le_refl _)
  have : ((j : ℕ) + 1 : ℤ) = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
  simpa using hreg

theorem jet_regular {f : RatFunc 𝕜} {τ : 𝕜} (h : RF.OrdGE τ 0 (ell f)) (i : ℕ) :
    RF.OrdGE τ 0 (jet f i) := by
  rw [jet]
  rw [mul_comm]
  exact ordGE_C_mul _ (ordGE_iter_deriv h (i - 1))

theorem jet_ordGE {f : RatFunc 𝕜} {τ : 𝕜} {a : ℤ} (h : RF.OrdGE τ a (ell f)) (i : ℕ) :
    RF.OrdGE τ (a - (i - 1 : ℕ)) (jet f i) := by
  rw [jet, mul_comm]
  exact ordGE_C_mul _ (ordGE_iter_deriv_drop h (i - 1))

theorem ell_ordGE_pole {f : RatFunc 𝕜} {τ : 𝕜} {m : ℕ} (hm : 1 ≤ m)
    (hf : RF.ordAt τ f = -(m : ℤ)) : RF.OrdGE τ (2 * (m : ℤ) - 1) (ell f) := by
  have hfne : f ≠ 0 := by
    intro h
    rw [h] at hf
    have : RF.ordAt τ (0 : RatFunc 𝕜) = 0 := by
      unfold RF.ordAt
      simp [RatFunc.num_zero, RatFunc.denom_zero]
    omega
  have hsq : RF.ordAt τ (f ^ 2) = -(2 * (m : ℤ)) := by
    rw [RF.ordAt_pow, hf]; push_cast; ring
  have hone : RF.ordAt τ (-1 : RatFunc 𝕜) = 0 := by
    rw [RF.ordAt_neg]
    have h : (1 : RatFunc 𝕜) = RatFunc.C 1 := (map_one _).symm
    rw [h, RF.ordAt_C τ one_ne_zero]
  have hsqne : f ^ 2 ≠ 0 := pow_ne_zero 2 hfne
  have honene : (-1 : RatFunc 𝕜) ≠ 0 := by norm_num
  have hs1 : f ^ 2 + (-1 : RatFunc 𝕜) ≠ 0 ∧ RF.ordAt τ (f ^ 2 + (-1)) = RF.ordAt τ (f ^ 2) :=
    RF.ordAt_add_eq_of_lt τ hsqne honene (by rw [hsq, hone]; omega)
  have hw : f ^ 2 - 1 = f ^ 2 + (-1 : RatFunc 𝕜) := by ring
  have hwne : f ^ 2 - 1 ≠ 0 := by rw [hw]; exact hs1.1
  have hword : RF.ordAt τ (f ^ 2 - 1) = -(2 * (m : ℤ)) := by rw [hw, hs1.2, hsq]
  have hdf := RF.ordAt_deriv τ hfne (by rw [hf]; omega)
  have hden : f * (f ^ 2 - 1) ≠ 0 := mul_ne_zero hfne hwne
  have hdenord : RF.ordAt τ (f * (f ^ 2 - 1)) = -(3 * (m : ℤ)) := by
    rw [RF.ordAt_mul τ hfne hwne, hf, hword]; ring
  have hnum : (2 : RatFunc 𝕜) * RF.deriv f ≠ 0 := by
    refine mul_ne_zero ?_ hdf.1
    norm_num
  have hnumord : RF.ordAt τ (2 * RF.deriv f) = -(m : ℤ) - 1 := by
    rw [C_two', RF.ordAt_mul τ (C_ne_zero' (by norm_num)) hdf.1, RF.ordAt_C τ (by norm_num),
      zero_add, hdf.2, hf]
  refine Or.inr ?_
  rw [ell, RF.ordAt_div τ hnum hden, hnumord, hdenord]
  omega

theorem jet_ordGE_pole {f : RatFunc 𝕜} {τ : 𝕜} {m i : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i)
    (hf : RF.ordAt τ f = -(m : ℤ)) : RF.OrdGE τ (2 * (m : ℤ) - i) (jet f i) := by
  have := jet_ordGE (ell_ordGE_pole hm hf) i
  refine this.mono ?_
  have : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by
    have : 1 ≤ i := hi
    push_cast [Nat.cast_sub this]
    ring
  omega

theorem ell_infGE {f : RatFunc 𝕜} {m : ℕ} (hm : 1 ≤ m) (hf : RF.ordInf f = -(m : ℤ)) :
    RF.InfGE (2 * (m : ℤ) + 1) (ell f) := by
  have hfne : f ≠ 0 := by
    intro h
    rw [h] at hf
    have : RF.ordInf (0 : RatFunc 𝕜) = 0 := by
      unfold RF.ordInf RatFunc.intDegree
      simp [RatFunc.num_zero, RatFunc.denom_zero]
    omega
  have hsq : RF.ordInf (f ^ 2) = -(2 * (m : ℤ)) := by
    rw [RF.ordInf_pow, hf]; push_cast; ring
  have hone : RF.ordInf (-1 : RatFunc 𝕜) = 0 := by
    rw [RF.ordInf_neg]
    have h : (1 : RatFunc 𝕜) = RF.ofPoly 1 := (map_one _).symm
    rw [h, RF.ordInf_ofPoly]
    simp
  have hsqne : f ^ 2 ≠ 0 := pow_ne_zero 2 hfne
  have honene : (-1 : RatFunc 𝕜) ≠ 0 := by norm_num
  have hs1 : f ^ 2 + (-1 : RatFunc 𝕜) ≠ 0 ∧ RF.ordInf (f ^ 2 + (-1)) = RF.ordInf (f ^ 2) :=
    RF.ordInf_add_eq_of_lt hsqne honene (by rw [hsq, hone]; omega)
  have hw : f ^ 2 - 1 = f ^ 2 + (-1 : RatFunc 𝕜) := by ring
  have hwne : f ^ 2 - 1 ≠ 0 := by rw [hw]; exact hs1.1
  have hword : RF.ordInf (f ^ 2 - 1) = -(2 * (m : ℤ)) := by rw [hw, hs1.2, hsq]
  have hdf := RF.ordInf_deriv hfne (by rw [hf]; omega)
  have hden : f * (f ^ 2 - 1) ≠ 0 := mul_ne_zero hfne hwne
  have hdenord : RF.ordInf (f * (f ^ 2 - 1)) = -(3 * (m : ℤ)) := by
    rw [RF.ordInf_mul hfne hwne, hf, hword]; ring
  have hnum : (2 : RatFunc 𝕜) * RF.deriv f ≠ 0 := by
    refine mul_ne_zero ?_ hdf.1
    norm_num
  have hnumord : RF.ordInf (2 * RF.deriv f) = -(m : ℤ) + 1 := by
    rw [C_two', RF.ordInf_mul (C_ne_zero' (by norm_num)) hdf.1, ordInf_C', zero_add, hdf.2, hf]
  refine Or.inr ?_
  rw [ell, RF.ordInf_div hnum hden, hnumord, hdenord]
  omega

theorem jet_infGE {f : RatFunc 𝕜} {m i : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i)
    (hf : RF.ordInf f = -(m : ℤ)) : RF.InfGE (2 * (m : ℤ) + i) (jet f i) := by
  have h := infGE_C_mul ((((i - 1).factorial : ℕ) : 𝕜))⁻¹
    (infGE_iter_deriv (ell_infGE hm hf) (i - 1))
  rw [jet, mul_comm (RF.deriv^[i - 1] (ell f))]
  refine h.mono ?_
  have : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by
    push_cast [Nat.cast_sub hi]
    ring
  omega

end JSP773.TriC2
end
end

/- TriC2Chk -/
section
namespace JSP773.TriC2

open JSP773.TriC0

def monoOK (c : Cert) (j : Jet) (m : Mono) : Bool :=
  (m.c.length == j.u) && (m.d.length == j.v) &&
    (m.c.sum + m.d.sum == c.w) &&
    m.c.all (fun i => decide (1 ≤ i) && decide (i ≤ c.o)) &&
    m.d.all (fun i => decide (1 ≤ i) && decide (i ≤ c.o))

def jetOK (c : Cert) (j : Jet) : Bool := j.ms.all (monoOK c j)

def certOK (c : Cert) : Bool :=
  decide (1 ≤ c.s) && decide (1 ≤ c.t0) && decide (1 ≤ c.A) && decide (1 ≤ c.B) &&
    decide (1 ≤ c.o) && decide (3 ≤ c.w) &&
    (c.rows.length == c.jets.length) &&
    c.jets.all (jetOK c) &&
    c.rows.all (fun rs => rs.all fun r => decide (r.a ≤ c.w) && decide (r.b ≤ c.w))

end JSP773.TriC2
end

/- TriC2Val -/
section
noncomputable section

namespace JSP773.TriC2

open Polynomial JSP773.TriC0

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

private lemma getD_mem_or_eq_TriC2Val {α : Type*} :
    ∀ (l : List α) (k : ℕ) (d : α), l.getD k d ∈ l ∨ l.getD k d = d
  | [], _, _ => Or.inr (by simp)
  | x :: l, 0, d => Or.inl (by simp)
  | x :: l, k + 1, d => by
    rcases getD_mem_or_eq_TriC2Val l k d with h | h
    · exact Or.inl (by simp only [List.getD_cons_succ]; exact List.mem_cons_of_mem x h)
    · exact Or.inr (by simp only [List.getD_cons_succ]; exact h)

lemma ordGE_listSum {τ : 𝕜} {a : ℤ} : ∀ {L : List (RatFunc 𝕜)},
    (∀ x ∈ L, RF.OrdGE τ a x) → RF.OrdGE τ a L.sum
  | [], _ => Or.inl (by simp)
  | x :: L, h => by
    rw [List.sum_cons]
    exact (h x (by simp)).add (ordGE_listSum fun y hy => h y (by simp [hy]))

lemma infGE_listSum {a : ℤ} : ∀ {L : List (RatFunc 𝕜)},
    (∀ x ∈ L, RF.InfGE a x) → RF.InfGE a L.sum
  | [], _ => Or.inl (by simp)
  | x :: L, h => by
    rw [List.sum_cons]
    exact (h x (by simp)).add (infGE_listSum fun y hy => h y (by simp [hy]))

lemma ordGE_listProd {τ : 𝕜} (b : ℕ → ℤ) (h : ℕ → RatFunc 𝕜)
    (hb : ∀ i, RF.OrdGE τ (b i) (h i)) : ∀ l : List ℕ,
    RF.OrdGE τ ((l.map b).sum) ((l.map h).prod)
  | [] => Or.inr (by
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      have h1 : (1 : RatFunc 𝕜) = RatFunc.C 1 := (map_one _).symm
      rw [h1, RF.ordAt_C τ one_ne_zero])
  | i :: l => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (hb i).mul (ordGE_listProd b h hb l)

lemma infGE_listProd (b : ℕ → ℤ) (h : ℕ → RatFunc 𝕜)
    (hb : ∀ i, RF.InfGE (b i) (h i)) : ∀ l : List ℕ,
    RF.InfGE ((l.map b).sum) ((l.map h).prod)
  | [] => Or.inr (by
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      have h1 : (1 : RatFunc 𝕜) = RF.ofPoly 1 := (map_one _).symm
      rw [h1, RF.ordInf_ofPoly]
      simp)
  | i :: l => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (hb i).mul (infGE_listProd b h hb l)

lemma ordGE_listProd' {τ : 𝕜} (b : ℕ → ℤ) (h : ℕ → RatFunc 𝕜) : ∀ (l : List ℕ),
    (∀ i ∈ l, RF.OrdGE τ (b i) (h i)) → RF.OrdGE τ ((l.map b).sum) ((l.map h).prod)
  | [], _ => Or.inr (by
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      have h1 : (1 : RatFunc 𝕜) = RatFunc.C 1 := (map_one _).symm
      rw [h1, RF.ordAt_C τ one_ne_zero])
  | i :: l, hb => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (hb i (by simp)).mul (ordGE_listProd' b h l fun j hj => hb j (by simp [hj]))

lemma infGE_listProd' (b : ℕ → ℤ) (h : ℕ → RatFunc 𝕜) : ∀ (l : List ℕ),
    (∀ i ∈ l, RF.InfGE (b i) (h i)) → RF.InfGE ((l.map b).sum) ((l.map h).prod)
  | [], _ => Or.inr (by
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      have h1 : (1 : RatFunc 𝕜) = RF.ofPoly 1 := (map_one _).symm
      rw [h1, RF.ordInf_ofPoly]
      simp)
  | i :: l, hb => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (hb i (by simp)).mul (infGE_listProd' b h l fun j hj => hb j (by simp [hj]))

lemma sum_map_const_sub (A : ℤ) : ∀ l : List ℕ,
    (l.map (fun (i : ℕ) => A - (i : ℤ))).sum = A * l.length - (l.sum : ℤ)
  | [] => by simp
  | i :: l => by
    have ih := sum_map_const_sub A l
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring

lemma sum_map_const_add (A : ℤ) : ∀ l : List ℕ,
    (l.map (fun (i : ℕ) => A + (i : ℤ))).sum = A * l.length + (l.sum : ℤ)
  | [] => by simp
  | i :: l => by
    have ih := sum_map_const_add A l
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring

lemma sum_map_neg : ∀ l : List ℕ, (l.map (fun (i : ℕ) => -(i : ℤ))).sum = -(l.sum : ℤ)
  | [] => by simp
  | i :: l => by
    have ih := sum_map_neg l
    simp only [List.map_cons, List.sum_cons, ih]
    push_cast
    ring

lemma ordGE_intCast (τ : 𝕜) (z : ℤ) : RF.OrdGE τ 0 ((z : ℤ) : RatFunc 𝕜) := by
  rw [← map_intCast (RatFunc.C (K := 𝕜)) z]
  exact RF.OrdGE.C τ _

lemma infGE_intCast (z : ℤ) : RF.InfGE 0 ((z : ℤ) : RatFunc 𝕜) := by
  rcases eq_or_ne ((z : ℤ) : RatFunc 𝕜) 0 with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    have hrep : ((z : ℤ) : RatFunc 𝕜) = RF.ofPoly ((z : ℤ) : 𝕜[X]) :=
      (map_intCast (algebraMap 𝕜[X] (RatFunc 𝕜)) z).symm
    have hdeg : ((z : ℤ) : 𝕜[X]).natDegree = 0 := by
      rw [show ((z : ℤ) : 𝕜[X]) = Polynomial.C ((z : ℤ) : 𝕜) from (map_intCast _ z).symm,
        Polynomial.natDegree_C]
    rw [hrep, RF.ordInf_ofPoly, hdeg]
    simp

def jetMono (f g : RatFunc 𝕜) (m : Mono) : RatFunc 𝕜 :=
  (((m.zp : ℤ) - m.zn : ℤ) : RatFunc 𝕜) * (m.c.map (jet f)).prod * (m.d.map (jet g)).prod

def jetSum (f g : RatFunc 𝕜) (j : Jet) : RatFunc 𝕜 := (j.ms.map (jetMono f g)).sum

def rowSum (f g : RatFunc 𝕜) (rs : List Row) : RatFunc 𝕜 :=
  (rs.map fun r =>
    (((r.cp : ℤ) - r.cn : ℤ) : RatFunc 𝕜) * f ^ (2 * r.a) * g ^ (2 * r.b)).sum

def Jval (c : Cert) (f g : RatFunc 𝕜) : RatFunc 𝕜 :=
  f ^ c.s * g ^ c.t0 * (f ^ 2 - 1) ^ c.A * (g ^ 2 - 1) ^ c.B *
    ∑ k ∈ Finset.range c.jets.length,
      rowSum f g (c.rows.getD k []) * jetSum f g (c.jets.getD k ⟨0, 0, []⟩)

def Iv (c : Cert) (u a : ℕ) : ℤ := 2 * (u : ℤ) - 2 * (a : ℤ) - (c.s : ℤ) - 2 * (c.A : ℤ)

def Jv (c : Cert) (v b : ℕ) : ℤ := 2 * (v : ℤ) - 2 * (b : ℤ) - (c.t0 : ℤ) - 2 * (c.B : ℤ)

def SlackOK (c : Cert) (m n : ℕ) : Prop :=
  ∀ k : ℕ, ∀ r ∈ c.rows.getD k [],
    (n : ℤ) - (m : ℤ) ≤ (m : ℤ) * Iv c (c.jets.getD k ⟨0, 0, []⟩).u r.a
      + (n : ℤ) * Jv c (c.jets.getD k ⟨0, 0, []⟩).v r.b

theorem ordGE_Jval_regular (c : Cert) {f g : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f)
    (hg : RF.OrdGE τ 0 g) (hef : RF.OrdGE τ 0 (ell f)) (heg : RF.OrdGE τ 0 (ell g)) :
    RF.OrdGE τ 0 (Jval c f g) := by
  have hjf : ∀ i, RF.OrdGE τ 0 (jet f i) := fun i => jet_regular hef i
  have hjg : ∀ i, RF.OrdGE τ 0 (jet g i) := fun i => jet_regular heg i
  have hone : RF.OrdGE τ 0 (1 : RatFunc 𝕜) := by
    simpa using ordGE_intCast τ 1
  have hprod : ∀ (h : ℕ → RatFunc 𝕜), (∀ i, RF.OrdGE τ 0 (h i)) → ∀ l : List ℕ,
      RF.OrdGE τ 0 ((l.map h).prod) := by
    intro h hh l
    have := ordGE_listProd (fun _ => (0 : ℤ)) h hh l
    refine this.mono ?_
    simp
  have hmono : ∀ m : Mono, RF.OrdGE τ 0 (jetMono f g m) := by
    intro m
    rw [jetMono]
    have h1 : RF.OrdGE τ 0 ((((m.zp : ℤ) - m.zn : ℤ) : RatFunc 𝕜) * (m.c.map (jet f)).prod) := by
      simpa using (ordGE_intCast τ ((m.zp : ℤ) - m.zn)).mul (hprod _ hjf m.c)
    simpa using h1.mul (hprod _ hjg m.d)
  have hjs : ∀ j : Jet, RF.OrdGE τ 0 (jetSum f g j) := by
    intro j
    exact ordGE_listSum fun x hx => by
      rw [List.mem_map] at hx
      obtain ⟨m, -, rfl⟩ := hx
      exact hmono m
  have hrs : ∀ rs : List Row, RF.OrdGE τ 0 (rowSum f g rs) := by
    intro rs
    refine ordGE_listSum fun x hx => ?_
    rw [List.mem_map] at hx
    obtain ⟨r, -, rfl⟩ := hx
    have hfa : RF.OrdGE τ 0 (f ^ (2 * r.a)) := by simpa using hf.pow (2 * r.a)
    have hgb : RF.OrdGE τ 0 (g ^ (2 * r.b)) := by simpa using hg.pow (2 * r.b)
    have h1 : RF.OrdGE τ 0 ((((r.cp : ℤ) - r.cn : ℤ) : RatFunc 𝕜) * f ^ (2 * r.a)) := by
      simpa using (ordGE_intCast τ ((r.cp : ℤ) - r.cn)).mul hfa
    simpa using h1.mul hgb
  rw [Jval]
  have hsum : RF.OrdGE τ 0 (∑ k ∈ Finset.range c.jets.length,
      rowSum f g (c.rows.getD k []) * jetSum f g (c.jets.getD k ⟨0, 0, []⟩)) := by
    refine RF.OrdGE.sum fun k _ => ?_
    simpa using (hrs _).mul (hjs _)
  have hpre : RF.OrdGE τ 0
      (f ^ c.s * g ^ c.t0 * (f ^ 2 - 1) ^ c.A * (g ^ 2 - 1) ^ c.B) := by
    have hf2 : RF.OrdGE τ 0 (f ^ 2) := by simpa using hf.pow 2
    have hg2 : RF.OrdGE τ 0 (g ^ 2) := by simpa using hg.pow 2
    have h1 : RF.OrdGE τ 0 ((f ^ 2 - 1 : RatFunc 𝕜)) := hf2.sub hone
    have h2 : RF.OrdGE τ 0 ((g ^ 2 - 1 : RatFunc 𝕜)) := hg2.sub hone
    have hfs : RF.OrdGE τ 0 (f ^ c.s) := by simpa using hf.pow c.s
    have hgt : RF.OrdGE τ 0 (g ^ c.t0) := by simpa using hg.pow c.t0
    have hwA : RF.OrdGE τ 0 ((f ^ 2 - 1 : RatFunc 𝕜) ^ c.A) := by simpa using h1.pow c.A
    have hwB : RF.OrdGE τ 0 ((g ^ 2 - 1 : RatFunc 𝕜) ^ c.B) := by simpa using h2.pow c.B
    have h3 : RF.OrdGE τ 0 (f ^ c.s * g ^ c.t0) := by simpa using hfs.mul hgt
    have h4 : RF.OrdGE τ 0 (f ^ c.s * g ^ c.t0 * (f ^ 2 - 1) ^ c.A) := by
      simpa using h3.mul hwA
    simpa using h4.mul hwB
  simpa using hpre.mul hsum

lemma monoOK_spec {c : Cert} {j : Jet} {m : Mono} (h : monoOK c j m = true) :
    m.c.length = j.u ∧ m.d.length = j.v ∧ m.c.sum + m.d.sum = c.w ∧
      (∀ i ∈ m.c, 1 ≤ i ∧ i ≤ c.o) ∧ (∀ i ∈ m.d, 1 ≤ i ∧ i ≤ c.o) := by
  rw [monoOK] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

lemma certOK_spec {c : Cert} (h : certOK c = true) :
    1 ≤ c.s ∧ 1 ≤ c.t0 ∧ 1 ≤ c.A ∧ 1 ≤ c.B ∧ 1 ≤ c.o ∧ 3 ≤ c.w ∧
      c.rows.length = c.jets.length ∧ (∀ j ∈ c.jets, jetOK c j = true) ∧
      (∀ rs ∈ c.rows, ∀ r ∈ rs, r.a ≤ c.w ∧ r.b ≤ c.w) := by
  rw [certOK] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
    h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

lemma jetOK_getD {c : Cert} (hjets : ∀ j ∈ c.jets, jetOK c j = true) (k : ℕ) :
    jetOK c (c.jets.getD k ⟨0, 0, []⟩) = true := by
  rcases getD_mem_or_eq_TriC2Val c.jets k (⟨0, 0, []⟩ : Jet) with hm | hm
  · exact hjets _ hm
  · rw [hm, jetOK]
    rfl

lemma monoOK_of_mem {c : Cert} {j : Jet} (hj : jetOK c j = true) {m : Mono} (hm : m ∈ j.ms) :
    monoOK c j m = true := by
  rw [jetOK, List.all_eq_true] at hj
  exact hj m hm

theorem ordGE_Jval_lone (c : Cert) (hjets : ∀ j ∈ c.jets, jetOK c j = true)
    {f g : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f) (hg : RF.OrdGE τ 0 g)
    (hef : RF.OrdGE τ (-1) (ell f)) (heg : RF.OrdGE τ (-1) (ell g))
    (hpre : RF.OrdGE τ 1 (f ^ c.s * (f ^ 2 - 1) ^ c.A) ∨
      RF.OrdGE τ 1 (g ^ c.t0 * (g ^ 2 - 1) ^ c.B)) :
    RF.OrdGE τ (1 - (c.w : ℤ)) (Jval c f g) := by
  have hone : RF.OrdGE τ 0 (1 : RatFunc 𝕜) := by simpa using ordGE_intCast τ 1
  have hjet : ∀ (h : RatFunc 𝕜), RF.OrdGE τ (-1) (ell h) → ∀ (i : ℕ), 1 ≤ i →
      RF.OrdGE τ (-(i : ℤ)) (jet h i) := by
    intro h hh i hi
    refine (jet_ordGE hh i).mono ?_
    have hc : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by push_cast [Nat.cast_sub hi]; ring
    omega

  have hmono : ∀ k : ℕ, ∀ mm ∈ (c.jets.getD k ⟨0, 0, []⟩).ms,
      RF.OrdGE τ (-(c.w : ℤ)) (jetMono f g mm) := by
    intro k mm hmm
    obtain ⟨hcu, hdv, hw, hc1, hd1⟩ :=
      monoOK_spec (monoOK_of_mem (jetOK_getD hjets k) hmm)
    have h1 : RF.OrdGE τ ((mm.c.map (fun (i : ℕ) => -(i : ℤ))).sum) ((mm.c.map (jet f)).prod) :=
      ordGE_listProd' _ _ mm.c fun i hi => hjet f hef i (hc1 i hi).1
    have h2 : RF.OrdGE τ ((mm.d.map (fun (i : ℕ) => -(i : ℤ))).sum) ((mm.d.map (jet g)).prod) :=
      ordGE_listProd' _ _ mm.d fun i hi => hjet g heg i (hd1 i hi).1
    rw [jetMono]
    refine (((ordGE_intCast τ _).mul h1).mul h2).mono ?_
    rw [sum_map_neg, sum_map_neg]
    omega
  have hjs : ∀ k : ℕ, RF.OrdGE τ (-(c.w : ℤ)) (jetSum f g (c.jets.getD k ⟨0, 0, []⟩)) := by
    intro k
    refine ordGE_listSum fun x hx => ?_
    rw [List.mem_map] at hx
    obtain ⟨mm, hmm, rfl⟩ := hx
    exact hmono k mm hmm
  have hrs : ∀ rs : List Row, RF.OrdGE τ 0 (rowSum f g rs) := by
    intro rs
    refine ordGE_listSum fun x hx => ?_
    rw [List.mem_map] at hx
    obtain ⟨r, -, rfl⟩ := hx
    have hfa : RF.OrdGE τ 0 (f ^ (2 * r.a)) := by simpa using hf.pow (2 * r.a)
    have hgb : RF.OrdGE τ 0 (g ^ (2 * r.b)) := by simpa using hg.pow (2 * r.b)
    have h1 : RF.OrdGE τ 0 ((((r.cp : ℤ) - r.cn : ℤ) : RatFunc 𝕜) * f ^ (2 * r.a)) := by
      simpa using (ordGE_intCast τ ((r.cp : ℤ) - r.cn)).mul hfa
    simpa using h1.mul hgb
  have hpf0 : RF.OrdGE τ 0 (f ^ c.s * (f ^ 2 - 1) ^ c.A) := by
    have hf2 : RF.OrdGE τ 0 (f ^ 2) := by simpa using hf.pow 2
    have h2 : RF.OrdGE τ 0 ((f ^ 2 - 1 : RatFunc 𝕜)) := hf2.sub hone
    have hfs : RF.OrdGE τ 0 (f ^ c.s) := by simpa using hf.pow c.s
    have hwA : RF.OrdGE τ 0 ((f ^ 2 - 1 : RatFunc 𝕜) ^ c.A) := by simpa using h2.pow c.A
    simpa using hfs.mul hwA
  have hpg0 : RF.OrdGE τ 0 (g ^ c.t0 * (g ^ 2 - 1) ^ c.B) := by
    have hg2 : RF.OrdGE τ 0 (g ^ 2) := by simpa using hg.pow 2
    have h2 : RF.OrdGE τ 0 ((g ^ 2 - 1 : RatFunc 𝕜)) := hg2.sub hone
    have hgt : RF.OrdGE τ 0 (g ^ c.t0) := by simpa using hg.pow c.t0
    have hwB : RF.OrdGE τ 0 ((g ^ 2 - 1 : RatFunc 𝕜) ^ c.B) := by simpa using h2.pow c.B
    simpa using hgt.mul hwB
  have hpre1 : RF.OrdGE τ 1
      ((f ^ c.s * (f ^ 2 - 1) ^ c.A) * (g ^ c.t0 * (g ^ 2 - 1) ^ c.B)) := by
    rcases hpre with h | h
    · simpa using h.mul hpg0
    · simpa using hpf0.mul h
  rw [Jval, show f ^ c.s * g ^ c.t0 * (f ^ 2 - 1) ^ c.A * (g ^ 2 - 1) ^ c.B
      = (f ^ c.s * (f ^ 2 - 1) ^ c.A) * (g ^ c.t0 * (g ^ 2 - 1) ^ c.B) from by ring]
  have hsum : RF.OrdGE τ (-(c.w : ℤ)) (∑ k ∈ Finset.range c.jets.length,
      rowSum f g (c.rows.getD k []) * jetSum f g (c.jets.getD k ⟨0, 0, []⟩)) := by
    refine RF.OrdGE.sum fun k _ => ?_
    simpa using (hrs _).mul (hjs k)
  exact (hpre1.mul hsum).mono (by omega)

def IsMarkC (f : RatFunc 𝕜) (τ : 𝕜) : Prop := 0 < RF.ordAt τ (f * (f ^ 2 - 1))

lemma ordGE_pre_of_mark (s A : ℕ) (hs : 1 ≤ s) (hA : 1 ≤ A) {f : RatFunc 𝕜} {τ : 𝕜}
    (hf : RF.OrdGE τ 0 f) (hfne : f ≠ 0) (hwne : (f ^ 2 - 1 : RatFunc 𝕜) ≠ 0)
    (hmark : IsMarkC f τ) : RF.OrdGE τ 1 (f ^ s * (f ^ 2 - 1) ^ A) := by
  have hone : RF.OrdGE τ 0 (1 : RatFunc 𝕜) := by simpa using ordGE_intCast τ 1
  have hsplit : RF.ordAt τ (f * (f ^ 2 - 1)) = RF.ordAt τ f + RF.ordAt τ (f ^ 2 - 1) :=
    RF.ordAt_mul τ hfne hwne
  have hf0 : 0 ≤ RF.ordAt τ f := hf.resolve_left hfne
  have hw0 : 0 ≤ RF.ordAt τ (f ^ 2 - 1) :=
    (((hf.pow 2).mono (by simp)).sub hone).resolve_left hwne
  rw [IsMarkC, hsplit] at hmark
  have hpf : RF.OrdGE τ 0 ((f ^ 2 - 1 : RatFunc 𝕜)) := ((hf.pow 2).mono (by simp)).sub hone
  rcases lt_or_ge 0 (RF.ordAt τ f) with hlt | hle
  · have hfpos : RF.OrdGE τ 1 f := Or.inr hlt
    have h1 : RF.OrdGE τ (s : ℤ) (f ^ s) := (hfpos.pow s).mono (le_of_eq (by push_cast; ring))
    have h2 : RF.OrdGE τ 0 ((f ^ 2 - 1 : RatFunc 𝕜) ^ A) := by simpa using hpf.pow A
    refine (h1.mul h2).mono ?_
    have hs' : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
    omega
  · have hwpos : 0 < RF.ordAt τ (f ^ 2 - 1) := by omega
    have hwp : RF.OrdGE τ 1 ((f ^ 2 - 1 : RatFunc 𝕜)) := Or.inr hwpos
    have h2 : RF.OrdGE τ (A : ℤ) ((f ^ 2 - 1 : RatFunc 𝕜) ^ A) :=
      (hwp.pow A).mono (le_of_eq (by push_cast; ring))
    have h1 : RF.OrdGE τ 0 (f ^ s) := by simpa using hf.pow s
    refine (h1.mul h2).mono ?_
    have hA' : (1 : ℤ) ≤ (A : ℤ) := by exact_mod_cast hA
    omega

lemma ordGE_ell_of_not_mark {f : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f) (hfne : f ≠ 0)
    (h1 : f - 1 ≠ 0) (h2 : f + 1 ≠ 0) (hnm : ¬ IsMarkC f τ) : RF.OrdGE τ 0 (ell f) := by
  have hone : RF.OrdGE τ 0 (1 : RatFunc 𝕜) := by simpa using ordGE_intCast τ 1
  have hwne : (f ^ 2 - 1 : RatFunc 𝕜) ≠ 0 := by
    intro hc
    refine h1 ?_
    have : (f - 1) * (f + 1) = 0 := by linear_combination hc
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h h2
  have hfact : (f ^ 2 - 1 : RatFunc 𝕜) = (f - 1) * (f + 1) := by ring
  have hsplit : RF.ordAt τ (f * (f ^ 2 - 1))
      = RF.ordAt τ f + (RF.ordAt τ (f - 1) + RF.ordAt τ (f + 1)) := by
    rw [RF.ordAt_mul τ hfne hwne, hfact, RF.ordAt_mul τ h1 h2]
  have hf0 : 0 ≤ RF.ordAt τ f := hf.resolve_left hfne
  have ha0 : 0 ≤ RF.ordAt τ (f - 1) := (hf.sub hone).resolve_left h1
  have hb0 : 0 ≤ RF.ordAt τ (f + 1) := (hf.add hone).resolve_left h2
  rw [IsMarkC, hsplit] at hnm
  push_neg at hnm
  have hzero : RF.ordAt τ (f - 1) + RF.ordAt τ (f + 1) - 2 * RF.ordAt τ f = 0 := by omega
  have := res_of τ hfne h1 h2
  rw [hzero] at this
  exact this.ordGE_zero

lemma ordGE_jetSum_pole (c : Cert) {f g : RatFunc 𝕜} {τ : 𝕜} {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hf : RF.ordAt τ f = -(m : ℤ)) (hg : RF.ordAt τ g = -(n : ℤ))
    {j : Jet} (hj : jetOK c j = true) :
    RF.OrdGE τ (2 * (m : ℤ) * j.u + 2 * (n : ℤ) * j.v - (c.w : ℤ)) (jetSum f g j) := by
  refine ordGE_listSum fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨mm, hmm, rfl⟩ := hx
  obtain ⟨hcu, hdv, hw, hc1, hd1⟩ := monoOK_spec (monoOK_of_mem hj hmm)
  have h1 : RF.OrdGE τ ((mm.c.map (fun (i : ℕ) => 2 * (m : ℤ) - (i : ℤ))).sum)
      ((mm.c.map (jet f)).prod) :=
    ordGE_listProd' _ _ mm.c fun i hi => jet_ordGE_pole hm (hc1 i hi).1 hf
  have h2 : RF.OrdGE τ ((mm.d.map (fun (i : ℕ) => 2 * (n : ℤ) - (i : ℤ))).sum)
      ((mm.d.map (jet g)).prod) :=
    ordGE_listProd' _ _ mm.d fun i hi => jet_ordGE_pole hn (hd1 i hi).1 hg
  rw [jetMono]
  refine (((ordGE_intCast τ _).mul h1).mul h2).mono ?_
  rw [sum_map_const_sub, sum_map_const_sub, hcu, hdv]
  have hwz : (mm.c.sum : ℤ) + (mm.d.sum : ℤ) = (c.w : ℤ) := by exact_mod_cast hw
  push_cast
  linarith

lemma infGE_jetSum (c : Cert) {f g : RatFunc 𝕜} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hf : RF.ordInf f = -(m : ℤ)) (hg : RF.ordInf g = -(n : ℤ)) {j : Jet} (hj : jetOK c j = true) :
    RF.InfGE (2 * (m : ℤ) * j.u + 2 * (n : ℤ) * j.v + (c.w : ℤ)) (jetSum f g j) := by
  refine infGE_listSum fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨mm, hmm, rfl⟩ := hx
  obtain ⟨hcu, hdv, hw, hc1, hd1⟩ := monoOK_spec (monoOK_of_mem hj hmm)
  have h1 : RF.InfGE ((mm.c.map (fun (i : ℕ) => 2 * (m : ℤ) + (i : ℤ))).sum)
      ((mm.c.map (jet f)).prod) :=
    infGE_listProd' _ _ mm.c fun i hi => jet_infGE hm (hc1 i hi).1 hf
  have h2 : RF.InfGE ((mm.d.map (fun (i : ℕ) => 2 * (n : ℤ) + (i : ℤ))).sum)
      ((mm.d.map (jet g)).prod) :=
    infGE_listProd' _ _ mm.d fun i hi => jet_infGE hn (hd1 i hi).1 hg
  rw [jetMono]
  refine (((infGE_intCast _).mul h1).mul h2).mono ?_
  rw [sum_map_const_add, sum_map_const_add, hcu, hdv]
  have hwz : (mm.c.sum : ℤ) + (mm.d.sum : ℤ) = (c.w : ℤ) := by exact_mod_cast hw
  push_cast
  linarith

theorem ordGE_Jval_pole (c : Cert) (hjets : ∀ j ∈ c.jets, jetOK c j = true)
    {f g : RatFunc 𝕜} {τ : 𝕜} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hf : RF.ordAt τ f = -(m : ℤ)) (hg : RF.ordAt τ g = -(n : ℤ)) (hslack : SlackOK c m n) :
    RF.OrdGE τ ((n : ℤ) - (m : ℤ) - (c.w : ℤ)) (Jval c f g) := by
  have hfo : RF.OrdGE τ (-(m : ℤ)) f := Or.inr (le_of_eq hf.symm)
  have hgo : RF.OrdGE τ (-(n : ℤ)) g := Or.inr (le_of_eq hg.symm)
  have hone : RF.OrdGE τ 0 (1 : RatFunc 𝕜) := by simpa using ordGE_intCast τ 1
  have hf2 : RF.OrdGE τ (-(2 * (m : ℤ))) (f ^ 2) :=
    (hfo.pow 2).mono (le_of_eq (by push_cast; ring))
  have hg2 : RF.OrdGE τ (-(2 * (n : ℤ))) (g ^ 2) :=
    (hgo.pow 2).mono (le_of_eq (by push_cast; ring))
  have hwf : RF.OrdGE τ (-(2 * (m : ℤ))) ((f ^ 2 - 1 : RatFunc 𝕜)) :=
    hf2.sub (hone.mono (by omega))
  have hwg : RF.OrdGE τ (-(2 * (n : ℤ))) ((g ^ 2 - 1 : RatFunc 𝕜)) :=
    hg2.sub (hone.mono (by omega))
  have hpre : RF.OrdGE τ (-(m : ℤ) * (c.s : ℤ) - 2 * (m : ℤ) * (c.A : ℤ)
      - (n : ℤ) * (c.t0 : ℤ) - 2 * (n : ℤ) * (c.B : ℤ))
      (f ^ c.s * g ^ c.t0 * (f ^ 2 - 1) ^ c.A * (g ^ 2 - 1) ^ c.B) :=
    (((hfo.pow c.s).mul (hgo.pow c.t0)).mul (hwf.pow c.A)).mul (hwg.pow c.B)
      |>.mono (le_of_eq (by push_cast; ring))
  have hsum : RF.OrdGE τ (((n : ℤ) - (m : ℤ) - (c.w : ℤ))
      - (-(m : ℤ) * (c.s : ℤ) - 2 * (m : ℤ) * (c.A : ℤ)
        - (n : ℤ) * (c.t0 : ℤ) - 2 * (n : ℤ) * (c.B : ℤ)))
      (∑ k ∈ Finset.range c.jets.length,
        rowSum f g (c.rows.getD k []) * jetSum f g (c.jets.getD k ⟨0, 0, []⟩)) := by
    refine RF.OrdGE.sum fun k _ => ?_
    have hjsum := ordGE_jetSum_pole c hm hn hf hg (jetOK_getD hjets k)
    have hrsum : RF.OrdGE τ ((((n : ℤ) - (m : ℤ) - (c.w : ℤ))
        - (-(m : ℤ) * (c.s : ℤ) - 2 * (m : ℤ) * (c.A : ℤ)
          - (n : ℤ) * (c.t0 : ℤ) - 2 * (n : ℤ) * (c.B : ℤ)))
        - (2 * (m : ℤ) * ((c.jets.getD k ⟨0, 0, []⟩).u : ℤ)
          + 2 * (n : ℤ) * ((c.jets.getD k ⟨0, 0, []⟩).v : ℤ) - (c.w : ℤ)))
        (rowSum f g (c.rows.getD k [])) := by
      refine ordGE_listSum fun x hx => ?_
      rw [List.mem_map] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      have hsl := hslack k r hr
      rw [Iv, Jv] at hsl
      refine (((ordGE_intCast τ ((r.cp : ℤ) - r.cn)).mul (hfo.pow (2 * r.a))).mul
        (hgo.pow (2 * r.b))).mono ?_
      push_cast at hsl ⊢
      linarith
    exact (hrsum.mul hjsum).mono (le_of_eq (by ring))
  rw [Jval]
  exact (hpre.mul hsum).mono (le_of_eq (by ring))

theorem infGE_Jval (c : Cert) (hjets : ∀ j ∈ c.jets, jetOK c j = true)
    {f g : RatFunc 𝕜} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hf : RF.ordInf f = -(m : ℤ)) (hg : RF.ordInf g = -(n : ℤ)) (hslack : SlackOK c m n) :
    RF.InfGE ((n : ℤ) - (m : ℤ) + (c.w : ℤ)) (Jval c f g) := by
  have hfo : RF.InfGE (-(m : ℤ)) f := Or.inr (le_of_eq hf.symm)
  have hgo : RF.InfGE (-(n : ℤ)) g := Or.inr (le_of_eq hg.symm)
  have hone : RF.InfGE 0 (1 : RatFunc 𝕜) := by simpa using infGE_intCast (𝕜 := 𝕜) 1
  have hf2 : RF.InfGE (-(2 * (m : ℤ))) (f ^ 2) :=
    (hfo.pow 2).mono (le_of_eq (by push_cast; ring))
  have hg2 : RF.InfGE (-(2 * (n : ℤ))) (g ^ 2) :=
    (hgo.pow 2).mono (le_of_eq (by push_cast; ring))
  have hwf : RF.InfGE (-(2 * (m : ℤ))) ((f ^ 2 - 1 : RatFunc 𝕜)) :=
    hf2.sub (hone.mono (by omega))
  have hwg : RF.InfGE (-(2 * (n : ℤ))) ((g ^ 2 - 1 : RatFunc 𝕜)) :=
    hg2.sub (hone.mono (by omega))
  have hpre : RF.InfGE (-(m : ℤ) * (c.s : ℤ) - 2 * (m : ℤ) * (c.A : ℤ)
      - (n : ℤ) * (c.t0 : ℤ) - 2 * (n : ℤ) * (c.B : ℤ))
      (f ^ c.s * g ^ c.t0 * (f ^ 2 - 1) ^ c.A * (g ^ 2 - 1) ^ c.B) :=
    (((hfo.pow c.s).mul (hgo.pow c.t0)).mul (hwf.pow c.A)).mul (hwg.pow c.B)
      |>.mono (le_of_eq (by push_cast; ring))
  have hsum : RF.InfGE (((n : ℤ) - (m : ℤ) + (c.w : ℤ))
      - (-(m : ℤ) * (c.s : ℤ) - 2 * (m : ℤ) * (c.A : ℤ)
        - (n : ℤ) * (c.t0 : ℤ) - 2 * (n : ℤ) * (c.B : ℤ)))
      (∑ k ∈ Finset.range c.jets.length,
        rowSum f g (c.rows.getD k []) * jetSum f g (c.jets.getD k ⟨0, 0, []⟩)) := by
    refine RF.InfGE.sum fun k _ => ?_
    have hjsum := infGE_jetSum c hm hn hf hg (jetOK_getD hjets k)
    have hrsum : RF.InfGE ((((n : ℤ) - (m : ℤ) + (c.w : ℤ))
        - (-(m : ℤ) * (c.s : ℤ) - 2 * (m : ℤ) * (c.A : ℤ)
          - (n : ℤ) * (c.t0 : ℤ) - 2 * (n : ℤ) * (c.B : ℤ)))
        - (2 * (m : ℤ) * ((c.jets.getD k ⟨0, 0, []⟩).u : ℤ)
          + 2 * (n : ℤ) * ((c.jets.getD k ⟨0, 0, []⟩).v : ℤ) + (c.w : ℤ)))
        (rowSum f g (c.rows.getD k [])) := by
      refine infGE_listSum fun x hx => ?_
      rw [List.mem_map] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      have hsl := hslack k r hr
      rw [Iv, Jv] at hsl
      refine (((infGE_intCast ((r.cp : ℤ) - r.cn)).mul (hfo.pow (2 * r.a))).mul
        (hgo.pow (2 * r.b))).mono ?_
      push_cast at hsl ⊢
      linarith
    exact (hrsum.mul hjsum).mono (le_of_eq (by ring))
  rw [Jval]
  exact (hpre.mul hsum).mono (le_of_eq (by ring))

end JSP773.TriC2
end
end

/- TriC3Core -/
section
namespace JSP773.TriC3

open JSP773.TriC0

def natSum : List Nat → Nat
  | [] => 0
  | i :: l => i + natSum l

def ph (P : List Int) (M N : Int) : Int :=
  match P with
  | [] => 0
  | p :: Q => p * M ^ Q.length + N * ph Q M N

def mulLin (cU cV : Int) (A : List Int) : List Int :=
  List.zipWith (· + ·) (A.map (fun a => cU * a) ++ [0]) (0 :: A.map (fun a => cV * a))

def powForm (cU cV : Int) : Nat → List Int
  | 0 => [1]
  | e + 1 => mulLin cU cV (powForm cU cV e)

def bern (hd ld hn ln : Int) : List Int → List Int
  | [] => []
  | p :: Q =>
      List.zipWith (· + ·) ((powForm hd ld Q.length).map (fun x => p * x))
        (mulLin hn ln (bern hd ld hn ln Q))

def allNeg (A : List Int) : Bool := A.all (fun a => decide (a < 0))

def allPos (A : List Int) : Bool := A.all (fun a => decide (0 < a))

def sameSign (A : List Int) : Bool := !A.isEmpty && (allNeg A || allPos A)

def intervalOK (ln ld hn hd : Int) : Bool :=
  decide (0 < ld) && decide (0 < hd) && decide (ln * hd < hn * ld)

def rowI (c : Cert) (u a : Nat) : Int := 2 * (u : Int) - 2 * (a : Int) - (c.s : Int) - 2 * (c.A : Int)

def rowJ (c : Cert) (v b : Nat) : Int :=
  2 * (v : Int) - 2 * (b : Int) - (c.t0 : Int) - 2 * (c.B : Int)

def classesGo (c : Cert) : List Jet → List (List Row) → List (Int × Int)
  | jt :: js, rs :: rss =>
      rs.map (fun r => (rowI c jt.u r.a, rowJ c jt.v r.b)) ++ classesGo c js rss
  | _, _ => []

def rowClasses (c : Cert) : List (Int × Int) := classesGo c c.jets c.rows

def facN : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * facN n

def facProd : List Nat → Nat
  | [] => 1
  | i :: l => facN (i - 1) * facProd l

def zeros : Nat → List Int
  | 0 => []
  | n + 1 => 0 :: zeros n

def addAt : Nat → Int → List Int → List Int
  | _, _, [] => []
  | 0, v, x :: xs => (x + v) :: xs
  | i + 1, v, x :: xs => x :: addAt i v xs

def monoCoef (fw : Nat) (neg : Bool) (C : Int) (m : Mono) : Int :=
  if neg then -(C * ((m.zp : Int) - (m.zn : Int)) * ((fw / facProd (m.c ++ m.d) : Nat) : Int))
  else C * ((m.zp : Int) - (m.zn : Int)) * ((fw / facProd (m.c ++ m.d) : Nat) : Int)

def monoAdd (fw : Nat) (neg : Bool) (C : Int) : List Mono → List Int → List Int
  | [], acc => acc
  | m :: ms, acc => monoAdd fw neg C ms (addAt (natSum m.d) (monoCoef fw neg C m) acc)

def classGo (c : Cert) (fw : Nat) (I J : Int) :
    List Jet → List (List Row) → List Int → List Int
  | jt :: js, rs :: rss, acc =>
      classGo c fw I J js rss
        (rs.foldl
          (fun ac r =>
            if rowI c jt.u r.a == I && rowJ c jt.v r.b == J then
              monoAdd fw (decide ((jt.u + jt.v) % 2 = 1)) ((r.cp : Int) - (r.cn : Int)) jt.ms ac
            else ac)
          acc)
  | _, _, acc => acc

def classPoly (c : Cert) (I J : Int) : List Int :=
  classGo c (facN c.w) I J c.jets c.rows (zeros (c.w + 1))

def monoSpec (fw : Nat) (neg : Bool) (C M N : Int) : List Mono → Int
  | [] => 0
  | m :: ms => monoCoef fw neg C m * N ^ natSum m.d * M ^ natSum m.c + monoSpec fw neg C M N ms

def rowsSpec (c : Cert) (fw : Nat) (I J M N : Int) (jt : Jet) : List Row → Int
  | [] => 0
  | r :: rs =>
      (if rowI c jt.u r.a == I && rowJ c jt.v r.b == J then
        monoSpec fw (decide ((jt.u + jt.v) % 2 = 1)) ((r.cp : Int) - (r.cn : Int)) M N jt.ms
      else 0) + rowsSpec c fw I J M N jt rs

def classSpec (c : Cert) (fw : Nat) (I J M N : Int) : List Jet → List (List Row) → Int
  | jt :: js, rs :: rss => rowsSpec c fw I J M N jt rs + classSpec c fw I J M N js rss
  | _, _ => 0

def classVal (c : Cert) (I J M N : Int) : Int :=
  classSpec c (facN c.w) I J M N c.jets c.rows

def monoWF (w o u v fw : Nat) (m : Mono) : Bool :=
  decide (m.c.length = u) && decide (m.d.length = v) &&
    decide (natSum m.c + natSum m.d = w) &&
    m.c.all (fun i => decide (1 ≤ i) && decide (i ≤ o)) &&
    m.d.all (fun i => decide (1 ≤ i) && decide (i ≤ o)) &&
    decide (facProd (m.c ++ m.d) * (fw / facProd (m.c ++ m.d)) = fw)

def jetsWF (w o : Nat) (js : List Jet) : Bool :=
  js.all (fun jt => jt.ms.all (monoWF w o jt.u jt.v (facN w)))

theorem jetsWF_append (w o : Nat) (a b : List Jet) :
    jetsWF w o (a ++ b) = (jetsWF w o a && jetsWF w o b) :=
  List.all_append

def certWF3 (c : Cert) : Bool :=
  decide (1 ≤ c.w) && decide (1 ≤ c.o) && decide (1 ≤ c.s) && decide (1 ≤ c.t0) &&
    decide (1 ≤ c.A) && decide (1 ≤ c.B) &&
    decide (c.rows.length = c.jets.length) &&
    jetsWF c.w c.o c.jets

def pairSlackOK (ln ld hn hd I J : Int) (x : Int × Int) : Bool :=
  decide (0 ≤ ld * (x.1 - I) + ln * (x.2 - J)) && decide (0 ≤ hd * (x.1 - I) + hn * (x.2 - J))

def slackOK (c : Cert) (ln ld hn hd I J : Int) : Bool :=
  intervalOK ln ld hn hd && (rowClasses c).all (pairSlackOK ln ld hn hd I J)

def norootOK (c : Cert) (ln ld hn hd I J : Int) : Bool :=
  intervalOK ln ld hn hd && sameSign (bern hd ld hn ln (classPoly c I J))

def tiesAt (xn xd I J : Int) (x : Int × Int) : Bool :=
  decide (xd * (x.1 - I) + xn * (x.2 - J) = 0)

def eqPair (x y : Int × Int) : Bool := (x.1 == y.1) && (x.2 == y.2)

def endsOK (c : Cert) (I J xn xd : Int) (others : List (Int × Int)) : Bool :=
  (rowClasses c).all
      (fun x => !tiesAt xn xd I J x || eqPair x (I, J) || others.any (eqPair x)) &&
    others.all (fun x => decide (ph (classPoly c x.1 x.2) xd xn = 0))

end JSP773.TriC3
end

/- TriC3Sound -/
section
noncomputable section

namespace JSP773.TriC3

open JSP773.TriC0

@[simp] lemma ph_nil (M N : ℤ) : ph [] M N = 0 := rfl

lemma ph_cons (p : ℤ) (Q : List ℤ) (M N : ℤ) :
    ph (p :: Q) M N = p * M ^ Q.length + N * ph Q M N := rfl

lemma ph_cons_zero (A : List ℤ) (U V : ℤ) : ph (0 :: A) U V = V * ph A U V := by
  simp [ph_cons]

lemma ph_append_zero (A : List ℤ) (U V : ℤ) : ph (A ++ [0]) U V = U * ph A U V := by
  induction A with
  | nil => simp [ph_cons]
  | cons p Q ih =>
    simp only [List.cons_append, ph_cons, ih, List.length_append, List.length_cons,
      List.length_nil]
    ring

lemma ph_map_mul (p : ℤ) (A : List ℤ) (U V : ℤ) :
    ph (A.map (fun a => p * a)) U V = p * ph A U V := by
  induction A with
  | nil => simp
  | cons a Q ih =>
    simp only [List.map_cons, ph_cons, ih, List.length_map]
    ring

lemma ph_zipWith_add (U V : ℤ) :
    ∀ (A B : List ℤ), A.length = B.length →
      ph (List.zipWith (· + ·) A B) U V = ph A U V + ph B U V := by
  intro A
  induction A with
  | nil => intro B h; cases B <;> simp_all
  | cons a A' ih =>
    intro B h
    cases B with
    | nil => simp at h
    | cons b B' =>
      have hl : A'.length = B'.length := by simpa using h
      have hz : (List.zipWith (· + ·) A' B').length = A'.length := by
        simp [List.length_zipWith, hl]
      simp only [List.zipWith_cons_cons, ph_cons, ih B' hl, hz]
      rw [← hl]
      ring

lemma mulLin_length (cU cV : ℤ) (A : List ℤ) : (mulLin cU cV A).length = A.length + 1 := by
  simp [mulLin, List.length_zipWith]

lemma ph_mulLin (cU cV : ℤ) (A : List ℤ) (U V : ℤ) :
    ph (mulLin cU cV A) U V = (cU * U + cV * V) * ph A U V := by
  rw [mulLin, ph_zipWith_add U V _ _ (by simp), ph_append_zero, ph_cons_zero, ph_map_mul,
    ph_map_mul]
  ring

lemma powForm_length (cU cV : ℤ) (e : ℕ) : (powForm cU cV e).length = e + 1 := by
  induction e with
  | zero => rfl
  | succ e ih => rw [powForm, mulLin_length, ih]

lemma ph_powForm (cU cV : ℤ) (e : ℕ) (U V : ℤ) :
    ph (powForm cU cV e) U V = (cU * U + cV * V) ^ e := by
  induction e with
  | zero => simp [powForm, ph_cons]
  | succ e ih => rw [powForm, ph_mulLin, ih, pow_succ]; ring

lemma bern_length (hd ld hn ln : ℤ) (P : List ℤ) : (bern hd ld hn ln P).length = P.length := by
  induction P with
  | nil => rfl
  | cons p Q ih =>
    rw [bern]
    simp [List.length_zipWith, powForm_length, mulLin_length, ih]

theorem ph_bern (hd ld hn ln : ℤ) (P : List ℤ) (U V : ℤ) :
    ph (bern hd ld hn ln P) U V = ph P (hd * U + ld * V) (hn * U + ln * V) := by
  induction P with
  | nil => simp [bern]
  | cons p Q ih =>
    rw [bern, ph_zipWith_add U V _ _ (by
      simp [List.length_map, powForm_length, mulLin_length, bern_length]),
      ph_map_mul, ph_powForm, ph_mulLin, ih, ph_cons]

theorem ph_smul (P : List ℤ) (c M N : ℤ) :
    ph P (c * M) (c * N) = c ^ (P.length - 1) * ph P M N := by
  induction P with
  | nil => simp
  | cons p Q ih =>
    cases Q with
    | nil => simp [ph_cons]
    | cons q Q' =>
      have h1 : (q :: Q').length - 1 = Q'.length := rfl
      have h2 : (p :: q :: Q').length - 1 = Q'.length + 1 := rfl
      rw [ph_cons, ih, h1, ph_cons (p := p), h2, List.length_cons]
      ring

theorem ph_bern_eq (hd ld hn ln M N : ℤ) (P : List ℤ) :
    ph (bern hd ld hn ln P) (ld * N - ln * M) (hn * M - hd * N)
      = (hn * ld - ln * hd) ^ (P.length - 1) * ph P M N := by
  rw [ph_bern]
  have h1 : hd * (ld * N - ln * M) + ld * (hn * M - hd * N) = (hn * ld - ln * hd) * M := by ring
  have h2 : hn * (ld * N - ln * M) + ln * (hn * M - hd * N) = (hn * ld - ln * hd) * N := by ring
  rw [h1, h2, ph_smul]

lemma ph_lt_zero_of_allNeg {U V : ℤ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hUV : 0 < U + V) :
    ∀ A : List ℤ, A ≠ [] → (∀ a ∈ A, a < 0) → ph A U V < 0 := by
  intro A
  induction A with
  | nil => intro h; exact absurd rfl h
  | cons a Q ih =>
    intro _ hall
    have ha : a < 0 := hall a (by simp)
    cases Q with
    | nil => simpa [ph_cons] using ha
    | cons b Q' =>
      have hQ : ph (b :: Q') U V < 0 :=
        ih (by simp) (fun x hx => hall x (by simp [hx]))
      rcases eq_or_lt_of_le hU with hU0 | hUpos
      · subst hU0
        have hV0 : 0 < V := by omega
        have hz : (0 : ℤ) ^ (b :: Q').length = 0 := by simp [List.length_cons]
        rw [ph_cons, hz]
        have := mul_neg_of_pos_of_neg hV0 hQ
        linarith
      · rw [ph_cons]
        have h1 : a * U ^ (b :: Q').length < 0 :=
          mul_neg_of_neg_of_pos ha (pow_pos hUpos _)
        have h2 : V * ph (b :: Q') U V ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hV hQ.le
        linarith

lemma ph_pos_of_allPos {U V : ℤ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hUV : 0 < U + V)
    (A : List ℤ) (hne : A ≠ []) (hall : ∀ a ∈ A, 0 < a) : 0 < ph A U V := by
  have h := ph_lt_zero_of_allNeg hU hV hUV (A.map (fun a => (-1 : ℤ) * a))
    (by simpa using hne) (by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have := hall y hy
      linarith)
  rw [ph_map_mul] at h
  linarith

lemma intervalOK_iff {ln ld hn hd : ℤ} :
    intervalOK ln ld hn hd = true ↔ 0 < ld ∧ 0 < hd ∧ ln * hd < hn * ld := by
  simp [intervalOK, and_assoc]

lemma uv_nonneg {ln ld hn hd m n : ℤ} (hlo : ln * m ≤ ld * n) (hhi : hd * n ≤ hn * m) :
    0 ≤ ld * n - ln * m ∧ 0 ≤ hn * m - hd * n := by
  constructor <;> linarith

lemma uv_pos {ln ld hn hd m n : ℤ} (hΔ : 0 < hn * ld - ln * hd) (hm : 0 < m)
    (hlo : ln * m ≤ ld * n) (hhi : hd * n ≤ hn * m) :
    0 < (ld * n - ln * m) + (hn * m - hd * n) := by
  obtain ⟨hU, hV⟩ := uv_nonneg hlo hhi
  by_contra hcon
  rw [not_lt] at hcon
  have hU0 : ld * n - ln * m = 0 := by omega
  have hV0 : hn * m - hd * n = 0 := by omega
  have key : hd * (ld * n - ln * m) + ld * (hn * m - hd * n) = (hn * ld - ln * hd) * m := by ring
  rw [hU0, hV0] at key
  have : 0 < (hn * ld - ln * hd) * m := mul_pos hΔ hm
  omega

theorem classPoly_ne_zero_of_norootOK {c : Cert} {ln ld hn hd I J : ℤ}
    (h : norootOK c ln ld hn hd I J = true) {m n : ℤ} (hm : 0 < m)
    (hlo : ln * m ≤ ld * n) (hhi : hd * n ≤ hn * m) :
    ph (classPoly c I J) m n ≠ 0 := by
  rw [norootOK, Bool.and_eq_true] at h
  obtain ⟨hint, hsign⟩ := h
  obtain ⟨hld, hhd, hlh⟩ := intervalOK_iff.mp hint
  have hΔ : 0 < hn * ld - ln * hd := by omega
  obtain ⟨hU, hV⟩ := uv_nonneg hlo hhi
  have hUV := uv_pos hΔ hm hlo hhi
  rw [sameSign, Bool.and_eq_true, Bool.or_eq_true] at hsign
  obtain ⟨hne, hsg⟩ := hsign
  have hne' : bern hd ld hn ln (classPoly c I J) ≠ [] := by
    intro hcon
    rw [hcon] at hne
    simp at hne
  have hmain : ph (bern hd ld hn ln (classPoly c I J)) (ld * n - ln * m) (hn * m - hd * n) ≠ 0 := by
    rcases hsg with hsg | hsg
    · have := ph_lt_zero_of_allNeg hU hV hUV _ hne'
        (by
          intro a ha
          rw [allNeg, List.all_eq_true] at hsg
          simpa using hsg a ha)
      omega
    · have := ph_pos_of_allPos hU hV hUV _ hne'
        (by
          intro a ha
          rw [allPos, List.all_eq_true] at hsg
          simpa using hsg a ha)
      omega
  rw [ph_bern_eq] at hmain
  intro hcon
  rw [hcon, mul_zero] at hmain
  exact hmain rfl

theorem slack_sound {c : Cert} {ln ld hn hd I J : ℤ} (h : slackOK c ln ld hn hd I J = true)
    {i j : ℤ} (hmem : (i, j) ∈ rowClasses c) {m n : ℤ} (hm : 0 < m)
    (hlo : ln * m ≤ ld * n) (hhi : hd * n ≤ hn * m) :
    m * I + n * J ≤ m * i + n * j := by
  rw [slackOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hint, hrows⟩ := h
  obtain ⟨hld, hhd, hlh⟩ := intervalOK_iff.mp hint
  have hΔ : 0 < hn * ld - ln * hd := by omega
  obtain ⟨hU, hV⟩ := uv_nonneg (ln := ln) (ld := ld) (hn := hn) (hd := hd) hlo hhi
  have hrow := hrows _ hmem
  rw [pairSlackOK, Bool.and_eq_true] at hrow
  obtain ⟨h1, h2⟩ := hrow
  simp only [decide_eq_true_eq] at h1 h2
  have hA1 : 0 ≤ ld * (i - I) + ln * (j - J) := h1
  have hA2 : 0 ≤ hd * (i - I) + hn * (j - J) := h2
  have key : (hn * ld - ln * hd) * (m * (i - I) + n * (j - J))
      = (ld * n - ln * m) * (hd * (i - I) + hn * (j - J))
        + (hn * m - hd * n) * (ld * (i - I) + ln * (j - J)) := by ring
  have hrhs : 0 ≤ (ld * n - ln * m) * (hd * (i - I) + hn * (j - J))
        + (hn * m - hd * n) * (ld * (i - I) + ln * (j - J)) := add_nonneg (mul_nonneg hU hA2) (mul_nonneg hV hA1)
  rw [← key] at hrhs
  nlinarith [hrhs, hΔ]

theorem slack_main {c : Cert} {ln ld hn hd : ℤ} (h : slackOK c ln ld hn hd (-1) 1 = true)
    {i j : ℤ} (hmem : (i, j) ∈ rowClasses c) {m n : ℤ} (hm : 0 < m)
    (hlo : ln * m ≤ ld * n) (hhi : hd * n ≤ hn * m) :
    n - m ≤ m * i + n * j := by
  have := slack_sound h hmem hm hlo hhi
  linarith

theorem slack_eq {c : Cert} {ln ld hn hd I J : ℤ} (h : slackOK c ln ld hn hd I J = true)
    {i j : ℤ} (hmem : (i, j) ∈ rowClasses c) {m n : ℤ} (hm : 0 < m)
    (hlo : ln * m < ld * n) (hhi : hd * n < hn * m)
    (heq : m * i + n * j = m * I + n * J) : i = I ∧ j = J := by
  rw [slackOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hint, hrows⟩ := h
  obtain ⟨hld, hhd, hlh⟩ := intervalOK_iff.mp hint
  have hΔ : 0 < hn * ld - ln * hd := by omega
  have hU : 0 < ld * n - ln * m := by omega
  have hV : 0 < hn * m - hd * n := by omega
  have hrow := hrows _ hmem
  rw [pairSlackOK, Bool.and_eq_true] at hrow
  obtain ⟨h1, h2⟩ := hrow
  simp only [decide_eq_true_eq] at h1 h2
  have hA1 : 0 ≤ ld * (i - I) + ln * (j - J) := h1
  have hA2 : 0 ≤ hd * (i - I) + hn * (j - J) := h2
  have key : (hn * ld - ln * hd) * (m * (i - I) + n * (j - J))
      = (ld * n - ln * m) * (hd * (i - I) + hn * (j - J))
        + (hn * m - hd * n) * (ld * (i - I) + ln * (j - J)) := by ring
  have hzero : (hn * ld - ln * hd) * (m * (i - I) + n * (j - J)) = 0 := by
    have : m * (i - I) + n * (j - J) = 0 := by linarith
    rw [this, mul_zero]
  rw [key] at hzero
  have hp1 : 0 ≤ (ld * n - ln * m) * (hd * (i - I) + hn * (j - J)) := mul_nonneg hU.le hA2
  have hp2 : 0 ≤ (hn * m - hd * n) * (ld * (i - I) + ln * (j - J)) := mul_nonneg hV.le hA1
  have e2 : hd * (i - I) + hn * (j - J) = 0 := by
    by_contra hcon
    have : 0 < hd * (i - I) + hn * (j - J) := lt_of_le_of_ne hA2 (Ne.symm hcon)
    nlinarith
  have e1 : ld * (i - I) + ln * (j - J) = 0 := by
    by_contra hcon
    have : 0 < ld * (i - I) + ln * (j - J) := lt_of_le_of_ne hA1 (Ne.symm hcon)
    nlinarith
  refine ⟨?_, ?_⟩
  · have h : (hn * ld - ln * hd) * (i - I) = 0 := by linear_combination hn * e1 - ln * e2
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' hΔ.ne'
    · linarith
  · have h : (hn * ld - ln * hd) * (j - J) = 0 := by linear_combination ld * e2 - hd * e1
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' hΔ.ne'
    · linarith

lemma eqPair_iff {x y : ℤ × ℤ} : eqPair x y = true ↔ x = y := by
  cases x; cases y; simp [eqPair, Prod.ext_iff]

theorem ends_sound {c : Cert} {I J xn xd : ℤ} {others : List (ℤ × ℤ)}
    (h : endsOK c I J xn xd others = true) {i j : ℤ} (hmem : (i, j) ∈ rowClasses c)
    (htie : xd * (i - I) + xn * (j - J) = 0) (hne : ¬(i = I ∧ j = J)) :
    ph (classPoly c i j) xd xn = 0 := by
  rw [endsOK, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨hcover, hvan⟩ := h
  have hc := hcover _ hmem
  rw [Bool.or_eq_true, Bool.or_eq_true] at hc
  have htie' : tiesAt xn xd I J (i, j) = true := by
    simp [tiesAt, htie]
  have hmem' : others.any (eqPair (i, j)) = true := by
    rcases hc with (hc | hc) | hc
    · rw [htie'] at hc; simp at hc
    · exact absurd (Prod.mk.injEq .. ▸ eqPair_iff.mp hc) (by simpa [Prod.ext_iff] using hne)
    · exact hc
  rw [List.any_eq_true] at hmem'
  obtain ⟨x, hx, hxe⟩ := hmem'
  have hxv := hvan _ hx
  have : x = (i, j) := (eqPair_iff.mp hxe).symm
  rw [this] at hxv
  simpa using hxv

lemma zeros_length (n : ℕ) : (zeros n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zeros, ih]

lemma addAt_length (v : ℤ) : ∀ (i : ℕ) (A : List ℤ), (addAt i v A).length = A.length := by
  intro i
  induction i with
  | zero => intro A; cases A <;> rfl
  | succ i ih =>
    intro A
    cases A with
    | nil => rfl
    | cons x xs => simp [addAt, ih]

lemma monoAdd_length (fw : ℕ) (neg : Bool) (C : ℤ) :
    ∀ (ms : List Mono) (A : List ℤ), (monoAdd fw neg C ms A).length = A.length := by
  intro ms
  induction ms with
  | nil => intro A; rfl
  | cons m ms ih => intro A; rw [monoAdd, ih, addAt_length]

lemma classGo_length (c : Cert) (fw : ℕ) (I J : ℤ) :
    ∀ (js : List Jet) (rss : List (List Row)) (A : List ℤ),
      (classGo c fw I J js rss A).length = A.length := by
  intro js
  induction js with
  | nil => intro rss A; cases rss <;> rfl
  | cons jt js ih =>
    intro rss A
    cases rss with
    | nil => rfl
    | cons rs rss =>
      have hfold : ∀ (l : List Row) (B : List ℤ),
          (l.foldl (fun ac r =>
            if rowI c jt.u r.a == I && rowJ c jt.v r.b == J then
              monoAdd fw (decide ((jt.u + jt.v) % 2 = 1)) ((r.cp : ℤ) - (r.cn : ℤ)) jt.ms ac
            else ac) B).length = B.length := by
        intro l
        induction l with
        | nil => intro B; rfl
        | cons r l ih2 =>
          intro B
          rw [List.foldl_cons, ih2]
          split
          · exact monoAdd_length fw _ _ jt.ms B
          · rfl
      rw [classGo, ih, hfold]

theorem classPoly_length (c : Cert) (I J : ℤ) : (classPoly c I J).length = c.w + 1 := by
  rw [classPoly, classGo_length, zeros_length]

theorem classPoly_bern_eq (c : Cert) (I J hd ld hn ln m n : ℤ) :
    ph (bern hd ld hn ln (classPoly c I J)) (ld * n - ln * m) (hn * m - hd * n)
      = (hn * ld - ln * hd) ^ c.w * ph (classPoly c I J) m n := by
  rw [ph_bern_eq, classPoly_length, Nat.add_sub_cancel]

lemma monoWF_spec {w o u v fw : ℕ} {m : Mono} (h : monoWF w o u v fw m = true) :
    m.c.length = u ∧ m.d.length = v ∧ natSum m.c + natSum m.d = w ∧
      facProd (m.c ++ m.d) * (fw / facProd (m.c ++ m.d)) = fw := by
  rw [monoWF] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.2⟩

lemma certWF3_spec {c : Cert} (h : certWF3 c = true) :
    1 ≤ c.w ∧ 1 ≤ c.o ∧ 1 ≤ c.s ∧ 1 ≤ c.t0 ∧ 1 ≤ c.A ∧ 1 ≤ c.B ∧
      c.rows.length = c.jets.length ∧
      ∀ jt ∈ c.jets, ∀ m ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) m = true := by
  rw [certWF3, jetsWF] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun jt hjt m hm => h8 jt hjt m hm⟩

lemma ph_addAt (v M N : ℤ) : ∀ (i : ℕ) (A : List ℤ), i < A.length →
    ph (addAt i v A) M N = ph A M N + v * N ^ i * M ^ (A.length - 1 - i) := by
  intro i
  induction i with
  | zero =>
    intro A hi
    cases A with
    | nil => simp at hi
    | cons x xs =>
      simp only [addAt, ph_cons, List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, pow_zero]
      ring
  | succ i ih =>
    intro A hi
    cases A with
    | nil => simp at hi
    | cons x xs =>
      have hi' : i < xs.length := by
        simp only [List.length_cons] at hi; omega
      simp only [addAt, ph_cons, addAt_length, ih xs hi', List.length_cons]
      have : xs.length + 1 - 1 - (i + 1) = xs.length - 1 - i := by omega
      rw [this, pow_succ]
      ring

lemma ph_monoAdd (w o u v : ℕ) (neg : Bool) (C M N : ℤ) :
    ∀ (ms : List Mono) (A : List ℤ), A.length = w + 1 →
      (∀ m ∈ ms, monoWF w o u v (facN w) m = true) →
      ph (monoAdd (facN w) neg C ms A) M N = ph A M N + monoSpec (facN w) neg C M N ms := by
  intro ms
  induction ms with
  | nil => intro A _ _; simp [monoAdd, monoSpec]
  | cons m ms ih =>
    intro A hA hwf
    obtain ⟨-, -, hwt, -⟩ := monoWF_spec (hwf m (by simp))
    have hlt : natSum m.d < A.length := by omega
    have hex : A.length - 1 - natSum m.d = natSum m.c := by omega
    rw [monoAdd, ih _ (by rw [addAt_length]; exact hA) (fun x hx => hwf x (by simp [hx])),
      ph_addAt _ _ _ _ _ hlt, hex, monoSpec]
    ring

lemma ph_rowsFold (c : Cert) (I J M N : ℤ) (jt : Jet) (hwf : ∀ m ∈ jt.ms,
    monoWF c.w c.o jt.u jt.v (facN c.w) m = true) :
    ∀ (rs : List Row) (A : List ℤ), A.length = c.w + 1 →
      ph (rs.foldl (fun ac r =>
          if rowI c jt.u r.a == I && rowJ c jt.v r.b == J then
            monoAdd (facN c.w) (decide ((jt.u + jt.v) % 2 = 1)) ((r.cp : ℤ) - (r.cn : ℤ)) jt.ms ac
          else ac) A) M N
        = ph A M N + rowsSpec c (facN c.w) I J M N jt rs := by
  intro rs
  induction rs with
  | nil => intro A _; simp [rowsSpec]
  | cons r rs ih =>
    intro A hA
    rw [List.foldl_cons, rowsSpec]
    by_cases hc : (rowI c jt.u r.a == I && rowJ c jt.v r.b == J) = true
    · rw [if_pos hc, ih _ (by rw [monoAdd_length]; exact hA),
        ph_monoAdd c.w c.o jt.u jt.v _ _ _ _ jt.ms A hA hwf, if_pos hc]
      ring
    · rw [if_neg hc, ih _ hA, if_neg hc]
      ring

lemma ph_classGo (c : Cert) (I J M N : ℤ) :
    ∀ (js : List Jet) (rss : List (List Row)) (A : List ℤ), A.length = c.w + 1 →
      (∀ jt ∈ js, ∀ m ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) m = true) →
      ph (classGo c (facN c.w) I J js rss A) M N
        = ph A M N + classSpec c (facN c.w) I J M N js rss := by
  intro js
  induction js with
  | nil => intro rss A _ _; cases rss <;> simp [classGo, classSpec]
  | cons jt js ih =>
    intro rss A hA hwf
    cases rss with
    | nil => simp [classGo, classSpec]
    | cons rs rss =>
      rw [classGo, ih _ _ (by
        rw [show ∀ B : List ℤ, (rs.foldl (fun ac r =>
              if rowI c jt.u r.a == I && rowJ c jt.v r.b == J then
                monoAdd (facN c.w) (decide ((jt.u + jt.v) % 2 = 1))
                  ((r.cp : ℤ) - (r.cn : ℤ)) jt.ms ac
              else ac) B).length = B.length from ?_]
        · exact hA
        · intro B
          induction rs generalizing B with
          | nil => rfl
          | cons r rs ih2 =>
            rw [List.foldl_cons, ih2]
            split
            · exact monoAdd_length _ _ _ jt.ms B
            · rfl)
        (fun x hx => hwf x (by simp [hx])),
        ph_rowsFold c I J M N jt (hwf jt (by simp)) rs A hA, classSpec]
      ring

theorem ph_classPoly {c : Cert} (hwf : certWF3 c = true) (I J M N : ℤ) :
    ph (classPoly c I J) M N = classVal c I J M N := by
  obtain ⟨-, -, -, -, -, -, -, hjets⟩ := certWF3_spec hwf
  have hz : ph (zeros (c.w + 1)) M N = 0 := by
    have : ∀ n : ℕ, ph (zeros n) M N = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [zeros, ph_cons, ih]; ring
    exact this _
  rw [classPoly, classVal, ph_classGo c I J M N c.jets c.rows _ (zeros_length _) hjets, hz]
  ring

theorem ph_eq_zero_of_ratio {P : List ℤ} {xn xd m n : ℤ} (hxd : xd ≠ 0)
    (hr : n * xd = m * xn) (h : ph P xd xn = 0) : ph P m n = 0 := by
  have h1 : ph P (xd * m) (xd * n) = xd ^ (P.length - 1) * ph P m n := ph_smul P xd m n
  have h2 : ph P (m * xd) (m * xn) = m ^ (P.length - 1) * ph P xd xn := ph_smul P m xd xn
  rw [h, mul_zero] at h2
  rw [show xd * m = m * xd by ring, show xd * n = m * xn by rw [← hr]; ring, h2] at h1
  have := pow_ne_zero (P.length - 1) hxd
  rcases mul_eq_zero.mp h1.symm with h' | h'
  · exact absurd h' this
  · exact h'

def phR {R : Type*} [CommRing R] (P : List ℤ) (M N : R) : R :=
  match P with
  | [] => 0
  | p :: Q => (p : R) * M ^ Q.length + N * phR Q M N

lemma phR_intCast {R : Type*} [CommRing R] (P : List ℤ) (M N : ℤ) :
    ((ph P M N : ℤ) : R) = phR P (M : R) (N : R) := by
  induction P with
  | nil => simp [phR]
  | cons p Q ih => push_cast [ph_cons, phR, ← ih]; ring

theorem phR_ne_zero {R : Type*} [CommRing R] [CharZero R] {P : List ℤ} {M N : ℤ}
    (h : ph P M N ≠ 0) : phR P (M : R) (N : R) ≠ 0 := by
  rw [← phR_intCast]
  exact_mod_cast h

def pev {R : Type*} [CommRing R] (P : List ℤ) (x : R) : R :=
  match P with
  | [] => 0
  | p :: Q => (p : R) + x * pev Q x

theorem pev_eq_phR {F : Type*} [Field F] (P : List ℤ) (M N : F) (hM : M ≠ 0) :
    M ^ (P.length - 1) * pev P (N / M) = phR P M N := by
  induction P with
  | nil => simp [pev, phR]
  | cons p Q ih =>
    cases Q with
    | nil => simp [pev, phR]
    | cons q Q' =>
      have h1 : (q :: Q').length - 1 = Q'.length := rfl
      have h2 : (p :: q :: Q').length - 1 = Q'.length + 1 := rfl
      rw [h2, pev, phR, List.length_cons, ← ih, h1]
      field_simp
      ring

end JSP773.TriC3

end
end

/- TriC2 -/
section
noncomputable section

namespace JSP773.TriC2

open Polynomial JSP773.TriC0

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜]

private lemma ordInf_one' : RF.ordInf (1 : RatFunc 𝕜) = 0 := by
  rw [show (1 : RatFunc 𝕜) = RF.ofPoly 1 from (map_one _).symm, RF.ordInf_ofPoly]
  simp

lemma coord_ne {f : RatFunc 𝕜} {m : ℕ} (hm : 1 ≤ m) (hf : RF.ordInf f = -(m : ℤ)) :
    f ≠ 0 ∧ f - 1 ≠ 0 ∧ f + 1 ≠ 0 ∧ (f ^ 2 - 1 : RatFunc 𝕜) ≠ 0 := by
  have hz : RF.ordInf (0 : RatFunc 𝕜) = 0 := by
    unfold RF.ordInf RatFunc.intDegree
    simp [RatFunc.num_zero, RatFunc.denom_zero]
  have h0 : f ≠ 0 := by
    intro h
    rw [h, hz] at hf
    omega
  have h1 : f - 1 ≠ 0 := by
    intro h
    have hf1 : f = 1 := by linear_combination h
    rw [hf1, ordInf_one'] at hf
    omega
  have h2 : f + 1 ≠ 0 := by
    intro h
    have hf1 : f = -1 := by linear_combination h
    rw [hf1, RF.ordInf_neg, ordInf_one'] at hf
    omega
  refine ⟨h0, h1, h2, ?_⟩
  intro hc
  have hfac : (f - 1) * (f + 1) = 0 := by linear_combination hc
  rcases mul_eq_zero.1 hfac with h | h
  · exact h1 h
  · exact h2 h

private lemma mem_classesGo (c : Cert) : ∀ (js : List Jet) (rss : List (List Row)),
    js.length = rss.length → ∀ (k : ℕ) (r : Row), r ∈ rss.getD k [] →
      (TriC3.rowI c (js.getD k ⟨0, 0, []⟩).u r.a,
        TriC3.rowJ c (js.getD k ⟨0, 0, []⟩).v r.b) ∈ TriC3.classesGo c js rss
  | [], [], _, k, r, hr => by
      rw [List.getD_nil] at hr
      exact absurd hr (by simp)
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | jt :: js, rs :: rss, hlen, 0, r, hr => by
      rw [TriC3.classesGo, List.mem_append]
      refine Or.inl (List.mem_map.2 ⟨r, ?_, rfl⟩)
      simpa using hr
  | jt :: js, rs :: rss, hlen, k + 1, r, hr => by
      rw [TriC3.classesGo, List.mem_append]
      refine Or.inr ?_
      simp only [List.getD_cons_succ] at hr ⊢
      exact mem_classesGo c js rss (by simpa using hlen) k r hr

theorem slack_of_slackOK (c : Cert) (hlen : c.rows.length = c.jets.length)
    {ln ld hn hd : ℤ} (h : TriC3.slackOK c ln ld hn hd (-1) 1 = true) {m n : ℕ} (hm : 1 ≤ m)
    (hlo : ln * (m : ℤ) ≤ ld * (n : ℤ)) (hhi : hd * (n : ℤ) ≤ hn * (m : ℤ)) : SlackOK c m n := by
  intro k r hr
  have hmem : (TriC3.rowI c (c.jets.getD k ⟨0, 0, []⟩).u r.a,
      TriC3.rowJ c (c.jets.getD k ⟨0, 0, []⟩).v r.b) ∈ TriC3.rowClasses c := by
    rw [TriC3.rowClasses]
    exact mem_classesGo c c.jets c.rows hlen.symm k r hr
  have hmain := TriC3.slack_main h hmem (by exact_mod_cast hm : (0 : ℤ) < (m : ℤ)) hlo hhi
  rw [TriC3.rowI, TriC3.rowJ] at hmain
  rw [Iv, Jv]
  exact hmain

theorem exclusion_onePole (c : Cert) (hc : certOK c = true) {f g : RatFunc 𝕜} {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m < n)
    (hfreg : ∀ τ : 𝕜, RF.OrdGE τ 0 f) (hgreg : ∀ τ : 𝕜, RF.OrdGE τ 0 g)
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hslack : SlackOK c m n) {δ : 𝕜}
    (hmatch : ∀ τ : 𝕜, τ ≠ δ → (IsMarkC f τ ↔ IsMarkC g τ))
    (hmark : ∀ τ : 𝕜, IsMarkC f τ → IsMarkC g τ → RF.OrdGE τ 0 (Jval c f g))
    (hJne : Jval c f g ≠ 0) : False := by
  obtain ⟨hs, ht0, hA, hB, ho, hw3, hlen, hjets, hrows⟩ := certOK_spec hc
  obtain ⟨hfne, hf1, hf2, hfw⟩ := coord_ne hm hfinf
  obtain ⟨hgne, hg1, hg2, hgw⟩ := coord_ne (by omega : 1 ≤ n) hginf
  have hwz : ((c.w - 1 : ℕ) : ℤ) = (c.w : ℤ) - 1 := by
    have h1 : 1 ≤ c.w := by omega
    push_cast [Nat.cast_sub h1]
    ring
  have hef : ∀ τ : 𝕜, RF.OrdGE τ (-1) (ell f) := fun τ => (res_of τ hfne hf1 hf2).ordGE_neg_one
  have heg : ∀ τ : 𝕜, RF.OrdGE τ (-1) (ell g) := fun τ => (res_of τ hgne hg1 hg2).ordGE_neg_one

  have hfin : ∀ τ : 𝕜, τ ≠ δ → RF.OrdGE τ 0 (Jval c f g) := by
    intro τ hτ
    by_cases hmk : IsMarkC f τ
    · exact hmark τ hmk ((hmatch τ hτ).1 hmk)
    · have hmg : ¬ IsMarkC g τ := fun h2 => hmk ((hmatch τ hτ).2 h2)
      exact ordGE_Jval_regular c (hfreg τ) (hgreg τ)
        (ordGE_ell_of_not_mark (hfreg τ) hfne hf1 hf2 hmk)
        (ordGE_ell_of_not_mark (hgreg τ) hgne hg1 hg2 hmg)

  have hδ : RF.OrdGE δ (-((c.w - 1 : ℕ) : ℤ)) (Jval c f g) := by
    have hbound : RF.OrdGE δ (1 - (c.w : ℤ)) (Jval c f g) := by
      by_cases hmk : IsMarkC f δ
      · exact ordGE_Jval_lone c hjets (hfreg δ) (hgreg δ) (hef δ) (heg δ)
          (Or.inl (ordGE_pre_of_mark c.s c.A hs hA (hfreg δ) hfne hfw hmk))
      · by_cases hmg : IsMarkC g δ
        · exact ordGE_Jval_lone c hjets (hfreg δ) (hgreg δ) (hef δ) (heg δ)
            (Or.inr (ordGE_pre_of_mark c.t0 c.B ht0 hB (hgreg δ) hgne hgw hmg))
        · exact (ordGE_Jval_regular c (hfreg δ) (hgreg δ)
            (ordGE_ell_of_not_mark (hfreg δ) hfne hf1 hf2 hmk)
            (ordGE_ell_of_not_mark (hgreg δ) hgne hg1 hg2 hmg)).mono (by omega)
    exact hbound.mono (by omega)

  have hinf : RF.InfGE (((c.w - 1 : ℕ) : ℤ) + 1) (Jval c f g) := by
    refine (infGE_Jval c hjets hm (by omega) hfinf hginf hslack).mono ?_
    omega
  exact hJne (RF.eq_zero_of_orders _ δ (c.w - 1) hfin hδ hinf)

theorem exclusion_twoPole (c : Cert) (hc : certOK c = true) {f g : RatFunc 𝕜} {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m < n)
    (hfreg : ∀ τ : 𝕜, τ ≠ 0 → RF.OrdGE τ 0 f) (hgreg : ∀ τ : 𝕜, τ ≠ 0 → RF.OrdGE τ 0 g)
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hf0 : RF.ordAt 0 f = -(m : ℤ)) (hg0 : RF.ordAt 0 g = -(n : ℤ))
    (hslack : SlackOK c m n)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 → (IsMarkC f τ ↔ IsMarkC g τ))
    (hmark : ∀ τ : 𝕜, τ ≠ 0 → IsMarkC f τ → IsMarkC g τ → RF.OrdGE τ 0 (Jval c f g))
    (hJne : Jval c f g ≠ 0) : False := by
  obtain ⟨hs, ht0, hA, hB, ho, hw3, hlen, hjets, hrows⟩ := certOK_spec hc
  obtain ⟨hfne, hf1, hf2, hfw⟩ := coord_ne hm hfinf
  obtain ⟨hgne, hg1, hg2, hgw⟩ := coord_ne (by omega : 1 ≤ n) hginf

  have hfin : ∀ τ : 𝕜, τ ≠ 0 → RF.OrdGE τ 0 (Jval c f g) := by
    intro τ hτ
    by_cases hmk : IsMarkC f τ
    · exact hmark τ hτ hmk ((hmatch τ hτ).1 hmk)
    · have hmg : ¬ IsMarkC g τ := fun h2 => hmk ((hmatch τ hτ).2 h2)
      exact ordGE_Jval_regular c (hfreg τ hτ) (hgreg τ hτ)
        (ordGE_ell_of_not_mark (hfreg τ hτ) hfne hf1 hf2 hmk)
        (ordGE_ell_of_not_mark (hgreg τ hτ) hgne hg1 hg2 hmg)

  have hzero : RF.OrdGE 0 (-((c.w : ℤ) - ((n : ℤ) - (m : ℤ)))) (Jval c f g) :=
    (ordGE_Jval_pole c hjets hm (by omega) hf0 hg0 hslack).mono (by omega)
  have hinf : RF.InfGE (((c.w : ℤ) - ((n : ℤ) - (m : ℤ))) + 1) (Jval c f g) := by
    refine (infGE_Jval c hjets hm (by omega) hfinf hginf hslack).mono ?_
    have : (m : ℤ) < (n : ℤ) := by exact_mod_cast hmn
    omega
  exact hJne (RF.eq_zero_of_orders_two _ ((c.w : ℤ) - ((n : ℤ) - (m : ℤ))) hfin hzero hinf)

end JSP773.TriC2
end
end

/- TriC6Core -/
section
namespace JSP773.TriC6

open JSP773.TriC0 JSP773.TriC3

def addU : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addU p q

def scaleU (k : Int) : List Int → List Int
  | [] => []
  | a :: p => k * a :: scaleU k p

def mulU : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => addU (scaleU a q) (0 :: mulU p q)

def zerosU : Nat → List Int
  | 0 => []
  | n + 1 => 0 :: zerosU n

def monoU (j : Nat) (k : Int) : List Int := zerosU j ++ [k]

def dfU : Nat → List Int
  | 0 => [1]
  | n + 1 => mulU (dfU n) [-(n : Int), 1]

def ffU : List Nat → List Int
  | [] => [1]
  | i :: l => mulU (dfU i) (ffU l)

def addP : List (List Int) → List (List Int) → List (List Int)
  | [], Q => Q
  | P, [] => P
  | p :: P, q :: Q => addU p q :: addP P Q

def outerP (a b : List Int) : List (List Int) := a.map (fun z => scaleU z b)

def shiftP : Nat → List (List Int) → List (List Int)
  | 0, P => P
  | n + 1, P => [] :: shiftP n P

def monoP (i j : Nat) (k : Int) : List (List Int) := shiftP i [monoU j k]

def kappa (fw : Nat) (m : Mono) : Int :=
  ((m.zp : Int) - (m.zn : Int)) * ((fw / facProd (m.c ++ m.d) : Nat) : Int)

def descMono (fw : Nat) (m : Mono) : List (List Int) :=
  addP (outerP (scaleU (kappa fw m) (ffU m.c)) (ffU m.d))
    (monoP (natSum m.c) (natSum m.d) (-(kappa fw m)))

def descJet (fw : Nat) : List Mono → List (List Int)
  | [] => []
  | m :: ms => addP (descMono fw m) (descJet fw ms)

def isZeroU (p : List Int) : Bool := p.all (fun a => a == 0)

def isZeroP (P : List (List Int)) : Bool := P.all isZeroU

def descJetOK (w : Nat) (jt : Jet) : Bool := isZeroP (descJet (facN w) jt.ms)

def descOK (w : Nat) (js : List Jet) : Bool := js.all (descJetOK w)

theorem descOK_append (w : Nat) (a b : List Jet) :
    descOK w (a ++ b) = (descOK w a && descOK w b) :=
  List.all_append

def certDescOK (c : Cert) : Bool := descOK c.w c.jets

end JSP773.TriC6
end
