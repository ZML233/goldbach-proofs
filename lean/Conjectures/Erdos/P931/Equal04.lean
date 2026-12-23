import Conjectures.Erdos.P931.Equal03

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

/- EqBAM2Core -/
section
noncomputable section

namespace JSP773.EqBA2

open Finset

variable {ι : Type*}

structure Sys (ι : Type*) (k ℓ M N : ℕ) where

  E : Finset ι

  idx : ι → ℕ

  jdx : ι → ℕ

  qq : ι → ℕ
  hℓ : 3 ≤ ℓ
  hk : ℓ ≤ k
  hM : 1 ≤ M
  hidx : ∀ t ∈ E, idx t < k
  hjdx : ∀ t ∈ E, jdx t < ℓ
  hq : ∀ t ∈ E, 1 ≤ qq t

  hlevel : ∀ a < k, (E.filter fun t => idx t = a).card = M

  hglevel : ∀ b < ℓ, ∑ t ∈ E.filter (fun t => jdx t = b), (qq t : ℚ) ≤ (N : ℚ)

  hdeg : (ℓ - 1) * N = k * M

def nrm (k ℓ : ℕ) : ℚ := (((ℓ - 1).factorial : ℕ) : ℚ) / (((k - 1).factorial : ℕ) : ℚ)

lemma nrm_pos {k ℓ : ℕ} : 0 < nrm k ℓ := by
  rw [nrm]
  have h1 : (0 : ℚ) < (((ℓ - 1).factorial : ℕ) : ℚ) := by
    exact_mod_cast Nat.factorial_pos (ℓ - 1)
  have h2 : (0 : ℚ) < (((k - 1).factorial : ℕ) : ℚ) := by
    exact_mod_cast Nat.factorial_pos (k - 1)
  positivity

lemma nrm_self (k : ℕ) : nrm k k = 1 := by
  rw [nrm, div_self]
  have : (0 : ℚ) < (((k - 1).factorial : ℕ) : ℚ) := by exact_mod_cast Nat.factorial_pos (k - 1)
  exact ne_of_gt this

namespace Sys

variable {k ℓ M N : ℕ}

def rv (S : Sys ι k ℓ M N) (t : ι) : ℚ :=
  (Strict.dP ℓ (S.jdx t) : ℚ) / ((Strict.dP k (S.idx t) : ℚ) * (S.qq t : ℚ))

def S1 (S : Sys ι k ℓ M N) (a : ℕ) : ℚ := ∑ t ∈ S.E.filter (fun t => S.idx t = a), S.rv t

def S2 (S : Sys ι k ℓ M N) (a : ℕ) : ℚ := ∑ t ∈ S.E.filter (fun t => S.idx t = a), S.rv t ^ 2

def GDeficient (S : Sys ι k ℓ M N) : Prop :=
  ∃ b < ℓ, ∑ t ∈ S.E.filter (fun t => S.jdx t = b), (S.qq t : ℚ) < (N : ℚ)

lemma hk3 (S : Sys ι k ℓ M N) : 3 ≤ k := le_trans S.hℓ S.hk

lemma kQ_sub_one_pos (S : Sys ι k ℓ M N) : (0 : ℚ) < (k : ℚ) - 1 := by
  have : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast S.hk3
  linarith

def phi (S : Sys ι k ℓ M N) (t : ι) : ℚ := (S.qq t : ℚ) / |(Strict.dP ℓ (S.jdx t) : ℚ)|

lemma qq_pos (S : Sys ι k ℓ M N) {t : ι} (ht : t ∈ S.E) : (0 : ℚ) < (S.qq t : ℚ) := by
  have := S.hq t ht; exact_mod_cast this

lemma rv_ne_zero (S : Sys ι k ℓ M N) {t : ι} (ht : t ∈ S.E) : S.rv t ≠ 0 := by
  rw [rv]
  exact div_ne_zero (Strict.dP_ne_zero (S.hjdx t ht))
    (mul_ne_zero (Strict.dP_ne_zero (S.hidx t ht)) (ne_of_gt (S.qq_pos ht)))

lemma abs_rv (S : Sys ι k ℓ M N) {t : ι} (ht : t ∈ S.E) :
    |S.rv t| = |(Strict.dP ℓ (S.jdx t) : ℚ)| / (|(Strict.dP k (S.idx t) : ℚ)| * (S.qq t : ℚ)) := by
  rw [rv, abs_div, abs_mul, abs_of_pos (S.qq_pos ht)]

theorem abs_rv_le (S : Sys ι k ℓ M N) {t : ι} (ht : t ∈ S.E)
    (ha : S.idx t = 0 ∨ S.idx t = k - 1) : |S.rv t| ≤ nrm k ℓ := by
  have hi := S.hidx t ht
  have hj := S.hjdx t ht
  have hq := S.qq_pos ht
  have hq1 : (1 : ℚ) ≤ (S.qq t : ℚ) := by exact_mod_cast S.hq t ht
  have hD : |(Strict.dP k (S.idx t) : ℚ)| = (((k - 1).factorial : ℕ) : ℚ) := by
    rw [Strict.abs_dP hi]
    rcases ha with h | h <;> rw [h] <;> simp
  have hA : |(Strict.dP ℓ (S.jdx t) : ℚ)| ≤ (((ℓ - 1).factorial : ℕ) : ℚ) := by
    rw [Strict.abs_dP hj]
    exact_mod_cast Strict.fact_mul_le (show S.jdx t ≤ ℓ - 1 by omega)
  have hkf : (0 : ℚ) < (((k - 1).factorial : ℕ) : ℚ) := by
    exact_mod_cast Nat.factorial_pos (k - 1)
  have hlf : (0 : ℚ) ≤ (((ℓ - 1).factorial : ℕ) : ℚ) := by positivity
  have h1 : |(Strict.dP ℓ (S.jdx t) : ℚ)| * (((k - 1).factorial : ℕ) : ℚ)
      ≤ (((ℓ - 1).factorial : ℕ) : ℚ) * (((k - 1).factorial : ℕ) : ℚ) :=
    mul_le_mul_of_nonneg_right hA hkf.le
  have h3 : (((k - 1).factorial : ℕ) : ℚ)
      ≤ (((k - 1).factorial : ℕ) : ℚ) * (S.qq t : ℚ) := by nlinarith [hq1, hkf]
  have h2 := mul_le_mul_of_nonneg_left h3 hlf
  rw [S.abs_rv ht, hD, nrm, div_le_div_iff₀ (by positivity) hkf]
  linarith

theorem S2_endpoint_le (S : Sys ι k ℓ M N) {a : ℕ} (ha : a = 0 ∨ a = k - 1) :
    S.S2 a ≤ (M : ℚ) * nrm k ℓ ^ 2 := by
  have hk3 := S.hk3
  have hak : a < k := by rcases ha with rfl | rfl <;> omega
  have hb : ∀ t ∈ S.E.filter (fun t => S.idx t = a), S.rv t ^ 2 ≤ nrm k ℓ ^ 2 := by
    intro t ht
    rcases mem_filter.mp ht with ⟨htE, hta⟩
    have h := S.abs_rv_le htE (by rcases ha with rfl | rfl <;> simp [hta])
    nlinarith [abs_nonneg (S.rv t), sq_abs (S.rv t), nrm_pos (k := k) (ℓ := ℓ)]
  have := Finset.sum_le_card_nsmul _ _ _ hb
  rw [S.hlevel a hak, nsmul_eq_mul] at this
  exact this

end Sys

structure Tr {ι : Type*} {k ℓ M N : ℕ} (S : Sys ι k ℓ M N) (κ : ℚ) : Prop where

  kappa_nonneg : 0 ≤ κ

  conv : ∀ a < k, ((k : ℚ) - 1) * S.S2 a + κ * ((k : ℚ) - 1) * a * ((k : ℚ) - 1 - a)
      ≤ ((k : ℚ) - 1 - a) * S.S2 0 + a * S.S2 (k - 1)

  lin : ∀ a, a + 2 < k → S.S1 a - 2 * S.S1 (a + 1) + S.S1 (a + 2) = 0

  one : (S.E.filter fun t => S.rv t = 1).card ≤ M

  neg_one : (S.E.filter fun t => S.rv t = -1).card ≤ M

namespace Tr

variable {k ℓ M N : ℕ} {S : Sys ι k ℓ M N} {κ : ℚ}

theorem S2_le (T : Tr S κ) {a : ℕ} (ha : a < k) :
    S.S2 a ≤ (M : ℚ) * nrm k ℓ ^ 2 - κ * a * ((k : ℚ) - 1 - a) := by
  have hk1 := S.kQ_sub_one_pos
  have haQ : (a : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast ha
  have haQ0 : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
  have e0 := S.S2_endpoint_le (a := 0) (Or.inl rfl)
  have eN := S.S2_endpoint_le (a := k - 1) (Or.inr rfl)
  have hc := T.conv a ha
  have h3 : ((k : ℚ) - 1) * (S.S2 a + κ * a * ((k : ℚ) - 1 - a))
      ≤ ((k : ℚ) - 1) * ((M : ℚ) * nrm k ℓ ^ 2) := by nlinarith [e0, eN, hc]
  have := le_of_mul_le_mul_left h3 hk1
  linarith

end Tr

namespace Sys

variable {k ℓ M N : ℕ}

private lemma finset_amgm {T : Finset ι} (r : ι → ℚ) {B : ℚ} (hB : 0 < B)
    (hr : ∀ t ∈ T, r t ≠ 0) :
    (T.card : ℚ) * (3 / (2 * B)) - (∑ t ∈ T, r t ^ 2) / (2 * B ^ 3) ≤ ∑ t ∈ T, 1 / |r t| := by
  have h := Finset.sum_le_sum (fun t ht => Strict.inv_abs_ge (hr t ht) hB)
  refine le_trans (le_of_eq ?_) h
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]

lemma phi_eq (S : Sys ι k ℓ M N) {t : ι} (ht : t ∈ S.E) :
    S.phi t = (1 / |(Strict.dP k (S.idx t) : ℚ)|) * (1 / |S.rv t|) := by
  have hq := S.qq_pos ht
  have hA : |(Strict.dP ℓ (S.jdx t) : ℚ)| ≠ 0 := abs_ne_zero.mpr (Strict.dP_ne_zero (S.hjdx t ht))
  have hD : |(Strict.dP k (S.idx t) : ℚ)| ≠ 0 := abs_ne_zero.mpr (Strict.dP_ne_zero (S.hidx t ht))
  rw [phi, S.abs_rv ht]
  field_simp

theorem sum_phi_f_ge (S : Sys ι k ℓ M N) {κ : ℚ} (T : Tr S κ) :
    (M : ℚ) / nrm k ℓ * (∑ a ∈ range k, 1 / |(Strict.dP k a : ℚ)|)
        + (1 / |(Strict.dP k 1 : ℚ)|) * (κ * ((k : ℚ) - 2) / (2 * nrm k ℓ ^ 3))
      ≤ ∑ t ∈ S.E, S.phi t := by
  classical
  have hB := nrm_pos (k := k) (ℓ := ℓ)
  have hk3 := S.hk3

  have hfib : ∀ a < k, (M : ℚ) / nrm k ℓ + κ * a * ((k : ℚ) - 1 - a) / (2 * nrm k ℓ ^ 3)
      ≤ ∑ t ∈ S.E.filter (fun t => S.idx t = a), 1 / |S.rv t| := by
    intro a ha
    have h := finset_amgm (T := S.E.filter (fun t => S.idx t = a)) S.rv hB
      (fun t ht => S.rv_ne_zero (mem_filter.mp ht).1)
    rw [S.hlevel a ha] at h
    have h2 := T.S2_le ha
    have h3 : (S.S2 a) / (2 * nrm k ℓ ^ 3)
        ≤ ((M : ℚ) * nrm k ℓ ^ 2 - κ * a * ((k : ℚ) - 1 - a)) / (2 * nrm k ℓ ^ 3) :=
      div_le_div_of_nonneg_right h2 (by positivity)
    have h4 : (M : ℚ) * (3 / (2 * nrm k ℓ))
        - ((M : ℚ) * nrm k ℓ ^ 2 - κ * a * ((k : ℚ) - 1 - a)) / (2 * nrm k ℓ ^ 3)
        = (M : ℚ) / nrm k ℓ + κ * a * ((k : ℚ) - 1 - a) / (2 * nrm k ℓ ^ 3) := by
      field_simp
      ring
    rw [S2] at h3
    linarith

  have hgroup : ∑ a ∈ range k, ∑ t ∈ S.E.filter (fun t => S.idx t = a), S.phi t
      = ∑ t ∈ S.E, S.phi t :=
    Finset.sum_fiberwise_of_maps_to (fun t ht => mem_range.mpr (S.hidx t ht)) _
  rw [← hgroup]

  have hlev : ∀ a ∈ range k, (M : ℚ) / nrm k ℓ * (1 / |(Strict.dP k a : ℚ)|)
      + (if a = 1 then (1 / |(Strict.dP k 1 : ℚ)|) * (κ * ((k : ℚ) - 2) / (2 * nrm k ℓ ^ 3))
          else 0)
      ≤ ∑ t ∈ S.E.filter (fun t => S.idx t = a), S.phi t := by
    intro a ha
    have ha' := mem_range.mp ha
    have hD : (0 : ℚ) < 1 / |(Strict.dP k a : ℚ)| := by
      have := abs_ne_zero.mpr (Strict.dP_ne_zero (n := k) (i := a) ha')
      positivity
    have he : ∑ t ∈ S.E.filter (fun t => S.idx t = a), S.phi t
        = (1 / |(Strict.dP k a : ℚ)|) * ∑ t ∈ S.E.filter (fun t => S.idx t = a), 1 / |S.rv t| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rcases mem_filter.mp ht with ⟨htE, hta⟩
      rw [S.phi_eq htE, hta]
    rw [he]
    have hj := hfib a ha'
    have hmul := mul_le_mul_of_nonneg_left hj hD.le
    by_cases h1 : a = 1
    · subst h1
      refine le_trans (le_of_eq ?_) hmul
      have : ((1 : ℕ) : ℚ) = 1 := by norm_num
      rw [if_pos rfl, this]
      ring
    · rw [if_neg h1, add_zero]
      refine le_trans ?_ hmul
      have hnn : 0 ≤ κ * a * ((k : ℚ) - 1 - a) / (2 * nrm k ℓ ^ 3) := by
        have h5 : (0 : ℚ) ≤ (k : ℚ) - 1 - a := by
          have : (a : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast ha'
          linarith
        have := T.kappa_nonneg
        have h6 : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
        positivity
      nlinarith [hD]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hlev)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' (range k) 1
    (fun _ => (1 / |(Strict.dP k 1 : ℚ)|) * (κ * ((k : ℚ) - 2) / (2 * nrm k ℓ ^ 3))),
    if_pos (mem_range.mpr (by omega))]

theorem sum_phi_g_le (S : Sys ι k ℓ M N) :
    ∑ t ∈ S.E, S.phi t ≤ (N : ℚ) * ∑ b ∈ range ℓ, 1 / |(Strict.dP ℓ b : ℚ)| := by
  classical
  have hgroup : ∑ b ∈ range ℓ, ∑ t ∈ S.E.filter (fun t => S.jdx t = b), S.phi t
      = ∑ t ∈ S.E, S.phi t :=
    Finset.sum_fiberwise_of_maps_to (fun t ht => mem_range.mpr (S.hjdx t ht)) _
  rw [← hgroup, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  have hb' := mem_range.mp hb
  have hD : (0 : ℚ) < 1 / |(Strict.dP ℓ b : ℚ)| := by
    have := abs_ne_zero.mpr (Strict.dP_ne_zero (n := ℓ) (i := b) hb')
    positivity
  have he : ∑ t ∈ S.E.filter (fun t => S.jdx t = b), S.phi t
      = (1 / |(Strict.dP ℓ b : ℚ)|) * ∑ t ∈ S.E.filter (fun t => S.jdx t = b), (S.qq t : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rcases mem_filter.mp ht with ⟨_, htb⟩
    rw [phi, htb]
    ring
  rw [he, mul_comm (N : ℚ)]
  exact mul_le_mul_of_nonneg_left (S.hglevel b hb') hD.le

theorem sum_phi_g_lt (S : Sys ι k ℓ M N) (hdef : S.GDeficient) :
    ∑ t ∈ S.E, S.phi t < (N : ℚ) * ∑ b ∈ range ℓ, 1 / |(Strict.dP ℓ b : ℚ)| := by
  classical
  obtain ⟨b₀, hb₀, hlt⟩ := hdef
  have hgroup : ∑ b ∈ range ℓ, ∑ t ∈ S.E.filter (fun t => S.jdx t = b), S.phi t
      = ∑ t ∈ S.E, S.phi t :=
    Finset.sum_fiberwise_of_maps_to (fun t ht => mem_range.mpr (S.hjdx t ht)) _
  have hD : ∀ b < ℓ, (0 : ℚ) < 1 / |(Strict.dP ℓ b : ℚ)| := by
    intro b hb
    have := abs_ne_zero.mpr (Strict.dP_ne_zero (n := ℓ) (i := b) hb)
    positivity
  have he : ∀ b < ℓ, ∑ t ∈ S.E.filter (fun t => S.jdx t = b), S.phi t
      = (1 / |(Strict.dP ℓ b : ℚ)|) * ∑ t ∈ S.E.filter (fun t => S.jdx t = b), (S.qq t : ℚ) := by
    intro b _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rcases mem_filter.mp ht with ⟨_, htb⟩
    rw [phi, htb]
    ring
  rw [← hgroup, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun b hb => ?_) ⟨b₀, mem_range.mpr hb₀, ?_⟩
  · have hb' := mem_range.mp hb
    rw [he b hb', mul_comm (N : ℚ)]
    exact mul_le_mul_of_nonneg_left (S.hglevel b hb') (hD b hb').le
  · rw [he b₀ hb₀, mul_comm (N : ℚ)]
    exact mul_lt_mul_of_pos_left hlt (hD b₀ hb₀)

theorem false_of_lt (S : Sys ι k ℓ M N) (hkl : ℓ < k) {κ : ℚ} (T : Tr S κ)
    (hstr : 0 < κ ∨ S.GDeficient) : False := by
  classical
  have hB := nrm_pos (k := k) (ℓ := ℓ)
  have hk3 := S.hk3
  have hl3 := S.hℓ
  have hsumk : ∑ a ∈ range k, 1 / |(Strict.dP k a : ℚ)|
      = 2 ^ (k - 1) / (((k - 1).factorial : ℕ) : ℚ) := by
    have := Strict.sum_inv_abs_dP (k - 1)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hsuml : ∑ b ∈ range ℓ, 1 / |(Strict.dP ℓ b : ℚ)|
      = 2 ^ (ℓ - 1) / (((ℓ - 1).factorial : ℕ) : ℚ) := by
    have := Strict.sum_inv_abs_dP (ℓ - 1)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hd1 : (0 : ℚ) < 1 / |(Strict.dP k 1 : ℚ)| := by
    have := abs_ne_zero.mpr (Strict.dP_ne_zero (n := k) (i := 1) (by omega))
    positivity
  have hf := S.sum_phi_f_ge T

  have hmain : (M : ℚ) / nrm k ℓ * (∑ a ∈ range k, 1 / |(Strict.dP k a : ℚ)|)
      < (N : ℚ) * ∑ b ∈ range ℓ, 1 / |(Strict.dP ℓ b : ℚ)| := by
    rcases hstr with hκ | hdef
    · have hgain : 0 < (1 / |(Strict.dP k 1 : ℚ)|) * (κ * ((k : ℚ) - 2) / (2 * nrm k ℓ ^ 3)) := by
        have hk2 : (0 : ℚ) < (k : ℚ) - 2 := by
          have : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk3
          linarith
        positivity
      have hg := S.sum_phi_g_le
      linarith
    · have hgain : 0 ≤ (1 / |(Strict.dP k 1 : ℚ)|) * (κ * ((k : ℚ) - 2) / (2 * nrm k ℓ ^ 3)) := by
        have hk2 : (0 : ℚ) ≤ (k : ℚ) - 2 := by
          have : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk3
          linarith
        have := T.kappa_nonneg
        positivity
      have hg := S.sum_phi_g_lt hdef
      linarith

  have hkf : (0 : ℚ) < (((k - 1).factorial : ℕ) : ℚ) := by
    exact_mod_cast Nat.factorial_pos (k - 1)
  have hlf : (0 : ℚ) < (((ℓ - 1).factorial : ℕ) : ℚ) := by
    exact_mod_cast Nat.factorial_pos (ℓ - 1)
  rw [hsumk, hsuml] at hmain
  have he : (M : ℚ) / nrm k ℓ * (2 ^ (k - 1) / (((k - 1).factorial : ℕ) : ℚ))
      = (M : ℚ) * 2 ^ (k - 1) / (((ℓ - 1).factorial : ℕ) : ℚ) := by
    rw [nrm]
    field_simp
  rw [he] at hmain
  have hltQ : (M : ℚ) * 2 ^ (k - 1) < (N : ℚ) * 2 ^ (ℓ - 1) := by
    rw [mul_div_assoc'] at hmain
    exact (div_lt_div_iff_of_pos_right hlf).mp hmain
  have hltN : M * 2 ^ (k - 1) < N * 2 ^ (ℓ - 1) := by exact_mod_cast hltQ
  exact Strict.final_arith S.hℓ hkl S.hM S.hdeg hltN

theorem affine (S : Sys ι k ℓ M N) {κ : ℚ} (T : Tr S κ) {a : ℕ} (ha : a < k) :
    S.S1 a = S.S1 0 + a * (S.S1 1 - S.S1 0) := by
  have step : ∀ b, b + 1 < k → S.S1 (b + 1) - S.S1 b = S.S1 1 - S.S1 0 := by
    intro b
    induction b with
    | zero => intro _; norm_num
    | succ b ih =>
      intro hb
      have h := T.lin b (by omega)
      have := ih (by omega)
      linarith
  induction a with
  | zero => norm_num
  | succ a ih =>
    have h1 := step a (by omega)
    have h2 := ih (by omega)
    push_cast
    rw [show S.S1 (a + 1) = S.S1 a + (S.S1 1 - S.S1 0) by linarith, h2]
    ring

theorem sum_weight_g_lt (S : Sys ι k ℓ M N) (hdef : S.GDeficient) (w : ℕ → ℚ)
    (hw : ∀ b < ℓ, 0 < w b) :
    ∑ t ∈ S.E, w (S.jdx t) * (S.qq t : ℚ) < (N : ℚ) * ∑ b ∈ range ℓ, w b := by
  classical
  obtain ⟨b₀, hb₀, hlt⟩ := hdef
  have hgroup : ∑ b ∈ range ℓ, ∑ t ∈ S.E.filter (fun t => S.jdx t = b), w (S.jdx t) * (S.qq t : ℚ)
      = ∑ t ∈ S.E, w (S.jdx t) * (S.qq t : ℚ) :=
    Finset.sum_fiberwise_of_maps_to (fun t ht => mem_range.mpr (S.hjdx t ht)) _
  have he : ∀ b < ℓ, ∑ t ∈ S.E.filter (fun t => S.jdx t = b), w (S.jdx t) * (S.qq t : ℚ)
      = w b * ∑ t ∈ S.E.filter (fun t => S.jdx t = b), (S.qq t : ℚ) := by
    intro b _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]
  rw [← hgroup, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun b hb => ?_) ⟨b₀, mem_range.mpr hb₀, ?_⟩
  · have hb' := mem_range.mp hb
    rw [he b hb', mul_comm (N : ℚ)]
    exact mul_le_mul_of_nonneg_left (S.hglevel b hb') (hw b hb').le
  · rw [he b₀ hb₀, mul_comm (N : ℚ)]
    exact mul_lt_mul_of_pos_left hlt (hw b₀ hb₀)

def toCfg (S : Sys ι k k M N) {κ : ℚ} (T : Tr S κ) (hκ : κ = 0) (hdef : S.GDeficient) :
    EqBA1.Cfg ι k M N where
  E := S.E
  idx := S.idx
  jdx := S.jdx
  qq := S.qq
  r := S.rv
  hk := S.hℓ
  hm := S.hM
  hdeg := S.hdeg
  hq := S.hq
  hidx := S.hidx
  hjdx := S.hjdx
  hlevel := S.hlevel
  hglt := fun w hw => S.sum_weight_g_lt hdef w hw
  hsq := fun a ha => by
    have := T.S2_le ha
    rw [hκ, nrm_self] at this
    simpa [S2] using (by linarith : S.S2 a ≤ (M : ℚ))
  hconv := fun a ha => by
    have := T.conv a ha
    rw [hκ] at this
    simpa [S2] using (by linarith : ((k : ℚ) - 1) * S.S2 a
      ≤ ((k : ℚ) - 1 - a) * S.S2 0 + a * S.S2 (k - 1))
  haff := fun a ha => by simpa [S1] using S.affine T ha
  hone := T.one
  honeg := T.neg_one
  hr := fun t ht => by
    rw [rv, div_mul_cancel₀]
    exact mul_ne_zero (Strict.dP_ne_zero (S.hidx t ht)) (ne_of_gt (S.qq_pos ht))

private lemma sum_levels (S : Sys ι k ℓ M N) (v : ℕ → ℚ) :
    ∑ t ∈ S.E, v (S.idx t) = ∑ a ∈ range k, (M : ℚ) * v a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := range k) (g := S.idx)
    (fun t ht => mem_range.mpr (S.hidx t ht)) (fun t => v (S.idx t))]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_congr rfl (fun t ht => by rw [(mem_filter.mp ht).2]
      : ∀ t ∈ S.E.filter (fun t => S.idx t = a), v (S.idx t) = v a),
    Finset.sum_const, S.hlevel a (mem_range.mp ha), nsmul_eq_mul]

private lemma sum_levels_sq_lt (S : Sys ι k k M N) {κ : ℚ} (T : Tr S κ) (hκ : 0 < κ)
    (B : ℕ → ℚ) (hB : ∀ a < k, 0 ≤ B a)
    (hint : ∃ a, 0 < a ∧ a + 1 < k ∧ 0 < B a) :
    ∑ t ∈ S.E, B (S.idx t) * S.rv t ^ 2 < ∑ a ∈ range k, (M : ℚ) * B a := by
  classical
  obtain ⟨a₀, ha₀pos, ha₀lt, ha₀B⟩ := hint
  have hgroup : ∑ a ∈ range k, ∑ t ∈ S.E.filter (fun t => S.idx t = a),
        B (S.idx t) * S.rv t ^ 2 = ∑ t ∈ S.E, B (S.idx t) * S.rv t ^ 2 :=
    Finset.sum_fiberwise_of_maps_to (fun t ht => mem_range.mpr (S.hidx t ht)) _
  have he : ∀ a, ∑ t ∈ S.E.filter (fun t => S.idx t = a), B (S.idx t) * S.rv t ^ 2
      = B a * S.S2 a := by
    intro a
    rw [S2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]
  have hS2 : ∀ a < k, S.S2 a ≤ (M : ℚ) - κ * a * ((k : ℚ) - 1 - a) := by
    intro a ha
    have h := T.S2_le ha
    rwa [nrm_self, one_pow, mul_one] at h
  have hkey : ∀ a < k, B a * S.S2 a ≤ (M : ℚ) * B a := by
    intro a ha
    have h := hS2 a ha
    have hnn : 0 ≤ κ * a * ((k : ℚ) - 1 - a) := by
      have h5 : (0 : ℚ) ≤ (k : ℚ) - 1 - a := by
        have : (a : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast (show a + 1 ≤ k by omega)
        linarith
      have h6 : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
      positivity
    nlinarith [hB a ha, h, hnn]
  have hstrict : B a₀ * S.S2 a₀ < (M : ℚ) * B a₀ := by
    have ha₀k : a₀ < k := by omega
    have h := hS2 a₀ ha₀k
    have hpos : 0 < κ * a₀ * ((k : ℚ) - 1 - a₀) := by
      have h5 : (0 : ℚ) < (k : ℚ) - 1 - a₀ := by
        have : (a₀ : ℚ) + 1 + 1 ≤ (k : ℚ) := by
          exact_mod_cast (show a₀ + 1 + 1 ≤ k by omega)
        linarith
      have h6 : (0 : ℚ) < (a₀ : ℚ) := by exact_mod_cast ha₀pos
      positivity
    nlinarith [ha₀B, h, hpos, mul_pos ha₀B hpos]
  rw [← hgroup]
  refine Finset.sum_lt_sum (fun a ha => ?_) ⟨a₀, mem_range.mpr (by omega), ?_⟩
  · rw [he a]; exact hkey a (mem_range.mp ha)
  · rw [he a₀]; exact hstrict

private lemma card_sq_one (S : Sys ι k ℓ M N) {κ : ℚ} (T : Tr S κ) :
    ((S.E.filter fun t => S.rv t ^ 2 = 1).card : ℚ) ≤ 2 * M := by
  classical
  have hsub : S.E.filter (fun t => S.rv t ^ 2 = 1)
      ⊆ (S.E.filter fun t => S.rv t = 1) ∪ (S.E.filter fun t => S.rv t = -1) := by
    intro t ht
    rcases mem_filter.mp ht with ⟨htE, hr⟩
    have : (S.rv t - 1) * (S.rv t + 1) = 0 := by nlinarith [hr]
    rcases mul_eq_zero.mp this with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨htE, by linarith⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨htE, by linarith⟩)
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : (S.E.filter fun t => S.rv t = 1).card
      + (S.E.filter fun t => S.rv t = -1).card ≤ 2 * M := by
    have := T.one; have := T.neg_one; omega
  have : (S.E.filter fun t => S.rv t ^ 2 = 1).card ≤ 2 * M := le_trans h1 h2
  exact_mod_cast this

theorem false_of_weights (S : Sys ι k ℓ M N) {κ : ℚ} (T : Tr S κ) (hκ : 0 < κ) (hℓk : ℓ = k)
    (A B R : ℕ → ℚ) (D : ℚ)
    (hA : ∀ b < k, 0 < A b) (hB : ∀ a < k, 0 ≤ B a) (hD : 0 ≤ D)
    (hint : ∃ a, 0 < a ∧ a + 1 < k ∧ 0 < B a)
    (h1 : ∀ a < k, ∀ b < k, ∀ q : ℕ, 1 ≤ q →
      R a ≤ A b * q + B a * (EqBA1.Cfg.wt k a / (q * EqBA1.Cfg.wt k b)) ^ 2
        + (if (k - 1).choose a = q * (k - 1).choose b then D else 0))
    (h2 : 2 * D * ((k : ℚ) - 1)
      ≤ ((k : ℚ) - 1) * (∑ a ∈ range k, R a - ∑ a ∈ range k, B a) - k * ∑ b ∈ range k, A b) :
    False := by
  classical
  subst hℓk

  have hrW : ∀ t ∈ S.E, S.rv t ^ 2 * ((S.qq t : ℚ) * EqBA1.Cfg.wt ℓ (S.jdx t)) ^ 2
      = EqBA1.Cfg.wt ℓ (S.idx t) ^ 2 := by
    intro t ht
    have hi := S.hidx t ht
    have hj := S.hjdx t ht
    have hrv : S.rv t * ((Strict.dP ℓ (S.idx t) : ℚ) * (S.qq t : ℚ))
        = (Strict.dP ℓ (S.jdx t) : ℚ) := by
      rw [rv, div_mul_cancel₀]
      exact mul_ne_zero (Strict.dP_ne_zero hi) (ne_of_gt (S.qq_pos ht))
    have key' : S.rv t ^ 2 * (Strict.dP ℓ (S.idx t) : ℚ) ^ 2 * (S.qq t : ℚ) ^ 2
        = (Strict.dP ℓ (S.jdx t) : ℚ) ^ 2 := by rw [← hrv]; ring
    have e1 := EqBA1.Cfg.dP_sq_choose (k := ℓ) (x := S.idx t) hi
    have e2 := EqBA1.Cfg.dP_sq_choose (k := ℓ) (x := S.jdx t) hj
    have hdi : (Strict.dP ℓ (S.idx t) : ℚ) ^ 2 ≠ 0 := pow_ne_zero _ (Strict.dP_ne_zero hi)
    apply mul_left_cancel₀ hdi
    simp only [EqBA1.Cfg.wt] at *
    linear_combination ((((ℓ - 1).choose (S.jdx t) : ℕ) : ℚ)) ^ 2 * key' + e2 - e1

  have hpt : ∀ t ∈ S.E, R (S.idx t) ≤ A (S.jdx t) * (S.qq t : ℚ) + B (S.idx t) * S.rv t ^ 2
      + (if S.rv t ^ 2 = 1 then D else 0) := by
    intro t ht
    have hi := S.hidx t ht
    have hj := S.hjdx t ht
    have hq := S.hq t ht
    have hwb : 0 < EqBA1.Cfg.wt ℓ (S.jdx t) := EqBA1.Cfg.wt_pos hj
    have hqne : ((S.qq t : ℚ) * EqBA1.Cfg.wt ℓ (S.jdx t)) ≠ 0 := by
      have := S.qq_pos ht
      positivity
    have hratio : (EqBA1.Cfg.wt ℓ (S.idx t) / ((S.qq t : ℚ) * EqBA1.Cfg.wt ℓ (S.jdx t))) ^ 2
        = S.rv t ^ 2 := by
      rw [div_pow, eq_comm, eq_div_iff (pow_ne_zero 2 hqne)]
      exact hrW t ht
    have hind : (if (ℓ - 1).choose (S.idx t) = S.qq t * (ℓ - 1).choose (S.jdx t) then D else 0)
        ≤ (if S.rv t ^ 2 = 1 then D else 0) := by
      split_ifs with h1' h2'
      · exact le_refl D
      · exfalso
        apply h2'
        have hw : EqBA1.Cfg.wt ℓ (S.idx t) = (S.qq t : ℚ) * EqBA1.Cfg.wt ℓ (S.jdx t) := by
          rw [EqBA1.Cfg.wt, EqBA1.Cfg.wt, h1']; push_cast; ring
        rw [← hratio, hw, div_self hqne, one_pow]
      · exact hD
      · exact le_refl 0
    have := h1 (S.idx t) hi (S.jdx t) hj (S.qq t) hq
    rw [hratio] at this
    exact this.trans (by linarith [hind])
  have hsum : ∑ t ∈ S.E, R (S.idx t)
      ≤ ∑ t ∈ S.E, (A (S.jdx t) * (S.qq t : ℚ)) + ∑ t ∈ S.E, B (S.idx t) * S.rv t ^ 2
        + ∑ t ∈ S.E, (if S.rv t ^ 2 = 1 then D else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hpt
  have hL : ∑ t ∈ S.E, R (S.idx t) = ∑ a ∈ range ℓ, (M : ℚ) * R a := S.sum_levels R

  have hAsum : ∑ t ∈ S.E, (A (S.jdx t) * (S.qq t : ℚ)) ≤ (N : ℚ) * ∑ b ∈ range ℓ, A b := by
    have hgroup : ∑ b ∈ range ℓ, ∑ t ∈ S.E.filter (fun t => S.jdx t = b),
          A (S.jdx t) * (S.qq t : ℚ) = ∑ t ∈ S.E, A (S.jdx t) * (S.qq t : ℚ) :=
      Finset.sum_fiberwise_of_maps_to (fun t ht => mem_range.mpr (S.hjdx t ht)) _
    rw [← hgroup, Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    have hb' := mem_range.mp hb
    have he : ∑ t ∈ S.E.filter (fun t => S.jdx t = b), A (S.jdx t) * (S.qq t : ℚ)
        = A b * ∑ t ∈ S.E.filter (fun t => S.jdx t = b), (S.qq t : ℚ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]
    rw [he, mul_comm (N : ℚ)]
    exact mul_le_mul_of_nonneg_left (S.hglevel b hb') (hA b hb').le
  have hBsum := S.sum_levels_sq_lt T hκ B hB hint
  have hDsum : ∑ t ∈ S.E, (if S.rv t ^ 2 = 1 then D else 0) ≤ 2 * M * D := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (S.card_sq_one T) hD
  set SR := ∑ a ∈ range ℓ, R a with hSR
  set SA := ∑ b ∈ range ℓ, A b with hSA
  set SB := ∑ a ∈ range ℓ, B a with hSB
  have eR : ∑ a ∈ range ℓ, (M : ℚ) * R a = M * SR := by rw [hSR, Finset.mul_sum]
  have eB : ∑ a ∈ range ℓ, (M : ℚ) * B a = M * SB := by rw [hSB, Finset.mul_sum]
  rw [eR] at hL
  rw [eB] at hBsum
  have hchain : (M : ℚ) * SR < (N : ℚ) * SA + M * SB + 2 * M * D := by
    rw [← hL]; linarith [hsum, hAsum, hBsum, hDsum]
  have hK : (0 : ℚ) < (ℓ : ℚ) - 1 := S.kQ_sub_one_pos
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast S.hM
  have hdegQ : ((ℓ : ℚ) - 1) * (N : ℚ) = (ℓ : ℚ) * (M : ℚ) := by
    have hc : (((ℓ - 1) * N : ℕ) : ℚ) = ((ℓ * M : ℕ) : ℚ) := by rw [S.hdeg]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 1 ≤ ℓ by omega), Nat.cast_one] at hc
    exact hc
  have e1 : ((ℓ : ℚ) - 1) * ((M : ℚ) * SR) < ((ℓ : ℚ) - 1) * ((N : ℚ) * SA)
      + ((ℓ : ℚ) - 1) * ((M : ℚ) * SB) + ((ℓ : ℚ) - 1) * (2 * (M : ℚ) * D) := by
    nlinarith [hchain, hK]
  have e2 : ((ℓ : ℚ) - 1) * ((N : ℚ) * SA) = (ℓ : ℚ) * (M : ℚ) * SA := by
    rw [← mul_assoc, hdegQ]
  have e3 : (M : ℚ) * (2 * D * ((ℓ : ℚ) - 1))
      ≤ (M : ℚ) * (((ℓ : ℚ) - 1) * (SR - SB) - (ℓ : ℚ) * SA) :=
    mul_le_mul_of_nonneg_left h2 hMpos.le
  rw [e2] at e1
  linarith [e1, e3]

end Sys

end JSP773.EqBA2
end
end

/- EqBAM2Uni -/
section
noncomputable section

namespace JSP773.EqBA2

open Finset

open JSP773.EqBA1.Cfg (wt)

namespace Uni

def Wq (k d : ℕ) : ℚ := (((k - 1).choose d : ℕ) : ℚ)

def dst (k a : ℕ) : ℕ := min a (k - 1 - a)

def bk (k a : ℕ) : ℕ := min (dst k a) 4

def Aval : ℕ → ℚ := fun e =>
  if e = 0 then 1 else if e = 1 then 2 else if e = 2 then 13 / 4 else if e = 3 then 9 / 2
  else 23 / 4

def Rval : ℕ → ℚ := fun e =>
  if e = 0 then 2 else if e = 1 then 13 / 4 else if e = 2 then 9 / 2 else 23 / 4

def Bval (k : ℕ) : ℕ → ℚ := fun e =>
  if e = 0 then 0 else if e ≤ 3 then 1 / 4 else 20 / ((k : ℚ) - 4) ^ 2

lemma Aval_pos (e : ℕ) : 0 < Aval e := by
  rw [Aval]; split_ifs <;> norm_num

lemma Aval_ge_one (e : ℕ) : 1 ≤ Aval e := by
  rw [Aval]; split_ifs <;> norm_num

lemma Bval_nonneg {k : ℕ} (hk : 13 ≤ k) (e : ℕ) : 0 ≤ Bval k e := by
  have h4 : (0 : ℚ) < (k : ℚ) - 4 := by
    have : (13 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith
  rw [Bval]; split_ifs <;> [norm_num; norm_num; positivity]

lemma Rval_le_max (e : ℕ) : Rval e ≤ 23 / 4 := by
  rw [Rval]; split_ifs <;> norm_num

lemma Rval_le_Aval {e e' : ℕ} (h : e < e') (h' : e' ≤ 4) : Rval e ≤ Aval e' := by
  interval_cases e' <;> interval_cases e <;> norm_num [Rval, Aval]

lemma Rval_le_two_Aval {e : ℕ} (h : e ≤ 4) : Rval e ≤ 2 * Aval e := by
  interval_cases e <;> norm_num [Rval, Aval]

lemma Rval_le_one {k e : ℕ} (h : e ≤ 3) : Rval e ≤ Aval e + Bval k e + 1 := by
  interval_cases e <;> norm_num [Rval, Aval, Bval]

lemma Wq_pos {k d : ℕ} (hd : d < k) : 0 < Wq k d := by
  have h : 0 < (k - 1).choose d := Nat.choose_pos (by omega)
  rw [Wq]; exact_mod_cast h

lemma Wq_zero (k : ℕ) : Wq k 0 = 1 := by
  rw [Wq, Nat.choose_zero_right]; norm_num

lemma Wq_step {k d : ℕ} (hd : d + 1 ≤ k - 1) :
    ((d : ℚ) + 1) * Wq k (d + 1) = ((k : ℚ) - 1 - d) * Wq k d := by
  have h := Nat.choose_succ_right_eq (k - 1) d
  have hc : (((k - 1).choose (d + 1) * (d + 1) : ℕ) : ℚ)
      = (((k - 1).choose d * (k - 1 - d) : ℕ) : ℚ) := by rw [h]
  push_cast [Nat.cast_sub (show d ≤ k - 1 by omega), Nat.cast_sub (show 1 ≤ k by omega)] at hc
  rw [Wq, Wq]
  linarith [hc]

lemma Wq_one {k : ℕ} (hk : 13 ≤ k) : Wq k 1 = (k : ℚ) - 1 := by
  have h := Wq_step (k := k) (d := 0) (by omega)
  rw [Wq_zero] at h
  push_cast at h
  linarith [h]

lemma Wq_two {k : ℕ} (hk : 13 ≤ k) : 2 * Wq k 2 = ((k : ℚ) - 2) * Wq k 1 := by
  have h := Wq_step (k := k) (d := 1) (by omega)
  push_cast at h
  linarith [h]

lemma Wq_three {k : ℕ} (hk : 13 ≤ k) : 3 * Wq k 3 = ((k : ℚ) - 3) * Wq k 2 := by
  have h := Wq_step (k := k) (d := 2) (by omega)
  push_cast at h
  linarith [h]

lemma Wq_four {k : ℕ} (hk : 13 ≤ k) : 4 * Wq k 4 = ((k : ℚ) - 4) * Wq k 3 := by
  have h := Wq_step (k := k) (d := 3) (by omega)
  push_cast at h
  linarith [h]

lemma choose_mono {N r s : ℕ} (hrs : r ≤ s) (hs : 2 * s ≤ N) :
    N.choose r ≤ N.choose s := by
  induction s with
  | zero => simp_all
  | succ s ih =>
      rcases Nat.lt_or_ge r (s + 1) with h | h
      · exact le_trans (ih (by omega) (by omega))
          (Nat.choose_le_succ_of_lt_half_left (by omega))
      · rw [show r = s + 1 by omega]

lemma Wq_mono {k r s : ℕ} (hrs : r ≤ s) (hs : 2 * s ≤ k - 1) : Wq k r ≤ Wq k s := by
  have h := choose_mono (N := k - 1) hrs hs
  rw [Wq, Wq]; exact_mod_cast h

lemma wt_eq_Wq {k a : ℕ} (ha : a < k) : wt k a = Wq k (dst k a) := by
  rw [wt, Wq, dst]
  rcases le_or_gt a (k - 1 - a) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega), Nat.choose_symm (by omega)]

lemma dst_le_half {k a : ℕ} (ha : a < k) : 2 * dst k a ≤ k - 1 := by
  rw [dst]; omega

lemma dst_lt {k a : ℕ} (ha : a < k) : dst k a < k := by rw [dst]; omega

lemma Aval0 : Aval 0 = 1 := by norm_num [Aval]
lemma Aval1 : Aval 1 = 2 := by norm_num [Aval]
lemma Aval2 : Aval 2 = 13 / 4 := by norm_num [Aval]
lemma Aval3 : Aval 3 = 9 / 2 := by norm_num [Aval]
lemma Aval4 : Aval 4 = 23 / 4 := by norm_num [Aval]
lemma Rval1 : Rval 1 = 13 / 4 := by norm_num [Rval]
lemma Rval2 : Rval 2 = 9 / 2 := by norm_num [Rval]
lemma Rval4 : Rval 4 = 23 / 4 := by norm_num [Rval]
lemma Bval_mid {k e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 3) : Bval k e = 1 / 4 := by
  rw [Bval]; rw [if_neg (by omega), if_pos h2]
lemma Bval_four {k : ℕ} : Bval k 4 = 20 / ((k : ℚ) - 4) ^ 2 := by
  rw [Bval]; norm_num

lemma choose_eq_dst {k a : ℕ} (ha : a < k) :
    (k - 1).choose a = (k - 1).choose (dst k a) := by
  rw [dst]
  rcases le_or_gt a (k - 1 - a) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega), Nat.choose_symm (by omega)]

lemma ratio_step {Rv Av Bv x y ρ : ℚ} {q : ℕ} (hq : 1 ≤ q)
    (hy : 0 < y) (hBv : 0 ≤ Bv) (hρ : 0 ≤ ρ) (hxy : ρ * y ≤ x)
    (h : Rv ≤ Av * q + Bv * (ρ / q) ^ 2) :
    Rv ≤ Av * q + Bv * (x / ((q : ℚ) * y)) ^ 2 := by
  have hQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
  have hpos : (0 : ℚ) < (q : ℚ) * y := by positivity
  have e1 : ρ / (q : ℚ) = (ρ * y) / ((q : ℚ) * y) := by field_simp
  have e2 : (ρ * y) / ((q : ℚ) * y) ≤ x / ((q : ℚ) * y) := by gcongr
  have e3 : (ρ / (q : ℚ)) ^ 2 ≤ (x / ((q : ℚ) * y)) ^ 2 := by
    rw [e1]; exact pow_le_pow_left₀ (by positivity) e2 2
  nlinarith [mul_le_mul_of_nonneg_left e3 hBv]

lemma base_10 {q : ℕ} (hq : 1 ≤ q) (hq5 : q ≤ 5) :
    (13 / 4 : ℚ) ≤ 1 * q + 1 / 4 * ((12 : ℚ) / q) ^ 2 := by
  interval_cases q <;> norm_num

lemma base_20 {q : ℕ} (hq : 1 ≤ q) (hq5 : q ≤ 5) :
    (9 / 2 : ℚ) ≤ 1 * q + 1 / 4 * ((66 : ℚ) / q) ^ 2 := by
  interval_cases q <;> norm_num

lemma base_21 {q : ℕ} (hq : 1 ≤ q) (hq5 : q ≤ 5) :
    (9 / 2 : ℚ) ≤ 2 * q + 1 / 4 * ((11 / 2 : ℚ) / q) ^ 2 := by
  interval_cases q <;> norm_num

lemma base_30 {c : ℚ} (hc : 1 / 4 ≤ c) {q : ℕ} (hq : 1 ≤ q) (hq5 : q ≤ 5) :
    (23 / 4 : ℚ) ≤ 1 * q + c * ((220 : ℚ) / q) ^ 2 := by
  have hsq : ∀ r : ℕ, 1 ≤ r → r ≤ 5 → (0 : ℚ) ≤ ((220 : ℚ) / r) ^ 2 := by
    intro r _ _; positivity
  interval_cases q <;> nlinarith [hc]

lemma base_31 {c : ℚ} (hc : 1 / 4 ≤ c) {q : ℕ} (hq : 1 ≤ q) (hq5 : q ≤ 5) :
    (23 / 4 : ℚ) ≤ 2 * q + c * ((55 / 3 : ℚ) / q) ^ 2 := by
  interval_cases q <;> nlinarith [hc]

lemma base_32 {c : ℚ} (hc : 1 / 4 ≤ c) {q : ℕ} (hq : 1 ≤ q) (hq5 : q ≤ 5) :
    (23 / 4 : ℚ) ≤ 13 / 4 * q + c * ((10 / 3 : ℚ) / q) ^ 2 := by
  interval_cases q <;> nlinarith [hc]

lemma base_43 {q : ℕ} (hq : 1 ≤ q) (hq5 : q ≤ 5) :
    (23 / 4 : ℚ) ≤ 9 / 2 * q + 5 / 4 * ((1 : ℚ) / q) ^ 2 := by
  interval_cases q <;> norm_num

lemma deep_bound {k : ℕ} (hk : 13 ≤ k) {x y : ℚ} {q : ℕ} (hq : 1 ≤ q)
    (hy : 0 < y) (hx : Wq k 4 ≤ x) :
    (5 / 4 : ℚ) * (Wq k 3 / ((q : ℚ) * y)) ^ 2 ≤ Bval k 4 * (x / ((q : ℚ) * y)) ^ 2 := by
  have hkQ : (13 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hk4 : (0 : ℚ) < (k : ℚ) - 4 := by linarith
  have hne : ((k : ℚ) - 4) ≠ 0 := ne_of_gt hk4
  have hQ : (0 : ℚ) < (q : ℚ) := by
    have : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    linarith
  have h4 : 4 * Wq k 4 = ((k : ℚ) - 4) * Wq k 3 := Wq_four hk
  have hW4pos : 0 < Wq k 4 := Wq_pos (k := k) (d := 4) (by omega)
  have hBp : 0 ≤ Bval k 4 := Bval_nonneg hk 4
  have step1 : Bval k 4 * Wq k 4 ^ 2 = 5 / 4 * Wq k 3 ^ 2 := by
    have hW4 : Wq k 4 = ((k : ℚ) - 4) * Wq k 3 / 4 := by linarith
    rw [Bval_four, hW4]
    field_simp
    ring
  have hx2 : Wq k 4 ^ 2 ≤ x ^ 2 := by nlinarith [hx, hW4pos]
  have step2 : Bval k 4 * Wq k 4 ^ 2 ≤ Bval k 4 * x ^ 2 := mul_le_mul_of_nonneg_left hx2 hBp
  have hd : (0 : ℚ) < ((q : ℚ) * y) ^ 2 := by positivity
  have e1 : (5 / 4 : ℚ) * (Wq k 3 / ((q : ℚ) * y)) ^ 2
      = (5 / 4 * Wq k 3 ^ 2) / ((q : ℚ) * y) ^ 2 := by rw [div_pow]; ring
  have e2 : Bval k 4 * (x / ((q : ℚ) * y)) ^ 2 = (Bval k 4 * x ^ 2) / ((q : ℚ) * y) ^ 2 := by
    rw [div_pow]; ring
  rw [e1, e2, ← sub_nonneg, div_sub_div_same]
  exact div_nonneg (by linarith) hd.le

lemma unif_one {k : ℕ} (hk : 13 ≤ k) :
    ∀ a < k, ∀ b < k, ∀ q : ℕ, 1 ≤ q →
      Rval (bk k a) ≤ Aval (bk k b) * q
        + Bval k (bk k a) * (wt k a / ((q : ℚ) * wt k b)) ^ 2
        + (if (k - 1).choose a = q * (k - 1).choose b then (1 : ℚ) else 0) := by
  intro a ha b hb q hq
  have hkQ : (13 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hQ1 : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hQ0 : (0 : ℚ) < (q : ℚ) := by linarith
  have hxa : wt k a = Wq k (dst k a) := wt_eq_Wq ha
  have hxb : wt k b = Wq k (dst k b) := wt_eq_Wq hb
  have hWapos : 0 < Wq k (dst k a) := Wq_pos (dst_lt ha)
  have hWbpos : 0 < Wq k (dst k b) := Wq_pos (dst_lt hb)
  have hBnn : 0 ≤ Bval k (bk k a) := Bval_nonneg hk _
  have hind : (0 : ℚ) ≤ (if (k - 1).choose a = q * (k - 1).choose b then (1 : ℚ) else 0) := by
    split_ifs <;> norm_num
  have hsq : (0 : ℚ) ≤ Bval k (bk k a) * (wt k a / ((q : ℚ) * wt k b)) ^ 2 :=
    mul_nonneg hBnn (sq_nonneg _)
  have hbka : bk k a ≤ 4 := min_le_right _ _
  have hbkb : bk k b ≤ 4 := min_le_right _ _
  have hdsa : bk k a ≤ 3 → dst k a = bk k a := by intro h; simp only [bk] at h ⊢; omega
  have hdsb : bk k b ≤ 3 → dst k b = bk k b := by intro h; simp only [bk] at h ⊢; omega
  have hdsa4 : bk k a = 4 → 4 ≤ dst k a := by intro h; simp only [bk] at h; omega

  have hw0 : Wq k 0 = 1 := Wq_zero k
  have hw1 : Wq k 1 = (k : ℚ) - 1 := Wq_one hk
  have hw2 : 2 * Wq k 2 = ((k : ℚ) - 2) * Wq k 1 := Wq_two hk
  have hw3 : 3 * Wq k 3 = ((k : ℚ) - 3) * Wq k 2 := Wq_three hk
  have hp1 : (12 : ℚ) ≤ Wq k 1 := by rw [hw1]; linarith
  have hp2 : (66 : ℚ) ≤ Wq k 2 := by nlinarith [hw2, hp1]
  have hp3 : (220 : ℚ) ≤ Wq k 3 := by nlinarith [hw3, hp2]
  have hr21 : (11 / 2 : ℚ) * Wq k 1 ≤ Wq k 2 := by nlinarith [hw2, hp1]
  have hr32 : (10 / 3 : ℚ) * Wq k 2 ≤ Wq k 3 := by nlinarith [hw3, hp2]
  have hr31 : (55 / 3 : ℚ) * Wq k 1 ≤ Wq k 3 := by
    have := mul_le_mul_of_nonneg_left hr21 (show (0 : ℚ) ≤ 10 / 3 by norm_num)
    linarith [hr32]
  rcases lt_trichotomy (bk k a) (bk k b) with hcase | hcase | hcase
  ·
    have h1 : Rval (bk k a) ≤ Aval (bk k b) := Rval_le_Aval hcase hbkb
    have h2 : Aval (bk k b) ≤ Aval (bk k b) * q := by nlinarith [Aval_pos (bk k b)]
    linarith
  ·
    rcases Nat.lt_or_ge (bk k a) 4 with hlt | hge
    · have hea3 : bk k a ≤ 3 := by omega
      have heb3 : bk k b ≤ 3 := by omega
      have hda := hdsa hea3
      have hdb := hdsb heb3
      rcases Nat.lt_or_ge 1 q with hq2 | hq1
      ·
        have hQ2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq2
        have h1 : Rval (bk k a) ≤ 2 * Aval (bk k a) := Rval_le_two_Aval hbka
        have h2 : 2 * Aval (bk k a) ≤ Aval (bk k b) * q := by
          rw [← hcase]; nlinarith [Aval_pos (bk k a)]
        linarith
      ·
        have hq1' : q = 1 := by omega
        subst hq1'
        have hchoose : (k - 1).choose a = 1 * (k - 1).choose b := by
          rw [choose_eq_dst ha, choose_eq_dst hb, hda, hdb, hcase, one_mul]
        have hwab : wt k a = wt k b := by rw [hxa, hxb, hda, hdb, hcase]
        have hwbne : wt k b ≠ 0 := by rw [hxb]; exact ne_of_gt hWbpos
        have hratio : (wt k a / (((1 : ℕ) : ℚ) * wt k b)) ^ 2 = 1 := by
          rw [hwab, Nat.cast_one, one_mul, div_self hwbne, one_pow]
        rw [if_pos hchoose, hratio, mul_one]
        have hle := Rval_le_one (k := k) (e := bk k a) hea3
        rw [← hcase]
        push_cast
        linarith [hle]
    ·
      have he4 : bk k a = 4 := by omega
      have he4' : bk k b = 4 := by omega
      have h1 : Rval (bk k a) ≤ Aval (bk k b) := by rw [he4, he4', Rval4, Aval4]
      have h2 : Aval (bk k b) ≤ Aval (bk k b) * q := by nlinarith [Aval_pos (bk k b)]
      linarith
  ·
    have heb3 : bk k b ≤ 3 := by omega
    have hdb := hdsb heb3
    have hybpos : 0 < Wq k (bk k b) := by rw [← hdb]; exact hWbpos
    rcases le_or_gt q 5 with hq5 | hq6
    · have key : Rval (bk k a) ≤ Aval (bk k b) * q
          + Bval k (bk k a) * (wt k a / ((q : ℚ) * wt k b)) ^ 2 := by
        rw [hxa, hxb, hdb]
        have heb : bk k b = 0 ∨ bk k b = 1 ∨ bk k b = 2 ∨ bk k b = 3 := by omega
        have hea : bk k a = 1 ∨ bk k a = 2 ∨ bk k a = 3 ∨ bk k a = 4 := by omega
        rcases hea with hea | hea | hea | hea
        ·
          have heb0 : bk k b = 0 := by omega
          rw [hdsa (by omega), hea, heb0, Rval1, Aval0, Bval_mid (by omega) (by omega)]
          exact ratio_step (ρ := 12) hq (by rw [hw0]; norm_num) (by norm_num) (by norm_num)
            (by rw [hw0]; linarith [hp1]) (base_10 hq hq5)
        ·
          rw [hdsa (by omega), hea, Rval2, Bval_mid (by omega) (by omega)]
          rcases heb with heb | heb | heb | heb
          · rw [heb, Aval0]
            exact ratio_step (ρ := 66) hq (by rw [hw0]; norm_num) (by norm_num) (by norm_num)
              (by rw [hw0]; linarith [hp2]) (base_20 hq hq5)
          · rw [heb, Aval1]
            exact ratio_step (ρ := 11 / 2) hq (by linarith [hp1]) (by norm_num) (by norm_num)
              (by linarith [hr21]) (base_21 hq hq5)
          · omega
          · omega
        ·
          rw [hdsa (by omega), hea, show Rval 3 = (23 / 4 : ℚ) by norm_num [Rval],
            Bval_mid (by omega) (by omega)]
          rcases heb with heb | heb | heb | heb
          · rw [heb, Aval0]
            exact ratio_step (ρ := 220) hq (by rw [hw0]; norm_num) (by norm_num) (by norm_num)
              (by rw [hw0]; linarith [hp3]) (base_30 (by norm_num) hq hq5)
          · rw [heb, Aval1]
            exact ratio_step (ρ := 55 / 3) hq (by linarith [hp1]) (by norm_num) (by norm_num)
              (by linarith [hr31]) (base_31 (by norm_num) hq hq5)
          · rw [heb, Aval2]
            exact ratio_step (ρ := 10 / 3) hq (by linarith [hp2]) (by norm_num) (by norm_num)
              (by linarith [hr32]) (base_32 (by norm_num) hq hq5)
          · omega
        ·
          have hmono : Wq k 4 ≤ Wq k (dst k a) := Wq_mono (hdsa4 hea) (dst_le_half ha)
          have hdeep := deep_bound hk (x := Wq k (dst k a)) (y := Wq k (bk k b)) hq hybpos hmono
          have hbase : Rval 4 ≤ Aval (bk k b) * q
              + 5 / 4 * (Wq k 3 / ((q : ℚ) * Wq k (bk k b))) ^ 2 := by
            rw [Rval4]
            rcases heb with heb | heb | heb | heb
            · rw [heb, Aval0]
              exact ratio_step (ρ := 220) hq (by rw [hw0]; norm_num) (by norm_num) (by norm_num)
                (by rw [hw0]; linarith [hp3]) (base_30 (by norm_num) hq hq5)
            · rw [heb, Aval1]
              exact ratio_step (ρ := 55 / 3) hq (by linarith [hp1]) (by norm_num) (by norm_num)
                (by linarith [hr31]) (base_31 (by norm_num) hq hq5)
            · rw [heb, Aval2]
              exact ratio_step (ρ := 10 / 3) hq (by linarith [hp2]) (by norm_num) (by norm_num)
                (by linarith [hr32]) (base_32 (by norm_num) hq hq5)
            · rw [heb, Aval3]
              exact ratio_step (ρ := 1) hq (by linarith [hp3]) (by norm_num) (by norm_num)
                (by linarith) (base_43 hq hq5)
          rw [hea]
          linarith [hbase, hdeep]
      linarith
    ·
      have hQ6 : (6 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq6
      have h1 : Rval (bk k a) ≤ 23 / 4 := Rval_le_max _
      have h2 : (23 / 4 : ℚ) ≤ Aval (bk k b) * q := by nlinarith [Aval_ge_one (bk k b)]
      linarith

lemma sum_bucket {k : ℕ} (hk : 13 ≤ k) (v : ℕ → ℚ) :
    ∑ a ∈ range k, v (bk k a)
      = (k : ℚ) * v 4 - ((v 4 - v 0) + (v 4 - v 1) + (v 4 - v 2) + (v 4 - v 3)) * 2 := by
  have hb0 : bk k 0 = 0 := by simp only [bk, dst]; omega
  have hb1 : bk k 1 = 1 := by simp only [bk, dst]; omega
  have hb2 : bk k 2 = 2 := by simp only [bk, dst]; omega
  have hb3 : bk k 3 = 3 := by simp only [bk, dst]; omega
  have hc0 : bk k (k - 1) = 0 := by simp only [bk, dst]; omega
  have hc1 : bk k (k - 2) = 1 := by simp only [bk, dst]; omega
  have hc2 : bk k (k - 3) = 2 := by simp only [bk, dst]; omega
  have hc3 : bk k (k - 4) = 3 := by simp only [bk, dst]; omega
  have hmid : ∀ a, 4 ≤ a → a + 5 ≤ k → bk k a = 4 := by
    intro a h1 h2; simp only [bk, dst]; omega
  have hsum : ∑ a ∈ range k, v (bk k a)
      = (k : ℚ) * v 4 - ∑ a ∈ range k, (v 4 - v (bk k a)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hsum]
  congr 1
  have hsplit : ∑ a ∈ range k, (v 4 - v (bk k a))
      = (∑ a ∈ Finset.Ico 0 4, (v 4 - v (bk k a)))
        + (∑ a ∈ Finset.Ico 4 (k - 4), (v 4 - v (bk k a)))
        + (∑ a ∈ Finset.Ico (k - 4) k, (v 4 - v (bk k a))) := by
    rw [Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive (fun a => v 4 - v (bk k a)) (show (0 : ℕ) ≤ 4 by omega)
        (show (4 : ℕ) ≤ k by omega),
      ← Finset.sum_Ico_consecutive (fun a => v 4 - v (bk k a)) (show (4 : ℕ) ≤ k - 4 by omega)
        (show k - 4 ≤ k by omega)]
    ring
  have hfirst : ∑ a ∈ Finset.Ico 0 4, (v 4 - v (bk k a))
      = (v 4 - v (bk k 0)) + (v 4 - v (bk k 1)) + (v 4 - v (bk k 2)) + (v 4 - v (bk k 3)) := by
    rw [← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
  have hzero : ∑ a ∈ Finset.Ico 4 (k - 4), (v 4 - v (bk k a)) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_Ico] at hx
    rw [hmid x hx.1 (by omega)]
    ring
  have hlast : ∑ a ∈ Finset.Ico (k - 4) k, (v 4 - v (bk k a))
      = (v 4 - v (bk k (k - 4))) + (v 4 - v (bk k (k - 3))) + (v 4 - v (bk k (k - 2)))
        + (v 4 - v (bk k (k - 1))) := by
    have h1 : Finset.Ico (k - 4) k = {k - 4, k - 3, k - 2, k - 1} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_singleton]
    ring
  rw [hsplit, hfirst, hzero, hlast, hb0, hb1, hb2, hb3, hc0, hc1, hc2, hc3]
  ring

lemma unif_two {k : ℕ} (hk : 13 ≤ k) :
    2 * (1 : ℚ) * ((k : ℚ) - 1)
      ≤ ((k : ℚ) - 1) * ((∑ a ∈ range k, Rval (bk k a)) - ∑ a ∈ range k, Bval k (bk k a))
        - (k : ℚ) * ∑ b ∈ range k, Aval (bk k b) := by
  have hkQ : (13 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hk4 : (0 : ℚ) < (k : ℚ) - 4 := by linarith
  have hT : (0 : ℚ) < ((k : ℚ) - 4) ^ 2 := by positivity
  have eA : ∑ b ∈ range k, Aval (bk k b) = (k : ℚ) * (23 / 4) - 49 / 2 := by
    rw [sum_bucket hk Aval, Aval0, Aval1, Aval2, Aval3, Aval4]; ring
  have eR : ∑ a ∈ range k, Rval (bk k a) = (k : ℚ) * (23 / 4) - 15 := by
    rw [sum_bucket hk Rval, Rval4, show Rval 0 = (2 : ℚ) by norm_num [Rval], Rval1, Rval2,
      show Rval 3 = (23 / 4 : ℚ) by norm_num [Rval]]
    ring
  have eB : ∑ a ∈ range k, Bval k (bk k a)
      = (k : ℚ) * (20 / ((k : ℚ) - 4) ^ 2)
        - ((20 / ((k : ℚ) - 4) ^ 2) + ((20 / ((k : ℚ) - 4) ^ 2) - 1 / 4) * 3) * 2 := by
    rw [sum_bucket hk (Bval k), Bval_four, show Bval k 0 = (0 : ℚ) by rw [Bval]; norm_num,
      Bval_mid (k := k) (e := 1) (by omega) (by omega),
      Bval_mid (k := k) (e := 2) (by omega) (by omega),
      Bval_mid (k := k) (e := 3) (by omega) (by omega)]
    ring
  have hkey : ((k : ℚ) - 1) * ((k : ℚ) - 8) * (20 / ((k : ℚ) - 4) ^ 2) ≤ 20 := by
    have h1 : ((k : ℚ) - 1) * ((k : ℚ) - 8) ≤ ((k : ℚ) - 4) ^ 2 := by nlinarith
    have h2 : ((k : ℚ) - 1) * ((k : ℚ) - 8) * (20 / ((k : ℚ) - 4) ^ 2)
        = 20 * (((k : ℚ) - 1) * ((k : ℚ) - 8)) / ((k : ℚ) - 4) ^ 2 := by ring
    rw [h2, div_le_iff₀ hT]
    nlinarith [h1]
  rw [eA, eR, eB]
  nlinarith [hkey, hkQ]

end Uni

end JSP773.EqBA2
end
end

/- EqBAM2Eq -/
section
noncomputable section

namespace JSP773.EqBA2

open Finset

open JSP773.EqBA1.Cfg (wt)

namespace Sys

variable {ι : Type*} {k ℓ M N : ℕ}

private lemma sum_levels' (S : Sys ι k ℓ M N) (v : ℕ → ℚ) :
    ∑ t ∈ S.E, v (S.idx t) = ∑ a ∈ range k, (M : ℚ) * v a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := range k) (g := S.idx)
    (fun t ht => mem_range.mpr (S.hidx t ht)) (fun t => v (S.idx t))]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_congr rfl (fun t ht => by rw [(mem_filter.mp ht).2]
      : ∀ t ∈ S.E.filter (fun t => S.idx t = a), v (S.idx t) = v a),
    Finset.sum_const, S.hlevel a (mem_range.mp ha), nsmul_eq_mul]

private lemma sum_weight_g_le (S : Sys ι k ℓ M N) (w : ℕ → ℚ) (hw : ∀ b < ℓ, 0 ≤ w b) :
    ∑ t ∈ S.E, w (S.jdx t) * (S.qq t : ℚ) ≤ (N : ℚ) * ∑ b ∈ range ℓ, w b := by
  classical
  have hgroup : ∑ b ∈ range ℓ, ∑ t ∈ S.E.filter (fun t => S.jdx t = b),
        w (S.jdx t) * (S.qq t : ℚ) = ∑ t ∈ S.E, w (S.jdx t) * (S.qq t : ℚ) :=
    Finset.sum_fiberwise_of_maps_to (fun t ht => mem_range.mpr (S.hjdx t ht)) _
  rw [← hgroup, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  have hb' := mem_range.mp hb
  have he : ∑ t ∈ S.E.filter (fun t => S.jdx t = b), w (S.jdx t) * (S.qq t : ℚ)
      = w b * ∑ t ∈ S.E.filter (fun t => S.jdx t = b), (S.qq t : ℚ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]
  rw [he, mul_comm (N : ℚ)]
  exact mul_le_mul_of_nonneg_left (S.hglevel b hb') (hw b hb')

private lemma sum_cf (S : Sys ι k ℓ M N) (c : ℕ → ℚ) :
    ∑ t ∈ S.E, c (S.idx t) * (2 * S.rv t - 3 * S.rv t ^ 2)
      = ∑ a ∈ range k, c a * (2 * S.S1 a - 3 * S.S2 a) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := range k) (g := S.idx)
    (fun t ht => mem_range.mpr (S.hidx t ht))
    (fun t => c (S.idx t) * (2 * S.rv t - 3 * S.rv t ^ 2))]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_congr rfl (fun t ht => by rw [(mem_filter.mp ht).2]
      : ∀ t ∈ S.E.filter (fun t => S.idx t = a),
        c (S.idx t) * (2 * S.rv t - 3 * S.rv t ^ 2) = c a * (2 * S.rv t - 3 * S.rv t ^ 2)),
    ← Finset.mul_sum]
  congr 1
  simp only [S1, S2]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma rv_clear (S : Sys ι k ℓ M N) {t : ι} (ht : t ∈ S.E) :
    S.rv t * ((Strict.dP k (S.idx t) : ℚ) * (S.qq t : ℚ)) = (Strict.dP ℓ (S.jdx t) : ℚ) := by
  rw [rv, div_mul_cancel₀]
  exact mul_ne_zero (Strict.dP_ne_zero (S.hidx t ht)) (ne_of_gt (S.qq_pos ht))

end Sys

namespace Tri

private lemma tri_A {h : ℚ} {q : ℕ} (hq : 1 ≤ q) (hh : h * (2 * (q : ℚ)) = 2) :
    (2 : ℚ) ≤ (q : ℚ) + (2 * h - 3 * h ^ 2) + (if h = 1 then 2 else 0) := by
  have hQ : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  rcases le_or_gt q 2 with hle | hgt
  · interval_cases q
    · have : h = 1 := by push_cast at hh; linarith
      rw [this]; norm_num
    · have : h = 1 / 2 := by push_cast at hh; linarith
      rw [this]; norm_num
  · have hQ3 : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hgt
    have hQ0 : (0 : ℚ) < (q : ℚ) := by linarith
    have hpos : 0 < h := by nlinarith [hh, hQ0]
    have hub : 3 * h ≤ 1 := by nlinarith [hh, hQ3, hpos]
    have hind : (0 : ℚ) ≤ (if h = 1 then 2 else 0) := by split_ifs <;> norm_num
    nlinarith [hpos, hub, hQ3, hind]

private lemma tri_B {h : ℚ} {q : ℕ} (hq : 1 ≤ q) (hh : h * (2 * (q : ℚ)) = -1) :
    (2 : ℚ) ≤ 4 * (q : ℚ) + (2 * h - 3 * h ^ 2) := by
  have hQ : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hQ0 : (0 : ℚ) < (q : ℚ) := by linarith
  have hneg : h < 0 := by nlinarith [hh, hQ0]
  have hlb : -1 ≤ 2 * h := by nlinarith [hh, hQ, hneg]
  nlinarith [hlb, hneg, hQ]

private lemma tri_C {h : ℚ} {q : ℕ} (hq : 1 ≤ q) (hh : h * (-1 * (q : ℚ)) = 2) :
    (7 : ℚ) ≤ (q : ℚ) + (-2) * (2 * h - 3 * h ^ 2) := by
  have hQ : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hQ0 : (0 : ℚ) < (q : ℚ) := by linarith
  rcases le_or_gt q 6 with hle | hgt
  · interval_cases q
    · have : h = -2 := by push_cast at hh; linarith
      rw [this]; norm_num
    · have : h = -1 := by push_cast at hh; linarith
      rw [this]; norm_num
    · have : h = -2 / 3 := by push_cast at hh; linarith
      rw [this]; norm_num
    · have : h = -1 / 2 := by push_cast at hh; linarith
      rw [this]; norm_num
    · have : h = -2 / 5 := by push_cast at hh; linarith
      rw [this]; norm_num
    · have : h = -1 / 3 := by push_cast at hh; linarith
      rw [this]; norm_num
  · have hQ7 : (7 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hgt
    have hneg : h < 0 := by nlinarith [hh, hQ0]
    nlinarith [hQ7, hneg, sq_nonneg h]

private lemma tri_D {h : ℚ} {q : ℕ} (hq : 1 ≤ q) (hh : h * (-1 * (q : ℚ)) = -1) :
    (7 : ℚ) ≤ 4 * (q : ℚ) + (-2) * (2 * h - 3 * h ^ 2) + (if h = 1 then 2 else 0) := by
  have hQ : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hQ0 : (0 : ℚ) < (q : ℚ) := by linarith
  rcases le_or_gt q 2 with hle | hgt
  · interval_cases q
    · have : h = 1 := by push_cast at hh; linarith
      rw [this]; norm_num
    · have : h = 1 / 2 := by push_cast at hh; linarith
      rw [this]; norm_num
  · have hQ3 : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hgt
    have hpos : 0 < h := by nlinarith [hh, hQ0]
    have hub : 3 * h ≤ 1 := by nlinarith [hh, hQ3, hpos]
    have hind : (0 : ℚ) ≤ (if h = 1 then 2 else 0) := by split_ifs <;> norm_num
    nlinarith [hpos, hub, hQ3, hind, sq_nonneg h]

private lemma dP3_zero : (Strict.dP 3 0 : ℚ) = 2 := by
  have he : (Finset.range 3).erase 0 = ({1, 2} : Finset ℕ) := by decide
  rw [Strict.dP, he]
  norm_num

private lemma dP3_one : (Strict.dP 3 1 : ℚ) = -1 := by
  have he : (Finset.range 3).erase 1 = ({0, 2} : Finset ℕ) := by decide
  rw [Strict.dP, he]
  norm_num

private lemma dP3_two : (Strict.dP 3 2 : ℚ) = 2 := by
  have he : (Finset.range 3).erase 2 = ({0, 1} : Finset ℕ) := by decide
  rw [Strict.dP, he]
  norm_num

private def psi3 : ℕ → ℚ := fun b => if b = 1 then 4 else 1

private def cf3 : ℕ → ℚ := fun a => if a = 1 then -2 else 1

private def Rv3 : ℕ → ℚ := fun a => if a = 1 then 7 else 2

private lemma psi3_0 : psi3 0 = 1 := rfl
private lemma psi3_1 : psi3 1 = 4 := rfl
private lemma psi3_2 : psi3 2 = 1 := rfl
private lemma cf3_0 : cf3 0 = 1 := rfl
private lemma cf3_1 : cf3 1 = -2 := rfl
private lemma cf3_2 : cf3 2 = 1 := rfl
private lemma Rv3_0 : Rv3 0 = 2 := rfl
private lemma Rv3_1 : Rv3 1 = 7 := rfl
private lemma Rv3_2 : Rv3 2 = 2 := rfl

private lemma psi3_nonneg : ∀ b < 3, 0 ≤ psi3 b := by
  intro b hb
  interval_cases b
  · rw [psi3_0]; norm_num
  · rw [psi3_1]; norm_num
  · rw [psi3_2]; norm_num

end Tri

namespace Sys

open Tri

variable {ι : Type*} {M N : ℕ}

theorem false_three_kappa (S : Sys ι 3 3 M N) {κ : ℚ} (T : Tr S κ) (hκ : 0 < κ) : False := by
  classical

  have hpt : ∀ t ∈ S.E, Rv3 (S.idx t) ≤ psi3 (S.jdx t) * (S.qq t : ℚ)
      + cf3 (S.idx t) * (2 * S.rv t - 3 * S.rv t ^ 2) + (if S.rv t = 1 then 2 else 0) := by
    intro t ht
    have hi := S.hidx t ht
    have hj := S.hjdx t ht
    have hq := S.hq t ht
    have hr := S.rv_clear ht
    have hind : (0 : ℚ) ≤ (if S.rv t = 1 then (2 : ℚ) else 0) := by split_ifs <;> norm_num
    have hi2 : S.idx t = 0 ∨ S.idx t = 1 ∨ S.idx t = 2 := by omega
    have hj2 : S.jdx t = 0 ∨ S.jdx t = 1 ∨ S.jdx t = 2 := by omega
    rcases hi2 with hi' | hi' | hi' <;> rcases hj2 with hj' | hj' | hj' <;>
      rw [hi', hj'] at hr <;> rw [hi', hj'] <;>
      simp only [psi3_0, psi3_1, psi3_2, cf3_0, cf3_1, cf3_2, Rv3_0, Rv3_1, Rv3_2] <;>
      simp only [dP3_zero, dP3_one, dP3_two] at hr <;> norm_num
    · linarith [tri_A hq (by linarith [hr] : S.rv t * (2 * (S.qq t : ℚ)) = 2), hind]
    · linarith [tri_B hq (by linarith [hr] : S.rv t * (2 * (S.qq t : ℚ)) = -1), hind]
    · linarith [tri_A hq (by linarith [hr] : S.rv t * (2 * (S.qq t : ℚ)) = 2), hind]
    · linarith [tri_C hq (by linarith [hr] : S.rv t * (-1 * (S.qq t : ℚ)) = 2), hind]
    · linarith [tri_D hq (by linarith [hr] : S.rv t * (-1 * (S.qq t : ℚ)) = -1), hind]
    · linarith [tri_C hq (by linarith [hr] : S.rv t * (-1 * (S.qq t : ℚ)) = 2), hind]
    · linarith [tri_A hq (by linarith [hr] : S.rv t * (2 * (S.qq t : ℚ)) = 2), hind]
    · linarith [tri_B hq (by linarith [hr] : S.rv t * (2 * (S.qq t : ℚ)) = -1), hind]
    · linarith [tri_A hq (by linarith [hr] : S.rv t * (2 * (S.qq t : ℚ)) = 2), hind]

  have hsum : ∑ t ∈ S.E, Rv3 (S.idx t)
      ≤ ∑ t ∈ S.E, (psi3 (S.jdx t) * (S.qq t : ℚ))
        + ∑ t ∈ S.E, cf3 (S.idx t) * (2 * S.rv t - 3 * S.rv t ^ 2)
        + ∑ t ∈ S.E, (if S.rv t = 1 then (2 : ℚ) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hpt
  have hL : ∑ t ∈ S.E, Rv3 (S.idx t) = 11 * (M : ℚ) := by
    rw [S.sum_levels' Rv3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Rv3_0, Rv3_1, Rv3_2]
    ring
  have hG : ∑ t ∈ S.E, (psi3 (S.jdx t) * (S.qq t : ℚ)) ≤ 6 * (N : ℚ) := by
    have h := S.sum_weight_g_le psi3 psi3_nonneg
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [psi3_0, psi3_1, psi3_2] at h
    linarith [h]
  have hI : ∑ t ∈ S.E, (if S.rv t = 1 then (2 : ℚ) else 0) ≤ 2 * (M : ℚ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : ((S.E.filter fun t => S.rv t = 1).card : ℚ) ≤ (M : ℚ) := by exact_mod_cast T.one
    linarith [this]

  have haff2 : S.S1 0 - 2 * S.S1 1 + S.S1 2 = 0 := T.lin 0 (by norm_num)
  have hconv1 : 2 * S.S2 1 + 2 * κ ≤ S.S2 0 + S.S2 2 := by
    have h1 := T.conv 1 (by norm_num)
    norm_num at h1
    linarith [h1]
  have hMid : ∑ t ∈ S.E, cf3 (S.idx t) * (2 * S.rv t - 3 * S.rv t ^ 2) ≤ -(6 * κ) := by
    rw [S.sum_cf cf3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [cf3_0, cf3_1, cf3_2]
    linarith [haff2, hconv1]

  have hdegQ : 2 * (N : ℚ) = 3 * (M : ℚ) := by
    have h := S.hdeg
    norm_num at h
    exact_mod_cast congrArg (fun z : ℕ => (z : ℚ)) h
  rw [hL] at hsum
  linarith [hsum, hG, hMid, hI, hdegQ]

end Sys

namespace Tab2

open JSP773.EqBA1

private lemma chkAll_spec {W A B R : List ℕ} {D : ℕ} (h : Tab.chkAll W A B R D = true)
    {a b q : ℕ} (ha : a < W.length) (hb : b < W.length) (hq1 : 1 ≤ q) (hq10 : q ≤ 10) :
    R.getD a 0 * (q * W.getD b 0) ^ 2 ≤
      (A.getD b 0 * q + (if W.getD a 0 = q * W.getD b 0 then D else 0)) * (q * W.getD b 0) ^ 2
        + B.getD a 0 * W.getD a 0 ^ 2 := by
  rw [Tab.chkAll, List.all_eq_true] at h
  have h1 := h a (List.mem_range.mpr ha)
  rw [List.all_eq_true] at h1
  have h2 := h1 b (List.mem_range.mpr hb)
  rw [List.all_eq_true] at h2
  have h3 := h2 (q - 1) (List.mem_range.mpr (by omega))
  rw [show q - 1 + 1 = q by omega] at h3
  simp only [Tab.chkOne] at h3
  exact of_decide_eq_true h3

private lemma chkTail_spec {A R : List ℕ} (h : Tab.chkTail A R = true)
    {a b : ℕ} (ha : a < R.length) (hb : b < A.length) :
    R.getD a 0 ≤ 11 * A.getD b 0 := by
  rw [Tab.chkTail, List.all_eq_true] at h
  have h1 := h a (List.mem_range.mpr ha)
  rw [List.all_eq_true] at h1
  exact of_decide_eq_true (h1 b (List.mem_range.mpr hb))

private lemma sum_range_getD (l : List ℕ) : ∑ a ∈ range l.length, l.getD a 0 = l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, ih, List.sum_cons]
      ring

lemma sum_range_getD_rat (l : List ℕ) :
    ∑ a ∈ range l.length, ((l.getD a 0 : ℕ) : ℚ) = ((l.sum : ℕ) : ℚ) := by
  rw [← sum_range_getD l]
  exact (Nat.cast_sum _ _).symm

lemma one_of_chk {k : ℕ} {W A B R : List ℕ} {D : ℕ}
    (hWlen : W.length = k)
    (hW : ∀ a < k, W.getD a 0 = (k - 1).choose a)
    (hchk : Tab.chkAll W A B R D = true) (htail : Tab.chkTail A R = true)
    (hAlen : A.length = k) (hRlen : R.length = k) :
    ∀ a < k, ∀ b < k, ∀ q : ℕ, 1 ≤ q →
      ((R.getD a 0 : ℕ) : ℚ) ≤ ((A.getD b 0 : ℕ) : ℚ) * q
        + ((B.getD a 0 : ℕ) : ℚ) * (wt k a / (q * wt k b)) ^ 2
        + (if (k - 1).choose a = q * (k - 1).choose b then (D : ℚ) else 0) := by
  intro a ha b hb q hq
  have hWa : wt k a = ((W.getD a 0 : ℕ) : ℚ) := by rw [EqBA1.Cfg.wt, hW a ha]
  have hWb : wt k b = ((W.getD b 0 : ℕ) : ℚ) := by rw [EqBA1.Cfg.wt, hW b hb]
  have hvpos : 0 < W.getD b 0 := by rw [hW b hb]; exact Nat.choose_pos (by omega)
  have hindeq : ((k - 1).choose a = q * (k - 1).choose b)
      ↔ (W.getD a 0 = q * W.getD b 0) := by rw [hW a ha, hW b hb]
  have hnat : R.getD a 0 * (q * W.getD b 0) ^ 2 ≤
      (A.getD b 0 * q + (if W.getD a 0 = q * W.getD b 0 then D else 0)) * (q * W.getD b 0) ^ 2
        + B.getD a 0 * W.getD a 0 ^ 2 := by
    rcases le_or_gt q 10 with hq10 | hq10
    · exact chkAll_spec hchk (by omega) (by omega) hq hq10
    · have h11 := chkTail_spec htail (a := a) (b := b) (by omega) (by omega)
      have hmul : R.getD a 0 ≤ A.getD b 0 * q := by nlinarith [h11, hq10]
      calc R.getD a 0 * (q * W.getD b 0) ^ 2
          ≤ (A.getD b 0 * q) * (q * W.getD b 0) ^ 2 := Nat.mul_le_mul_right _ hmul
        _ ≤ _ := by
            refine le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  have hT : (0 : ℚ) < ((q : ℚ) * ((W.getD b 0 : ℕ) : ℚ)) ^ 2 := by
    have h1 : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
    have h2 : (0 : ℚ) < ((W.getD b 0 : ℕ) : ℚ) := by exact_mod_cast hvpos
    positivity
  rw [hWa, hWb]
  refine le_of_mul_le_mul_right ?_ hT
  have hexp : (((A.getD b 0 : ℕ) : ℚ) * q
        + ((B.getD a 0 : ℕ) : ℚ) * (((W.getD a 0 : ℕ) : ℚ) / ((q : ℚ) * ((W.getD b 0 : ℕ) : ℚ))) ^ 2
        + (if (k - 1).choose a = q * (k - 1).choose b then (D : ℚ) else 0))
      * ((q : ℚ) * ((W.getD b 0 : ℕ) : ℚ)) ^ 2
      = (((A.getD b 0 : ℕ) : ℚ) * q
          + (if (k - 1).choose a = q * (k - 1).choose b then (D : ℚ) else 0))
        * ((q : ℚ) * ((W.getD b 0 : ℕ) : ℚ)) ^ 2
        + ((B.getD a 0 : ℕ) : ℚ) * ((W.getD a 0 : ℕ) : ℚ) ^ 2 := by
    field_simp
    ring
  rw [hexp]
  have hcast : (if (k - 1).choose a = q * (k - 1).choose b then (D : ℚ) else 0)
      = ((if W.getD a 0 = q * W.getD b 0 then D else 0 : ℕ) : ℚ) := by
    by_cases h : W.getD a 0 = q * W.getD b 0
    · rw [if_pos (hindeq.mpr h), if_pos h]
    · rw [if_neg (fun hh => h (hindeq.mp hh)), if_neg h, Nat.cast_zero]
  rw [hcast]
  exact_mod_cast hnat

end Tab2

namespace Sys

open JSP773.EqBA1

variable {ι : Type*} {k M N : ℕ}

private lemma false_of_table (S : Sys ι k k M N) {κ : ℚ} (T : Tr S κ) (hκ : 0 < κ)
    (W A B R : List ℕ) (Dv : ℕ)
    (hWlen : W.length = k) (hAlen : A.length = k) (hBlen : B.length = k) (hRlen : R.length = k)
    (hW : ∀ a < k, W.getD a 0 = (k - 1).choose a)
    (hApos : ∀ b < k, 0 < A.getD b 0)
    (hint : ∃ a, 0 < a ∧ a + 1 < k ∧ 0 < B.getD a 0)
    (hchk : Tab.chkAll W A B R Dv = true) (htail : Tab.chkTail A R = true)
    (h2 : 2 * (Dv : ℚ) * ((k : ℚ) - 1)
      ≤ ((k : ℚ) - 1) * (((R.sum : ℕ) : ℚ) - ((B.sum : ℕ) : ℚ)) - (k : ℚ) * ((A.sum : ℕ) : ℚ)) :
    False := by
  refine S.false_of_weights T hκ rfl (fun b => ((A.getD b 0 : ℕ) : ℚ))
    (fun a => ((B.getD a 0 : ℕ) : ℚ)) (fun a => ((R.getD a 0 : ℕ) : ℚ)) (Dv : ℚ) ?_
    (fun a _ => by positivity) (by positivity) ?_
    (Tab2.one_of_chk hWlen hW hchk htail hAlen hRlen) ?_
  · intro b hb; exact_mod_cast hApos b hb
  · obtain ⟨a, ha0, ha1, haB⟩ := hint
    exact ⟨a, ha0, ha1, by exact_mod_cast haB⟩
  · have eR : ∑ a ∈ range k, ((R.getD a 0 : ℕ) : ℚ) = ((R.sum : ℕ) : ℚ) := by
      rw [← hRlen]; exact Tab2.sum_range_getD_rat R
    have eB : ∑ a ∈ range k, ((B.getD a 0 : ℕ) : ℚ) = ((B.sum : ℕ) : ℚ) := by
      rw [← hBlen]; exact Tab2.sum_range_getD_rat B
    have eA : ∑ b ∈ range k, ((A.getD b 0 : ℕ) : ℚ) = ((A.sum : ℕ) : ℚ) := by
      rw [← hAlen]; exact Tab2.sum_range_getD_rat A
    rw [eR, eB, eA]
    exact h2

theorem false_table_kappa (S : Sys ι k k M N) {κ : ℚ} (T : Tr S κ) (hκ : 0 < κ)
    (hk4 : 4 ≤ k) (hk12 : k ≤ 12) : False := by
  interval_cases k
  · exact false_of_table S T hκ Tab.W4 Tab.A4 Tab.B4 Tab.R4 Tab.D4 rfl rfl rfl rfl (by decide)
      (by decide) ⟨1, by norm_num, by norm_num, by norm_num [Tab.B4]⟩ Tab.chk4 Tab.tail4
      (by norm_num [Tab.R4, Tab.B4, Tab.A4, Tab.D4])
  · exact false_of_table S T hκ Tab.W5 Tab.A5 Tab.B5 Tab.R5 Tab.D5 rfl rfl rfl rfl (by decide)
      (by decide) ⟨1, by norm_num, by norm_num, by norm_num [Tab.B5]⟩ Tab.chk5 Tab.tail5
      (by norm_num [Tab.R5, Tab.B5, Tab.A5, Tab.D5])
  · exact false_of_table S T hκ Tab.W6 Tab.A6 Tab.B6 Tab.R6 Tab.D6 rfl rfl rfl rfl (by decide)
      (by decide) ⟨1, by norm_num, by norm_num, by norm_num [Tab.B6]⟩ Tab.chk6 Tab.tail6
      (by norm_num [Tab.R6, Tab.B6, Tab.A6, Tab.D6])
  · exact false_of_table S T hκ Tab.W7 Tab.A7 Tab.B7 Tab.R7 Tab.D7 rfl rfl rfl rfl (by decide)
      (by decide) ⟨1, by norm_num, by norm_num, by norm_num [Tab.B7]⟩ Tab.chk7 Tab.tail7
      (by norm_num [Tab.R7, Tab.B7, Tab.A7, Tab.D7])
  · exact false_of_table S T hκ Tab.W8 Tab.A8 Tab.B8 Tab.R8 Tab.D8 rfl rfl rfl rfl (by decide)
      (by decide) ⟨1, by norm_num, by norm_num, by norm_num [Tab.B8]⟩ Tab.chk8 Tab.tail8
      (by norm_num [Tab.R8, Tab.B8, Tab.A8, Tab.D8])
  · exact false_of_table S T hκ Tab.W9 Tab.A9 Tab.B9 Tab.R9 Tab.D9 rfl rfl rfl rfl (by decide)
      (by decide) ⟨1, by norm_num, by norm_num, by norm_num [Tab.B9]⟩ Tab.chk9 Tab.tail9
      (by norm_num [Tab.R9, Tab.B9, Tab.A9, Tab.D9])
  · exact false_of_table S T hκ Tab.W10 Tab.A10 Tab.B10 Tab.R10 Tab.D10 rfl rfl rfl rfl (by decide)
      (by decide) ⟨1, by norm_num, by norm_num, by norm_num [Tab.B10]⟩ Tab.chk10 Tab.tail10
      (by norm_num [Tab.R10, Tab.B10, Tab.A10, Tab.D10])
  · exact false_of_table S T hκ Tab.W11 Tab.A11 Tab.B11 Tab.R11 Tab.D11 rfl rfl rfl rfl (by decide)
      (by decide) ⟨1, by norm_num, by norm_num, by norm_num [Tab.B11]⟩ Tab.chk11 Tab.tail11
      (by norm_num [Tab.R11, Tab.B11, Tab.A11, Tab.D11])
  · exact false_of_table S T hκ Tab.W12 Tab.A12 Tab.B12 Tab.R12 Tab.D12 rfl rfl rfl rfl (by decide)
      (by decide) ⟨2, by norm_num, by norm_num, by norm_num [Tab.B12]⟩ Tab.chk12 Tab.tail12
      (by norm_num [Tab.R12, Tab.B12, Tab.A12, Tab.D12])

theorem false_uniform_kappa (S : Sys ι k k M N) {κ : ℚ} (T : Tr S κ) (hκ : 0 < κ)
    (hk : 13 ≤ k) : False := by
  have hbk1 : Uni.bk k 1 = 1 := by
    simp only [Uni.bk, Uni.dst]
    omega
  refine S.false_of_weights T hκ rfl (fun b => Uni.Aval (Uni.bk k b))
    (fun a => Uni.Bval k (Uni.bk k a)) (fun a => Uni.Rval (Uni.bk k a)) 1
    (fun b _ => Uni.Aval_pos _) (fun a _ => Uni.Bval_nonneg hk _) (by norm_num)
    ⟨1, by norm_num, by omega, ?_⟩ (Uni.unif_one hk) (Uni.unif_two hk)
  rw [hbk1, Uni.Bval_mid (k := k) (e := 1) (by omega) (by omega)]
  norm_num

theorem false_equal (S : Sys ι k k M N) {κ : ℚ} (T : Tr S κ) (hκ : 0 < κ) : False := by
  rcases eq_or_lt_of_le S.hk3 with h3 | h4
  · subst h3
    exact S.false_three_kappa T hκ
  · rcases le_or_gt k 12 with h12 | h13
    · exact S.false_table_kappa T hκ (by omega) h12
    · exact S.false_uniform_kappa T hκ (by omega)

end Sys

end JSP773.EqBA2
end
end

/- EqBAM2Ext -/
section
noncomputable section

namespace JSP773.EqBA2

open Polynomial Finset JSP773.EqB

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜] [DecidableEq 𝕜]

lemma pencil_level_unique {F : 𝕜[X]} {m : ℕ} {t : 𝕜} (ht : t ≠ 0) {a b : ℕ}
    (ha : (LTr.pencil F m ((a + 1 : ℕ) : 𝕜)).eval t = 0)
    (hb : (LTr.pencil F m ((b + 1 : ℕ) : 𝕜)).eval t = 0) : a = b := by
  rw [LTr.eval_pencil] at ha hb
  have htm : (t : 𝕜) ^ m ≠ 0 := pow_ne_zero _ ht
  have key : (((a + 1 : ℕ) : 𝕜) - ((b + 1 : ℕ) : 𝕜)) * t ^ m = 0 := by linear_combination ha - hb
  rcases mul_eq_zero.mp key with h | h
  · have hc : ((a + 1 : ℕ) : 𝕜) = ((b + 1 : ℕ) : 𝕜) := sub_eq_zero.mp h
    have := Nat.cast_injective (R := 𝕜) hc
    omega
  · exact absurd h htm

def tlevel (F : 𝕜[X]) (k m : ℕ) (t : 𝕜) : ℕ :=
  ∑ a ∈ range k, if (LTr.pencil F m ((a + 1 : ℕ) : 𝕜)).eval t = 0 then a else 0

lemma tlevel_eq {F : 𝕜[X]} {k m : ℕ} {t : 𝕜} (ht : t ≠ 0) {a : ℕ} (ha : a < k)
    (hea : (LTr.pencil F m ((a + 1 : ℕ) : 𝕜)).eval t = 0) : tlevel F k m t = a := by
  classical
  rw [tlevel,
    Finset.sum_eq_single a
      (fun b _ hba => by rw [if_neg (fun hbe => hba (pencil_level_unique ht hbe hea))])
      (fun hmem => absurd (mem_range.mpr ha) hmem)]
  exact if_pos hea

lemma tlevel_spec {F : 𝕜[X]} {k m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) {t : 𝕜}
    (ht : t ≠ 0) (htm : t ∈ tmarks F k m) :
    tlevel F k m t < k ∧ (LTr.pencil F m ((tlevel F k m t + 1 : ℕ) : 𝕜)).eval t = 0 := by
  obtain ⟨a, ha, hea⟩ := (mem_tmarks hm hF).mp htm
  rw [tlevel_eq ht ha hea]
  exact ⟨ha, hea⟩

lemma mem_level_iff {F : 𝕜[X]} {k m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (h0 : F.eval 0 ≠ 0) {a : ℕ} (ha : a < k) (t : 𝕜) :
    (t ∈ tmarks F k m ∧ tlevel F k m t = a) ↔ t ∈ LTr.fib F m ((a + 1 : ℕ) : 𝕜) := by
  constructor
  · rintro ⟨htm, hl⟩
    have ht : t ≠ 0 := fun h => zero_notMem_tmarks hm hF h0 k (h ▸ htm)
    obtain ⟨-, he⟩ := tlevel_spec hm hF ht htm
    rw [hl] at he
    exact (mem_roots (LTr.pencil_ne_zero hm hF _)).mpr he
  · intro hfib
    have ht : t ≠ 0 := LTr.ne_zero_of_mem_fib hm hF h0 hfib
    have he : (LTr.pencil F m ((a + 1 : ℕ) : 𝕜)).eval t = 0 :=
      (mem_roots (LTr.pencil_ne_zero hm hF _)).mp hfib
    exact ⟨(mem_tmarks hm hF).mpr ⟨a, ha, he⟩, tlevel_eq ht ha he⟩

lemma sum_mult_le {p : 𝕜[X]} (T : Finset 𝕜) :
    ∑ t ∈ T, rootMultiplicity t p ≤ p.natDegree := by
  calc ∑ t ∈ T, rootMultiplicity t p = ∑ t ∈ T, p.roots.count t :=
        Finset.sum_congr rfl fun t _ => (count_roots _).symm
    _ ≤ Multiset.card p.roots := Fibre.sum_count_le _ _
    _ ≤ p.natDegree := card_roots' _

private lemma rat_cast_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    (((∑ i ∈ s, f i : ℚ)) : 𝕜) = ∑ i ∈ s, ((f i : ℚ) : 𝕜) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Rat.cast_add, ih]

private lemma neg_one_pow_sq (e : ℕ) : ((-1 : 𝕜) ^ e) ^ 2 = 1 := by
  rw [sq, ← mul_pow]
  norm_num

theorem twoPole_false_generic {F G : 𝕜[X]} {k ℓ m n : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
        (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0))
    (hcon : k * m ≤ (ℓ - 1) * n)
    (hpos : ∀ (c : 𝕜) (κ : ℚ), c ≠ 0 →
      c * (F.eval 0 ^ k * (-(n : 𝕜) * G.eval 0)) = G.eval 0 ^ ℓ →
      (κ : 𝕜) = 2 * (m : 𝕜) ^ 3 * c ^ 2 → 0 < κ) :
    False := by
  classical
  have hk3 : 3 ≤ k := le_trans hℓ hk

  have hΦne : tgrid F k m ≠ 0 := tgrid_ne_zero hm hF k
  have hΨne : tgrid G ℓ n ≠ 0 := tgrid_ne_zero hn hG ℓ
  have hzF : (0 : 𝕜) ∉ tmarks F k m := zero_notMem_tmarks hm hF hF0 k
  have hne0 : ∀ t ∈ tmarks F k m, t ≠ 0 := fun t ht h => hzF (h ▸ ht)
  have heval : ∀ (P : 𝕜[X]) (K' M' : ℕ) (t : 𝕜), (tgrid P K' M').eval t
      = ∏ i ∈ Finset.Icc 1 K', (P.eval t + (i : 𝕜) * t ^ M') := by
    intro P K' M' t
    rw [tgrid_eq_prod_Icc, eval_prod]
    exact Finset.prod_congr rfl fun i _ => LTr.eval_pencil _ _

  have hmarks : tmarks G ℓ n = tmarks F k m := by
    ext t
    rw [tmarks, tmarks, Multiset.mem_toFinset, Multiset.mem_toFinset, mem_roots hΨne,
      mem_roots hΦne, IsRoot, IsRoot]
    by_cases ht : t = 0
    · subst ht
      constructor
      · intro h; exact absurd h (tgrid_eval_zero_ne hn hG0 ℓ)
      · intro h; exact absurd h (tgrid_eval_zero_ne hm hF0 k)
    · rw [heval, heval]
      exact (hmatch t ht).symm

  have hdegΦ : (tgrid F k m).natDegree = 2 * m * k := by
    have hsum : ∑ a ∈ range k, (LTr.pencil F m ((a + 1 : ℕ) : 𝕜)).natDegree
        = ∑ _a ∈ range k, 2 * m :=
      Finset.sum_congr rfl fun a _ => LTr.pencil_natDegree hm hF _
    rw [tgrid, natDegree_prod _ _ (fun a _ => LTr.pencil_ne_zero hm hF _), hsum, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    ring
  have hdegΨ : (tgrid G ℓ n).natDegree = 2 * n * ℓ := by
    have hsum : ∑ b ∈ range ℓ, (LTr.pencil G n ((b + 1 : ℕ) : 𝕜)).natDegree
        = ∑ _b ∈ range ℓ, 2 * n :=
      Finset.sum_congr rfl fun b _ => LTr.pencil_natDegree hn hG _
    rw [tgrid, natDegree_prod _ _ (fun b _ => LTr.pencil_ne_zero hn hG _), hsum, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    ring
  have hsumΦ : ∑ t ∈ tmarks F k m, rootMultiplicity t (tgrid F k m) = 2 * m * k := by
    rw [← hdegΦ]
    exact sum_rootMultiplicity_eq hΦne _ (by unfold tmarks; exact Finset.Subset.refl _)
  have hsumΨ : ∑ t ∈ tmarks F k m, rootMultiplicity t (tgrid G ℓ n) = 2 * n * ℓ := by
    rw [← hdegΨ]
    refine sum_rootMultiplicity_eq hΨne _ ?_
    rw [← hmarks]
    unfold tmarks
    exact Finset.Subset.refl _

  have hsplitF : ∑ t ∈ tmarks F k m, rootMultiplicity t (tgrid F k m)
      = ∑ t ∈ tmarks F k m, (1 + rootMultiplicity t (LTr.ram F m)) :=
    Finset.sum_congr rfl fun t ht => by
      rw [mult_tgrid hm hF k (hne0 t ht), if_pos ht]; omega
  have hsplitG : ∑ t ∈ tmarks F k m, rootMultiplicity t (tgrid G ℓ n)
      = ∑ t ∈ tmarks F k m, (1 + rootMultiplicity t (LTr.ram G n)) :=
    Finset.sum_congr rfl fun t ht => by
      rw [mult_tgrid hn hG ℓ (hne0 t ht), if_pos (hmarks ▸ ht : t ∈ tmarks G ℓ n)]; omega
  have hcardF : 2 * (k * m)
      = (tmarks F k m).card + ∑ t ∈ tmarks F k m, rootMultiplicity t (LTr.ram F m) := by
    rw [show 2 * (k * m) = 2 * m * k from by ring, ← hsumΦ, hsplitF, Finset.sum_add_distrib,
      Finset.sum_const, smul_eq_mul, mul_one]
  have hcardG : 2 * (ℓ * n)
      = (tmarks F k m).card + ∑ t ∈ tmarks F k m, rootMultiplicity t (LTr.ram G n) := by
    rw [show 2 * (ℓ * n) = 2 * n * ℓ from by ring, ← hsumΨ, hsplitG, Finset.sum_add_distrib,
      Finset.sum_const, smul_eq_mul, mul_one]
  have hboundG : ∑ t ∈ tmarks F k m, rootMultiplicity t (LTr.ram G n) ≤ 2 * n := by
    have h := sum_mult_le (p := LTr.ram G n) (tmarks F k m)
    exact le_trans h (LTr.ram_natDegree_le hn hG)

  have hnle : n ≤ ℓ * n := Nat.le_mul_of_pos_left n (by omega)
  have hcon' : k * m + n ≤ ℓ * n := by
    have hsub : (ℓ - 1) * n + n = ℓ * n := by rw [Nat.sub_mul, one_mul]; omega
    omega
  have key : ∀ P Q EC sF sG nn : ℕ, 2 * P = EC + sF → 2 * Q = EC + sG → sG ≤ 2 * nn →
      P + nn ≤ Q → sF = 0 ∧ sG = 2 * nn ∧ Q = P + nn := by
    intro P Q EC sF sG nn h1 h2 h3 h4
    omega
  obtain ⟨hsF0, hsG, hQP⟩ := key (k * m) (ℓ * n) (tmarks F k m).card _ _ n hcardF hcardG
    hboundG hcon'

  have hordF : ∀ t ∈ tmarks F k m, rootMultiplicity t (LTr.ram F m) = 0 :=
    fun t ht => Finset.sum_eq_zero_iff.mp hsF0 t ht
  have hramFne : LTr.ram F m ≠ 0 := ram_ne_zero hm hF0
  have hramF : ∀ t ∈ tmarks F k m, (LTr.ram F m).eval t ≠ 0 := by
    intro t ht he
    have := (rootMultiplicity_pos hramFne).mpr he
    rw [hordF t ht] at this
    omega
  have hsimple : ∀ t ∈ tmarks F k m, rootMultiplicity t (tgrid F k m) = 1 := by
    intro t ht
    rw [mult_tgrid hm hF k (hne0 t ht), if_pos ht, hordF t ht]
  have hcrit : ∀ s : 𝕜, s ∉ tmarks G ℓ n → rootMultiplicity s (LTr.ram G n) = 0 := by
    intro s hs
    by_contra hne
    have hs' : s ∉ tmarks F k m := by rwa [hmarks] at hs
    have h1 : ∑ t ∈ insert s (tmarks F k m), rootMultiplicity t (LTr.ram G n)
        = rootMultiplicity s (LTr.ram G n)
          + ∑ t ∈ tmarks F k m, rootMultiplicity t (LTr.ram G n) :=
      Finset.sum_insert hs'
    have h2 : ∑ t ∈ insert s (tmarks F k m), rootMultiplicity t (LTr.ram G n) ≤ 2 * n :=
      le_trans (sum_mult_le _) (LTr.ram_natDegree_le hn hG)
    omega
  have hExt : TExtremal F G k ℓ m n := ⟨hmarks, hsimple, hcrit⟩
  obtain ⟨c, hc0, hid⟩ := tgrid_identity hm hn hF hG hF0 hG0 hExt

  have hzpow : ∀ (M' : ℕ), 1 ≤ M' → ((0 : 𝕜)) ^ M' = 0 := fun M' h => zero_pow (by omega)
  have hΦ0 : (tgrid F k m).eval 0 = F.eval 0 ^ k := by
    have hterm : ∀ a ∈ range k, F.eval 0 + ((a + 1 : ℕ) : 𝕜) * (0 : 𝕜) ^ m = F.eval 0 := by
      intro a _; rw [hzpow m hm, mul_zero, add_zero]
    rw [eval_tgrid, Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  have hΨ0 : (tgrid G ℓ n).eval 0 = G.eval 0 ^ ℓ := by
    have hterm : ∀ b ∈ range ℓ, G.eval 0 + ((b + 1 : ℕ) : 𝕜) * (0 : 𝕜) ^ n = G.eval 0 := by
      intro b _; rw [hzpow n hn, mul_zero, add_zero]
    rw [eval_tgrid, Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  have hram0 : (LTr.ram G n).eval 0 = -(n : 𝕜) * G.eval 0 := by
    rw [← coeff_zero_eq_eval_zero, LTr.ram_coeff_zero hn]
  have hcrel : c * (F.eval 0 ^ k * (-(n : 𝕜) * G.eval 0)) = G.eval 0 ^ ℓ := by
    have h := congrArg (eval 0) hid
    simp only [eval_mul, eval_C] at h
    rw [hΨ0, hΦ0, hram0] at h
    exact h.symm

  set c' : 𝕜 := (-1 : 𝕜) ^ (k + ℓ) * c with hc'def
  have hc'0 : c' ≠ 0 := by
    rw [hc'def]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hc0
  have hc'sq : c' ^ 2 = c ^ 2 := by
    rw [hc'def, mul_pow, neg_one_pow_sq, one_mul]

  have hdegrel : n * (ℓ - 1) = k * m := by
    have hsub : (ℓ - 1) * n + n = ℓ * n := by rw [Nat.sub_mul, one_mul]; omega
    have : (ℓ - 1) * n = k * m := by omega
    rw [mul_comm n (ℓ - 1)]; exact this
  have hnd : ∀ a < k, (LTr.fib F m ((a + 1 : ℕ) : 𝕜)).Nodup := by
    intro a ha
    refine fib_nodup_of_ram_ne hm hF hF0 fun t ht => ?_
    exact hramF t ((mem_level_iff hm hF hF0 ha t).mpr ht).1
  have hmemlev : ∀ a < k, ∀ t : 𝕜,
      (t ∈ tmarks F k m ∧ tlevel F k m t = a) ↔ t ∈ LTr.fib F m ((a + 1 : ℕ) : 𝕜) :=
    fun a ha t => mem_level_iff hm hF hF0 ha t

  have hjlt : ∀ t ∈ tmarks F k m, tlevel G ℓ n t < ℓ := fun t ht =>
    (tlevel_spec hn hG (hne0 t ht) (hmarks ▸ ht : t ∈ tmarks G ℓ n)).1
  have hjeval : ∀ t ∈ tmarks F k m,
      (LTr.pencil G n ((tlevel G ℓ n t + 1 : ℕ) : 𝕜)).eval t = 0 := fun t ht =>
    (tlevel_spec hn hG (hne0 t ht) (hmarks ▸ ht : t ∈ tmarks G ℓ n)).2
  have hqq : ∀ t ∈ tmarks F k m, rootMultiplicity t (LTr.ram G n) + 1
      = rootMultiplicity t (LTr.pencil G n ((tlevel G ℓ n t + 1 : ℕ) : 𝕜)) := fun t ht =>
    mult_ram_pencil hn hG (hne0 t ht) (hjeval t ht)
  obtain ⟨S, hSE, hSidx, hSjdx, hSqq⟩ :
      ∃ S : Sys 𝕜 k ℓ (2 * m) (2 * n), S.E = tmarks F k m ∧ S.idx = tlevel F k m ∧
        S.jdx = tlevel G ℓ n ∧ S.qq = fun t => rootMultiplicity t (LTr.ram G n) + 1 :=
    ⟨{ E := tmarks F k m
       idx := tlevel F k m
       jdx := tlevel G ℓ n
       qq := fun t => rootMultiplicity t (LTr.ram G n) + 1
       hℓ := hℓ
       hk := hk
       hM := by omega
       hidx := fun t ht => (tlevel_spec hm hF (hne0 t ht) ht).1
       hjdx := hjlt
       hq := fun t _ => by omega
       hlevel := fun a ha => card_filter_eq hm hF (hnd a ha) (hmemlev a ha)
       hglevel := by
         intro b hb
         have hcast : ∑ t ∈ (tmarks F k m).filter (fun t => tlevel G ℓ n t = b),
               ((rootMultiplicity t (LTr.ram G n) + 1 : ℕ) : ℚ)
             = ((∑ t ∈ (tmarks F k m).filter (fun t => tlevel G ℓ n t = b),
               (rootMultiplicity t (LTr.ram G n) + 1) : ℕ) : ℚ) := by
           push_cast
           rfl
         rw [hcast]
         have hle : ∑ t ∈ (tmarks F k m).filter (fun t => tlevel G ℓ n t = b),
             (rootMultiplicity t (LTr.ram G n) + 1) ≤ 2 * n := by
           have hrw : ∑ t ∈ (tmarks F k m).filter (fun t => tlevel G ℓ n t = b),
                 (rootMultiplicity t (LTr.ram G n) + 1)
               = ∑ t ∈ (tmarks F k m).filter (fun t => tlevel G ℓ n t = b),
                 rootMultiplicity t (LTr.pencil G n ((b + 1 : ℕ) : 𝕜)) := by
             refine Finset.sum_congr rfl fun t ht => ?_
             obtain ⟨htm, htb⟩ := mem_filter.mp ht
             rw [hqq t htm, htb]
           rw [hrw]
           exact le_trans (sum_mult_le _) (le_of_eq (LTr.pencil_natDegree hn hG _))
         exact_mod_cast hle
       hdeg := by
         have hsub : (ℓ - 1) * n + n = ℓ * n := by rw [Nat.sub_mul, one_mul]; omega
         have h1 : (ℓ - 1) * n = k * m := by omega
         calc (ℓ - 1) * (2 * n) = 2 * ((ℓ - 1) * n) := by ring
           _ = 2 * (k * m) := by rw [h1]
           _ = k * (2 * m) := by ring }, rfl, rfl, rfl, rfl⟩
  have hfilter : ∀ a : ℕ, S.E.filter (fun t => S.idx t = a)
      = (tmarks F k m).filter (fun t => tlevel F k m t = a) := by
    intro a
    ext t
    simp only [mem_filter, hSE, hSidx]

  have hrvcast : ∀ t ∈ tmarks F k m, ((S.rv t : ℚ) : 𝕜) = LTr.hval c' F m t := by
    intro t ht
    have ht0 := hne0 t ht
    obtain ⟨hia, hie⟩ := tlevel_spec hm hF ht0 ht
    have hfa : F.eval t = -(((tlevel F k m t + 1 : ℕ)) : 𝕜) * t ^ m := by
      rw [LTr.eval_pencil] at hie
      linear_combination hie
    have hgb : G.eval t = -(((tlevel G ℓ n t + 1 : ℕ)) : 𝕜) * t ^ n := by
      have h := hjeval t ht
      rw [LTr.eval_pencil] at h
      linear_combination h
    have hsim : rootMultiplicity t (LTr.pencil F m ((tlevel F k m t + 1 : ℕ) : 𝕜)) = 1 := by
      have h := mult_ram_pencil hm hF ht0 hie
      rw [hordF t ht] at h
      omega
    have h := hval_eq_rv (G := G) (ℓ := ℓ) (n := n) hm hn hF hG hid hdegrel ht0 hia (hjlt t ht)
      (show 1 ≤ rootMultiplicity t (LTr.ram G n) + 1 by omega) hfa hsim hgb (hqq t ht).symm
    rw [← hc'def] at h
    rw [h]
    simp only [Sys.rv, hSidx, hSjdx, hSqq]
    rw [Rat.cast_div, Rat.cast_mul, Strict.dP_cast, Strict.dP_cast, Rat.cast_natCast]

  have hS2 : ∀ a < k, ((S.S2 a : ℚ) : 𝕜) = LTr.htr c' F m 2 ((a + 1 : ℕ) : 𝕜) := by
    intro a ha
    rw [← htr_eq_sum_filter (F := F) (m := m) (c := c') (x := ((a + 1 : ℕ) : 𝕜)) (h := 2)
      (E := tmarks F k m) (P := fun t => tlevel F k m t = a) (hnd a ha) (hmemlev a ha)]
    rw [Sys.S2, hfilter a, rat_cast_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Rat.cast_pow, hrvcast t (mem_filter.mp ht).1]
  have hS1 : ∀ a < k, ((S.S1 a : ℚ) : 𝕜) = LTr.htr c' F m 1 ((a + 1 : ℕ) : 𝕜) := by
    intro a ha
    rw [← htr_eq_sum_filter (F := F) (m := m) (c := c') (x := ((a + 1 : ℕ) : 𝕜)) (h := 1)
      (E := tmarks F k m) (P := fun t => tlevel F k m t = a) (hnd a ha) (hmemlev a ha)]
    rw [Sys.S1, hfilter a, rat_cast_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [pow_one, hrvcast t (mem_filter.mp ht).1]

  obtain ⟨u, v, hq2⟩ := LTr.hsum_two hm hF hF0 c'
  obtain ⟨u1, hq1⟩ := LTr.hsum_one hm hF hF0 c'
  have hv : ∀ a < k, ((S.S2 a : ℚ) : 𝕜)
      = u + v * ((a : 𝕜) + 1) + 2 * (m : 𝕜) ^ 3 * c' ^ 2 * ((a : 𝕜) + 1) ^ 2 := by
    intro a ha
    rw [hS2 a ha, hq2]
    push_cast
    ring
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℚ, κ = (S.S2 0 - 2 * S.S2 1 + S.S2 2) / 2 := ⟨_, rfl⟩
  have e0 := hv 0 (by omega)
  have e1 := hv 1 (by omega)
  have e2 := hv 2 (by omega)
  push_cast at e0 e1 e2
  have hκcast : ((κ : ℚ) : 𝕜) = 2 * (m : 𝕜) ^ 3 * c' ^ 2 := by
    rw [hκdef]
    push_cast
    linear_combination e0 / 2 - e1 + e2 / 2
  have hκpos : 0 < κ := by
    refine hpos c κ hc0 hcrel ?_
    rw [hκcast, hc'sq]

  have hkcast : ((k - 1 : ℕ) : 𝕜) = (k : 𝕜) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hT : Tr S κ := by
    refine ⟨le_of_lt hκpos, ?_, ?_, ?_, ?_⟩
    ·
      intro a ha
      refine le_of_eq ?_
      refine Rat.cast_injective (α := 𝕜) ?_
      push_cast
      rw [hv a ha, hv 0 (by omega), hv (k - 1) (by omega), hκcast, hkcast]
      push_cast
      ring
    ·
      intro a ha
      refine Rat.cast_injective (α := 𝕜) ?_
      push_cast
      rw [hS1 a (by omega), hS1 (a + 1) (by omega), hS1 (a + 2) (by omega), hq1, hq1, hq1]
      ring
    ·
      set P : 𝕜[X] := C c' * LTr.ram F m - X ^ m with hPdef
      have hP0 : P.eval 0 ≠ 0 := by
        rw [hPdef]
        simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
        rw [hzpow m hm, sub_zero, ← coeff_zero_eq_eval_zero, LTr.ram_coeff_zero hm]
        exact mul_ne_zero hc'0 (mul_ne_zero (neg_ne_zero.mpr
          (Nat.cast_ne_zero.mpr (by omega : m ≠ 0))) hF0)
      have hPne : P ≠ 0 := fun h => hP0 (by rw [h]; simp)
      have hPdeg : P.natDegree ≤ 2 * m := by
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_C_mul_le _ _).trans (LTr.ram_natDegree_le hm hF)
        · rw [natDegree_X_pow]; omega
      have hsub : (S.E.filter fun t => S.rv t = 1) ⊆ P.roots.toFinset := by
        intro t ht
        obtain ⟨htm, hr1⟩ := mem_filter.mp ht
        rw [hSE] at htm
        have ht0 := hne0 t htm
        have h := hrvcast t htm
        rw [hr1] at h
        rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot, hPdef]
        simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
        have h' : c' * (LTr.ram F m).eval t / t ^ m = 1 := by
          rw [LTr.hval] at h
          rw [← h]
          norm_num
        field_simp at h'
        linear_combination h'
      calc (S.E.filter fun t => S.rv t = 1).card ≤ P.roots.toFinset.card :=
            Finset.card_le_card hsub
        _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := card_roots' _
        _ ≤ 2 * m := hPdeg
    ·
      set P : 𝕜[X] := C c' * LTr.ram F m + X ^ m with hPdef
      have hP0 : P.eval 0 ≠ 0 := by
        rw [hPdef]
        simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
        rw [hzpow m hm, add_zero, ← coeff_zero_eq_eval_zero, LTr.ram_coeff_zero hm]
        exact mul_ne_zero hc'0 (mul_ne_zero (neg_ne_zero.mpr
          (Nat.cast_ne_zero.mpr (by omega : m ≠ 0))) hF0)
      have hPne : P ≠ 0 := fun h => hP0 (by rw [h]; simp)
      have hPdeg : P.natDegree ≤ 2 * m := by
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_C_mul_le _ _).trans (LTr.ram_natDegree_le hm hF)
        · rw [natDegree_X_pow]; omega
      have hsub : (S.E.filter fun t => S.rv t = -1) ⊆ P.roots.toFinset := by
        intro t ht
        obtain ⟨htm, hr1⟩ := mem_filter.mp ht
        rw [hSE] at htm
        have ht0 := hne0 t htm
        have h := hrvcast t htm
        rw [hr1] at h
        rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot, hPdef]
        simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
        have h' : c' * (LTr.ram F m).eval t / t ^ m = -1 := by
          rw [LTr.hval] at h
          rw [← h]
          norm_num
        field_simp at h'
        linear_combination h'
      calc (S.E.filter fun t => S.rv t = -1).card ≤ P.roots.toFinset.card :=
            Finset.card_le_card hsub
        _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := card_roots' _
        _ ≤ 2 * m := hPdeg

  rcases lt_or_eq_of_le hk with hlt | heq
  · exact S.false_of_lt hlt hT (Or.inl hκpos)
  · subst heq
    exact S.false_equal hT hκpos

end JSP773.EqBA2
end
end

/- EqBAM2CoreCx -/
section
noncomputable section

namespace JSP773.EqBA2

open Polynomial
open OAI.NumberTheory.Vojta.Unbounded.Four

theorem cx_eq_cxHom (z : K) : cx z = cxHom z := rfl

theorem cx_fun_eq_cxHom : (cx : K → ℂ) = (cxHom : K →+* ℂ) := rfl

lemma cx_zero : cx (0 : K) = 0 := map_zero cxHom

lemma cx_one : cx (1 : K) = 1 := map_one cxHom

lemma cx_add (a b : K) : cx (a + b) = cx a + cx b := map_add cxHom a b

lemma cx_mul (a b : K) : cx (a * b) = cx a * cx b := map_mul cxHom a b

lemma cx_neg (a : K) : cx (-a) = -cx a := map_neg cxHom a

lemma cx_sub (a b : K) : cx (a - b) = cx a - cx b := map_sub cxHom a b

lemma cx_inv (a : K) : cx a⁻¹ = (cx a)⁻¹ := map_inv₀ cxHom a

lemma cx_div (a b : K) : cx (a / b) = cx a / cx b := map_div₀ cxHom a b

lemma cx_pow (a : K) (e : ℕ) : cx (a ^ e) = cx a ^ e := map_pow cxHom a e

lemma cx_natCast (e : ℕ) : cx (e : K) = (e : ℂ) := map_natCast cxHom e

lemma cx_ratCast (q : ℚ) : cx ((q : ℚ) : K) = (q : ℂ) := map_ratCast cxHom q

theorem cx_injective : Function.Injective (cx : K → ℂ) := cxHom.injective

@[simp] lemma cx_eq_zero_iff {z : K} : cx z = 0 ↔ z = 0 := by
  constructor
  · intro h; exact cx_injective (by rw [h, cx_zero])
  · rintro rfl; exact cx_zero

lemma cx_ne_zero {z : K} (hz : z ≠ 0) : cx z ≠ 0 := fun h => hz (cx_eq_zero_iff.mp h)

def IsRealVal (z : K) : Prop := (cx z).im = 0

lemma isRealVal_def {z : K} : IsRealVal z ↔ (cx z).im = 0 := Iff.rfl

lemma isRealVal_zero : IsRealVal (0 : K) := by simp [IsRealVal, cx_zero]

lemma isRealVal_one : IsRealVal (1 : K) := by simp [IsRealVal, cx_one]

lemma isRealVal_natCast (e : ℕ) : IsRealVal (e : K) := by simp [IsRealVal, cx_natCast]

lemma isRealVal_ratCast (q : ℚ) : IsRealVal ((q : ℚ) : K) := by simp [IsRealVal, cx_ratCast]

lemma IsRealVal.add {a b : K} (ha : IsRealVal a) (hb : IsRealVal b) : IsRealVal (a + b) := by
  have ha' : (cx a).im = 0 := ha
  have hb' : (cx b).im = 0 := hb
  show (cx (a + b)).im = 0
  rw [cx_add, Complex.add_im, ha', hb', add_zero]

lemma IsRealVal.neg {a : K} (ha : IsRealVal a) : IsRealVal (-a) := by
  have ha' : (cx a).im = 0 := ha
  show (cx (-a)).im = 0
  rw [cx_neg, Complex.neg_im, ha', neg_zero]

lemma IsRealVal.sub {a b : K} (ha : IsRealVal a) (hb : IsRealVal b) : IsRealVal (a - b) := by
  have ha' : (cx a).im = 0 := ha
  have hb' : (cx b).im = 0 := hb
  show (cx (a - b)).im = 0
  rw [cx_sub, Complex.sub_im, ha', hb', sub_zero]

lemma IsRealVal.mul {a b : K} (ha : IsRealVal a) (hb : IsRealVal b) : IsRealVal (a * b) := by
  have ha' : (cx a).im = 0 := ha
  have hb' : (cx b).im = 0 := hb
  show (cx (a * b)).im = 0
  rw [cx_mul, Complex.mul_im, ha', hb', mul_zero, zero_mul, add_zero]

lemma IsRealVal.inv {a : K} (ha : IsRealVal a) : IsRealVal a⁻¹ := by
  have ha' : (cx a).im = 0 := ha
  show (cx a⁻¹).im = 0
  rw [cx_inv, Complex.inv_im, ha', neg_zero, zero_div]

lemma IsRealVal.div {a b : K} (ha : IsRealVal a) (hb : IsRealVal b) : IsRealVal (a / b) := by
  rw [div_eq_mul_inv]; exact ha.mul hb.inv

lemma IsRealVal.pow {a : K} (ha : IsRealVal a) (e : ℕ) : IsRealVal (a ^ e) := by
  induction e with
  | zero => simpa using isRealVal_one
  | succ e ih => rw [pow_succ]; exact ih.mul ha

lemma cx_eq_ofReal {z : K} (hz : IsRealVal z) : cx z = ((cx z).re : ℂ) :=
  Complex.ext rfl (by rw [Complex.ofReal_im]; exact hz)

lemma isRealVal_two : IsRealVal (2 : K) := by simpa using isRealVal_natCast 2

lemma IsRealPoly.coeff {p : K[X]} (hp : IsRealPoly p) (i : ℕ) : IsRealVal (p.coeff i) := hp i

lemma IsRealPoly.leadingCoeff {p : K[X]} (hp : IsRealPoly p) : IsRealVal p.leadingCoeff :=
  hp p.natDegree

lemma IsRealPoly.eval_zero {p : K[X]} (hp : IsRealPoly p) : IsRealVal (p.eval 0) := by
  rw [← coeff_zero_eq_eval_zero]; exact hp 0

theorem rat_pos_of_real_sq {z : K} {q : ℚ} (hz : z ≠ 0) (him : IsRealVal z)
    (h : z ^ 2 = (q : K)) : 0 < q := by
  have hcx : cx z ^ 2 = (q : ℂ) := by rw [← cx_pow, h, cx_ratCast]
  have hre : ((cx z).re : ℂ) ^ 2 = (q : ℂ) := by rw [← cx_eq_ofReal him]; exact hcx
  have hq : ((cx z).re ^ 2 : ℝ) = (q : ℝ) := by
    have : (((cx z).re ^ 2 : ℝ) : ℂ) = ((q : ℝ) : ℂ) := by push_cast; push_cast at hre; exact hre
    exact_mod_cast this
  have hne : (cx z).re ≠ 0 := by
    intro h0
    exact cx_ne_zero hz (Complex.ext (by rw [Complex.zero_re]; exact h0)
      (by rw [Complex.zero_im]; exact him))
  have : (0 : ℝ) < (q : ℝ) := by rw [← hq]; positivity
  exact_mod_cast this

def cConst {k ℓ : ℕ} (D : TwoPoleData k ℓ) : K :=
  D.G.leadingCoeff ^ (ℓ - 1) / ((D.n : K) * D.F.leadingCoeff ^ k)

theorem cConst_isReal {k ℓ : ℕ} (D : TwoPoleData k ℓ) : IsRealVal (cConst D) :=
  ((IsRealPoly.leadingCoeff D.realG).pow _).div
    ((isRealVal_natCast D.n).mul ((IsRealPoly.leadingCoeff D.realF).pow _))

lemma F_ne_zero {k ℓ : ℕ} (D : TwoPoleData k ℓ) : D.F ≠ 0 := fun h => D.F0 (by rw [h]; simp)

lemma G_ne_zero {k ℓ : ℕ} (D : TwoPoleData k ℓ) : D.G ≠ 0 := fun h => D.G0 (by rw [h]; simp)

lemma n_pos {k ℓ : ℕ} (D : TwoPoleData k ℓ) : 1 ≤ D.n := le_trans D.m_pos D.m_le

theorem cConst_ne_zero {k ℓ : ℕ} (D : TwoPoleData k ℓ) : cConst D ≠ 0 := by
  have hF : D.F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (F_ne_zero D)
  have hG : D.G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (G_ne_zero D)
  have hn : (D.n : K) ≠ 0 := by
    have := n_pos D
    exact_mod_cast Nat.cast_ne_zero.mpr (by omega : D.n ≠ 0)
  exact div_ne_zero (pow_ne_zero _ hG) (mul_ne_zero hn (pow_ne_zero _ hF))

theorem kappa_pos {m : ℕ} {c : K} {κ : ℚ} (hm : 1 ≤ m) (hc : c ≠ 0) (hcr : IsRealVal c)
    (hκ : (κ : K) = 2 * (m : K) ^ 3 * c ^ 2) : 0 < κ := by
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)

  have key : ((2 * (m : K) ^ 3 * c) : K) ^ 2 = ((κ * (2 * (m : ℚ) ^ 3) : ℚ) : K) := by
    push_cast
    rw [hκ]
    ring
  have hw : (2 * (m : K) ^ 3 * c) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hm0)) hc
  have hwr : IsRealVal (2 * (m : K) ^ 3 * c) :=
    (isRealVal_two.mul ((isRealVal_natCast m).pow 3)).mul hcr
  have hpos : 0 < κ * (2 * (m : ℚ) ^ 3) := rat_pos_of_real_sq hw hwr key
  have h2 : (0 : ℚ) < 2 * (m : ℚ) ^ 3 := by positivity
  by_contra hcon
  push_neg at hcon
  nlinarith

end JSP773.EqBA2
end
end

/- EqBAM2 -/
section
noncomputable section

namespace JSP773.EqB

open OAI.NumberTheory.Vojta.Unbounded.Four Polynomial

open scoped Classical

theorem twoPole_strict_degree_bound {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k)
    (D : TwoPoleData k ℓ) : (ℓ - 1) * D.n < k * D.m := by
  by_contra hcon
  push_neg at hcon
  have hn : 1 ≤ D.n := le_trans D.m_pos D.m_le
  refine EqBA2.twoPole_false_generic hℓ hk D.m_pos hn D.degF D.degG D.F0 D.G0 D.matching hcon
    (fun c κ hc0 hrel hκ => ?_)

  have hG1 : EqBA2.IsRealVal (D.G.eval 0) := EqBA2.IsRealPoly.eval_zero D.realG
  have hF1 : EqBA2.IsRealVal (D.F.eval 0) := EqBA2.IsRealPoly.eval_zero D.realF
  have hden : D.F.eval 0 ^ k * (-(D.n : K) * D.G.eval 0) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ D.F0)
      (mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega : D.n ≠ 0))) D.G0)
  have hceq : c = D.G.eval 0 ^ ℓ / (D.F.eval 0 ^ k * (-(D.n : K) * D.G.eval 0)) := by
    rw [eq_div_iff hden]
    exact hrel
  have hcreal : EqBA2.IsRealVal c := by
    rw [hceq]
    exact (hG1.pow ℓ).div
      ((hF1.pow k).mul (((EqBA2.isRealVal_natCast D.n).neg).mul hG1))
  exact EqBA2.kappa_pos D.m_pos hc0 hcreal hκ

end JSP773.EqB
end
end

/- EqBAM3Avg -/
section
noncomputable section

namespace JSP773.EqB.M3A

open Finset

variable {ι : Type*}

def lev1 : ℕ → ℚ := fun n => (n : ℚ)

def lev2 : ℕ → ℚ := fun n => (n : ℚ) ^ 2

@[simp] lemma lev1_apply (n : ℕ) : lev1 n = (n : ℚ) := rfl

@[simp] lemma lev2_apply (n : ℕ) : lev2 n = (n : ℚ) ^ 2 := rfl

structure Avg (ι : Type*) where

  E : Finset ι

  a : ι → ℕ

  b : ι → ℕ

  p : ι → ℚ

  q : ι → ℚ

  k : ℕ

  l : ℕ

  M : ℚ
  hk : 3 ≤ k
  hl : 3 ≤ l
  hM : 0 < M
  hp : ∀ t ∈ E, 0 < p t
  hq : ∀ t ∈ E, 0 < q t
  ha : ∀ t ∈ E, 1 ≤ a t ∧ a t ≤ k
  hb : ∀ t ∈ E, 1 ≤ b t ∧ b t ≤ l
  hfa : ∀ i, 1 ≤ i → i ≤ k → ∑ t ∈ E.filter (fun t => a t = i), p t = M
  hfb : ∀ j, 1 ≤ j → j ≤ l → ∑ t ∈ E.filter (fun t => b t = j), q t = M

namespace Avg

variable (A : Avg ι)

def S (w : ℕ → ℚ) (i : ℕ) : ℚ :=
  (∑ t ∈ A.E.filter (fun t => A.a t = i), A.p t * w (A.b t)) / A.M

def T (v : ℕ → ℚ) (j : ℕ) : ℚ :=
  (∑ t ∈ A.E.filter (fun t => A.b t = j), A.q t * v (A.a t)) / A.M

def MM (v : ℕ → ℚ) : ℕ → ℚ := A.S (A.T v)

lemma S_congr {w w' : ℕ → ℚ} (h : ∀ j, 1 ≤ j → j ≤ A.l → w j = w' j) (i : ℕ) :
    A.S w i = A.S w' i := by
  refine congrArg (· / A.M) (Finset.sum_congr rfl fun t ht => ?_)
  have htE := (Finset.mem_filter.mp ht).1
  rw [h _ (A.hb t htE).1 (A.hb t htE).2]

lemma T_congr {v v' : ℕ → ℚ} (h : ∀ i, 1 ≤ i → i ≤ A.k → v i = v' i) (j : ℕ) :
    A.T v j = A.T v' j := by
  refine congrArg (· / A.M) (Finset.sum_congr rfl fun t ht => ?_)
  have htE := (Finset.mem_filter.mp ht).1
  rw [h _ (A.ha t htE).1 (A.ha t htE).2]

private lemma S_aff (w₂ w₁ : ℕ → ℚ) (c₂ c₁ c₀ : ℚ) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ A.k) :
    A.S (fun j => c₂ * w₂ j + c₁ * w₁ j + c₀) i = c₂ * A.S w₂ i + c₁ * A.S w₁ i + c₀ := by
  have hsum : ∑ t ∈ A.E.filter (fun t => A.a t = i),
        A.p t * (c₂ * w₂ (A.b t) + c₁ * w₁ (A.b t) + c₀)
      = c₂ * (∑ t ∈ A.E.filter (fun t => A.a t = i), A.p t * w₂ (A.b t))
        + c₁ * (∑ t ∈ A.E.filter (fun t => A.a t = i), A.p t * w₁ (A.b t))
        + c₀ * (∑ t ∈ A.E.filter (fun t => A.a t = i), A.p t) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hMne : A.M ≠ 0 := A.hM.ne'
  rw [S, S, S, hsum, A.hfa i hi1 hik]
  field_simp

private lemma T_aff (v₂ v₁ : ℕ → ℚ) (c₂ c₁ c₀ : ℚ) {j : ℕ} (hj1 : 1 ≤ j) (hjl : j ≤ A.l) :
    A.T (fun n => c₂ * v₂ n + c₁ * v₁ n + c₀) j = c₂ * A.T v₂ j + c₁ * A.T v₁ j + c₀ := by
  have hsum : ∑ t ∈ A.E.filter (fun t => A.b t = j),
        A.q t * (c₂ * v₂ (A.a t) + c₁ * v₁ (A.a t) + c₀)
      = c₂ * (∑ t ∈ A.E.filter (fun t => A.b t = j), A.q t * v₂ (A.a t))
        + c₁ * (∑ t ∈ A.E.filter (fun t => A.b t = j), A.q t * v₁ (A.a t))
        + c₀ * (∑ t ∈ A.E.filter (fun t => A.b t = j), A.q t) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hMne : A.M ≠ 0 := A.hM.ne'
  rw [T, T, T, hsum, A.hfb j hj1 hjl]
  field_simp

lemma S_affine (w w₂ w₁ : ℕ → ℚ) (c₂ c₁ c₀ : ℚ)
    (hw : ∀ j, 1 ≤ j → j ≤ A.l → w j = c₂ * w₂ j + c₁ * w₁ j + c₀)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ A.k) :
    A.S w i = c₂ * A.S w₂ i + c₁ * A.S w₁ i + c₀ := by
  rw [A.S_congr (w' := fun j => c₂ * w₂ j + c₁ * w₁ j + c₀) hw i]
  exact A.S_aff w₂ w₁ c₂ c₁ c₀ hi1 hik

lemma T_affine (v v₂ v₁ : ℕ → ℚ) (c₂ c₁ c₀ : ℚ)
    (hv : ∀ n, 1 ≤ n → n ≤ A.k → v n = c₂ * v₂ n + c₁ * v₁ n + c₀)
    {j : ℕ} (hj1 : 1 ≤ j) (hjl : j ≤ A.l) :
    A.T v j = c₂ * A.T v₂ j + c₁ * A.T v₁ j + c₀ := by
  rw [A.T_congr (v' := fun n => c₂ * v₂ n + c₁ * v₁ n + c₀) hv j]
  exact A.T_aff v₂ v₁ c₂ c₁ c₀ hj1 hjl

lemma S_const (w : ℕ → ℚ) (c : ℚ) (hw : ∀ j, 1 ≤ j → j ≤ A.l → w j = c)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ A.k) : A.S w i = c := by
  have h := A.S_affine w w w 0 0 c (fun j hj1 hjl => by rw [hw j hj1 hjl]; ring) hi1 hik
  simpa using h

lemma T_const (v : ℕ → ℚ) (c : ℚ) (hv : ∀ n, 1 ≤ n → n ≤ A.k → v n = c)
    {j : ℕ} (hj1 : 1 ≤ j) (hjl : j ≤ A.l) : A.T v j = c := by
  have h := A.T_affine v v v 0 0 c (fun n hn1 hnk => by rw [hv n hn1 hnk]; ring) hj1 hjl
  simpa using h

lemma MM_affine (v v₂ v₁ : ℕ → ℚ) (c₂ c₁ c₀ : ℚ)
    (hv : ∀ n, 1 ≤ n → n ≤ A.k → v n = c₂ * v₂ n + c₁ * v₁ n + c₀)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ A.k) :
    A.MM v i = c₂ * A.MM v₂ i + c₁ * A.MM v₁ i + c₀ := by
  rw [MM, MM, MM]
  exact A.S_affine (A.T v) (A.T v₂) (A.T v₁) c₂ c₁ c₀
    (fun j hj1 hjl => A.T_affine v v₂ v₁ c₂ c₁ c₀ hv hj1 hjl) hi1 hik

lemma MM_const (v : ℕ → ℚ) (c : ℚ) (hv : ∀ n, 1 ≤ n → n ≤ A.k → v n = c)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ A.k) : A.MM v i = c := by
  have h := A.MM_affine v v v 0 0 c (fun n hn1 hnk => by rw [hv n hn1 hnk]; ring) hi1 hik
  simpa using h

lemma S_mono {w w' : ℕ → ℚ} (h : ∀ j, 1 ≤ j → j ≤ A.l → w j ≤ w' j) (i : ℕ) :
    A.S w i ≤ A.S w' i := by
  rw [S, S, div_le_div_iff_of_pos_right A.hM]
  refine Finset.sum_le_sum fun t ht => ?_
  have htE := (Finset.mem_filter.mp ht).1
  exact mul_le_mul_of_nonneg_left (h _ (A.hb t htE).1 (A.hb t htE).2) (A.hp t htE).le

lemma T_mono {v v' : ℕ → ℚ} (h : ∀ i, 1 ≤ i → i ≤ A.k → v i ≤ v' i) (j : ℕ) :
    A.T v j ≤ A.T v' j := by
  rw [T, T, div_le_div_iff_of_pos_right A.hM]
  refine Finset.sum_le_sum fun t ht => ?_
  have htE := (Finset.mem_filter.mp ht).1
  exact mul_le_mul_of_nonneg_left (h _ (A.ha t htE).1 (A.ha t htE).2) (A.hq t htE).le

lemma MM_mono {v v' : ℕ → ℚ} (h : ∀ i, 1 ≤ i → i ≤ A.k → v i ≤ v' i) (i : ℕ) :
    A.MM v i ≤ A.MM v' i :=
  A.S_mono (fun j _ _ => A.T_mono h j) i

lemma MM_abs_le {v : ℕ → ℚ} {C : ℚ} (h : ∀ i, 1 ≤ i → i ≤ A.k → |v i| ≤ C) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ A.k) : |A.MM v i| ≤ C := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1 : A.MM (fun _ => -C) i ≤ A.MM v i :=
      A.MM_mono (fun n hn1 hnk => neg_le_of_abs_le (h n hn1 hnk)) i
    rwa [A.MM_const (fun _ => -C) (-C) (fun _ _ _ => rfl) hi1 hik] at h1
  · have h1 : A.MM v i ≤ A.MM (fun _ => C) i :=
      A.MM_mono (fun n hn1 hnk => le_of_abs_le (h n hn1 hnk)) i
    rwa [A.MM_const (fun _ => C) C (fun _ _ _ => rfl) hi1 hik] at h1

private lemma grid_nonempty : (Finset.Icc 1 A.k).Nonempty :=
  ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by have := A.hk; omega⟩⟩

theorem abs_mu_le {v : ℕ → ℚ} {μ : ℚ}
    (hv : ∀ i, 1 ≤ i → i ≤ A.k → A.MM v i = μ * v i)
    (hne : ∃ i, 1 ≤ i ∧ i ≤ A.k ∧ v i ≠ 0) : |μ| ≤ 1 := by
  obtain ⟨i₀, hi₀, hmax⟩ :=
    Finset.exists_max_image (Finset.Icc 1 A.k) (fun i => |v i|) A.grid_nonempty
  obtain ⟨hi₀1, hi₀k⟩ := Finset.mem_Icc.mp hi₀
  have hbnd : ∀ i, 1 ≤ i → i ≤ A.k → |v i| ≤ |v i₀| := fun i h1 h2 =>
    hmax i (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  have hpos : 0 < |v i₀| := by
    obtain ⟨i, h1, h2, hvi⟩ := hne
    exact lt_of_lt_of_le (abs_pos.mpr hvi) (hbnd i h1 h2)
  have hkey : |μ| * |v i₀| ≤ 1 * |v i₀| := by
    have h1 : |A.MM v i₀| ≤ |v i₀| := A.MM_abs_le hbnd hi₀1 hi₀k
    rw [hv i₀ hi₀1 hi₀k, abs_mul] at h1
    linarith
  exact le_of_mul_le_mul_right hkey hpos

theorem shift_zero {v : ℕ → ℚ} {c : ℚ}
    (hv : ∀ i, 1 ≤ i → i ≤ A.k → A.MM v i = v i + c) : c = 0 := by
  have hle : c ≤ 0 := by
    obtain ⟨i₀, hi₀, hmax⟩ :=
      Finset.exists_max_image (Finset.Icc 1 A.k) (fun i => v i) A.grid_nonempty
    obtain ⟨hi₀1, hi₀k⟩ := Finset.mem_Icc.mp hi₀
    have h1 : A.MM v i₀ ≤ A.MM (fun _ => v i₀) i₀ :=
      A.MM_mono (fun i h1 h2 => hmax i (Finset.mem_Icc.mpr ⟨h1, h2⟩)) i₀
    rw [hv i₀ hi₀1 hi₀k,
      A.MM_const (fun _ => v i₀) (v i₀) (fun _ _ _ => rfl) hi₀1 hi₀k] at h1
    linarith
  have hge : 0 ≤ c := by
    obtain ⟨i₀, hi₀, hmin⟩ :=
      Finset.exists_max_image (Finset.Icc 1 A.k) (fun i => -v i) A.grid_nonempty
    obtain ⟨hi₀1, hi₀k⟩ := Finset.mem_Icc.mp hi₀
    have h1 : A.MM (fun _ => v i₀) i₀ ≤ A.MM v i₀ := by
      refine A.MM_mono (fun i h1 h2 => ?_) i₀
      have h2' : -v i ≤ -v i₀ := hmin i (Finset.mem_Icc.mpr ⟨h1, h2⟩)
      linarith
    rw [hv i₀ hi₀1 hi₀k,
      A.MM_const (fun _ => v i₀) (v i₀) (fun _ _ _ => rfl) hi₀1 hi₀k] at h1
    linarith
  linarith

private lemma fibre_step {E : Finset ι} {idx : ι → ℕ} {wt val : ι → ℚ} {Mw V : ℚ} {i : ℕ}
    (hM : 0 < Mw) (hwt : ∀ t ∈ E, 0 < wt t)
    (hsum : ∑ t ∈ E.filter (fun t => idx t = i), wt t = Mw)
    (hV : V = (∑ t ∈ E.filter (fun t => idx t = i), wt t * val t) / Mw)
    {t₀ : ι} (ht₀ : t₀ ∈ E) (hidx : idx t₀ = i) (hlt : val t₀ < V) :
    ∃ s ∈ E, idx s = i ∧ V < val s := by
  by_contra hcon
  push_neg at hcon
  have hmem : t₀ ∈ E.filter (fun t => idx t = i) := Finset.mem_filter.mpr ⟨ht₀, hidx⟩
  have hkey : ∑ t ∈ E.filter (fun t => idx t = i), wt t * val t
      < ∑ t ∈ E.filter (fun t => idx t = i), wt t * V := by
    refine Finset.sum_lt_sum (fun t ht => ?_) ⟨t₀, hmem, ?_⟩
    · have htE := (Finset.mem_filter.mp ht).1
      have hidx' := (Finset.mem_filter.mp ht).2
      exact mul_le_mul_of_nonneg_left (hcon t htE hidx') (hwt t htE).le
    · exact mul_lt_mul_of_pos_left hlt (hwt t₀ ht₀)
  rw [← Finset.sum_mul, hsum] at hkey
  have hVM : V * Mw = ∑ t ∈ E.filter (fun t => idx t = i), wt t * val t := by
    rw [hV, div_mul_cancel₀ _ hM.ne']
  nlinarith [hkey, hVM]

theorem avg_eq {u w : ℕ → ℚ}
    (hu : ∀ i, 1 ≤ i → i ≤ A.k → u i = A.S w i)
    (hw : ∀ j, 1 ≤ j → j ≤ A.l → w j = A.T u j) :
    ∀ t ∈ A.E, u (A.a t) = w (A.b t) := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨t₁, ht₁E, ht₁⟩ := hcon
  set B := A.E.filter (fun t => u (A.a t) ≠ w (A.b t)) with hBdef
  have hBne : B.Nonempty := ⟨t₁, Finset.mem_filter.mpr ⟨ht₁E, ht₁⟩⟩
  obtain ⟨t₀, ht₀B, ht₀max⟩ :=
    Finset.exists_max_image B (fun t => max (u (A.a t)) (w (A.b t))) hBne
  have ht₀E : t₀ ∈ A.E := (Finset.mem_filter.mp ht₀B).1
  have ht₀ne : u (A.a t₀) ≠ w (A.b t₀) := (Finset.mem_filter.mp ht₀B).2
  rcases lt_or_gt_of_ne ht₀ne with hlt | hgt
  ·
    obtain ⟨hj1, hjl⟩ := A.hb t₀ ht₀E
    have hV : w (A.b t₀)
        = (∑ t ∈ A.E.filter (fun t => A.b t = A.b t₀), A.q t * u (A.a t)) / A.M := by
      rw [hw _ hj1 hjl]; rfl
    obtain ⟨s, hsE, hsb, hsgt⟩ :=
      fibre_step A.hM A.hq (A.hfb _ hj1 hjl) hV ht₀E rfl hlt
    have hsB : s ∈ B := by
      refine Finset.mem_filter.mpr ⟨hsE, ?_⟩
      rw [hsb]
      exact fun h => absurd h (ne_of_gt hsgt)
    have hmax := ht₀max s hsB
    simp only [hsb] at hmax hsgt
    have h1 : max (u (A.a t₀)) (w (A.b t₀)) = w (A.b t₀) := max_eq_right hlt.le
    have h2 : u (A.a s) ≤ max (u (A.a s)) (w (A.b t₀)) := le_max_left _ _
    rw [h1] at hmax
    linarith
  ·
    obtain ⟨hi1, hik⟩ := A.ha t₀ ht₀E
    have hV : u (A.a t₀)
        = (∑ t ∈ A.E.filter (fun t => A.a t = A.a t₀), A.p t * w (A.b t)) / A.M := by
      rw [hu _ hi1 hik]; rfl
    obtain ⟨s, hsE, hsa, hsgt⟩ :=
      fibre_step A.hM A.hp (A.hfa _ hi1 hik) hV ht₀E rfl hgt
    have hsB : s ∈ B := by
      refine Finset.mem_filter.mpr ⟨hsE, ?_⟩
      rw [hsa]
      exact fun h => absurd h.symm (ne_of_gt hsgt)
    have hmax := ht₀max s hsB
    simp only [hsa] at hmax hsgt
    have h1 : max (u (A.a t₀)) (w (A.b t₀)) = u (A.a t₀) := max_eq_left hgt.le
    have h2 : w (A.b s) ≤ max (u (A.a t₀)) (w (A.b s)) := le_max_right _ _
    rw [h1] at hmax
    linarith

theorem main {b1 a1 d1 c1 l1 b2 a2 d2 c2 l2 : ℚ}
    (hS1 : ∀ i, 1 ≤ i → i ≤ A.k → A.S lev1 i = b1 + a1 * i)
    (hS2 : ∀ i, 1 ≤ i → i ≤ A.k → A.S lev2 i = d1 + c1 * i + l1 * (i : ℚ) ^ 2)
    (hT1 : ∀ j, 1 ≤ j → j ≤ A.l → A.T lev1 j = b2 + a2 * j)
    (hT2 : ∀ j, 1 ≤ j → j ≤ A.l → A.T lev2 j = d2 + c2 * j + l2 * (j : ℚ) ^ 2) :
    l1 * l2 ≤ 1 ∧ (l1 * l2 = 1 → ∃ g : ℚ, ∀ t ∈ A.E,
      ((A.a t : ℚ) ^ 2 + g * (A.a t))
        = l2 * (A.b t : ℚ) ^ 2 + (c2 + g * a2) * (A.b t) + (d2 + g * b2)) := by
  classical
  set α := a1 * a2 with hαdef
  set β := a2 * b1 + b2 with hβdef
  set γ := l2 * c1 + c2 * a1 with hγdef
  set δ := l2 * d1 + c2 * b1 + d2 with hδdef
  set lam := l1 * l2 with hlamdef
  have hk3 : (3 : ℚ) ≤ (A.k : ℚ) := by exact_mod_cast A.hk

  have hMM1 : ∀ i, 1 ≤ i → i ≤ A.k → A.MM lev1 i = α * i + β := by
    intro i hi1 hik
    rw [MM, A.S_affine (A.T lev1) lev2 lev1 0 a2 b2
      (fun j hj1 hjl => by rw [hT1 j hj1 hjl]; simp only [lev1_apply, lev2_apply]; ring)
      hi1 hik, hS1 i hi1 hik, hαdef, hβdef]
    ring
  have hMM2 : ∀ i, 1 ≤ i → i ≤ A.k → A.MM lev2 i = lam * (i : ℚ) ^ 2 + γ * i + δ := by
    intro i hi1 hik
    rw [MM, A.S_affine (A.T lev2) lev2 lev1 l2 c2 d2
      (fun j hj1 hjl => by rw [hT2 j hj1 hjl]; simp only [lev1_apply, lev2_apply]; ring)
      hi1 hik, hS1 i hi1 hik, hS2 i hi1 hik, hlamdef, hγdef, hδdef]
    ring

  have hMMq : ∀ (v : ℕ → ℚ) (e2 e1 e0 : ℚ),
      (∀ n, 1 ≤ n → n ≤ A.k → v n = e2 * (n : ℚ) ^ 2 + e1 * (n : ℚ) + e0) →
      ∀ i, 1 ≤ i → i ≤ A.k →
        A.MM v i = e2 * (lam * (i : ℚ) ^ 2 + γ * i + δ) + e1 * (α * i + β) + e0 := by
    intro v e2 e1 e0 hv i hi1 hik
    rw [A.MM_affine v lev2 lev1 e2 e1 e0
      (fun n hn1 hnk => by rw [hv n hn1 hnk]; simp only [lev1_apply, lev2_apply]) hi1 hik,
      hMM1 i hi1 hik, hMM2 i hi1 hik]

  have hαle : α ≤ 1 := by
    rcases eq_or_ne α 1 with h1 | h1
    · exact le_of_eq h1
    · have hαne : α - 1 ≠ 0 := sub_ne_zero.mpr h1
      obtain ⟨c, hcfix⟩ : ∃ c : ℚ, β + c = α * c := by
        refine ⟨β / (α - 1), ?_⟩
        have h : β / (α - 1) * (α - 1) = β := by field_simp
        linear_combination -h
      set v : ℕ → ℚ := fun n => (n : ℚ) + c with hvdef
      have hev : ∀ i, 1 ≤ i → i ≤ A.k → A.MM v i = α * v i := by
        intro i hi1 hik
        rw [hMMq v 0 1 c (fun n _ _ => by simp only [hvdef]; ring) i hi1 hik]
        simp only [hvdef]
        linear_combination hcfix
      have hne : ∃ i, 1 ≤ i ∧ i ≤ A.k ∧ v i ≠ 0 := by
        by_contra hc2
        push_neg at hc2
        have e1 := hc2 1 (by omega) (by have := A.hk; omega)
        have e2 := hc2 2 (by omega) (by have := A.hk; omega)
        simp only [hvdef] at e1 e2
        norm_num at e1 e2
        linarith
      exact le_trans (le_abs_self α) (A.abs_mu_le hev hne)

  have hlamle : lam ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    have hlam1 : lam - 1 ≠ 0 := by intro h; rw [sub_eq_zero] at h; linarith
    have hlamα : lam - α ≠ 0 := by intro h; rw [sub_eq_zero] at h; linarith
    obtain ⟨g, hgfix⟩ : ∃ g : ℚ, γ + g * α = lam * g := by
      refine ⟨γ / (lam - α), ?_⟩
      have h : γ / (lam - α) * (lam - α) = γ := by field_simp
      linear_combination -h
    obtain ⟨c, hcfix⟩ : ∃ c : ℚ, δ + g * β + c = lam * c := by
      refine ⟨(δ + g * β) / (lam - 1), ?_⟩
      have h : (δ + g * β) / (lam - 1) * (lam - 1) = δ + g * β := by field_simp
      linear_combination -h
    set v : ℕ → ℚ := fun n => (n : ℚ) ^ 2 + g * (n : ℚ) + c with hvdef
    have hev : ∀ i, 1 ≤ i → i ≤ A.k → A.MM v i = lam * v i := by
      intro i hi1 hik
      rw [hMMq v 1 g c (fun n _ _ => by simp only [hvdef]; ring) i hi1 hik]
      simp only [hvdef]
      linear_combination (i : ℚ) * hgfix + hcfix
    have hne : ∃ i, 1 ≤ i ∧ i ≤ A.k ∧ v i ≠ 0 := by
      by_contra hc2
      push_neg at hc2
      have e1 := hc2 1 (by omega) (by have := A.hk; omega)
      have e2 := hc2 2 (by omega) (by have := A.hk; omega)
      have e3 := hc2 3 (by omega) (by have := A.hk; omega)
      simp only [hvdef] at e1 e2 e3
      norm_num at e1 e2 e3
      linarith
    have := le_trans (le_abs_self lam) (A.abs_mu_le hev hne)
    linarith
  refine ⟨hlamle, fun hlam1 => ?_⟩

  have hfix : ∃ g : ℚ, γ + g * α = g ∧ δ + g * β = 0 := by
    rcases eq_or_ne α 1 with hα1 | hα1
    ·
      have hβ0 : β = 0 := by
        refine A.shift_zero (v := lev1) (c := β) (fun i hi1 hik => ?_)
        rw [hMM1 i hi1 hik, hα1]
        simp only [lev1_apply]
        ring
      have hMM1' : ∀ i, 1 ≤ i → i ≤ A.k → A.MM lev1 i = (i : ℚ) := by
        intro i hi1 hik
        rw [hMM1 i hi1 hik, hα1, hβ0]; ring
      have hMMaff : ∀ (v : ℕ → ℚ) (e1 e0 : ℚ),
          (∀ n, 1 ≤ n → n ≤ A.k → v n = e1 * (n : ℚ) + e0) →
          ∀ i, 1 ≤ i → i ≤ A.k → A.MM v i = e1 * (i : ℚ) + e0 := by
        intro v e1 e0 hv i hi1 hik
        rw [A.MM_affine v lev2 lev1 0 e1 e0
          (fun n hn1 hnk => by rw [hv n hn1 hnk]; simp only [lev1_apply, lev2_apply]; ring)
          hi1 hik, hMM1' i hi1 hik]
        ring
      have hk1 : (1 : ℕ) ≤ A.k := by have := A.hk; omega

      have hR : γ * (A.k : ℚ) + δ = 0 := by
        have hup : A.MM lev2 A.k ≤ (A.k : ℚ) ^ 2 := by
          have h := A.MM_mono (v := lev2) (v' := fun _ => (A.k : ℚ) ^ 2) (fun i hi1 hik => ?_) A.k
          · rwa [A.MM_const (fun _ => (A.k : ℚ) ^ 2) ((A.k : ℚ) ^ 2) (fun _ _ _ => rfl) hk1
              (le_refl A.k)] at h
          · have hiq : (i : ℚ) ≤ (A.k : ℚ) := by exact_mod_cast hik
            have hi1q : (1 : ℚ) ≤ (i : ℚ) := by exact_mod_cast hi1
            simp only [lev2_apply]
            nlinarith
        have hlo : (A.k : ℚ) ^ 2 ≤ A.MM lev2 A.k := by
          have h := A.MM_mono (v := fun n => 2 * (A.k : ℚ) * (n : ℚ) - (A.k : ℚ) ^ 2)
            (v' := lev2) (fun i hi1 hik => ?_) A.k
          · rw [hMMaff (fun n => 2 * (A.k : ℚ) * (n : ℚ) - (A.k : ℚ) ^ 2) (2 * (A.k : ℚ))
              (-(A.k : ℚ) ^ 2) (fun n _ _ => by ring) A.k hk1 (le_refl A.k)] at h
            calc (A.k : ℚ) ^ 2 = 2 * (A.k : ℚ) * (A.k : ℚ) + -(A.k : ℚ) ^ 2 := by ring
              _ ≤ _ := h
          · have hiq : (i : ℚ) ≤ (A.k : ℚ) := by exact_mod_cast hik
            have hi1q : (1 : ℚ) ≤ (i : ℚ) := by exact_mod_cast hi1
            simp only [lev2_apply]
            nlinarith
        have heq : A.MM lev2 A.k = (A.k : ℚ) ^ 2 := le_antisymm hup hlo
        rw [hMM2 A.k hk1 (le_refl A.k), hlam1, one_mul] at heq
        linarith

      have hL : γ + δ = 0 := by
        have hlo : (1 : ℚ) ≤ A.MM lev2 1 := by
          have h := A.MM_mono (v := fun _ => (1 : ℚ)) (v' := lev2) (fun i hi1 hik => ?_) 1
          · rwa [A.MM_const (fun _ => (1 : ℚ)) 1 (fun _ _ _ => rfl) (le_refl 1) hk1] at h
          · have hi1q : (1 : ℚ) ≤ (i : ℚ) := by exact_mod_cast hi1
            simp only [lev2_apply]
            nlinarith
        have hup : A.MM lev2 1 ≤ 1 := by
          have h := A.MM_mono (v := lev2)
            (v' := fun n => ((A.k : ℚ) + 1) * (n : ℚ) - (A.k : ℚ)) (fun i hi1 hik => ?_) 1
          · rw [hMMaff (fun n => ((A.k : ℚ) + 1) * (n : ℚ) - (A.k : ℚ)) ((A.k : ℚ) + 1)
              (-(A.k : ℚ)) (fun n _ _ => by ring) 1 (le_refl 1) hk1] at h
            calc A.MM lev2 1 ≤ ((A.k : ℚ) + 1) * ((1 : ℕ) : ℚ) + -(A.k : ℚ) := h
              _ = 1 := by push_cast; ring
          · have hiq : (i : ℚ) ≤ (A.k : ℚ) := by exact_mod_cast hik
            have hi1q : (1 : ℚ) ≤ (i : ℚ) := by exact_mod_cast hi1
            simp only [lev2_apply]
            nlinarith
        have heq : A.MM lev2 1 = 1 := le_antisymm hup hlo
        rw [hMM2 1 (le_refl 1) hk1, hlam1, one_mul] at heq
        push_cast at heq
        linarith
      have hγ0 : γ = 0 := by
        have hmul : γ * ((A.k : ℚ) - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h | h
        · exact h
        · exfalso; rw [sub_eq_zero] at h; linarith
      have hδ0 : δ = 0 := by linarith
      exact ⟨0, by rw [hγ0]; ring, by rw [hδ0]; ring⟩
    ·
      have hαne : (1 : ℚ) - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα1)
      set g := γ / (1 - α) with hgdef
      have hgfix : γ + g * α = g := by
        have h : γ / (1 - α) * (1 - α) = γ := by field_simp
        rw [hgdef]
        linear_combination -h
      refine ⟨g, hgfix, ?_⟩
      refine A.shift_zero (v := fun n => (n : ℚ) ^ 2 + g * (n : ℚ)) (c := δ + g * β)
        (fun i hi1 hik => ?_)
      rw [hMMq (fun n => (n : ℚ) ^ 2 + g * (n : ℚ)) 1 g 0 (fun n _ _ => by ring) i hi1 hik, hlam1]
      linear_combination (i : ℚ) * hgfix
  obtain ⟨g, hgfix, hg0⟩ := hfix
  refine ⟨g, ?_⟩
  set u : ℕ → ℚ := fun n => (n : ℚ) ^ 2 + g * (n : ℚ) with hudef
  set w : ℕ → ℚ := fun j => l2 * (j : ℚ) ^ 2 + (c2 + g * a2) * (j : ℚ) + (d2 + g * b2) with hwdef
  have hwT : ∀ j, 1 ≤ j → j ≤ A.l → w j = A.T u j := by
    intro j hj1 hjl
    rw [A.T_affine u lev2 lev1 1 g 0
      (fun n _ _ => by simp only [hudef, lev1_apply, lev2_apply]; ring) hj1 hjl,
      hT1 j hj1 hjl, hT2 j hj1 hjl]
    simp only [hwdef]
    ring
  have huS : ∀ i, 1 ≤ i → i ≤ A.k → u i = A.S w i := by
    intro i hi1 hik
    have hfixi : A.MM u i = u i := by
      rw [hMMq u 1 g 0 (fun n _ _ => by simp only [hudef]; ring) i hi1 hik, hlam1]
      simp only [hudef]
      linear_combination (i : ℚ) * hgfix + hg0
    rw [← hfixi, MM, A.S_congr (w' := w) (fun j hj1 hjl => (hwT j hj1 hjl).symm) i]
  exact A.avg_eq huS hwT

end Avg

end JSP773.EqB.M3A
end
end

/- EqBAM3ConicAr -/
section
namespace JSP773.EqB.M3

theorem sq_le (n i : ℤ) (h1 : 1 ≤ i) (h2 : i ≤ n) : (n + 1 - 2 * i) ^ 2 ≤ (n - 1) ^ 2 := by
  nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ i - 1) (by linarith : (0 : ℤ) ≤ n - i)]

theorem sq_le_sub (n i : ℤ) (h1 : 1 ≤ i) (h2 : i ≤ n)
    (h : (n + 1 - 2 * i) ^ 2 < (n - 1) ^ 2) : (n + 1 - 2 * i) ^ 2 ≤ (n - 3) ^ 2 := by
  have hi2 : 2 ≤ i := by
    rcases (by omega : i = 1 ∨ 2 ≤ i) with rfl | h3
    · exfalso; nlinarith
    · exact h3
  have hi3 : i ≤ n - 1 := by
    rcases (by omega : i = n ∨ i ≤ n - 1) with rfl | h4
    · exfalso; nlinarith
    · exact h4
  nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ (n - 3) - (n + 1 - 2 * i))
    (by linarith : (0 : ℤ) ≤ (n - 3) + (n + 1 - 2 * i))]

theorem arith {k ℓ : ℤ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) {q g : ℚ} (hq : 0 < q)
    (h1 : ∀ i : ℤ, 1 ≤ i → i ≤ k → ∃ j : ℤ, 1 ≤ j ∧ j ≤ ℓ ∧
      ((k : ℚ) + 1 - 2 * i) ^ 2 - q * ((ℓ : ℚ) + 1 - 2 * j) ^ 2 = 4 * g)
    (h2 : ∀ j : ℤ, 1 ≤ j → j ≤ ℓ → ∃ i : ℤ, 1 ≤ i ∧ i ≤ k ∧
      ((k : ℚ) + 1 - 2 * i) ^ 2 - q * ((ℓ : ℚ) + 1 - 2 * j) ^ 2 = 4 * g)
    {x y : ℤ} (hx : 0 ≤ x) (hxy : x + k ≤ y)
    (hp : ((k : ℚ) + 1 + 2 * x) ^ 2 - q * ((ℓ : ℚ) + 1 + 2 * y) ^ 2 = 4 * g) : False := by
  have hk3 : (3 : ℤ) ≤ k := le_trans hℓ hk
  have hℓQ : (3 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hℓ
  have hkQ : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk3
  have hkℓQ : (ℓ : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk

  obtain ⟨i₁, hi₁a, hi₁b, e₁⟩ := h2 1 le_rfl (by omega)
  obtain ⟨j₁, hj₁a, hj₁b, e₂⟩ := h1 1 le_rfl (by omega)
  have b₁ : ((k : ℚ) + 1 - 2 * (i₁ : ℚ)) ^ 2 ≤ ((k : ℚ) - 1) ^ 2 := by
    exact_mod_cast sq_le k i₁ hi₁a hi₁b
  have b₂ : ((ℓ : ℚ) + 1 - 2 * (j₁ : ℚ)) ^ 2 ≤ ((ℓ : ℚ) - 1) ^ 2 := by
    exact_mod_cast sq_le ℓ j₁ hj₁a hj₁b
  have d₂ : q * ((ℓ : ℚ) + 1 - 2 * (j₁ : ℚ)) ^ 2 ≤ q * ((ℓ : ℚ) - 1) ^ 2 :=
    mul_le_mul_of_nonneg_left b₂ hq.le
  push_cast at e₁ e₂
  have hmax : q * ((ℓ : ℚ) - 1) ^ 2 + 4 * g = ((k : ℚ) - 1) ^ 2 := by linarith

  obtain ⟨j₂, hj₂a, hj₂b, e₃⟩ := h1 2 (by omega) (by omega)
  obtain ⟨i₂, hi₂a, hi₂b, e₄⟩ := h2 2 (by omega) (by omega)
  push_cast at e₃ e₄

  have hlt₂ : ((ℓ : ℚ) + 1 - 2 * (j₂ : ℚ)) ^ 2 < ((ℓ : ℚ) - 1) ^ 2 := by
    have hstep : q * ((ℓ : ℚ) + 1 - 2 * (j₂ : ℚ)) ^ 2 < q * ((ℓ : ℚ) - 1) ^ 2 := by linarith
    exact lt_of_mul_lt_mul_left (by linarith [hstep]) hq.le
  have hb₂ : ((ℓ : ℚ) + 1 - 2 * (j₂ : ℚ)) ^ 2 ≤ ((ℓ : ℚ) - 3) ^ 2 := by
    have hZ : ((ℓ : ℤ) + 1 - 2 * j₂) ^ 2 < ((ℓ : ℤ) - 1) ^ 2 := by exact_mod_cast hlt₂
    exact_mod_cast sq_le_sub ℓ j₂ hj₂a hj₂b hZ
  have hsq3 : ((ℓ : ℚ) - 3) ^ 2 < ((ℓ : ℚ) - 1) ^ 2 := by linarith
  have hlt₄ : ((k : ℚ) + 1 - 2 * (i₂ : ℚ)) ^ 2 < ((k : ℚ) - 1) ^ 2 := by
    have := mul_lt_mul_of_pos_left hsq3 hq
    linarith
  have hb₄ : ((k : ℚ) + 1 - 2 * (i₂ : ℚ)) ^ 2 ≤ ((k : ℚ) - 3) ^ 2 := by
    have hZ : ((k : ℤ) + 1 - 2 * i₂) ^ 2 < ((k : ℤ) - 1) ^ 2 := by exact_mod_cast hlt₄
    exact_mod_cast sq_le_sub k i₂ hi₂a hi₂b hZ
  have hsub : q * ((ℓ : ℚ) - 3) ^ 2 + 4 * g = ((k : ℚ) - 3) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hb₂ hq.le
    linarith

  have hq1 : (1 : ℚ) ≤ q := by
    have hlin : q * (4 * (ℓ : ℚ) - 8) = 4 * (k : ℚ) - 8 := by linarith
    have hpos : (0 : ℚ) < 4 * (ℓ : ℚ) - 8 := by linarith
    have : (1 : ℚ) * (4 * (ℓ : ℚ) - 8) ≤ q * (4 * (ℓ : ℚ) - 8) := by rw [hlin]; linarith
    exact le_of_mul_le_mul_right (by linarith [this]) hpos

  have hx0 : (0 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
  have hXpos : (0 : ℚ) < (k : ℚ) + 1 + 2 * (x : ℚ) := by linarith
  have hYX : (k : ℚ) + 1 + 2 * (x : ℚ) < (ℓ : ℚ) + 1 + 2 * (y : ℚ) := by
    have : (x : ℚ) + (k : ℚ) ≤ (y : ℚ) := by exact_mod_cast hxy
    linarith
  have hYbig : ((ℓ : ℚ) - 1) ^ 2 ≤ ((ℓ : ℚ) + 1 + 2 * (y : ℚ)) ^ 2 := by
    have hy : (0 : ℚ) ≤ (y : ℚ) := by linarith [hYX]
    have := mul_nonneg (by linarith : (0 : ℚ) ≤ 1 + (y : ℚ)) (by linarith : (0 : ℚ) ≤ (ℓ : ℚ) + y)
    linarith
  have hkl : ((ℓ : ℚ) - 1) ^ 2 ≤ ((k : ℚ) - 1) ^ 2 := by
    have := mul_nonneg (by linarith : (0 : ℚ) ≤ (k : ℚ) - ℓ)
      (by linarith : (0 : ℚ) ≤ (k : ℚ) + ℓ - 2)
    linarith

  have hge : ((ℓ : ℚ) + 1 + 2 * (y : ℚ)) ^ 2 ≤ ((k : ℚ) + 1 + 2 * (x : ℚ)) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hq1
      (by linarith [hYbig] : (0 : ℚ) ≤ ((ℓ : ℚ) + 1 + 2 * (y : ℚ)) ^ 2 - ((ℓ : ℚ) - 1) ^ 2)
    linarith
  have hfin := mul_pos (by linarith : (0 : ℚ) < ((ℓ : ℚ) + 1 + 2 * y) - ((k : ℚ) + 1 + 2 * x))
    (by linarith : (0 : ℚ) < ((ℓ : ℚ) + 1 + 2 * y) + ((k : ℚ) + 1 + 2 * x))
  linarith

end JSP773.EqB.M3
end
