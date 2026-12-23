import Conjectures.Erdos.P931.Power04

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

/- DUnAssembly32 -/
section
namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open Polynomial JSP773.DSec1

open scoped Classical

private theorem onePole_32_seam {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hlk : ℓ < k) (D : OnePoleData k ℓ)
    (E : ∀ {f g : K[X]}, 1 ≤ f.natDegree → 1 ≤ g.natDegree → ∀ {tstar : K},
      (∀ τ, (τ ∈ marksP (fun i : ℕ => (i : K)) f k ∧
          τ ∉ marksP (fun i : ℕ => (i : K)) g ℓ) ∨
        (τ ∈ marksP (fun i : ℕ => (i : K)) g ℓ ∧
          τ ∉ marksP (fun i : ℕ => (i : K)) f k) → τ = tstar) →
      (((k : ℤ) - 1) * f.natDegree ≤ (ℓ : ℤ) * g.natDegree) →
      (((ℓ : ℤ) - 1) * g.natDegree < (k : ℤ) * f.natDegree) → False) :
    False := by
  have hlk' : ℓ ≤ k := le_of_lt hlk
  have hm : 1 ≤ D.F.natDegree := D.degF_pos
  have hmn : D.F.natDegree < D.G.natDegree := D.degF_lt_degG hℓ hlk'
  have hf : 1 ≤ (-(D.F + C 1)).natDegree := by rw [natDegree_neg_add_one]; exact hm
  have hg : 1 ≤ (-(D.G + C 1)).natDegree := by
    rw [natDegree_neg_add_one]; exact le_trans hm (le_of_lt hmn)
  obtain ⟨tstar, hlone⟩ := DUn.exists_tstar_marks D.symm_card
  have hk1 : 1 ≤ k := by omega
  have hl1 : 1 ≤ ℓ := by omega
  have hA : (((k : ℤ) - 1)) * ((-(D.F + C 1)).natDegree : ℤ)
      ≤ (ℓ : ℤ) * ((-(D.G + C 1)).natDegree : ℤ) := by
    rw [natDegree_neg_add_one, natDegree_neg_add_one]
    have h : (((k - 1) * D.F.natDegree : ℕ) : ℤ) ≤ ((ℓ * D.G.natDegree : ℕ) : ℤ) := by
      exact_mod_cast D.lower_degree_bound
    push_cast [Nat.cast_sub hk1] at h
    linarith [h]
  have hB : ((ℓ : ℤ) - 1) * ((-(D.G + C 1)).natDegree : ℤ)
      < (k : ℤ) * ((-(D.F + C 1)).natDegree : ℤ) := by
    rw [natDegree_neg_add_one, natDegree_neg_add_one]
    have h : (((ℓ - 1) * D.G.natDegree : ℕ) : ℤ) < ((k * D.F.natDegree : ℕ) : ℤ) := by
      exact_mod_cast D.strict_degree_bound hℓ hlk
    push_cast [Nat.cast_sub hl1] at h
    linarith [h]
  exact E hf hg hlone hA hB

theorem isEmpty_onePoleData_of_32_three {k : ℕ} (hk : 197 ≤ k) : IsEmpty (OnePoleData k 3) := by
  refine ⟨fun D => onePole_32_seam (by norm_num) (by omega) D ?_⟩
  intro f g hf hg tstar hlone hA hB
  have hone : (1 : K) ≠ 0 := by simp
  refine DSec1.excluded_32_three hf hg hone hone (Ag := k - 1) (by omega) hk hlone ?_ ?_
  · have := hA; push_cast at this ⊢; linarith [this]
  · have := hB; push_cast at this ⊢; linarith [this]

theorem isEmpty_onePoleData_of_32_four {k : ℕ} (hk : 128 ≤ k) : IsEmpty (OnePoleData k 4) := by
  refine ⟨fun D => onePole_32_seam (by norm_num) (by omega) D ?_⟩
  intro f g hf hg tstar hlone hA hB
  have hone : (1 : K) ≠ 0 := by simp
  refine DSec1.excluded_32_four hf hg hone hone (Ag := k - 1) (by omega) hk hlone ?_ ?_
  · have := hA; push_cast at this ⊢; linarith [this]
  · have := hB; push_cast at this ⊢; linarith [this]

theorem isEmpty_twoPoleData_of_32_four {k : ℕ} (hk : 128 ≤ k) : IsEmpty (TwoPoleData k 4) := by
  classical
  refine ⟨fun D => ?_⟩
  have hone : (1 : K) ≠ 0 := by simp
  have hm : 1 ≤ D.m := D.m_pos
  have hn : 1 ≤ D.n := le_trans hm D.m_le
  have hlk : (4 : ℕ) < k := by omega
  have hstrict : (4 - 1) * D.n < k * D.m := D.strict_bound (by norm_num) hlk
  refine DSec1.excluded_32_four_two_count hm hn D.degF D.degG D.F0 D.G0 hone hone
    (Ag := k - 1) (by omega) hk D.matching ?_
  have h : ((3 * D.n : ℕ) : ℤ) < ((k * D.m : ℕ) : ℤ) := by exact_mod_cast hstrict
  push_cast at h ⊢
  linarith [h]

theorem isEmpty_twoPoleData_of_32_three_of {k : ℕ} (hk : 197 ≤ k)
    (hstrict : ∀ D : TwoPoleData k 3, 2 * D.n < k * D.m) : IsEmpty (TwoPoleData k 3) := by
  classical
  refine ⟨fun D => ?_⟩
  have hone : (1 : K) ≠ 0 := by simp
  have hm : 1 ≤ D.m := D.m_pos
  have hn : 1 ≤ D.n := le_trans hm D.m_le
  refine DSec1.excluded_32_three_two_count hm hn D.degF D.degG D.F0 D.G0 hone hone
    (Ag := k - 1) (by omega) hk D.matching ?_
  have h : ((2 * D.n : ℕ) : ℤ) < ((k * D.m : ℕ) : ℤ) := by exact_mod_cast hstrict D
  push_cast at h ⊢
  linarith [h]

theorem halves_of_32_four {k : ℕ} (hk : 128 ≤ k) :
    IsEmpty (OnePoleData k 4) ∧ IsEmpty (TwoPoleData k 4) :=
  ⟨isEmpty_onePoleData_of_32_four hk, isEmpty_twoPoleData_of_32_four hk⟩

end JSP773
end

/- DStrictThree -/
section
noncomputable section

open Polynomial Finset
namespace JSP773.StrictTwo

section Pure
variable {ι : Type*} {T : Finset ι} {iF jG eG : ι → ℕ} {k ℓ : ℕ}

theorem pure_bound_lt {m n : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ ℓ)
    (hi : ∀ t ∈ T, iF t ∈ Icc 1 k) (hj : ∀ t ∈ T, jG t ∈ Icc 1 ℓ) (he : ∀ t ∈ T, 1 ≤ eG t)
    (hcard : ∀ i ∈ Icc 1 k, (T.filter fun t => iF t = i).card = 2 * m)
    (hesum : ∀ j ∈ Icc 1 ℓ, ∑ t ∈ T with jG t = j, (eG t : ℚ) = 2 * n)
    (hU : ∀ i ∈ Icc 1 k, UU T iF jG eG k ℓ i ≤ 2 * m * RR k ℓ ^ 2)
    (hk2 : 2 ≤ k) (hu2 : UU T iF jG eG k ℓ 2 < 2 * m * RR k ℓ ^ 2) :
    (m : ℚ) * 2 ^ (k - 1) < n * 2 ^ (ℓ - 1) := by
  set R := RR k ℓ
  have hR : 0 < R := RR_pos
  set Wv : ℕ → ℚ := fun i => ((k - 1).factorial : ℚ) / fct k i
  set Z : ℕ → ℚ := fun j => ((ℓ - 1).factorial : ℚ) / fct ℓ j
  have hWv : ∀ i, 0 ≤ Wv i := fun i =>
    div_nonneg (by exact_mod_cast (Nat.factorial_pos _).le) (fct_pos _ _).le
  have hkf : (0 : ℚ) < (k - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hlf : (0 : ℚ) < (ℓ - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have key : ∀ t ∈ T, Wv (iF t) * (3 - (rr iF jG eG k ℓ t / R) ^ 2) ≤ 2 * (eG t : ℚ) * Z (jG t) := by
    intro t ht
    have hpos := rr_pos (iF := iF) (jG := jG) (k := k) (ℓ := ℓ) (he t ht)
    have h := pointwise (hWv (iF t)) (div_pos hpos hR)
    refine h.trans (le_of_eq ?_)
    have he0 : (0 : ℚ) < eG t := by exact_mod_cast he t ht
    have h1 := fct_pos k (iF t); have h2 := fct_pos ℓ (jG t)
    simp only [Wv, Z, R, RR, rr]
    field_simp
  have hL : ∑ t ∈ T, 2 * (eG t : ℚ) * Z (jG t) = 4 * n * 2 ^ (ℓ - 1) := by
    rw [← sum_fiberwise_of_maps_to hj]
    have : ∀ j ∈ Icc 1 ℓ, ∑ t ∈ T with jG t = j, 2 * (eG t : ℚ) * Z (jG t) = 4 * n * Z j := by
      intro j hjm
      rw [sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2], ← sum_mul, ← mul_sum, hesum j hjm]
      ring
    rw [sum_congr rfl this, ← mul_sum, sum_binom ℓ hl]
  have hRs : ∑ t ∈ T, Wv (iF t) * (3 - (rr iF jG eG k ℓ t / R) ^ 2) =
      ∑ i ∈ Icc 1 k, Wv i * (6 * m - UU T iF jG eG k ℓ i / R ^ 2) := by
    rw [← sum_fiberwise_of_maps_to hi]
    refine sum_congr rfl fun i hi' => ?_
    rw [sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2], ← mul_sum, sum_sub_distrib,
      sum_const, hcard i hi', UU, sum_div]
    simp only [div_pow, nsmul_eq_mul]; push_cast; ring
  have hge : ∑ i ∈ Icc 1 k, Wv i * (4 * m) < ∑ i ∈ Icc 1 k, Wv i * (6 * m - UU T iF jG eG k ℓ i / R ^ 2) := by
    refine sum_lt_sum ?_ ⟨2, mem_Icc.mpr ⟨by decide, hk2⟩, ?_⟩
    swap
    · have h2 : UU T iF jG eG k ℓ 2 / R ^ 2 < 2 * m :=
        (div_lt_iff₀ (by positivity)).2 hu2
      refine mul_lt_mul_of_pos_left ?_ (show 0 < Wv 2 from div_pos hkf (fct_pos _ _))
      linarith
    intro i hi'
    refine mul_le_mul_of_nonneg_left ?_ (hWv i)
    have h2 : UU T iF jG eG k ℓ i / R ^ 2 ≤ 2 * m :=
      (div_le_iff₀ (by positivity)).2 (hU i hi')
    linarith
  have hW2 : ∑ i ∈ Icc 1 k, Wv i * (4 * m) = 4 * m * 2 ^ (k - 1) := by
    rw [← sum_mul, sum_binom k hk]; ring
  have := sum_le_sum key
  linarith

end Pure
section Alg
variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]
open JSP773.LCount JSP773.TraceQ

lemma final_arith_lt {m n k ℓ : ℕ} (hm : 1 ≤ m) (hl : 3 ≤ ℓ) (hlk : ℓ < k)
    (hdeg : (ℓ - 1) * n = k * m) (h : (m : ℚ) * 2 ^ (k - 1) < n * 2 ^ (ℓ - 1)) : False := by
  have h' : m * 2 ^ (k - 1) < n * 2 ^ (ℓ - 1) := by exact_mod_cast h
  obtain ⟨L, rfl⟩ : ∃ L, ℓ = L + 1 := ⟨ℓ - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = L + 2 + d := ⟨k - L - 2, by omega⟩
  simp only [Nat.add_sub_cancel] at hdeg h'
  rw [show L + 2 + d - 1 = L + (d + 1) by omega, pow_add] at h'
  have hpos : 0 < 2 ^ L := by positivity
  have h2 : m * 2 ^ (d + 1) < n := by
    have : 2 ^ L * (m * 2 ^ (d + 1)) < 2 ^ L * n := by
      calc 2 ^ L * (m * 2 ^ (d + 1)) = m * (2 ^ L * 2 ^ (d + 1)) := by ring
        _ < n * 2 ^ L := h'
        _ = 2 ^ L * n := by ring
    exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
  have hd : d + 2 ≤ 2 ^ (d + 1) := Nat.lt_two_pow_self
  have h3 : L * (m * 2 ^ (d + 1)) < (L + 2 + d) * m := by
    rw [← hdeg]; exact Nat.mul_lt_mul_of_pos_left h2 (by omega)
  have h4 : L * m * (d + 2) ≤ L * (m * 2 ^ (d + 1)) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hd
  have h5 : 2 * m * d ≤ L * m * d := Nat.mul_le_mul_right d (Nat.mul_le_mul_right m (by omega))
  nlinarith [Nat.mul_le_mul_right d hm, Nat.mul_le_mul_left m (show 2 ≤ L by omega)]

theorem no_equality_of_three (φ : 𝕜 →+* ℂ) {F G : 𝕜[X]} {m n k ℓ : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hFr : (φ F.leadingCoeff).im = 0) (hGr : (φ G.leadingCoeff).im = 0)
    (hl : 3 ≤ ℓ) (hlk : ℓ < k)
    (heq : marksL F m k = marksL G n ℓ) (hdeg : (ℓ - 1) * n = k * m) : False := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hW0, -, -⟩ := extremalL_of_eq hm hn hF hG hF0 hG0 (by omega) heq hdeg
  obtain ⟨c, hrig, hcdef⟩ := rigid hm hn hF hG hF0 hG0 (by omega) heq hdeg

  have hcR : (φ c).im = 0 := by
    have hVlc : (wronL G n).leadingCoeff = (n : 𝕜) * G.leadingCoeff := by
      rw [leadingCoeff, wronL_natDegree hn hG, wronL_coeff, leadingCoeff, hG]; push_cast; ring
    have ha : φ G.leadingCoeff = ((φ G.leadingCoeff).re : ℂ) :=
      Complex.ext (by simp) (by simp [hGr])
    have hb : φ F.leadingCoeff = ((φ F.leadingCoeff).re : ℂ) :=
      Complex.ext (by simp) (by simp [hFr])
    have key : φ c = (((φ G.leadingCoeff).re ^ ℓ /
        ((φ F.leadingCoeff).re ^ k * ((n : ℝ) * (φ G.leadingCoeff).re)) : ℝ) : ℂ) := by
      rw [hcdef, leadingCoeff_mul, leadingCoeff_prod, leadingCoeff_prod, hVlc]
      simp only [levL_leadingCoeff hn hG, levL_leadingCoeff hm hF, prod_const, Nat.card_Icc,
        Nat.add_sub_cancel]
      rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_natCast]
      push_cast
      rw [← ha, ← hb]
    rw [key, Complex.ofReal_im]
  have hex : ∀ t ∈ marksL F m k, ∃ i ∈ Icc 1 k, t ∈ ptsL F m (i : 𝕜) :=
    fun t ht => (mem_marksL_iff hm hF).1 ht
  have hexG : ∀ t ∈ marksL F m k, ∃ j ∈ Icc 1 ℓ, t ∈ ptsL G n (j : 𝕜) :=
    fun t ht => (mem_marksL_iff hn hG).1 (heq ▸ ht)
  choose! iF hiF hiF' using hex
  choose! jG hjG hjG' using hexG
  set T := marksL F m k with hT
  set eG : 𝕜 → ℕ := fun t => (levL G n (jG t : 𝕜)).rootMultiplicity t with heG
  have he : ∀ t ∈ T, 1 ≤ eG t := fun t ht =>
    (rootMultiplicity_pos (levL_ne_zero hn hG _)).2 ((mem_ptsL hn hG).1 (hjG' t ht))
  have hfilF : ∀ i ∈ Icc 1 k, T.filter (fun t => iF t = i) = ptsL F m (i : 𝕜) := by
    intro i hi; ext t; rw [mem_filter]; constructor
    · rintro ⟨ht, rfl⟩; exact hiF' t ht
    · intro ht
      have htT : t ∈ T := (mem_marksL_iff hm hF).2 ⟨i, hi, ht⟩
      exact ⟨htT, by exact_mod_cast lev_unique hm hF hF0 (hiF' t htT) ht⟩
  have hfilG : ∀ j ∈ Icc 1 ℓ, T.filter (fun t => jG t = j) = ptsL G n (j : 𝕜) := by
    intro j hj; ext t; rw [mem_filter]; constructor
    · rintro ⟨ht, rfl⟩; exact hjG' t ht
    · intro ht
      have htT : t ∈ T := by
        rw [heq]; exact (mem_marksL_iff hn hG).2 ⟨j, hj, ht⟩
      exact ⟨htT, by exact_mod_cast lev_unique hn hG hG0 (hjG' t htT) ht⟩
  have hcard : ∀ i ∈ Icc 1 k, (T.filter fun t => iF t = i).card = 2 * m := by
    intro i hi
    rw [hfilF i hi]
    have h := level_countL hm hF hF0 (i : 𝕜)
    rw [sum_eq_zero (fun t ht => hW0 t ((mem_marksL_iff hm hF).2 ⟨i, hi, ht⟩)), add_zero] at h
    exact h.symm
  have hcnt : ∀ j : ℕ, ∑ t ∈ ptsL G n (j : 𝕜), (levL G n (j : 𝕜)).rootMultiplicity t = 2 * n := by
    intro j
    have hc := IsAlgClosed.card_roots_eq_natDegree (p := levL G n (j : 𝕜))
    rw [levL_natDegree hn hG] at hc
    rw [← hc, ptsL, ← Multiset.toFinset_sum_count_eq]
    exact sum_congr rfl fun t _ => (count_roots _).symm
  have hesum : ∀ j ∈ Icc 1 ℓ, ∑ t ∈ T with jG t = j, (eG t : ℚ) = 2 * n := by
    intro j hj
    rw [sum_congr (hfilG j hj) (g := fun t => (((levL G n (j : 𝕜)).rootMultiplicity t : ℕ) : ℚ))
      (fun t ht => by
        have h := (mem_filter.1 ((hfilG j hj).symm ▸ ht)).2
        simp only [heG, h])]
    rw [← Nat.cast_sum, hcnt j]; push_cast; ring

  have hrr : ∀ t ∈ T, ((rr iF jG eG k ℓ t ^ 2 : ℚ) : 𝕜) =
      c ^ 2 * ((wronL F m).eval t ^ 2 / t ^ (2 * m)) := by
    intro t ht
    have hi := hiF t ht
    have hj := hjG t ht
    have hti := hiF' t ht
    have htj := hjG' t ht
    have hloc : ((dQ ℓ (jG t) : ℚ) : 𝕜) * t ^ m =
        c * (wronL F m).eval t * ((eG t : ℕ) : 𝕜) * ((dQ k (iF t) : ℚ) : 𝕜) :=
      local_value hm hn hF hG hF0 hk1 hdeg hrig hi hj hti htj
    have ht0 : t ≠ 0 := ne_zero_of_mem_ptsL hm hF hF0 hti
    have he0 : ((eG t : ℕ) : 𝕜) ≠ 0 := by
      have := he t ht
      exact_mod_cast (show eG t ≠ 0 by omega)
    have hdk : ((dQ k (iF t) : ℚ) : 𝕜) ≠ 0 := by exact_mod_cast dQ_ne_zero _ _
    rw [mem_Icc] at hi hj
    have hq : rr iF jG eG k ℓ t ^ 2 = (dQ ℓ (jG t) / ((eG t : ℚ) * dQ k (iF t))) ^ 2 := by
      rw [rr, div_pow, div_pow, mul_pow, mul_pow, dQ_sq hi.1 hi.2, dQ_sq hj.1 hj.2]
    rw [hq]; push_cast
    have hd : ((dQ ℓ (jG t) : ℚ) : 𝕜) =
        c * (wronL F m).eval t * ((eG t : ℕ) : 𝕜) * ((dQ k (iF t) : ℚ) : 𝕜) / t ^ m := by
      rw [eq_div_iff (pow_ne_zero m ht0)]; exact hloc
    rw [hd]
    field_simp
    ring
  have hUi : ∀ i ∈ Icc 1 k, ((UU T iF jG eG k ℓ i : ℚ) : 𝕜) = c ^ 2 * Sq F m (i : 𝕜) := by
    intro i hi
    have hnd : (levL F m (i : 𝕜)).roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]; intro t
      rw [count_roots]
      by_cases ht : t ∈ ptsL F m (i : 𝕜)
      · have h := wronL_rootMultiplicity hm hF hF0 ht
        rw [hW0 t ((mem_marksL_iff hm hF).2 ⟨i, hi, ht⟩)] at h; omega
      · rw [rootMultiplicity_eq_zero (fun h => ht ((mem_ptsL hm hF).2 h))]; omega
    have hSq : Sq F m (i : 𝕜) =
        ∑ t ∈ ptsL F m (i : 𝕜), (wronL F m).eval t ^ 2 / t ^ (2 * m) := by
      rw [Sq, Finset.sum_eq_multiset_sum, ptsL, Multiset.toFinset_val,
        Multiset.dedup_eq_self.2 hnd]
    rw [UU, Rat.cast_sum, hSq, mul_sum, ← hfilF i hi]
    exact sum_congr rfl fun t ht => hrr t (mem_filter.1 ht).1
  obtain ⟨b, a, hQ⟩ := Sq_quad hm hF hF0
  have hUq : ∀ i ∈ Icc 1 k, ((UU T iF jG eG k ℓ i : ℚ) : 𝕜) =
      c ^ 2 * (a + b * (i : 𝕜) + 2 * (m : 𝕜) ^ 3 * (i : 𝕜) ^ 2) := by
    intro i hi; rw [hUi i hi, hQ]
  have h1 : (1 : ℕ) ∈ Icc 1 k := mem_Icc.2 ⟨le_rfl, hk1⟩
  have h2 : (2 : ℕ) ∈ Icc 1 k := mem_Icc.2 ⟨by norm_num, by omega⟩
  have hkk : k ∈ Icc 1 k := mem_Icc.2 ⟨hk1, le_rfl⟩
  have hU1 := hUq 1 h1
  have hU2 := hUq 2 h2
  have hUk := hUq k hkk
  push_cast at hU1 hU2
  obtain ⟨β, hβdef⟩ : ∃ β : ℚ, β = (((k : ℚ) - 2) * UU T iF jG eG k ℓ 1 + UU T iF jG eG k ℓ k -
      ((k : ℚ) - 1) * UU T iF jG eG k ℓ 2) /
      (2 * (m : ℚ) ^ 3 * ((k : ℚ) - 1) * ((k : ℚ) - 2)) := ⟨_, rfl⟩
  have hk2 : ((k : 𝕜) - 2) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (show k ≠ 2 by omega)
  have hk1' : ((k : 𝕜) - 1) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (show k ≠ 1 by omega)
  have hm0 : (m : 𝕜) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hβ : (β : 𝕜) = c ^ 2 := by
    rw [hβdef]; push_cast
    rw [hU1, hU2, hUk]
    field_simp
    ring
  have hβnn : 0 ≤ β := sq_rat_nonneg φ hcR hβ
  have hchord : ∀ i ∈ Icc 1 k, ((k : ℚ) - 1) * UU T iF jG eG k ℓ i =
      ((k : ℚ) - i) * UU T iF jG eG k ℓ 1 + ((i : ℚ) - 1) * UU T iF jG eG k ℓ k -
        2 * (m : ℚ) ^ 3 * β * ((k : ℚ) - 1) * ((i : ℚ) - 1) * ((k : ℚ) - i) := by
    intro i hi
    apply Rat.cast_injective (α := 𝕜)
    push_cast
    rw [hUq i hi, hU1, hUk, hβ]
    ring
  have hU := UU_le (by omega) hiF hjG he hcard β hβnn hchord
  have hc0 : c ≠ 0 := by
    intro hc
    have hne : (∏ j ∈ Icc 1 ℓ, levL G n (j : 𝕜)) ≠ 0 :=
      prod_ne_zero_iff.2 fun j _ => levL_ne_zero hn hG _
    exact hne (by rw [hrig, hc, map_zero, zero_mul])
  have hbpos : 0 < β := lt_of_le_of_ne hβnn (by
    intro h; exact (pow_ne_zero 2 hc0) (by rw [← hβ, ← h, Rat.cast_zero]))
  have hstrict : UU T iF jG eG k ℓ 2 < 2 * m * RR k ℓ ^ 2 := by
    have hkq : (3 : ℚ) < k := by exact_mod_cast (show 3 < k by omega)
    have hx := hchord 2 h2
    push_cast at hx
    have hp : 0 < 2 * (m : ℚ) ^ 3 * β * ((k : ℚ) - 1) * (2 - 1) * ((k : ℚ) - 2) := by
      have hm' : (0 : ℚ) < m := by exact_mod_cast hm
      have hk' : (0 : ℚ) < k - 1 := by linarith
      have hk'' : (0 : ℚ) < k - 2 := by linarith
      positivity
    apply lt_of_mul_lt_mul_left _ (show (0 : ℚ) ≤ k - 1 by linarith)
    nlinarith [mul_le_mul_of_nonneg_left (hU 1 h1) (show (0 : ℚ) ≤ k - 2 by linarith), hU k hkk]
  exact final_arith_lt hm hl hlk hdeg
    (pure_bound_lt hk1 (by omega) hiF hjG he hcard hesum hU (by omega) hstrict)

end Alg
end JSP773.StrictTwo

namespace JSP773
open OAI.NumberTheory.Vojta.Unbounded.Four JSP773.LCount
theorem TwoPoleData.strict_bound_of_three {k ℓ : ℕ} (hl : 3 ≤ ℓ) (hlk : ℓ < k)
    (D : TwoPoleData k ℓ) : (ℓ - 1) * D.n < k * D.m := by
  classical
  have hn := le_trans D.m_pos D.m_le
  refine lt_of_le_of_ne (upper_bound_of_matching D.m_pos hn D.degF D.degG D.F0 D.G0 D.matching) ?_
  exact StrictTwo.no_equality_of_three cxHom D.m_pos hn D.degF D.degG D.F0 D.G0
    (im_leadingCoeff_eq_zero D.realF) (im_leadingCoeff_eq_zero D.realG) hl hlk
    (marksL_eq_of_matching D.m_pos hn D.degF D.degG D.F0 D.G0 D.matching)

theorem halves_of_32_three {k : ℕ} (hk : 197 ≤ k) :
    IsEmpty (OnePoleData k 3) ∧ IsEmpty (TwoPoleData k 3) :=
  ⟨isEmpty_onePoleData_of_32_three hk, isEmpty_twoPoleData_of_32_three_of hk
    (fun D => D.strict_bound_of_three (by decide) (by omega))⟩
end JSP773
end
end

/- TwoPoleEqTrace -/
section
noncomputable section

open Polynomial Finset

namespace JSP773.TwoPoleEq

variable {K : Type*} [Field K]

theorem newton_ms (s : Multiset K) (d : ℕ) (hd : 0 < d) :
    (s.map (· ^ d)).sum = (-1) ^ (d + 1) * d * s.esymm d -
      ∑ r ∈ Ioo 0 d, (-1) ^ r * s.esymm r * (s.map (· ^ (d - r))).sum := by
  classical
  set x : Fin s.toList.length → K := s.toList.get with hxdef
  have hx : (univ : Finset (Fin s.toList.length)).val.map x = s := by
    rw [Fin.univ_val_map, hxdef, List.ofFn_get, Multiset.coe_toList]
  have hps : ∀ n, MvPolynomial.aeval x (MvPolynomial.psum (Fin s.toList.length) K n)
      = (s.map (· ^ n)).sum := by
    intro n
    have : (s.map (· ^ n)).sum = ∑ i, x i ^ n := by
      conv_lhs => rw [← hx]
      rw [Multiset.map_map, Finset.sum_eq_multiset_sum]; rfl
    rw [this]; simp [MvPolynomial.psum]
  have hes : ∀ n, MvPolynomial.aeval x (MvPolynomial.esymm (Fin s.toList.length) K n)
      = s.esymm n := by
    intro n; rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, hx]
  have h := congrArg (MvPolynomial.aeval x)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin s.toList.length) K d hd)
  rw [hps] at h
  rw [h]
  simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, hes, map_sum, hps]
  congr 1
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => if i ∈ Set.Ioo 0 d then (-1 : K) ^ i * s.esymm i * (s.map (· ^ j)).sum else 0)]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext r; simp only [mem_filter, mem_range, Set.mem_Ioo, mem_Ioo]; omega
  · intro r _; rfl

def lay (D : K[X]) (m : ℕ) (z : K) : K[X] := D - C z * X ^ m

theorem lay_coeff (D : K[X]) (m : ℕ) (z : K) (i : ℕ) :
    (lay D m z).coeff i = D.coeff i - if i = m then z else 0 := by
  simp [lay, coeff_C_mul, coeff_X_pow]

theorem lay_natDegree {D : K[X]} {m : ℕ} (hm : 1 ≤ m) (hD : D.natDegree = 2 * m) (z : K) :
    (lay D m z).natDegree = 2 * m := by
  rw [lay, natDegree_sub_eq_left_of_natDegree_lt, hD]
  exact lt_of_le_of_lt (natDegree_C_mul_X_pow_le z m) (by omega)

theorem lay_leadingCoeff {D : K[X]} {m : ℕ} (hm : 1 ≤ m) (hD : D.natDegree = 2 * m) (z : K) :
    (lay D m z).leadingCoeff = D.coeff (2 * m) := by
  rw [leadingCoeff, lay_natDegree hm hD, lay_coeff]; simp; omega

variable [IsAlgClosed K] in
theorem lay_card {D : K[X]} {m : ℕ} (hm : 1 ≤ m) (hD : D.natDegree = 2 * m) (z : K) :
    Multiset.card (lay D m z).roots = 2 * m := by
  rw [IsAlgClosed.card_roots_eq_natDegree, lay_natDegree hm hD]

variable [IsAlgClosed K] in
theorem lay_esymm {D : K[X]} {m : ℕ} (hm : 1 ≤ m) (hD : D.natDegree = 2 * m)
    (hDN : D.coeff (2 * m) ≠ 0) (z : K) {j : ℕ} (hj : j ≤ 2 * m) :
    (lay D m z).roots.esymm j =
      (-1) ^ j / D.coeff (2 * m) * (D.coeff (2 * m - j) - if j = m then z else 0) := by
  have h := coeff_eq_esymm_roots_of_card (p := lay D m z) (k := 2 * m - j)
    (by rw [IsAlgClosed.card_roots_eq_natDegree]) (by rw [lay_natDegree hm hD]; omega)
  rw [lay_natDegree hm hD, lay_leadingCoeff hm hD, lay_coeff,
    show 2 * m - (2 * m - j) = j by omega] at h
  have hj' : (2 * m - j = m) ↔ (j = m) := by omega
  simp only [hj'] at h
  rw [h]
  have h1 : ((-1 : K) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; simp
  have e : (-1 : K) ^ j / D.coeff (2 * m) * (D.coeff (2 * m) * (-1) ^ j * (lay D m z).roots.esymm j)
      = ((-1) ^ j * (-1) ^ j) * (lay D m z).roots.esymm j * (D.coeff (2 * m) / D.coeff (2 * m)) := by
    ring
  rw [e, h1, div_self hDN]; ring

def E (D : K[X]) (m j : ℕ) : K[X] :=
  C ((-1) ^ j / D.coeff (2 * m)) * (C (D.coeff (2 * m - j)) - if j = m then X else 0)

variable [IsAlgClosed K] in
theorem eval_E {D : K[X]} {m : ℕ} (hm : 1 ≤ m) (hD : D.natDegree = 2 * m)
    (hDN : D.coeff (2 * m) ≠ 0) (z : K) {j : ℕ} (hj : j ≤ 2 * m) :
    (E D m j).eval z = (lay D m z).roots.esymm j := by
  rw [lay_esymm hm hD hDN z hj, E]
  split_ifs <;> simp

theorem natDegree_E (D : K[X]) (m j : ℕ) : (E D m j).natDegree ≤ if j = m then 1 else 0 := by
  unfold E
  refine (natDegree_C_mul_le _ _).trans ?_
  split_ifs
  · exact (natDegree_sub_le _ _).trans (by simp)
  · simp

def S (D : K[X]) (m : ℕ) : ℕ → K[X]
  | d => C ((-1 : K) ^ (d + 1) * (d : K)) * E D m d -
      ∑ r ∈ (Ioo 0 d).attach, C ((-1 : K) ^ (r : ℕ)) * E D m r * S D m (d - r)
decreasing_by
  have := r.2; simp only [mem_Ioo] at this; omega

theorem S_eq (D : K[X]) (m d : ℕ) : S D m d = C ((-1 : K) ^ (d + 1) * (d : K)) * E D m d -
      ∑ r ∈ Ioo 0 d, C ((-1 : K) ^ r) * E D m r * S D m (d - r) := by
  rw [S, Finset.sum_attach (Ioo 0 d) (fun r => C ((-1 : K) ^ r) * E D m r * S D m (d - r))]

variable [IsAlgClosed K] in
theorem eval_S {D : K[X]} {m : ℕ} (hm : 1 ≤ m) (hD : D.natDegree = 2 * m)
    (hDN : D.coeff (2 * m) ≠ 0) (z : K) :
    ∀ d, 1 ≤ d → d ≤ 2 * m → (S D m d).eval z = ((lay D m z).roots.map (· ^ d)).sum := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro h1 h2
    rw [newton_ms _ d (by omega), S_eq, eval_sub, eval_mul, eval_C, eval_E hm hD hDN z h2,
      eval_finsetSum]
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    rw [mem_Ioo] at hr
    rw [eval_mul, eval_mul, eval_C, eval_E hm hD hDN z (by omega), ih (d - r) (by omega)
      (by omega) (by omega)]

theorem natDegree_S {D : K[X]} {m : ℕ} (hm : 1 ≤ m) : ∀ d, (S D m d).natDegree ≤ d / m := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    have hE : ∀ j, (E D m j).natDegree ≤ j / m := fun j => (natDegree_E D m j).trans (by
      split_ifs with h
      · subst h; rw [Nat.div_self (by omega)]
      · exact Nat.zero_le _)
    rw [S_eq]
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (hE d)) ?_)
    refine natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
    rw [mem_Ioo] at hr
    refine (natDegree_mul_le).trans ?_
    refine le_trans (add_le_add ((natDegree_C_mul_le _ _).trans (hE r)) (ih (d - r) (by omega))) ?_
    calc r / m + (d - r) / m ≤ (r + (d - r)) / m := Nat.div_add_div_le_add_div
      _ = d / m := by rw [Nat.add_sub_cancel' (by omega)]

theorem natDegree_S_le_one {D : K[X]} {m : ℕ} (hm : 1 ≤ m) {d : ℕ} (hd : d < 2 * m) :
    (S D m d).natDegree ≤ 1 :=
  (natDegree_S hm d).trans (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).2
    (by linarith)))

theorem natDegree_S_le_two {D : K[X]} {m : ℕ} (hm : 1 ≤ m) {d : ℕ} (hd : d ≤ 2 * m) :
    (S D m d).natDegree ≤ 2 :=
  (natDegree_S hm d).trans ((Nat.div_le_iff_le_mul_add_pred (by omega)).2 (by nlinarith))

theorem coeff_one_S_m {D : K[X]} {m : ℕ} (hm : 1 ≤ m) [CharZero K] (hDN : D.coeff (2 * m) ≠ 0) :
    (S D m m).coeff 1 = m / D.coeff (2 * m) := by
  rw [S_eq, coeff_sub, finsetSum_coeff]
  have h0 : ∑ r ∈ Ioo 0 m, (C ((-1 : K) ^ r) * E D m r * S D m (m - r)).coeff 1 = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    rw [mem_Ioo] at hr
    apply coeff_eq_zero_of_natDegree_lt
    refine lt_of_le_of_lt natDegree_mul_le ?_
    have h1 := (natDegree_C_mul_le ((-1 : K) ^ r) (E D m r)).trans (natDegree_E D m r)
    have h2 := natDegree_S (D := D) hm (m - r)
    rw [if_neg (by omega)] at h1
    rw [Nat.div_eq_of_lt (by omega)] at h2
    omega
  rw [h0, sub_zero, coeff_C_mul, E, coeff_C_mul, if_pos rfl, coeff_sub, coeff_C, coeff_X_one]
  simp only [one_ne_zero, if_false]
  have h1 : ((-1 : K) ^ (m + 1)) * (-1) ^ m = -1 := by
    rw [← pow_add, show m + 1 + m = 2 * m + 1 by ring, pow_succ, pow_mul]; simp
  rw [show (-1 : K) ^ (m + 1) * ↑m * ((-1) ^ m / D.coeff (2 * m) * (0 - 1))
    = -((-1) ^ (m + 1) * (-1) ^ m) * (↑m / D.coeff (2 * m)) by ring, h1]; ring

theorem coeff_two_S_two_m {D : K[X]} {m : ℕ} (hm : 1 ≤ m) [CharZero K]
    (hDN : D.coeff (2 * m) ≠ 0) :
    (S D m (2 * m)).coeff 2 = m / D.coeff (2 * m) ^ 2 := by
  rw [S_eq, coeff_sub, finsetSum_coeff]
  have hE2 : (C ((-1 : K) ^ (2 * m + 1) * ↑(2 * m)) * E D m (2 * m)).coeff 2 = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    have := (natDegree_C_mul_le ((-1 : K) ^ (2 * m + 1) * ↑(2 * m)) _).trans (natDegree_E D m (2 * m))
    rw [if_neg (by omega)] at this; omega
  rw [hE2, zero_sub, Finset.sum_eq_single_of_mem m (by rw [mem_Ioo]; omega)]
  ·
    have hEm : (C ((-1 : K) ^ m) * E D m m).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans ((natDegree_E D m m).trans (by simp))
    have hSm : (S D m m).natDegree ≤ 1 := natDegree_S_le_one hm (by omega)
    have hc := coeff_mul_add_eq_of_natDegree_le hEm hSm
    rw [show (1 : ℕ) + 1 = 2 from rfl] at hc
    rw [show 2 * m - m = m by omega, hc, coeff_one_S_m hm hDN, coeff_C_mul, E, coeff_C_mul,
      if_pos rfl, coeff_sub, coeff_C, coeff_X_one]
    simp only [one_ne_zero, if_false]
    have h1 : ((-1 : K) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
    rw [show -((-1 : K) ^ m * ((-1) ^ m / D.coeff (2 * m) * (0 - 1)) * (↑m / D.coeff (2 * m)))
      = ((-1) ^ m * (-1) ^ m) * (↑m / D.coeff (2 * m) ^ 2) by ring, h1, one_mul]
  · intro r hr hrm
    rw [mem_Ioo] at hr
    apply coeff_eq_zero_of_natDegree_lt
    refine lt_of_le_of_lt natDegree_mul_le ?_
    have h1 := (natDegree_C_mul_le ((-1 : K) ^ r) (E D m r)).trans (natDegree_E D m r)
    rw [if_neg hrm] at h1
    have h2 := natDegree_S_le_one (D := D) hm (d := 2 * m - r) (by omega)
    omega

theorem reflect_prod_X_sub_C (s : Multiset K) :
    reflect (Multiset.card s) ((s.map fun a => X - C a).prod) =
      (s.map fun a => 1 - C a * X).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hdeg : ((s.map fun a => X - C a).prod).natDegree ≤ Multiset.card s := by
      rw [natDegree_multiset_prod_of_monic _ (by simp [monic_X_sub_C])]; simp
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm,
      reflect_mul (X - C a) _ (natDegree_X_sub_C_le a) hdeg, ih, Multiset.map_cons,
      Multiset.prod_cons]
    congr 1
    rw [reflect_sub, show (X : K[X]) = X ^ 1 by simp, reflect_monomial, reflect_C, revAt_le (le_refl 1)]
    simp

theorem roots_prod_one_sub (s : Multiset K) (h0 : (0 : K) ∉ s) :
    ((s.map fun a => 1 - C a * X).prod).roots = s.map (·⁻¹) := by
  have e : (s.map fun a => 1 - C a * X) = s.map fun a => C (-a) * (X - C a⁻¹) := by
    apply Multiset.map_congr rfl
    intro a ha
    have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
    have e1 : C (-a) * (X - C a⁻¹) = -(C a * X) + C (a * a⁻¹) := by
      simp only [C_neg, C_mul]; ring
    rw [e1, mul_inv_cancel₀ ha0, C_1]; ring
  have hc : (s.map fun a => C (-a)).prod = C ((s.map fun a => -a).prod) := by
    rw [map_multiset_prod, Multiset.map_map]; rfl
  have hne : (s.map fun a => -a).prod ≠ 0 := by
    rw [Ne, Multiset.prod_eq_zero_iff]; simp only [Multiset.mem_map, neg_eq_zero, exists_eq_right]
    exact h0
  rw [e, Multiset.prod_map_mul, hc, roots_C_mul _ hne,
    show (s.map fun a => X - C a⁻¹) = (s.map (·⁻¹)).map fun a => X - C a by
      rw [Multiset.map_map]; rfl, roots_multiset_prod_X_sub_C]

variable [IsAlgClosed K] in
theorem roots_lay_reflect {D : K[X]} {m : ℕ} (hm : 1 ≤ m) (hD : D.natDegree = 2 * m)
    (hD0 : D.coeff 0 ≠ 0) (z : K) :
    (lay (reflect (2 * m) D) m z).roots = (lay D m z).roots.map (·⁻¹) := by
  have hrl : lay (reflect (2 * m) D) m z = reflect (2 * m) (lay D m z) := by
    rw [lay, lay, reflect_sub, reflect_C_mul_X_pow, revAt_le (by omega),
      show 2 * m - m = m by omega]
  have hp := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := lay D m z)
    (by rw [IsAlgClosed.card_roots_eq_natDegree])
  have hlc : (lay D m z).leadingCoeff ≠ 0 := by
    rw [lay_leadingCoeff hm hD]
    intro h
    have : D.leadingCoeff = 0 := by rw [leadingCoeff, hD]; exact h
    exact hD0 (by rw [leadingCoeff_eq_zero.mp this]; simp)
  have h0 : (0 : K) ∉ (lay D m z).roots := by
    intro h
    have := (mem_roots'.mp h).2
    rw [IsRoot, ← coeff_zero_eq_eval_zero, lay_coeff, if_neg (by omega), sub_zero] at this
    exact hD0 this
  rw [hrl]
  conv_lhs => rw [← hp]
  rw [reflect_C_mul, roots_C_mul _ hlc, show 2 * m = Multiset.card (lay D m z).roots from
    (lay_card hm hD z).symm, reflect_prod_X_sub_C, roots_prod_one_sub _ h0]

theorem reflect_facts {D : K[X]} {m : ℕ} (hD : D.natDegree = 2 * m) (hD0 : D.coeff 0 ≠ 0) :
    (reflect (2 * m) D).natDegree = 2 * m ∧ (reflect (2 * m) D).coeff (2 * m) = D.coeff 0 ∧
      (reflect (2 * m) D).coeff 0 = D.coeff (2 * m) := by
  have c1 : (reflect (2 * m) D).coeff (2 * m) = D.coeff 0 := by
    rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self]
  have c2 : (reflect (2 * m) D).coeff 0 = D.coeff (2 * m) := by
    rw [coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero]
  refine ⟨le_antisymm ?_ ?_, c1, c2⟩
  · exact natDegree_reflect_le.trans (by rw [hD, max_self])
  · exact le_natDegree_of_ne_zero (by rw [c1]; exact hD0)

def tr (D L : K[X]) (m : ℕ) (z : K) : K :=
  ((lay D m z).roots.map fun t => (L.eval t / t ^ m) ^ 2).sum

def wt (m i : ℕ) (t : K) : K := if 2 * m ≤ i then t ^ (i - 2 * m) else t⁻¹ ^ (2 * m - i)

theorem sq_div_expand {L : K[X]} {m : ℕ} (hL : L.natDegree ≤ 2 * m) {t : K} (ht : t ≠ 0) :
    (L.eval t / t ^ m) ^ 2 = ∑ i ∈ range (4 * m + 1), (L * L).coeff i * wt m i t := by
  have h1 : (L.eval t / t ^ m) ^ 2 = (L * L).eval t / t ^ (2 * m) := by
    rw [eval_mul, div_pow, ← pow_mul, mul_comm m 2, sq]
  have hdeg : (L * L).natDegree < 4 * m + 1 := by
    have := natDegree_mul_le (p := L) (q := L); omega
  rw [h1, eval_eq_sum_range' hdeg, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_div_assoc]
  congr 1
  unfold wt
  split_ifs with h
  · rw [div_eq_iff (pow_ne_zero _ ht), ← pow_add, Nat.sub_add_cancel h]
  · rw [inv_pow, div_eq_iff (pow_ne_zero _ ht)]
    field_simp
    rw [← pow_add]; congr 1; omega

theorem ms_sum_comm (s : Multiset K) (I : Finset ℕ) (f : ℕ → K → K) :
    (s.map fun t => ∑ i ∈ I, f i t).sum = ∑ i ∈ I, (s.map (f i)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, Finset.sum_add_distrib]

def W (D : K[X]) (m i : ℕ) : K[X] :=
  if 2 * m ≤ i then (if i = 2 * m then C ((2 * m : ℕ) : K) else S D m (i - 2 * m))
  else S (reflect (2 * m) D) m (2 * m - i)

def Pi (D L : K[X]) (m : ℕ) : K[X] := ∑ i ∈ range (4 * m + 1), C ((L * L).coeff i) * W D m i

variable [IsAlgClosed K] in
theorem eval_W {D : K[X]} {m : ℕ} (hm : 1 ≤ m) (hD : D.natDegree = 2 * m) (hD0 : D.coeff 0 ≠ 0)
    (z : K) {i : ℕ} (hi : i ≤ 4 * m) :
    (W D m i).eval z = ((lay D m z).roots.map (wt m i)).sum := by
  have hDN : D.coeff (2 * m) ≠ 0 := by
    intro h; have : D.leadingCoeff = 0 := by rw [leadingCoeff, hD]; exact h
    exact hD0 (by rw [leadingCoeff_eq_zero.mp this]; simp)
  obtain ⟨r1, r2, r3⟩ := reflect_facts hD hD0
  unfold W wt
  by_cases h1 : 2 * m ≤ i
  · simp only [h1, if_true]
    by_cases h2 : i = 2 * m
    · subst h2; simp [lay_card hm hD]
    · rw [if_neg h2, eval_S hm hD hDN z (i - 2 * m) (by omega) (by omega)]
  · simp only [h1, if_false]
    rw [eval_S hm r1 (by rw [r2]; exact hD0) z (2 * m - i) (by omega) (by omega),
      roots_lay_reflect hm hD hD0, Multiset.map_map]
    rfl

variable [IsAlgClosed K] in
theorem eval_Pi {D L : K[X]} {m : ℕ} (hm : 1 ≤ m) (hD : D.natDegree = 2 * m)
    (hD0 : D.coeff 0 ≠ 0) (hL : L.natDegree ≤ 2 * m) (z : K) :
    (Pi D L m).eval z = tr D L m z := by
  have hnz : ∀ t ∈ (lay D m z).roots, t ≠ 0 := by
    intro t ht h; subst h
    have := (mem_roots'.mp ht).2
    rw [IsRoot, ← coeff_zero_eq_eval_zero, lay_coeff, if_neg (by omega), sub_zero] at this
    exact hD0 this
  rw [tr, Multiset.map_congr rfl (fun t ht => sq_div_expand hL (hnz t ht)), ms_sum_comm, Pi,
    eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [eval_mul, eval_C, eval_W hm hD hD0 z (by omega), Multiset.sum_map_mul_left]

theorem natDegree_W {D : K[X]} {m : ℕ} (hm : 1 ≤ m) {i : ℕ} (hi : i ≤ 4 * m) :
    (W D m i).natDegree ≤ 2 := by
  unfold W
  split_ifs
  · rw [natDegree_C]; norm_num
  · exact natDegree_S_le_two hm (by omega)
  · exact natDegree_S_le_two hm (by omega)

theorem natDegree_Pi (D L : K[X]) {m : ℕ} (hm : 1 ≤ m) : (Pi D L m).natDegree ≤ 2 := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  rw [mem_range] at hi
  exact (natDegree_C_mul_le _ _).trans (natDegree_W hm (by omega))

theorem coeff_two_W {D : K[X]} {m : ℕ} (hm : 1 ≤ m) [CharZero K] (hD : D.natDegree = 2 * m)
    (hD0 : D.coeff 0 ≠ 0) {i : ℕ} (hi : i ≤ 4 * m) :
    (W D m i).coeff 2 = (if i = 4 * m then m / D.coeff (2 * m) ^ 2 else 0) +
      (if i = 0 then m / D.coeff 0 ^ 2 else 0) := by
  have hDN : D.coeff (2 * m) ≠ 0 := by
    intro h; have : D.leadingCoeff = 0 := by rw [leadingCoeff, hD]; exact h
    exact hD0 (by rw [leadingCoeff_eq_zero.mp this]; simp)
  obtain ⟨r1, r2, r3⟩ := reflect_facts hD hD0
  unfold W
  by_cases h1 : 2 * m ≤ i
  · rw [if_pos h1, if_neg (show i ≠ 0 by omega), add_zero]
    by_cases h2 : i = 2 * m
    · rw [if_pos h2, if_neg (by omega), coeff_C]; simp
    · rw [if_neg h2]
      by_cases h3 : i = 4 * m
      · rw [if_pos h3, show i - 2 * m = 2 * m by omega, coeff_two_S_two_m hm hDN]
      · rw [if_neg h3]
        exact coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (natDegree_S_le_one hm (by omega)) (by norm_num))
  · rw [if_neg h1, if_neg (show i ≠ 4 * m by omega), zero_add]
    by_cases h3 : i = 0
    · rw [if_pos h3, h3, Nat.sub_zero, coeff_two_S_two_m hm (by rw [r2]; exact hD0), r2]
    · rw [if_neg h3]
      exact coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_S_le_one hm (by omega)) (by norm_num))

theorem coeff_two_Pi {D L : K[X]} {m : ℕ} (hm : 1 ≤ m) [CharZero K] (hD : D.natDegree = 2 * m)
    (hD0 : D.coeff 0 ≠ 0) (hL : L.natDegree ≤ 2 * m) :
    (Pi D L m).coeff 2 = m * ((L.coeff (2 * m) / D.coeff (2 * m)) ^ 2 +
      (L.coeff 0 / D.coeff 0) ^ 2) := by
  rw [Pi, finsetSum_coeff]
  rw [Finset.sum_congr rfl (fun i hi => by
    rw [coeff_C_mul, coeff_two_W hm hD hD0 (by rw [mem_range] at hi; omega)])]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' _ _ , Finset.sum_ite_eq' _ _, if_pos (by simp), if_pos (by simp)]
  have e1 : (L * L).coeff (4 * m) = L.coeff (2 * m) ^ 2 := by
    rw [show 4 * m = 2 * m + 2 * m by ring, coeff_mul_add_eq_of_natDegree_le hL hL, sq]
  rw [e1, mul_coeff_zero, ← sq]
  ring

variable [IsAlgClosed K] in

theorem trace_pair [CharZero K] {D L : K[X]} {m : ℕ} (hm : 1 ≤ m) (hD : D.natDegree = 2 * m)
    (hD0 : D.coeff 0 ≠ 0) (hL : L.natDegree ≤ 2 * m) (z w : K) :
    tr D L m z + tr D L m (-z) - tr D L m w - tr D L m (-w) =
      2 * m * ((L.coeff (2 * m) / D.coeff (2 * m)) ^ 2 + (L.coeff 0 / D.coeff 0) ^ 2) *
        (z ^ 2 - w ^ 2) := by
  have hlt : (Pi D L m).natDegree < 3 := by have := natDegree_Pi D L hm; omega
  simp only [← eval_Pi hm hD hD0 hL, eval_eq_sum_range' hlt, Finset.sum_range_succ,
    Finset.sum_range_zero, coeff_two_Pi hm hD hD0 hL]
  ring

end JSP773.TwoPoleEq
end
end

/- TwoPoleEqMain -/
section
noncomputable section

open Polynomial Finset

namespace JSP773.TwoPoleEq

def zz (J j : ℕ) : ℤ := (J : ℤ) + 1 - 2 * j

def eps (J : ℕ) : ℤ := ((J : ℤ) + 1) % 2

theorem eps_cases (J : ℕ) : eps J = 0 ∨ eps J = 1 := by unfold eps; omega

theorem eps_sq (J : ℕ) : eps J ^ 2 = eps J := by rcases eps_cases J with h | h <;> rw [h] <;> norm_num

theorem grid_sq {J j : ℕ} (hj : j ∈ Icc 1 J) :
    eps J ≤ zz J j ^ 2 ∧ zz J j ^ 2 ≤ ((J : ℤ) - 1) ^ 2 := by
  rw [mem_Icc] at hj
  constructor
  · have : eps J = 0 ∨ (eps J = 1 ∧ zz J j ≠ 0) := by unfold eps zz; omega
    rcases this with h | ⟨h, h'⟩
    · rw [h]; positivity
    · rw [h]
      have := Int.one_le_abs h'
      nlinarith [sq_abs (zz J j)]
  · exact sq_le_sq' (by unfold zz; omega) (by unfold zz; omega)

theorem grid_inner {J j : ℕ} (h2 : 2 ≤ j) (h3 : j + 1 ≤ J) : zz J j ^ 2 ≤ ((J : ℤ) - 3) ^ 2 :=
  sq_le_sq' (by unfold zz; omega) (by unfold zz; omega)

theorem width_gap {k ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hk : ℓ < k) :
    ((k : ℤ) - 2) * (((ℓ : ℤ) - 1) ^ 2 - eps ℓ) < ((ℓ : ℤ) - 2) * (((k : ℤ) - 1) ^ 2 - eps k) := by
  have e1 := eps_cases k
  have e2 := eps_cases ℓ
  have hl : (4 : ℤ) ≤ ℓ := by exact_mod_cast hℓ
  have hkl : (ℓ : ℤ) + 1 ≤ k := by exact_mod_cast hk
  have h0 : 0 ≤ eps ℓ := by rcases e2 with h | h <;> rw [h] <;> norm_num
  have h1 : eps k ≤ 1 := by rcases e1 with h | h <;> rw [h] <;> norm_num
  have key : 0 < ((k : ℤ) - 2) * (((ℓ : ℤ) - 2) * ((k : ℤ) - ℓ) - 1) := by
    apply mul_pos (by linarith)
    nlinarith
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ (k : ℤ) - 2 by linarith) h0,
    mul_nonneg (show (0 : ℤ) ≤ (ℓ : ℤ) - 2 by linarith) (show 0 ≤ 1 - eps k by linarith)]

theorem ms_int {K : Type*} [Field K] [CharZero K] (s : Multiset K) (g : K → K) (lo hi : ℤ)
    (h : ∀ t ∈ s, ∃ n : ℤ, lo ≤ n ∧ n ≤ hi ∧ g t = n) :
    ∃ M : ℤ, (s.map g).sum = M ∧ (Multiset.card s : ℤ) * lo ≤ M ∧ M ≤ Multiset.card s * hi ∧
      (M = Multiset.card s * hi → ∀ t ∈ s, g t = hi) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp, by simp⟩
  | cons a s ih =>
    obtain ⟨n, h1, h2, h3⟩ := h a (Multiset.mem_cons_self a s)
    obtain ⟨M, hM, hM1, hM2, hM3⟩ := ih (fun t ht => h t (Multiset.mem_cons_of_mem ht))
    refine ⟨n + M, by simp [h3, hM], ?_, ?_, ?_⟩
    · rw [Multiset.card_cons]; push_cast; linarith
    · rw [Multiset.card_cons]; push_cast; linarith
    · intro heq t ht
      rw [Multiset.card_cons] at heq; push_cast at heq
      have hn : n = hi := by linarith
      have hM' : M = Multiset.card s * hi := by linarith
      rcases Multiset.mem_cons.mp ht with rfl | ht
      · rw [h3, hn]
      · exact hM3 hM' t ht

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

def Pc (F : K[X]) (k m : ℕ) : K[X] := C 2 * F + C ((k : K) + 1) * X ^ m

omit [IsAlgClosed K] in
theorem Pc_coeff (F : K[X]) (k m i : ℕ) :
    (Pc F k m).coeff i = 2 * F.coeff i + if i = m then (k : K) + 1 else 0 := by
  rw [Pc, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp

omit [IsAlgClosed K] in
theorem Pc_facts {F : K[X]} {k m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) :
    (Pc F k m).natDegree = 2 * m ∧ (Pc F k m).coeff 0 ≠ 0 ∧ (Pc F k m).coeff (2 * m) ≠ 0 := by
  have h2F : (C (2 : K) * F).natDegree = 2 * m := by
    rw [natDegree_C_mul (by norm_num), hF]
  have hdeg : (Pc F k m).natDegree = 2 * m := by
    rw [Pc, natDegree_add_eq_left_of_natDegree_lt, h2F]
    rw [h2F]
    exact lt_of_le_of_lt (natDegree_C_mul_X_pow_le _ m) (by omega)
  refine ⟨hdeg, ?_, ?_⟩
  · rw [Pc_coeff, if_neg (by omega), add_zero, coeff_zero_eq_eval_zero]
    exact mul_ne_zero (by norm_num) hF0
  · intro h
    have : (Pc F k m).leadingCoeff = 0 := by rw [leadingCoeff, hdeg]; exact h
    rw [leadingCoeff_eq_zero] at this
    rw [this, natDegree_zero] at hdeg; omega

omit [IsAlgClosed K] in

theorem transfer {F G : K[X]} {k ℓ m : ℕ} (hm : 1 ≤ m) (hF0 : F.eval 0 ≠ 0)
    (hdir : ∀ τ : K, τ ≠ 0 → (∏ i ∈ Icc 1 k, (F.eval τ + (i : K) * τ ^ m)) = 0 →
      (∏ j ∈ Icc 1 ℓ, (G.eval τ + (j : K) * τ ^ m)) = 0)
    {i : ℕ} (hi : i ∈ Icc 1 k) {t : K} (ht : t ∈ (lay (Pc F k m) m (zz k i : K)).roots) :
    t ≠ 0 ∧ (Pc F k m).eval t / t ^ m = (zz k i : K) ∧
      ∃ j ∈ Icc 1 ℓ, (Pc G ℓ m).eval t / t ^ m = (zz ℓ j : K) := by
  have hr := (mem_roots'.mp ht).2
  rw [IsRoot, lay, eval_sub, eval_mul, eval_C, eval_pow, eval_X, sub_eq_zero] at hr
  have hP : (Pc F k m).eval t = 2 * F.eval t + ((k : K) + 1) * t ^ m := by
    simp [Pc]
  rw [hP] at hr
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), mul_zero, mul_zero, add_zero] at hr
    exact hF0 (by simpa using hr)
  refine ⟨ht0, ?_, ?_⟩
  · rw [hP, div_eq_iff (pow_ne_zero _ ht0), hr]
  have hFi : F.eval t + (i : K) * t ^ m = 0 := by
    unfold zz at hr; push_cast at hr; linear_combination hr / 2
  have hprod := hdir t ht0 (Finset.prod_eq_zero hi hFi)
  obtain ⟨j, hj, hGj⟩ := Finset.prod_eq_zero_iff.mp hprod
  refine ⟨j, hj, ?_⟩
  rw [div_eq_iff (pow_ne_zero _ ht0)]
  simp only [Pc, eval_add, eval_mul, eval_C, eval_pow, eval_X, zz]
  push_cast
  linear_combination 2 * hGj

theorem layer_int {F G : K[X]} {k ℓ m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0)
    (hdir : ∀ τ : K, τ ≠ 0 → (∏ i ∈ Icc 1 k, (F.eval τ + (i : K) * τ ^ m)) = 0 →
      (∏ j ∈ Icc 1 ℓ, (G.eval τ + (j : K) * τ ^ m)) = 0)
    {i : ℕ} (hi : i ∈ Icc 1 k) (lo hi' : ℤ)
    (hb : ∀ t ∈ (lay (Pc F k m) m (zz k i : K)).roots, ∀ j ∈ Icc 1 ℓ,
      (Pc G ℓ m).eval t / t ^ m = (zz ℓ j : K) → lo ≤ zz ℓ j ^ 2 ∧ zz ℓ j ^ 2 ≤ hi') :
    ∃ M : ℤ, tr (Pc F k m) (Pc G ℓ m) m (zz k i : K) = M ∧ 2 * m * lo ≤ M ∧ M ≤ 2 * m * hi' ∧
      (M = 2 * m * hi' → ∀ t ∈ (lay (Pc F k m) m (zz k i : K)).roots,
        ((Pc G ℓ m).eval t / t ^ m) ^ 2 = hi') := by
  obtain ⟨M, h1, h2, h3, h4⟩ := ms_int (lay (Pc F k m) m (zz k i : K)).roots
    (fun t => ((Pc G ℓ m).eval t / t ^ m) ^ 2) lo hi' (by
      intro t ht
      obtain ⟨_, _, j, hj, hval⟩ := transfer hm hF0 hdir hi ht
      obtain ⟨b1, b2⟩ := hb t ht j hj hval
      exact ⟨zz ℓ j ^ 2, b1, b2, by simp only [hval]; push_cast; ring⟩)
  have hc : (Multiset.card (lay (Pc F k m) m (zz k i : K)).roots : ℤ) = 2 * m := by
    rw [lay_card hm (Pc_facts hm hF hF0).1]; push_cast; ring
  rw [hc] at h2 h3 h4
  exact ⟨M, h1, h2, h3, h4⟩

omit [IsAlgClosed K] in
theorem real_Pc (φ : K →+* ℂ) {F : K[X]} (rF : ∀ i, (φ (F.coeff i)).im = 0) (k m : ℕ) :
    ∀ i, (φ ((Pc F k m).coeff i)).im = 0 := by
  intro i
  rw [Pc_coeff]
  split_ifs <;> simp [map_add, map_mul, map_ofNat, rF i, map_natCast]

omit [IsAlgClosed K] [CharZero K] in
theorem ratio_real (φ : K →+* ℂ) {x y : K} (hx : (φ x).im = 0) (hy : (φ y).im = 0)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    ∃ ρ : ℝ, ρ ≠ 0 ∧ φ (x / y) = ρ ∧ φ (y / x) = (ρ⁻¹ : ℝ) := by
  have ex : φ x = ((φ x).re : ℂ) := Complex.ext (by simp) (by simp [hx])
  have ey : φ y = ((φ y).re : ℂ) := Complex.ext (by simp) (by simp [hy])
  have nx : (φ x).re ≠ 0 := by
    intro h; apply (map_ne_zero φ).mpr hx0; rw [ex, h]; simp
  have ny : (φ y).re ≠ 0 := by
    intro h; apply (map_ne_zero φ).mpr hy0; rw [ey, h]; simp
  refine ⟨(φ x).re / (φ y).re, div_ne_zero nx ny, ?_, ?_⟩
  · rw [map_div₀, ex, ey]; push_cast; simp
  · rw [map_div₀, ex, ey]; push_cast; rw [inv_div]; simp

omit [IsAlgClosed K] in
theorem to_real (φ : K →+* ℂ) {c : K} {cr : ℝ} (hc : φ c = cr) {m : ℕ} {M1 M2 M3 M4 z w : ℤ}
    (h : (M1 : K) + M2 - M3 - M4 = 2 * m * c * ((z : K) ^ 2 - (w : K) ^ 2)) :
    (M1 : ℝ) + M2 - M3 - M4 = 2 * m * cr * ((z : ℝ) ^ 2 - (w : ℝ) ^ 2) := by
  have := congrArg φ h
  simp only [map_add, map_sub, map_mul, map_pow, map_intCast, map_natCast, map_ofNat, hc] at this
  exact_mod_cast this

theorem sq_sub_pos {x e : ℝ} (hx : 3 ≤ x) (he : e ≤ 1) : 0 < x ^ 2 - e := by nlinarith

theorem finish {k ℓ m : ℕ} (hℓ : 4 ≤ ℓ) (hk : ℓ < k) (hm : 1 ≤ m) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (huv : 4 ≤ u * v)
    {XA XmA Xr Xmr YB YmB Ys Yms : ℤ}
    (hXA : XA ≤ 2 * m * ((ℓ : ℤ) - 1) ^ 2) (hXmA : XmA ≤ 2 * m * ((ℓ : ℤ) - 1) ^ 2)
    (hXr : 2 * m * eps ℓ ≤ Xr) (hXmr : 2 * m * eps ℓ ≤ Xmr)
    (hYB : YB ≤ 2 * m * ((k : ℤ) - 1) ^ 2) (hYmB : YmB ≤ 2 * m * ((k : ℤ) - 1) ^ 2)
    (hYs : 2 * m * eps k ≤ Ys) (hYms : 2 * m * eps k ≤ Yms)
    (hT1 : (XA : ℝ) + XmA - Xr - Xmr = 2 * m * u * (((k : ℝ) - 1) ^ 2 - (eps k : ℝ)))
    (hU1 : (YB : ℝ) + YmB - Ys - Yms = 2 * m * v * (((ℓ : ℝ) - 1) ^ 2 - (eps ℓ : ℝ)))
    (hinner : YB = 2 * m * ((k : ℤ) - 1) ^ 2 → YmB = 2 * m * ((k : ℤ) - 1) ^ 2 →
      ∃ X2 Xm2 : ℤ, X2 ≤ 2 * m * ((ℓ : ℤ) - 3) ^ 2 ∧ Xm2 ≤ 2 * m * ((ℓ : ℤ) - 3) ^ 2 ∧
        (XA : ℝ) + XmA - X2 - Xm2 = 2 * m * u * (((k : ℝ) - 1) ^ 2 - ((k : ℝ) - 3) ^ 2)) :
    False := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hN : (0 : ℝ) < 2 * m := by linarith
  have hlR : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hkl : (ℓ : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have ek1 : (eps k : ℝ) ≤ 1 := by rcases eps_cases k with h | h <;> rw [h] <;> norm_num
  have el1 : (eps ℓ : ℝ) ≤ 1 := by rcases eps_cases ℓ with h | h <;> rw [h] <;> norm_num

  have rXA : (XA : ℝ) ≤ 2 * m * ((ℓ : ℝ) - 1) ^ 2 := by exact_mod_cast hXA
  have rXmA : (XmA : ℝ) ≤ 2 * m * ((ℓ : ℝ) - 1) ^ 2 := by exact_mod_cast hXmA
  have rXr : 2 * m * (eps ℓ : ℝ) ≤ Xr := by exact_mod_cast hXr
  have rXmr : 2 * m * (eps ℓ : ℝ) ≤ Xmr := by exact_mod_cast hXmr
  have rYB : (YB : ℝ) ≤ 2 * m * ((k : ℝ) - 1) ^ 2 := by exact_mod_cast hYB
  have rYmB : (YmB : ℝ) ≤ 2 * m * ((k : ℝ) - 1) ^ 2 := by exact_mod_cast hYmB
  have rYs : 2 * m * (eps k : ℝ) ≤ Ys := by exact_mod_cast hYs
  have rYms : 2 * m * (eps k : ℝ) ≤ Yms := by exact_mod_cast hYms
  have Dk0 : 0 < ((k : ℝ) - 1) ^ 2 - eps k := sq_sub_pos (by linarith) ek1
  have Dl0 : 0 < ((ℓ : ℝ) - 1) ^ 2 - eps ℓ := sq_sub_pos (by linarith) el1

  have w1 : 2 * m * (u * (((k : ℝ) - 1) ^ 2 - eps k)) ≤
      2 * m * (2 * (((ℓ : ℝ) - 1) ^ 2 - eps ℓ)) := by linarith
  have w2 : 2 * m * (v * (((ℓ : ℝ) - 1) ^ 2 - eps ℓ)) ≤
      2 * m * (2 * (((k : ℝ) - 1) ^ 2 - eps k)) := by linarith
  have h1 := le_of_mul_le_mul_left w1 hN
  have h2 := le_of_mul_le_mul_left w2 hN

  have h4 : v * (((ℓ : ℝ) - 1) ^ 2 - eps ℓ) = 2 * (((k : ℝ) - 1) ^ 2 - eps k) := by
    have a1 := mul_le_mul_of_nonneg_right huv Dk0.le
    have a2 := mul_le_mul_of_nonneg_left h1 hv.le
    nlinarith
  have h5 : u * (((k : ℝ) - 1) ^ 2 - eps k) = 2 * (((ℓ : ℝ) - 1) ^ 2 - eps ℓ) := by
    have a1 := mul_le_mul_of_nonneg_right huv Dl0.le
    have a2 : u * v * (((ℓ : ℝ) - 1) ^ 2 - eps ℓ) = 2 * (u * (((k : ℝ) - 1) ^ 2 - eps k)) := by
      rw [mul_assoc, h4]; ring
    linarith
  have hU' : 2 * (m : ℝ) * (v * (((ℓ : ℝ) - 1) ^ 2 - eps ℓ)) =
      2 * m * (2 * (((k : ℝ) - 1) ^ 2 - eps k)) := by rw [h4]
  have hT' : 2 * (m : ℝ) * (u * (((k : ℝ) - 1) ^ 2 - eps k)) =
      2 * m * (2 * (((ℓ : ℝ) - 1) ^ 2 - eps ℓ)) := by rw [h5]
  have sB : (YB : ℝ) = 2 * m * ((k : ℝ) - 1) ^ 2 := by linarith
  have smB : (YmB : ℝ) = 2 * m * ((k : ℝ) - 1) ^ 2 := by linarith
  obtain ⟨X2, Xm2, hX2, hXm2, hT3⟩ := hinner (by exact_mod_cast sB) (by exact_mod_cast smB)
  have rX2 : (X2 : ℝ) ≤ 2 * m * ((ℓ : ℝ) - 3) ^ 2 := by exact_mod_cast hX2
  have rXm2 : (Xm2 : ℝ) ≤ 2 * m * ((ℓ : ℝ) - 3) ^ 2 := by exact_mod_cast hXm2

  have hsum : (XA : ℝ) + XmA ≥ 2 * m * (2 * ((ℓ : ℝ) - 1) ^ 2) := by linarith
  have hstep : 2 * m * (u * ((k : ℝ) - 2)) ≥ 2 * m * (2 * ((ℓ : ℝ) - 2)) := by linarith
  have hs2 : u * ((k : ℝ) - 2) ≥ 2 * ((ℓ : ℝ) - 2) := le_of_mul_le_mul_left hstep hN

  have g' : ((k : ℝ) - 2) * (((ℓ : ℝ) - 1) ^ 2 - eps ℓ) <
      ((ℓ : ℝ) - 2) * (((k : ℝ) - 1) ^ 2 - eps k) := by exact_mod_cast width_gap hℓ hk
  have b1 := mul_le_mul_of_nonneg_right hs2 Dk0.le
  have b2 : ((k : ℝ) - 2) * (u * (((k : ℝ) - 1) ^ 2 - eps k)) =
      ((k : ℝ) - 2) * (2 * (((ℓ : ℝ) - 1) ^ 2 - eps ℓ)) := by rw [h5]
  linarith

theorem eq_orders_false (φ : K →+* ℂ) {k ℓ m : ℕ} (hℓ : 4 ≤ ℓ) (hk : ℓ < k) (hm : 1 ≤ m)
    {F G : K[X]} (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (rF : ∀ i, (φ (F.coeff i)).im = 0) (rG : ∀ i, (φ (G.coeff i)).im = 0)
    (hmatch : ∀ τ : K, τ ≠ 0 →
      ((∏ i ∈ Icc 1 k, (F.eval τ + (i : K) * τ ^ m)) = 0 ↔
        (∏ j ∈ Icc 1 ℓ, (G.eval τ + (j : K) * τ ^ m)) = 0)) : False := by
  set P := Pc F k m with hPdef
  set Q := Pc G ℓ m with hQdef
  obtain ⟨hP, hP0, hPN⟩ := Pc_facts (k := k) hm hF hF0
  obtain ⟨hQ, hQ0, hQN⟩ := Pc_facts (k := ℓ) hm hG hG0
  have fwd := fun τ hτ => (hmatch τ hτ).mp
  have bwd := fun τ hτ => (hmatch τ hτ).mpr
  have hk3 : 3 ≤ k := by omega

  have mem1 : ∀ J : ℕ, 3 ≤ J → 1 ∈ Icc 1 J ∧ J ∈ Icc 1 J ∧ (J + 1) / 2 ∈ Icc 1 J ∧
      (J + 2) / 2 ∈ Icc 1 J ∧ 2 ∈ Icc 1 J ∧ J - 1 ∈ Icc 1 J := by
    intro J hJ; simp only [mem_Icc]; omega
  obtain ⟨k1, kk, kr, kmr, k2, km2⟩ := mem1 k hk3
  obtain ⟨l1, ll, ls, lms, -, -⟩ := mem1 ℓ (by omega)
  have gk : ∀ J : ℕ, 3 ≤ J → zz J J = -zz J 1 ∧ zz J ((J + 2) / 2) = -zz J ((J + 1) / 2) ∧
      zz J (J - 1) = -zz J 2 ∧ zz J 1 = (J : ℤ) - 1 ∧ zz J ((J + 1) / 2) = eps J ∧
      zz J 2 = (J : ℤ) - 1 - 2 := by
    intro J hJ; unfold zz eps; omega
  obtain ⟨gk1, gk2, gk3, gk4, gk5, gk6⟩ := gk k hk3
  obtain ⟨gl1, gl2, -, gl4, gl5, -⟩ := gk ℓ (by omega)
  have plain_f := fun i (hi : i ∈ Icc 1 k) => layer_int (G := G) (ℓ := ℓ) hm hF hF0 fwd hi
    (eps ℓ) (((ℓ : ℤ) - 1) ^ 2) (fun _ _ j hj _ => grid_sq hj)
  have plain_b := fun j (hj : j ∈ Icc 1 ℓ) => layer_int (G := F) (ℓ := k) hm hG hG0 bwd hj
    (eps k) (((k : ℤ) - 1) ^ 2) (fun _ _ i hi _ => grid_sq hi)
  obtain ⟨XA, eXA, -, hXA, -⟩ := plain_f 1 k1
  obtain ⟨XmA, eXmA, -, hXmA, -⟩ := plain_f k kk
  obtain ⟨Xr, eXr, hXr, -, -⟩ := plain_f _ kr
  obtain ⟨Xmr, eXmr, hXmr, -, -⟩ := plain_f _ kmr
  obtain ⟨YB, eYB, -, hYB, sYB⟩ := plain_b 1 l1
  obtain ⟨YmB, eYmB, -, hYmB, sYmB⟩ := plain_b ℓ ll
  obtain ⟨Ys, eYs, hYs, -, -⟩ := plain_b _ ls
  obtain ⟨Yms, eYms, hYms, -, -⟩ := plain_b _ lms

  have rP := real_Pc φ rF k m
  have rQ := real_Pc φ rG ℓ m
  obtain ⟨ρ1, hρ1, e1, e1'⟩ := ratio_real φ (rQ (2 * m)) (rP (2 * m)) hQN hPN
  obtain ⟨ρ0, hρ0, e0, e0'⟩ := ratio_real φ (rQ 0) (rP 0) hQ0 hP0
  set u : ℝ := ρ1 ^ 2 + ρ0 ^ 2 with hu
  set v : ℝ := (ρ1⁻¹) ^ 2 + (ρ0⁻¹) ^ 2 with hv
  have hcu : φ ((Q.coeff (2 * m) / P.coeff (2 * m)) ^ 2 + (Q.coeff 0 / P.coeff 0) ^ 2) = u := by
    rw [map_add, map_pow, map_pow, e1, e0, hu]; push_cast; ring
  have hcv : φ ((P.coeff (2 * m) / Q.coeff (2 * m)) ^ 2 + (P.coeff 0 / Q.coeff 0) ^ 2) = v := by
    rw [map_add, map_pow, map_pow, e1', e0', hv]; push_cast; ring
  have hu0 : 0 < u := by positivity
  have hv0 : 0 < v := by positivity
  have huv : 4 ≤ u * v := by
    have ha : 0 < ρ1 ^ 2 := by positivity
    have hb : 0 < ρ0 ^ 2 := by positivity
    have : u * v - 4 = (ρ1 ^ 2 - ρ0 ^ 2) ^ 2 / (ρ1 ^ 2 * ρ0 ^ 2) := by
      rw [hu, hv]; field_simp; ring
    have : 0 ≤ (ρ1 ^ 2 - ρ0 ^ 2) ^ 2 / (ρ1 ^ 2 * ρ0 ^ 2) := by positivity
    linarith

  have castneg : ∀ a b : ℤ, b = -a → -((a : ℤ) : K) = ((b : ℤ) : K) := by
    intro a b h; rw [h]; push_cast; ring
  have T1 := trace_pair hm hP hP0 hQ.le (zz k 1 : K) (zz k ((k + 1) / 2) : K)
  rw [castneg _ _ gk1, castneg _ _ gk2, eXA, eXmA, eXr, eXmr] at T1
  have U1 := trace_pair hm hQ hQ0 hP.le (zz ℓ 1 : K) (zz ℓ ((ℓ + 1) / 2) : K)
  rw [castneg _ _ gl1, castneg _ _ gl2, eYB, eYmB, eYs, eYms] at U1
  have T1r := to_real φ hcu T1
  have U1r := to_real φ hcv U1
  rw [gk4, gk5] at T1r
  rw [gl4, gl5] at U1r
  have ek : ((eps k : ℤ) : ℝ) ^ 2 = (eps k : ℝ) := by exact_mod_cast eps_sq k
  have el : ((eps ℓ : ℤ) : ℝ) ^ 2 = (eps ℓ : ℝ) := by exact_mod_cast eps_sq ℓ
  rw [ek] at T1r
  rw [el] at U1r
  push_cast at T1r U1r
  refine finish hℓ hk hm hu0 hv0 huv hXA hXmA hXr hXmr hYB hYmB hYs hYms T1r U1r ?_
  intro satB satmB
  have pt1 := sYB satB
  have ptl := sYmB satmB

  have inner := fun i (hi : i ∈ Icc 1 k) (hz : zz k i ^ 2 ≠ ((k : ℤ) - 1) ^ 2) =>
    layer_int (G := G) (ℓ := ℓ) hm hF hF0 fwd hi 0 (((ℓ : ℤ) - 3) ^ 2) (by
      intro t ht j hj hval
      obtain ⟨ht0, hpv, -⟩ := transfer (G := G) (ℓ := ℓ) hm hF0 fwd hi ht
      have hQne : ∀ w : K, lay Q m w ≠ 0 := by
        intro w h
        have := lay_natDegree hm hQ w
        rw [h, natDegree_zero] at this; omega
      have hroot : ∀ w : K, Q.eval t / t ^ m = w → t ∈ (lay Q m w).roots := by
        intro w hw
        rw [mem_roots (hQne w), IsRoot, lay, eval_sub, eval_mul, eval_C, eval_pow, eval_X,
          sub_eq_zero]
        rw [div_eq_iff (pow_ne_zero _ ht0)] at hw; exact hw
      have hne : ∀ j', (j' = 1 ∨ j' = ℓ) → j ≠ j' := by
        intro j' hj' hjj
        subst hjj
        have hsq : (P.eval t / t ^ m) ^ 2 = ((((k : ℤ) - 1) ^ 2 : ℤ) : K) := by
          rcases hj' with rfl | rfl
          · exact pt1 t (hroot _ hval)
          · exact ptl t (hroot _ hval)
        rw [hpv] at hsq
        exact hz (by exact_mod_cast hsq)
      rw [mem_Icc] at hj
      refine ⟨by positivity, grid_inner (by have := hne 1 (Or.inl rfl); omega)
        (by have := hne ℓ (Or.inr rfl); omega)⟩)
  have hz2 : zz k 2 ^ 2 ≠ ((k : ℤ) - 1) ^ 2 := by
    rw [gk6]; intro h
    have e : ((k : ℤ) - 1 - 2) ^ 2 - ((k : ℤ) - 1) ^ 2 = -4 * k + 8 := by ring
    rw [h, sub_self] at e; omega
  have hzm2 : zz k (k - 1) ^ 2 ≠ ((k : ℤ) - 1) ^ 2 := by
    rw [gk3, neg_sq, gk6]; intro h
    have e : ((k : ℤ) - 1 - 2) ^ 2 - ((k : ℤ) - 1) ^ 2 = -4 * k + 8 := by ring
    rw [h, sub_self] at e; omega
  obtain ⟨X2, eX2, -, hX2, -⟩ := inner 2 k2 hz2
  obtain ⟨Xm2, eXm2, -, hXm2, -⟩ := inner (k - 1) km2 hzm2
  have T3 := trace_pair hm hP hP0 hQ.le (zz k 1 : K) (zz k 2 : K)
  rw [castneg _ _ gk1, castneg _ _ gk3, eXA, eXmA, eX2, eXm2] at T3
  have T3r := to_real φ hcu T3
  rw [gk4, gk6] at T3r
  push_cast at T3r
  refine ⟨X2, Xm2, hX2, hXm2, ?_⟩
  rw [T3r]; ring

end JSP773.TwoPoleEq
end
end

/- TwoPoleNe -/
section
noncomputable section

namespace JSP773

open Polynomial OAI.NumberTheory.Vojta.Unbounded.Four

namespace TwoPoleNe

open OAI.NumberTheory.Transcendence

def ψ : K →+* ℂ := (algebraMap qbar ℂ).comp (toQbar : K →+* qbar)

theorem ψ_eq_cx (z : K) : ψ z = cx z := rfl

end TwoPoleNe

theorem twoPole_ne_of_four {k ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hk : ℓ < k) (D : TwoPoleData k ℓ) :
    D.m ≠ D.n := by
  haveI : CharZero K := RingHom.charZero TwoPoleNe.ψ
  intro he
  have hG : D.G.natDegree = 2 * D.m := by rw [D.degG, he]
  refine TwoPoleEq.eq_orders_false TwoPoleNe.ψ hℓ hk D.m_pos D.degF hG D.F0 D.G0
    (fun i => by rw [TwoPoleNe.ψ_eq_cx]; exact D.realF i)
    (fun i => by rw [TwoPoleNe.ψ_eq_cx]; exact D.realG i) ?_
  intro τ hτ
  have h := D.matching τ hτ
  rw [← he] at h
  exact h

theorem twoPole_ne_of_108 :
    ∀ (k ℓ : ℕ), 108 ≤ ℓ → ℓ < k → ∀ D : TwoPoleData k ℓ, D.m ≠ D.n :=
  fun _ _ hl hk D => twoPole_ne_of_four (by omega) hk D

end JSP773
end
end

/- TwoPoleThree -/
section
noncomputable section
open Polynomial Finset JSP773.LCount
namespace JSP773.TwoPoleEq

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

private theorem endpoint_values {u v : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hu : 0 < u) (hv : 0 < v) (huv : 4 ≤ u * v)
    {a b c d e f g h : ℤ}
    (ha : a ≤ 2 * m * (4:ℤ)) (hb : b ≤ 2 * m * (4:ℤ)) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : e ≤ 2 * m * (9:ℤ)) (hf : f ≤ 2 * m * (9:ℤ))
    (hg : 2 * (m:ℤ) ≤ g) (hh : 2 * (m:ℤ) ≤ h)
    (hx : (a:ℝ) + b - c - d = 2 * m * u * 8)
    (hy : (e:ℝ) + f - g - h = 2 * m * v * 4) :
    a = 2*m*4 ∧ b = 2*m*4 ∧ e = 2*m*9 ∧ f = 2*m*9 := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hu' : u ≤ 1 := le_of_mul_le_mul_left (a := (m:ℝ))
    (by linarith [show (a:ℝ) ≤ 2*m*4 by exact_mod_cast ha,
                  show (b:ℝ) ≤ 2*m*4 by exact_mod_cast hb,
                  show (0:ℝ) ≤ c by exact_mod_cast hc,
                  show (0:ℝ) ≤ d by exact_mod_cast hd]) hp
  have hv' : v ≤ 4 := le_of_mul_le_mul_left (a := (m:ℝ))
    (by linarith [show (e:ℝ) ≤ 2*m*9 by exact_mod_cast he,
                  show (f:ℝ) ≤ 2*m*9 by exact_mod_cast hf,
                  show 2*(m:ℝ) ≤ g by exact_mod_cast hg,
                  show 2*(m:ℝ) ≤ h by exact_mod_cast hh]) hp
  have eu : u = 1 := by nlinarith [mul_le_mul_of_nonneg_left hv' hu.le]
  have ev : v = 4 := by nlinarith
  rw [eu, mul_one] at hx
  rw [ev] at hy
  have hx' : a+b-c-d = 2*(m:ℤ)*8 := by exact_mod_cast hx
  have hy' : e+f-g-h = 2*(m:ℤ)*4*4 := by exact_mod_cast hy
  omega

theorem conic (φ : K →+* ℂ) {m : ℕ} (hm : 1 ≤ m)
    {F G : K[X]} (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (rF : ∀ i, (φ (F.coeff i)).im = 0) (rG : ∀ i, (φ (G.coeff i)).im = 0)
    (hmatch : ∀ τ : K, τ ≠ 0 →
      ((∏ i ∈ Icc (1 : ℕ) 4, (F.eval τ + (i : K) * τ ^ m)) = 0 ↔
        (∏ j ∈ Icc (1 : ℕ) 3, (G.eval τ + (j : K) * τ ^ m)) = 0)) :
    Pc F 4 m ^ 2 - C 2 * Pc G 3 m ^ 2 - (X ^ m)^2 = 0 := by
  classical
  let k : ℕ := 4
  let ℓ : ℕ := 3
  set P := Pc F k m with hPdef
  set Q := Pc G ℓ m with hQdef
  obtain ⟨hP, hP0, hPN⟩ := Pc_facts (k := k) hm hF hF0
  obtain ⟨hQ, hQ0, hQN⟩ := Pc_facts (k := ℓ) hm hG hG0
  have fwd := fun τ hτ => (hmatch τ hτ).mp
  have bwd := fun τ hτ => (hmatch τ hτ).mpr
  have hk3 : 3 ≤ k := by norm_num [k]
  have hl3 : 3 ≤ ℓ := by norm_num [ℓ]

  have mem1 : ∀ J : ℕ, 3 ≤ J → 1 ∈ Icc 1 J ∧ J ∈ Icc 1 J ∧ (J + 1) / 2 ∈ Icc 1 J ∧
      (J + 2) / 2 ∈ Icc 1 J ∧ 2 ∈ Icc 1 J ∧ J - 1 ∈ Icc 1 J := by
    intro J hJ; simp only [mem_Icc]; omega
  obtain ⟨k1, kk, kr, kmr, k2, km2⟩ := mem1 k hk3
  obtain ⟨l1, ll, ls, lms, -, -⟩ := mem1 ℓ (by omega)
  have gk : ∀ J : ℕ, 3 ≤ J → zz J J = -zz J 1 ∧ zz J ((J + 2) / 2) = -zz J ((J + 1) / 2) ∧
      zz J (J - 1) = -zz J 2 ∧ zz J 1 = (J : ℤ) - 1 ∧ zz J ((J + 1) / 2) = eps J ∧
      zz J 2 = (J : ℤ) - 1 - 2 := by
    intro J hJ; unfold zz eps; omega
  obtain ⟨gk1, gk2, gk3, gk4, gk5, gk6⟩ := gk k hk3
  obtain ⟨gl1, gl2, -, gl4, gl5, -⟩ := gk ℓ (by omega)
  have plain_f := fun i (hi : i ∈ Icc 1 k) => layer_int (G := G) (ℓ := ℓ) hm hF hF0 fwd hi
    (eps ℓ) (((ℓ : ℤ) - 1) ^ 2) (fun _ _ j hj _ => grid_sq hj)
  have plain_b := fun j (hj : j ∈ Icc 1 ℓ) => layer_int (G := F) (ℓ := k) hm hG hG0 bwd hj
    (eps k) (((k : ℤ) - 1) ^ 2) (fun _ _ i hi _ => grid_sq hi)
  obtain ⟨XA, eXA, -, hXA, sXA⟩ := plain_f 1 k1
  obtain ⟨XmA, eXmA, -, hXmA, sXmA⟩ := plain_f k kk
  obtain ⟨Xr, eXr, hXr, -, -⟩ := plain_f _ kr
  obtain ⟨Xmr, eXmr, hXmr, -, -⟩ := plain_f _ kmr
  obtain ⟨YB, eYB, -, hYB, sYB⟩ := plain_b 1 l1
  obtain ⟨YmB, eYmB, -, hYmB, sYmB⟩ := plain_b ℓ ll
  obtain ⟨Ys, eYs, hYs, -, -⟩ := plain_b _ ls
  obtain ⟨Yms, eYms, hYms, -, -⟩ := plain_b _ lms

  have rP := real_Pc φ rF k m
  have rQ := real_Pc φ rG ℓ m
  obtain ⟨ρ1, hρ1, e1, e1'⟩ := ratio_real φ (rQ (2 * m)) (rP (2 * m)) hQN hPN
  obtain ⟨ρ0, hρ0, e0, e0'⟩ := ratio_real φ (rQ 0) (rP 0) hQ0 hP0
  set u : ℝ := ρ1 ^ 2 + ρ0 ^ 2 with hu
  set v : ℝ := (ρ1⁻¹) ^ 2 + (ρ0⁻¹) ^ 2 with hv
  have hcu : φ ((Q.coeff (2 * m) / P.coeff (2 * m)) ^ 2 + (Q.coeff 0 / P.coeff 0) ^ 2) = u := by
    rw [map_add, map_pow, map_pow, e1, e0, hu]; push_cast; ring
  have hcv : φ ((P.coeff (2 * m) / Q.coeff (2 * m)) ^ 2 + (P.coeff 0 / Q.coeff 0) ^ 2) = v := by
    rw [map_add, map_pow, map_pow, e1', e0', hv]; push_cast; ring
  have hu0 : 0 < u := by positivity
  have hv0 : 0 < v := by positivity
  have huv : 4 ≤ u * v := by
    have ha : 0 < ρ1 ^ 2 := by positivity
    have hb : 0 < ρ0 ^ 2 := by positivity
    have : u * v - 4 = (ρ1 ^ 2 - ρ0 ^ 2) ^ 2 / (ρ1 ^ 2 * ρ0 ^ 2) := by
      rw [hu, hv]; field_simp; ring
    have : 0 ≤ (ρ1 ^ 2 - ρ0 ^ 2) ^ 2 / (ρ1 ^ 2 * ρ0 ^ 2) := by positivity
    linarith

  have castneg : ∀ a b : ℤ, b = -a → -((a : ℤ) : K) = ((b : ℤ) : K) := by
    intro a b h; rw [h]; push_cast; ring
  have T1 := trace_pair hm hP hP0 hQ.le (zz k 1 : K) (zz k ((k + 1) / 2) : K)
  rw [castneg _ _ gk1, castneg _ _ gk2, eXA, eXmA, eXr, eXmr] at T1
  have U1 := trace_pair hm hQ hQ0 hP.le (zz ℓ 1 : K) (zz ℓ ((ℓ + 1) / 2) : K)
  rw [castneg _ _ gl1, castneg _ _ gl2, eYB, eYmB, eYs, eYms] at U1
  have T1r := to_real φ hcu T1
  have U1r := to_real φ hcv U1
  rw [gk4, gk5] at T1r
  rw [gl4, gl5] at U1r
  have ek : ((eps k : ℤ) : ℝ) ^ 2 = (eps k : ℝ) := by exact_mod_cast eps_sq k
  have el : ((eps ℓ : ℤ) : ℝ) ^ 2 = (eps ℓ : ℝ) := by exact_mod_cast eps_sq ℓ
  rw [ek] at T1r
  rw [el] at U1r
  push_cast at T1r U1r

  norm_num [k, ℓ, eps] at hXA hXmA hXr hXmr hYB hYmB hYs hYms T1r U1r
  obtain ⟨ea,eb,ee,ef⟩ := endpoint_values hm hu0 hv0 huv hXA hXmA hXr hXmr
    hYB hYmB hYs hYms T1r U1r
  have xa := sXA (by norm_num [k, ℓ]; exact ea)
  have xb := sXmA (by norm_num [k, ℓ]; exact eb)
  have ya := sYB (by norm_num [k, ℓ]; exact ee)
  have yb := sYmB (by norm_num [k, ℓ]; exact ef)
  have hEq := marksL_eq_of_matching hm hm hF hG hF0 hG0 hmatch
  obtain ⟨-, -, hc⟩ := extremalL_of_eq hm hm hG hF hG0 hF0 (by decide) hEq.symm (by simp)
  change P ^ 2 - C 2 * Q ^ 2 - (X ^ m)^2 = 0
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (marksL G m 3)
  · intro t ht
    have ht0 := ne_zero_of_mem_marksL hm hG hG0 ht
    obtain ⟨i,hi,hi'⟩ := (mem_marksL hm hF).1 (hEq.symm ▸ ht : t ∈ marksL F m 4)
    obtain ⟨j,hj,hj'⟩ := (mem_marksL hm hG).1 ht
    have hroot : ∀ (R : K[X]) (d a : ℕ), R.natDegree = 2*m → R.eval t + a * t ^ m = 0 →
        t ∈ (lay (Pc R d m) m (zz d a : K)).roots := by
      intro R d a hR he
      have hdeg : (Pc R d m).natDegree = 2*m := by
        have h2 : (C (2:K)*R).natDegree = 2*m := by rw [natDegree_C_mul (by norm_num), hR]
        rw [Pc, natDegree_add_eq_left_of_natDegree_lt, h2]
        rw [h2]; exact lt_of_le_of_lt (natDegree_C_mul_X_pow_le _ m) (by omega)
      have hn : lay (Pc R d m) m (zz d a : K) ≠ 0 := by
        intro hz; have hh := lay_natDegree hm hdeg (zz d a : K)
        rw [hz, natDegree_zero] at hh; omega
      rw [mem_roots hn, IsRoot]
      simp only [lay, Pc, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X, zz]
      push_cast
      linear_combination 2 * he
    have hx := hroot F 4 i hF hi'
    have hy := hroot G 3 j hG hj'
    have px := (transfer hm hF0 fwd hi hx).2.1
    have py := (transfer hm hG0 bwd hj hy).2.1
    have xy : (P.eval t / t ^ m)^2 - 2*(Q.eval t / t ^ m)^2 - 1 = 0 := by
      change P.eval t / t ^ m = _ at px
      change Q.eval t / t ^ m = _ at py
      rw [mem_Icc] at hi hj
      rcases show i=1 ∨ i=4 ∨ (i=2 ∨ i=3) by omega with rfl|rfl|hi2
      · rw [xa t hx, px]; norm_num [k, ℓ, zz]
      · rw [xb t hx, px]; norm_num [k, ℓ, zz]
      · rcases show j=1 ∨ j=3 ∨ j=2 by omega with rfl|rfl|rfl
        · rw [ya t hy, py]; norm_num [k, ℓ, zz]
        · rw [yb t hy, py]; norm_num [k, ℓ, zz]
        · rw [px, py]; rcases hi2 with rfl|rfl <;> norm_num [zz]
    simp only [eval_sub, eval_pow, eval_mul, eval_C, eval_X]
    field_simp at xy
    linear_combination xy
  · rw [hc]
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    rw [max_lt_iff, natDegree_pow, natDegree_X_pow]
    refine ⟨lt_of_le_of_lt (natDegree_sub_le _ _) ?_, by omega⟩
    rw [max_lt_iff, natDegree_pow, natDegree_C_mul (by norm_num), natDegree_pow, hP, hQ]
    omega

end JSP773.TwoPoleEq

namespace JSP773
open OAI.NumberTheory.Vojta.Unbounded.Four TwoPoleEq

theorem twoPole_ne_three {k : ℕ} (hk : 3 < k) (D : TwoPoleData k 3) : D.m ≠ D.n := by
  classical
  have : CharZero K := RingHom.charZero TwoPoleNe.ψ
  intro he
  have hm := D.m_pos
  have hG : D.G.natDegree = 2 * D.m := by rw [D.degG, he]
  have lb := lower_bound_of_matching hm (le_trans hm D.m_le) D.degF D.degG D.F0 D.G0 D.matching
  rw [← he] at lb
  have hk4 : k = 4 := by have := Nat.le_of_mul_le_mul_right lb hm; omega
  subst k
  have match' := D.matching
  rw [← he] at match'
  have hc := conic TwoPoleNe.ψ hm D.degF hG D.F0 D.G0 D.realF D.realG match'
  obtain ⟨t, ht, x, y, hx, hy, hxy, -⟩ := D.infinite.nonempty
  rw [← he] at hy
  have hz := congrArg (eval t) hc
  simp only [Pc, eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_zero, eval_X, hx, hy] at hz
  have eq : ((2*(x:K)+5)^2 - 2*(2*(y:K)+4)^2 - 1) * (t^D.m)^2 = 0 := by
    push_cast at hz
    linear_combination hz
  have h := (mul_eq_zero.mp eq).resolve_right (pow_ne_zero _ (pow_ne_zero _ ht))
  have h' : (2*(x:ℤ)+5)^2 - 2*(2*(y:ℤ)+4)^2 - 1 = 0 := by exact_mod_cast h
  have hxy' : (x:ℤ)+4 ≤ y := by exact_mod_cast hxy
  nlinarith [show (0:ℤ) ≤ x by positivity, show (0:ℤ) ≤ y by positivity]

theorem twoPole_ne_of_three {k ℓ : ℕ} (hl : 3 ≤ ℓ) (hk : ℓ < k) (D : TwoPoleData k ℓ) :
    D.m ≠ D.n := by
  rcases hl.eq_or_lt with rfl | h
  · exact twoPole_ne_three hk D
  · exact twoPole_ne_of_four h hk D

end JSP773
end
end
