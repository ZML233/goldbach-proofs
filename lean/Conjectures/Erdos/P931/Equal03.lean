import Conjectures.Erdos.P931.Equal02
import Conjectures.Erdos.P931.Slopes05
import Mathlib.Data.Nat.Basic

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

/- EqBAM1Tri -/
section
noncomputable section

namespace JSP773.EqBA1

open Finset

namespace Cfg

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

private lemma psi3_pos : ∀ b < 3, 0 < psi3 b := by
  intro b hb
  interval_cases b
  · rw [psi3_0]; norm_num
  · rw [psi3_1]; norm_num
  · rw [psi3_2]; norm_num

variable {ι : Type*} {m n : ℕ}

private lemma sum_fib (C : Cfg ι 3 m n) (φ : ι → ℚ) :
    ∑ t ∈ C.E, φ t = ∑ a ∈ range 3, ∑ t ∈ C.E.filter (fun t => C.idx t = a), φ t :=
  (Finset.sum_fiberwise_of_maps_to (fun t ht => mem_range.mpr (C.hidx t ht)) φ).symm

private lemma sum_const_levels (C : Cfg ι 3 m n) (v : ℕ → ℚ) :
    ∑ t ∈ C.E, v (C.idx t) = ∑ a ∈ range 3, (m : ℚ) * v a := by
  rw [sum_fib C (fun t => v (C.idx t))]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2]
      : ∀ t ∈ C.E.filter (fun t => C.idx t = a), v (C.idx t) = v a),
    Finset.sum_const, C.hlevel a (mem_range.mp ha), nsmul_eq_mul]

theorem false_three (C : Cfg ι 3 m n) : False := by
  classical
  set S1 : ℕ → ℚ := fun a => ∑ t ∈ C.E.filter (fun t => C.idx t = a), C.r t with hS1def
  set S2 : ℕ → ℚ := fun a => ∑ t ∈ C.E.filter (fun t => C.idx t = a), C.r t ^ 2 with hS2def

  have hpt : ∀ t ∈ C.E, Rv3 (C.idx t) ≤ psi3 (C.jdx t) * (C.qq t : ℚ)
      + cf3 (C.idx t) * (2 * C.r t - 3 * C.r t ^ 2) + (if C.r t = 1 then 2 else 0) := by
    intro t ht
    have hi := C.hidx t ht
    have hj := C.hjdx t ht
    have hq := C.hq t ht
    have hr := C.hr t ht
    have hind : (0 : ℚ) ≤ (if C.r t = 1 then (2 : ℚ) else 0) := by split_ifs <;> norm_num
    have hi2 : C.idx t = 0 ∨ C.idx t = 1 ∨ C.idx t = 2 := by omega
    have hj2 : C.jdx t = 0 ∨ C.jdx t = 1 ∨ C.jdx t = 2 := by omega
    rcases hi2 with hi' | hi' | hi' <;> rcases hj2 with hj' | hj' | hj' <;>
      rw [hi', hj'] at hr <;> rw [hi', hj'] <;>
      simp only [psi3_0, psi3_1, psi3_2, cf3_0, cf3_1, cf3_2, Rv3_0, Rv3_1, Rv3_2] <;>
      simp only [dP3_zero, dP3_one, dP3_two] at hr <;> norm_num
    · linarith [tri_A hq (by linarith [hr] : C.r t * (2 * (C.qq t : ℚ)) = 2), hind]
    · linarith [tri_B hq (by linarith [hr] : C.r t * (2 * (C.qq t : ℚ)) = -1), hind]
    · linarith [tri_A hq (by linarith [hr] : C.r t * (2 * (C.qq t : ℚ)) = 2), hind]
    · linarith [tri_C hq (by linarith [hr] : C.r t * (-1 * (C.qq t : ℚ)) = 2), hind]
    · linarith [tri_D hq (by linarith [hr] : C.r t * (-1 * (C.qq t : ℚ)) = -1), hind]
    · linarith [tri_C hq (by linarith [hr] : C.r t * (-1 * (C.qq t : ℚ)) = 2), hind]
    · linarith [tri_A hq (by linarith [hr] : C.r t * (2 * (C.qq t : ℚ)) = 2), hind]
    · linarith [tri_B hq (by linarith [hr] : C.r t * (2 * (C.qq t : ℚ)) = -1), hind]
    · linarith [tri_A hq (by linarith [hr] : C.r t * (2 * (C.qq t : ℚ)) = 2), hind]

  have hsum : ∑ t ∈ C.E, Rv3 (C.idx t)
      ≤ ∑ t ∈ C.E, (psi3 (C.jdx t) * (C.qq t : ℚ))
        + ∑ t ∈ C.E, cf3 (C.idx t) * (2 * C.r t - 3 * C.r t ^ 2)
        + ∑ t ∈ C.E, (if C.r t = 1 then (2 : ℚ) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hpt

  have hL : ∑ t ∈ C.E, Rv3 (C.idx t) = 11 * (m : ℚ) := by
    rw [sum_const_levels C Rv3, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Rv3_0, Rv3_1, Rv3_2]
    ring
  have hG : ∑ t ∈ C.E, (psi3 (C.jdx t) * (C.qq t : ℚ)) < 6 * (n : ℚ) := by
    have h := C.hglt psi3 psi3_pos
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [psi3_0, psi3_1, psi3_2] at h
    linarith [h]
  have hM : ∑ t ∈ C.E, cf3 (C.idx t) * (2 * C.r t - 3 * C.r t ^ 2)
      = ∑ a ∈ range 3, cf3 a * (2 * S1 a - 3 * S2 a) := by
    simp only [hS1def, hS2def]
    rw [sum_fib C _]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hc : ∀ t ∈ C.E.filter (fun t => C.idx t = a),
        cf3 (C.idx t) * (2 * C.r t - 3 * C.r t ^ 2) = cf3 a * (2 * C.r t - 3 * C.r t ^ 2) :=
      fun t ht => by rw [(Finset.mem_filter.mp ht).2]
    rw [Finset.sum_congr rfl hc, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hI : ∑ t ∈ C.E, (if C.r t = 1 then (2 : ℚ) else 0) ≤ 2 * (m : ℚ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : ((C.E.filter fun t => C.r t = 1).card : ℚ) ≤ (m : ℚ) := by exact_mod_cast C.hone
    linarith [this]

  have haff2 : S1 0 - 2 * S1 1 + S1 2 = 0 := by
    have h2 := C.haff 2 (by norm_num)
    simp only [hS1def]
    push_cast at h2 ⊢
    linarith [h2]
  have hconv1 : 2 * S2 1 ≤ S2 0 + S2 2 := by
    have h1 := C.hconv 1 (by norm_num)
    simp only [hS2def]
    norm_num at h1 ⊢
    linarith [h1]
  have hMid : ∑ a ∈ range 3, cf3 a * (2 * S1 a - 3 * S2 a) ≤ 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [cf3_0, cf3_1, cf3_2]
    linarith [haff2, hconv1]

  have hdegQ : 2 * (n : ℚ) = 3 * (m : ℚ) := by
    have h := C.hdeg
    norm_num at h
    exact_mod_cast congrArg (fun z : ℕ => (z : ℚ)) h
  rw [hL, hM] at hsum
  linarith [hsum, hG, hMid, hI, hdegQ]

end Cfg

end JSP773.EqBA1
end
end

/- EqBAM1Wt -/
section
noncomputable section

namespace JSP773.EqBA1

open Finset

namespace Cfg

variable {ι : Type*} {k m n : ℕ}

private lemma sq_eq_one_iff {x : ℚ} : x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h
    have : (x - 1) * (x + 1) = 0 := by nlinarith [h]
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

def wt (k a : ℕ) : ℚ := (((k - 1).choose a : ℕ) : ℚ)

lemma wt_pos {k a : ℕ} (ha : a < k) : 0 < wt k a := by
  have h : 0 < (k - 1).choose a := Nat.choose_pos (by omega)
  rw [wt]
  exact_mod_cast h

private lemma sum_levels (C : Cfg ι k m n) (v : ℕ → ℚ) :
    ∑ t ∈ C.E, v (C.idx t) = ∑ a ∈ range k, (m : ℚ) * v a := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := range k) (g := C.idx)
    (fun t ht => mem_range.mpr (C.hidx t ht)) (fun t => v (C.idx t))]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2]
      : ∀ t ∈ C.E.filter (fun t => C.idx t = a), v (C.idx t) = v a),
    Finset.sum_const, C.hlevel a (mem_range.mp ha), nsmul_eq_mul]

private lemma sum_levels_sq (C : Cfg ι k m n) (B : ℕ → ℚ) (hB : ∀ a < k, 0 ≤ B a) :
    ∑ t ∈ C.E, B (C.idx t) * C.r t ^ 2 ≤ ∑ a ∈ range k, (m : ℚ) * B a := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := range k) (g := C.idx)
    (fun t ht => mem_range.mpr (C.hidx t ht)) (fun t => B (C.idx t) * C.r t ^ 2)]
  refine Finset.sum_le_sum fun a ha => ?_
  have ha' := mem_range.mp ha
  have he : ∑ t ∈ C.E.filter (fun t => C.idx t = a), B (C.idx t) * C.r t ^ 2
      = B a * ∑ t ∈ C.E.filter (fun t => C.idx t = a), C.r t ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
  rw [he, mul_comm (m : ℚ)]
  exact mul_le_mul_of_nonneg_left (C.hsq a ha') (hB a ha')

private lemma card_sq_one (C : Cfg ι k m n) :
    ((C.E.filter fun t => C.r t ^ 2 = 1).card : ℚ) ≤ 2 * m := by
  classical
  have hsub : C.E.filter (fun t => C.r t ^ 2 = 1)
      ⊆ (C.E.filter fun t => C.r t = 1) ∪ (C.E.filter fun t => C.r t = -1) := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htE, hr⟩
    rcases sq_eq_one_iff.mp hr with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htE, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htE, h⟩)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : (C.E.filter fun t => C.r t = 1).card
      + (C.E.filter fun t => C.r t = -1).card ≤ 2 * m := by
    have := C.hone; have := C.honeg; omega
  have : (C.E.filter fun t => C.r t ^ 2 = 1).card ≤ 2 * m := le_trans this h2
  exact_mod_cast this

theorem false_of_weights (C : Cfg ι k m n) (A B R : ℕ → ℚ) (D : ℚ)
    (hA : ∀ b < k, 0 < A b) (hB : ∀ a < k, 0 ≤ B a) (hD : 0 ≤ D)
    (h1 : ∀ a < k, ∀ b < k, ∀ q : ℕ, 1 ≤ q →
      R a ≤ A b * q + B a * (wt k a / (q * wt k b)) ^ 2
        + (if (k - 1).choose a = q * (k - 1).choose b then D else 0))
    (h2 : 2 * D * ((k : ℚ) - 1)
      ≤ ((k : ℚ) - 1) * (∑ a ∈ range k, R a - ∑ a ∈ range k, B a) - k * ∑ b ∈ range k, A b) :
    False := by
  classical

  have hpt : ∀ t ∈ C.E, R (C.idx t) ≤ A (C.jdx t) * (C.qq t : ℚ) + B (C.idx t) * C.r t ^ 2
      + (if C.r t ^ 2 = 1 then D else 0) := by
    intro t ht
    have hi := C.hidx t ht
    have hj := C.hjdx t ht
    have hq := C.hq t ht
    have hwb : 0 < wt k (C.jdx t) := wt_pos hj
    have hqne : ((C.qq t : ℚ) * wt k (C.jdx t)) ≠ 0 := by
      have : (0 : ℚ) < (C.qq t : ℚ) := by exact_mod_cast hq
      positivity
    have hrw := C.rW ht
    have hratio : (wt k (C.idx t) / ((C.qq t : ℚ) * wt k (C.jdx t))) ^ 2 = C.r t ^ 2 := by
      rw [div_pow, eq_comm, eq_div_iff (pow_ne_zero 2 hqne)]
      rw [wt, wt]
      exact hrw
    have hind : (if (k - 1).choose (C.idx t) = C.qq t * (k - 1).choose (C.jdx t) then D else 0)
        ≤ (if C.r t ^ 2 = 1 then D else 0) := by
      split_ifs with h1' h2'
      · exact le_refl D
      · exfalso
        apply h2'
        have : wt k (C.idx t) = (C.qq t : ℚ) * wt k (C.jdx t) := by
          rw [wt, wt, h1']; push_cast; ring
        rw [← hratio, this, div_self hqne, one_pow]
      · exact hD
      · exact le_refl 0
    have := h1 (C.idx t) hi (C.jdx t) hj (C.qq t) hq
    rw [hratio] at this
    exact this.trans (by linarith [hind])

  have hsum : ∑ t ∈ C.E, R (C.idx t)
      ≤ ∑ t ∈ C.E, (A (C.jdx t) * (C.qq t : ℚ)) + ∑ t ∈ C.E, B (C.idx t) * C.r t ^ 2
        + ∑ t ∈ C.E, (if C.r t ^ 2 = 1 then D else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hpt
  have hL : ∑ t ∈ C.E, R (C.idx t) = ∑ a ∈ range k, (m : ℚ) * R a := C.sum_levels R
  have hAsum : ∑ t ∈ C.E, (A (C.jdx t) * (C.qq t : ℚ)) < n * ∑ b ∈ range k, A b := C.hglt A hA
  have hBsum := C.sum_levels_sq B hB
  have hDsum : ∑ t ∈ C.E, (if C.r t ^ 2 = 1 then D else 0) ≤ 2 * m * D := by
    rw [← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right C.card_sq_one hD

  set SR := ∑ a ∈ range k, R a with hSR
  set SA := ∑ b ∈ range k, A b with hSA
  set SB := ∑ a ∈ range k, B a with hSB
  have eR : ∑ a ∈ range k, (m : ℚ) * R a = m * SR := by rw [hSR, Finset.mul_sum]
  have eB : ∑ a ∈ range k, (m : ℚ) * B a = m * SB := by rw [hSB, Finset.mul_sum]
  rw [eR] at hL
  rw [eB] at hBsum
  have hchain : (m : ℚ) * SR < n * SA + m * SB + 2 * m * D := by
    rw [← hL]; linarith [hsum, hAsum, hBsum, hDsum]

  have hK : (0 : ℚ) < (k : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast C.hk
    linarith
  have hM : (0 : ℚ) < (m : ℚ) := by exact_mod_cast C.hm
  have hdegQ : ((k : ℚ) - 1) * (n : ℚ) = (k : ℚ) * (m : ℚ) := by
    have hk3 := C.hk
    have hc : (((k - 1) * n : ℕ) : ℚ) = ((k * m : ℕ) : ℚ) := by rw [C.hdeg]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one] at hc
    exact hc
  have e1 : ((k : ℚ) - 1) * ((m : ℚ) * SR) < ((k : ℚ) - 1) * ((n : ℚ) * SA)
      + ((k : ℚ) - 1) * ((m : ℚ) * SB) + ((k : ℚ) - 1) * (2 * (m : ℚ) * D) := by
    nlinarith [hchain, hK]
  have e2 : ((k : ℚ) - 1) * ((n : ℚ) * SA) = (k : ℚ) * (m : ℚ) * SA := by
    rw [← mul_assoc, hdegQ]
  have e3 : (m : ℚ) * (2 * D * ((k : ℚ) - 1))
      ≤ (m : ℚ) * (((k : ℚ) - 1) * (SR - SB) - (k : ℚ) * SA) :=
    mul_le_mul_of_nonneg_left h2 hM.le
  rw [e2] at e1
  linarith [e1, e3]

end Cfg

end JSP773.EqBA1
end
end

/- JSP773.Cert.EqBAM1Data -/
section
namespace JSP773.EqBA1.Tab

set_option maxRecDepth 32768 in
def chkOne (W A B R : List Nat) (D a b q : Nat) : Bool :=
  decide (R.getD a 0 * (q * W.getD b 0) ^ 2 ≤
    (A.getD b 0 * q + (if W.getD a 0 = q * W.getD b 0 then D else 0)) * (q * W.getD b 0) ^ 2
      + B.getD a 0 * W.getD a 0 ^ 2)

set_option maxRecDepth 32768 in
def chkAll (W A B R : List Nat) (D : Nat) : Bool :=
  (List.range W.length).all fun a =>
    (List.range W.length).all fun b =>
      (List.range 10).all fun q => chkOne W A B R D a b (q + 1)

set_option maxRecDepth 32768 in
def chkTail (A R : List Nat) : Bool :=
  (List.range R.length).all fun a =>
    (List.range A.length).all fun b => decide (R.getD a 0 ≤ 11 * A.getD b 0)

set_option maxRecDepth 32768 in
def W4 : List Nat := [1,3,3,1]
set_option maxRecDepth 32768 in
def A4 : List Nat := [1,2,2,1]
set_option maxRecDepth 32768 in
def B4 : List Nat := [0,1,1,0]
set_option maxRecDepth 32768 in
def R4 : List Nat := [2,4,4,2]
set_option maxRecDepth 32768 in
def D4 : Nat := 1
set_option maxRecDepth 32768 in
def W5 : List Nat := [1,4,6,4,1]
set_option maxRecDepth 32768 in
def A5 : List Nat := [27,54,86,54,27]
set_option maxRecDepth 32768 in
def B5 : List Nat := [0,9,32,9,0]
set_option maxRecDepth 32768 in
def R5 : List Nat := [54,90,126,90,54]
set_option maxRecDepth 32768 in
def D5 : Nat := 27
set_option maxRecDepth 32768 in
def W6 : List Nat := [1,5,10,10,5,1]
set_option maxRecDepth 32768 in
def A6 : List Nat := [1,2,4,4,2,1]
set_option maxRecDepth 32768 in
def B6 : List Nat := [0,1,1,1,1,0]
set_option maxRecDepth 32768 in
def R6 : List Nat := [2,4,6,6,4,2]
set_option maxRecDepth 32768 in
def D6 : Nat := 1
set_option maxRecDepth 32768 in
def W7 : List Nat := [1,6,15,20,15,6,1]
set_option maxRecDepth 32768 in
def A7 : List Nat := [1,2,4,6,4,2,1]
set_option maxRecDepth 32768 in
def B7 : List Nat := [0,1,2,3,2,1,0]
set_option maxRecDepth 32768 in
def R7 : List Nat := [2,4,7,9,7,4,2]
set_option maxRecDepth 32768 in
def D7 : Nat := 1
set_option maxRecDepth 32768 in
def W8 : List Nat := [1,7,21,35,35,21,7,1]
set_option maxRecDepth 32768 in
def A8 : List Nat := [1,2,4,5,5,4,2,1]
set_option maxRecDepth 32768 in
def B8 : List Nat := [0,1,1,2,2,1,1,0]
set_option maxRecDepth 32768 in
def R8 : List Nat := [2,4,5,8,8,5,4,2]
set_option maxRecDepth 32768 in
def D8 : Nat := 1
set_option maxRecDepth 32768 in
def W9 : List Nat := [1,8,28,56,70,56,28,8,1]
set_option maxRecDepth 32768 in
def A9 : List Nat := [1,2,3,5,7,5,3,2,1]
set_option maxRecDepth 32768 in
def B9 : List Nat := [0,1,1,1,4,1,1,1,0]
set_option maxRecDepth 32768 in
def R9 : List Nat := [2,3,5,7,11,7,5,3,2]
set_option maxRecDepth 32768 in
def D9 : Nat := 1
set_option maxRecDepth 32768 in
def W10 : List Nat := [1,9,36,84,126,126,84,36,9,1]
set_option maxRecDepth 32768 in
def A10 : List Nat := [1,2,3,5,6,6,5,3,2,1]
set_option maxRecDepth 32768 in
def B10 : List Nat := [0,1,1,1,2,2,1,1,1,0]
set_option maxRecDepth 32768 in
def R10 : List Nat := [2,3,5,6,9,9,6,5,3,2]
set_option maxRecDepth 32768 in
def D10 : Nat := 1
set_option maxRecDepth 32768 in
def W11 : List Nat := [1,10,45,120,210,252,210,120,45,10,1]
set_option maxRecDepth 32768 in
def A11 : List Nat := [1,2,3,5,7,9,7,5,3,2,1]
set_option maxRecDepth 32768 in
def B11 : List Nat := [0,1,1,1,2,3,2,1,1,1,0]
set_option maxRecDepth 32768 in
def R11 : List Nat := [2,3,5,7,10,11,10,7,5,3,2]
set_option maxRecDepth 32768 in
def D11 : Nat := 1
set_option maxRecDepth 32768 in
def W12 : List Nat := [1,11,55,165,330,462,462,330,165,55,11,1]
set_option maxRecDepth 32768 in
def A12 : List Nat := [1,1,2,4,6,7,7,6,4,2,1,1]
set_option maxRecDepth 32768 in
def B12 : List Nat := [0,0,1,1,1,3,3,1,1,1,0,0]
set_option maxRecDepth 32768 in
def R12 : List Nat := [1,1,4,6,7,11,11,7,6,4,1,1]
set_option maxRecDepth 32768 in
def D12 : Nat := 1

set_option maxRecDepth 32768 in
theorem chk4 : chkAll W4 A4 B4 R4 D4 = true := by decide +kernel
set_option maxRecDepth 32768 in
theorem tail4 : chkTail A4 R4 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem chk5 : chkAll W5 A5 B5 R5 D5 = true := by decide +kernel
set_option maxRecDepth 32768 in
theorem tail5 : chkTail A5 R5 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem chk6 : chkAll W6 A6 B6 R6 D6 = true := by decide +kernel
set_option maxRecDepth 32768 in
theorem tail6 : chkTail A6 R6 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem chk7 : chkAll W7 A7 B7 R7 D7 = true := by decide +kernel
set_option maxRecDepth 32768 in
theorem tail7 : chkTail A7 R7 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem chk8 : chkAll W8 A8 B8 R8 D8 = true := by decide +kernel
set_option maxRecDepth 32768 in
theorem tail8 : chkTail A8 R8 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem chk9 : chkAll W9 A9 B9 R9 D9 = true := by decide +kernel
set_option maxRecDepth 32768 in
theorem tail9 : chkTail A9 R9 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem chk10 : chkAll W10 A10 B10 R10 D10 = true := by decide +kernel
set_option maxRecDepth 32768 in
theorem tail10 : chkTail A10 R10 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem chk11 : chkAll W11 A11 B11 R11 D11 = true := by decide +kernel
set_option maxRecDepth 32768 in
theorem tail11 : chkTail A11 R11 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem chk12 : chkAll W12 A12 B12 R12 D12 = true := by decide +kernel
set_option maxRecDepth 32768 in
theorem tail12 : chkTail A12 R12 = true := by decide +kernel

end JSP773.EqBA1.Tab
end

/- EqBAM1Tab -/
section
noncomputable section

namespace JSP773.EqBA1

open Finset

namespace Cfg

variable {ι : Type*}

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

private lemma sum_range_getD_rat (l : List ℕ) :
    ∑ a ∈ range l.length, ((l.getD a 0 : ℕ) : ℚ) = ((l.sum : ℕ) : ℚ) := by
  rw [← sum_range_getD l]
  exact (Nat.cast_sum _ _).symm

private lemma one_of_chk {k : ℕ} {W A B R : List ℕ} {D : ℕ}
    (hWlen : W.length = k)
    (hW : ∀ a < k, W.getD a 0 = (k - 1).choose a)
    (hchk : Tab.chkAll W A B R D = true) (htail : Tab.chkTail A R = true)
    (hAlen : A.length = k) (hRlen : R.length = k) :
    ∀ a < k, ∀ b < k, ∀ q : ℕ, 1 ≤ q →
      ((R.getD a 0 : ℕ) : ℚ) ≤ ((A.getD b 0 : ℕ) : ℚ) * q
        + ((B.getD a 0 : ℕ) : ℚ) * (wt k a / (q * wt k b)) ^ 2
        + (if (k - 1).choose a = q * (k - 1).choose b then (D : ℚ) else 0) := by
  intro a ha b hb q hq
  have hWa : wt k a = ((W.getD a 0 : ℕ) : ℚ) := by rw [wt, hW a ha]
  have hWb : wt k b = ((W.getD b 0 : ℕ) : ℚ) := by rw [wt, hW b hb]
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

private lemma false_of_table {k m n : ℕ} (C : Cfg ι k m n)
    (W A B R : List ℕ) (D : ℕ)
    (hWlen : W.length = k) (hAlen : A.length = k) (hBlen : B.length = k) (hRlen : R.length = k)
    (hW : ∀ a < k, W.getD a 0 = (k - 1).choose a)
    (hApos : ∀ b < k, 0 < A.getD b 0)
    (hchk : Tab.chkAll W A B R D = true) (htail : Tab.chkTail A R = true)
    (h2 : 2 * (D : ℚ) * ((k : ℚ) - 1)
      ≤ ((k : ℚ) - 1) * (((R.sum : ℕ) : ℚ) - ((B.sum : ℕ) : ℚ)) - (k : ℚ) * ((A.sum : ℕ) : ℚ)) :
    False := by
  refine C.false_of_weights (fun b => ((A.getD b 0 : ℕ) : ℚ)) (fun a => ((B.getD a 0 : ℕ) : ℚ))
    (fun a => ((R.getD a 0 : ℕ) : ℚ)) (D : ℚ) ?_ (fun a _ => by positivity) (by positivity)
    (one_of_chk hWlen hW hchk htail hAlen hRlen) ?_
  · intro b hb; exact_mod_cast hApos b hb
  · have eR : ∑ a ∈ range k, ((R.getD a 0 : ℕ) : ℚ) = ((R.sum : ℕ) : ℚ) := by
      rw [← hRlen]; exact sum_range_getD_rat R
    have eB : ∑ a ∈ range k, ((B.getD a 0 : ℕ) : ℚ) = ((B.sum : ℕ) : ℚ) := by
      rw [← hBlen]; exact sum_range_getD_rat B
    have eA : ∑ b ∈ range k, ((A.getD b 0 : ℕ) : ℚ) = ((A.sum : ℕ) : ℚ) := by
      rw [← hAlen]; exact sum_range_getD_rat A
    rw [eR, eB, eA]
    exact h2

theorem false_table {k m n : ℕ} (C : Cfg ι k m n) (hk4 : 4 ≤ k) (hk12 : k ≤ 12) : False := by
  interval_cases k
  · exact false_of_table C Tab.W4 Tab.A4 Tab.B4 Tab.R4 Tab.D4 rfl rfl rfl rfl (by decide)
      (by decide) Tab.chk4 Tab.tail4 (by norm_num [Tab.R4, Tab.B4, Tab.A4, Tab.D4])
  · exact false_of_table C Tab.W5 Tab.A5 Tab.B5 Tab.R5 Tab.D5 rfl rfl rfl rfl (by decide)
      (by decide) Tab.chk5 Tab.tail5 (by norm_num [Tab.R5, Tab.B5, Tab.A5, Tab.D5])
  · exact false_of_table C Tab.W6 Tab.A6 Tab.B6 Tab.R6 Tab.D6 rfl rfl rfl rfl (by decide)
      (by decide) Tab.chk6 Tab.tail6 (by norm_num [Tab.R6, Tab.B6, Tab.A6, Tab.D6])
  · exact false_of_table C Tab.W7 Tab.A7 Tab.B7 Tab.R7 Tab.D7 rfl rfl rfl rfl (by decide)
      (by decide) Tab.chk7 Tab.tail7 (by norm_num [Tab.R7, Tab.B7, Tab.A7, Tab.D7])
  · exact false_of_table C Tab.W8 Tab.A8 Tab.B8 Tab.R8 Tab.D8 rfl rfl rfl rfl (by decide)
      (by decide) Tab.chk8 Tab.tail8 (by norm_num [Tab.R8, Tab.B8, Tab.A8, Tab.D8])
  · exact false_of_table C Tab.W9 Tab.A9 Tab.B9 Tab.R9 Tab.D9 rfl rfl rfl rfl (by decide)
      (by decide) Tab.chk9 Tab.tail9 (by norm_num [Tab.R9, Tab.B9, Tab.A9, Tab.D9])
  · exact false_of_table C Tab.W10 Tab.A10 Tab.B10 Tab.R10 Tab.D10 rfl rfl rfl rfl (by decide)
      (by decide) Tab.chk10 Tab.tail10 (by norm_num [Tab.R10, Tab.B10, Tab.A10, Tab.D10])
  · exact false_of_table C Tab.W11 Tab.A11 Tab.B11 Tab.R11 Tab.D11 rfl rfl rfl rfl (by decide)
      (by decide) Tab.chk11 Tab.tail11 (by norm_num [Tab.R11, Tab.B11, Tab.A11, Tab.D11])
  · exact false_of_table C Tab.W12 Tab.A12 Tab.B12 Tab.R12 Tab.D12 rfl rfl rfl rfl (by decide)
      (by decide) Tab.chk12 Tab.tail12 (by norm_num [Tab.R12, Tab.B12, Tab.A12, Tab.D12])

end Cfg

end JSP773.EqBA1
end
end

/- EqBAM1Uni -/
section
noncomputable section

namespace JSP773.EqBA1

open Finset

namespace Cfg

private def Wq (k d : ℕ) : ℚ := (((k - 1).choose d : ℕ) : ℚ)

private def dst (k a : ℕ) : ℕ := min a (k - 1 - a)

private def bk (k a : ℕ) : ℕ := min (dst k a) 4

private def Aval : ℕ → ℚ := fun e =>
  if e = 0 then 1 else if e = 1 then 2 else if e = 2 then 13 / 4 else if e = 3 then 9 / 2
  else 23 / 4

private def Rval : ℕ → ℚ := fun e =>
  if e = 0 then 2 else if e = 1 then 13 / 4 else if e = 2 then 9 / 2 else 23 / 4

private def Bval (k : ℕ) : ℕ → ℚ := fun e =>
  if e = 0 then 0 else if e ≤ 3 then 1 / 4 else 20 / ((k : ℚ) - 4) ^ 2

private lemma Aval_pos (e : ℕ) : 0 < Aval e := by
  rw [Aval]; split_ifs <;> norm_num

private lemma Aval_ge_one (e : ℕ) : 1 ≤ Aval e := by
  rw [Aval]; split_ifs <;> norm_num

private lemma Bval_nonneg {k : ℕ} (hk : 13 ≤ k) (e : ℕ) : 0 ≤ Bval k e := by
  have h4 : (0 : ℚ) < (k : ℚ) - 4 := by
    have : (13 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith
  rw [Bval]; split_ifs <;> [norm_num; norm_num; positivity]

private lemma Rval_le_max (e : ℕ) : Rval e ≤ 23 / 4 := by
  rw [Rval]; split_ifs <;> norm_num

private lemma Rval_le_Aval {e e' : ℕ} (h : e < e') (h' : e' ≤ 4) : Rval e ≤ Aval e' := by
  interval_cases e' <;> interval_cases e <;> norm_num [Rval, Aval]

private lemma Rval_le_two_Aval {e : ℕ} (h : e ≤ 4) : Rval e ≤ 2 * Aval e := by
  interval_cases e <;> norm_num [Rval, Aval]

private lemma Rval_le_one {k e : ℕ} (h : e ≤ 3) : Rval e ≤ Aval e + Bval k e + 1 := by
  interval_cases e <;> norm_num [Rval, Aval, Bval]

private lemma Wq_pos {k d : ℕ} (hd : d < k) : 0 < Wq k d := by
  have h : 0 < (k - 1).choose d := Nat.choose_pos (by omega)
  rw [Wq]; exact_mod_cast h

private lemma Wq_zero (k : ℕ) : Wq k 0 = 1 := by
  rw [Wq, Nat.choose_zero_right]; norm_num

private lemma Wq_step {k d : ℕ} (hd : d + 1 ≤ k - 1) :
    ((d : ℚ) + 1) * Wq k (d + 1) = ((k : ℚ) - 1 - d) * Wq k d := by
  have h := Nat.choose_succ_right_eq (k - 1) d
  have hc : (((k - 1).choose (d + 1) * (d + 1) : ℕ) : ℚ)
      = (((k - 1).choose d * (k - 1 - d) : ℕ) : ℚ) := by rw [h]
  push_cast [Nat.cast_sub (show d ≤ k - 1 by omega), Nat.cast_sub (show 1 ≤ k by omega)] at hc
  rw [Wq, Wq]
  linarith [hc]

private lemma Wq_one {k : ℕ} (hk : 13 ≤ k) : Wq k 1 = (k : ℚ) - 1 := by
  have h := Wq_step (k := k) (d := 0) (by omega)
  rw [Wq_zero] at h
  push_cast at h
  linarith [h]

private lemma Wq_two {k : ℕ} (hk : 13 ≤ k) : 2 * Wq k 2 = ((k : ℚ) - 2) * Wq k 1 := by
  have h := Wq_step (k := k) (d := 1) (by omega)
  push_cast at h
  linarith [h]

private lemma Wq_three {k : ℕ} (hk : 13 ≤ k) : 3 * Wq k 3 = ((k : ℚ) - 3) * Wq k 2 := by
  have h := Wq_step (k := k) (d := 2) (by omega)
  push_cast at h
  linarith [h]

private lemma Wq_four {k : ℕ} (hk : 13 ≤ k) : 4 * Wq k 4 = ((k : ℚ) - 4) * Wq k 3 := by
  have h := Wq_step (k := k) (d := 3) (by omega)
  push_cast at h
  linarith [h]

private lemma choose_mono {N r s : ℕ} (hrs : r ≤ s) (hs : 2 * s ≤ N) :
    N.choose r ≤ N.choose s := by
  induction s with
  | zero => simp_all
  | succ s ih =>
      rcases Nat.lt_or_ge r (s + 1) with h | h
      · exact le_trans (ih (by omega) (by omega))
          (Nat.choose_le_succ_of_lt_half_left (by omega))
      · rw [show r = s + 1 by omega]

private lemma Wq_mono {k r s : ℕ} (hrs : r ≤ s) (hs : 2 * s ≤ k - 1) : Wq k r ≤ Wq k s := by
  have h := choose_mono (N := k - 1) hrs hs
  rw [Wq, Wq]; exact_mod_cast h

private lemma wt_eq_Wq {k a : ℕ} (ha : a < k) : wt k a = Wq k (dst k a) := by
  rw [wt, Wq, dst]
  rcases le_or_gt a (k - 1 - a) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega), Nat.choose_symm (by omega)]

private lemma dst_le_half {k a : ℕ} (ha : a < k) : 2 * dst k a ≤ k - 1 := by
  rw [dst]; omega

private lemma dst_lt {k a : ℕ} (ha : a < k) : dst k a < k := by rw [dst]; omega

private lemma Aval0 : Aval 0 = 1 := by norm_num [Aval]
private lemma Aval1 : Aval 1 = 2 := by norm_num [Aval]
private lemma Aval2 : Aval 2 = 13 / 4 := by norm_num [Aval]
private lemma Aval3 : Aval 3 = 9 / 2 := by norm_num [Aval]
private lemma Aval4 : Aval 4 = 23 / 4 := by norm_num [Aval]
private lemma Rval1 : Rval 1 = 13 / 4 := by norm_num [Rval]
private lemma Rval2 : Rval 2 = 9 / 2 := by norm_num [Rval]
private lemma Rval4 : Rval 4 = 23 / 4 := by norm_num [Rval]
private lemma Bval_mid {k e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 3) : Bval k e = 1 / 4 := by
  rw [Bval]; rw [if_neg (by omega), if_pos h2]
private lemma Bval_four {k : ℕ} : Bval k 4 = 20 / ((k : ℚ) - 4) ^ 2 := by
  rw [Bval]; norm_num

private lemma choose_eq_dst {k a : ℕ} (ha : a < k) :
    (k - 1).choose a = (k - 1).choose (dst k a) := by
  rw [dst]
  rcases le_or_gt a (k - 1 - a) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega), Nat.choose_symm (by omega)]

private lemma ratio_step {Rv Av Bv x y ρ : ℚ} {q : ℕ} (hq : 1 ≤ q)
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

private lemma base_10 {q : ℕ} (hq : 1 ≤ q) (hq5 : q ≤ 5) :
    (13 / 4 : ℚ) ≤ 1 * q + 1 / 4 * ((12 : ℚ) / q) ^ 2 := by
  interval_cases q <;> norm_num

private lemma base_20 {q : ℕ} (hq : 1 ≤ q) (hq5 : q ≤ 5) :
    (9 / 2 : ℚ) ≤ 1 * q + 1 / 4 * ((66 : ℚ) / q) ^ 2 := by
  interval_cases q <;> norm_num

private lemma base_21 {q : ℕ} (hq : 1 ≤ q) (hq5 : q ≤ 5) :
    (9 / 2 : ℚ) ≤ 2 * q + 1 / 4 * ((11 / 2 : ℚ) / q) ^ 2 := by
  interval_cases q <;> norm_num

private lemma base_30 {c : ℚ} (hc : 1 / 4 ≤ c) {q : ℕ} (hq : 1 ≤ q) (hq5 : q ≤ 5) :
    (23 / 4 : ℚ) ≤ 1 * q + c * ((220 : ℚ) / q) ^ 2 := by
  have hsq : ∀ r : ℕ, 1 ≤ r → r ≤ 5 → (0 : ℚ) ≤ ((220 : ℚ) / r) ^ 2 := by
    intro r _ _; positivity
  interval_cases q <;> nlinarith [hc]

private lemma base_31 {c : ℚ} (hc : 1 / 4 ≤ c) {q : ℕ} (hq : 1 ≤ q) (hq5 : q ≤ 5) :
    (23 / 4 : ℚ) ≤ 2 * q + c * ((55 / 3 : ℚ) / q) ^ 2 := by
  interval_cases q <;> nlinarith [hc]

private lemma base_32 {c : ℚ} (hc : 1 / 4 ≤ c) {q : ℕ} (hq : 1 ≤ q) (hq5 : q ≤ 5) :
    (23 / 4 : ℚ) ≤ 13 / 4 * q + c * ((10 / 3 : ℚ) / q) ^ 2 := by
  interval_cases q <;> nlinarith [hc]

private lemma base_43 {q : ℕ} (hq : 1 ≤ q) (hq5 : q ≤ 5) :
    (23 / 4 : ℚ) ≤ 9 / 2 * q + 5 / 4 * ((1 : ℚ) / q) ^ 2 := by
  interval_cases q <;> norm_num

private lemma deep_bound {k : ℕ} (hk : 13 ≤ k) {x y : ℚ} {q : ℕ} (hq : 1 ≤ q)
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

private lemma unif_one {k : ℕ} (hk : 13 ≤ k) :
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

private lemma sum_bucket {k : ℕ} (hk : 13 ≤ k) (v : ℕ → ℚ) :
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

private lemma unif_two {k : ℕ} (hk : 13 ≤ k) :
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

theorem false_uniform {ι : Type*} {k m n : ℕ} (C : Cfg ι k m n) (hk : 13 ≤ k) : False :=
  C.false_of_weights (fun b => Aval (bk k b)) (fun a => Bval k (bk k a))
    (fun a => Rval (bk k a)) 1 (fun b _ => Aval_pos _) (fun a _ => Bval_nonneg hk _)
    (by norm_num) (unif_one hk) (unif_two hk)

end Cfg

end JSP773.EqBA1
end
end

/- EqBAM1 -/
section
noncomputable section

namespace JSP773.EqBA1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

theorem strict_bound_equal {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {k : ℕ}
    (hk : 3 ≤ k)
    (hsym : ((Strict.marks f k \ Strict.marks g k) ∪ (Strict.marks g k \ Strict.marks f k)).card ≤ 1) :
    (k - 1) * g.natDegree < k * f.natDegree := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨C⟩ := cfg_of hf hg hk hsym hcon
  rcases eq_or_lt_of_le hk with h3 | h4
  · subst h3
    exact Cfg.false_three C
  · rcases le_or_gt k 12 with h12 | h13
    · exact Cfg.false_table C (by omega) h12
    · exact Cfg.false_uniform C (by omega)

end JSP773.EqBA1

namespace JSP773.EqB

open OAI.NumberTheory.Vojta.Unbounded.Four Polynomial

open scoped Classical

theorem onePole_strict_degree_bound_equal {k : ℕ} (hk : 3 ≤ k) (D : OnePoleData k k) :
    (k - 1) * D.G.natDegree < k * D.F.natDegree := by
  have hF := D.degF_pos
  have hG : 1 ≤ D.G.natDegree := hF.trans D.deg_le
  have h := EqBA1.strict_bound_equal (f := -(D.F + C 1)) (g := -(D.G + C 1))
    (by rwa [natDegree_neg_add_one]) (by rwa [natDegree_neg_add_one]) hk D.symm_card
  rwa [natDegree_neg_add_one, natDegree_neg_add_one] at h

end JSP773.EqB
end
end

/- EqBATrace -/
section
noncomputable section

namespace JSP773.EqB

open Polynomial

namespace LTr

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜]

def pencil (F : 𝕜[X]) (m : ℕ) (x : 𝕜) : 𝕜[X] := F + C x * X ^ m

def fib (F : 𝕜[X]) (m : ℕ) (x : 𝕜) : Multiset 𝕜 := (pencil F m x).roots

def tr (F : 𝕜[X]) (m : ℕ) (c : 𝕜[X]) (x : 𝕜) : 𝕜 := ((fib F m x).map fun t => c.eval t).sum

def ltr (F : 𝕜[X]) (m : ℕ) (c : 𝕜[X]) (j : ℕ) (x : 𝕜) : 𝕜 :=
  ((fib F m x).map fun t => c.eval t / t ^ j).sum

def psum (F : 𝕜[X]) (m : ℕ) (e : ℤ) (x : 𝕜) : 𝕜 := ((fib F m x).map fun t => t ^ e).sum

def ram (F : 𝕜[X]) (m : ℕ) : 𝕜[X] := X * derivative F - C (m : 𝕜) * F

section Basic

variable {F : 𝕜[X]} {m : ℕ}

lemma eval_pencil (x t : 𝕜) : (pencil F m x).eval t = F.eval t + x * t ^ m := by
  simp [pencil]

lemma pencil_coeff_zero (hm : 1 ≤ m) (x : 𝕜) : (pencil F m x).coeff 0 = F.coeff 0 := by
  simp [pencil, coeff_X_pow, show (0 : ℕ) ≠ m by omega]

lemma pencil_coeff_two (hm : 1 ≤ m) (x : 𝕜) : (pencil F m x).coeff (2 * m) = F.coeff (2 * m) := by
  simp [pencil, coeff_X_pow, show 2 * m ≠ m by omega]

lemma F_ne_zero (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) : F ≠ 0 := by
  rintro rfl; simp at hF; omega

lemma lc_ne_zero (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) : F.leadingCoeff ≠ 0 :=
  leadingCoeff_ne_zero.mpr (F_ne_zero hm hF)

lemma pencil_natDegree (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (x : 𝕜) :
    (pencil F m x).natDegree = 2 * m := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · refine (natDegree_add_le _ _).trans (max_le (le_of_eq hF) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp; omega)
  · rw [pencil_coeff_two hm, ← hF, coeff_natDegree]
    exact lc_ne_zero hm hF

lemma pencil_ne_zero (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (x : 𝕜) : pencil F m x ≠ 0 := by
  intro h
  have := pencil_natDegree hm hF x
  rw [h, natDegree_zero] at this
  omega

lemma pencil_leadingCoeff (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (x : 𝕜) :
    (pencil F m x).leadingCoeff = F.leadingCoeff := by
  rw [leadingCoeff, pencil_natDegree hm hF, pencil_coeff_two hm, ← hF, coeff_natDegree]

lemma fib_card (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (x : 𝕜) :
    Multiset.card (fib F m x) = 2 * m := by
  rw [fib, IsAlgClosed.card_roots_eq_natDegree, pencil_natDegree hm hF]

lemma fib_factor (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (x : 𝕜) :
    C F.leadingCoeff * Fibre.prodX (fib F m x) = pencil F m x := by
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := pencil F m x)
    (by rw [← fib]; rw [fib_card hm hF, pencil_natDegree hm hF])
  rwa [pencil_leadingCoeff hm hF] at h

lemma eval_eq_zero_of_mem {x t : 𝕜} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (ht : t ∈ fib F m x) : F.eval t + x * t ^ m = 0 := by
  have := (mem_roots (pencil_ne_zero hm hF x)).mp ht
  rwa [IsRoot, eval_pencil] at this

lemma ne_zero_of_mem_fib {x t : 𝕜} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0)
    (ht : t ∈ fib F m x) : t ≠ 0 := by
  rintro rfl
  have := eval_eq_zero_of_mem hm hF ht
  rw [zero_pow (by omega), mul_zero, add_zero] at this
  exact h0 this

lemma ram_pencil (hm : 1 ≤ m) (x : 𝕜) :
    X * derivative (pencil F m x) - C (m : 𝕜) * pencil F m x = ram F m := by
  have hx : X * derivative (C x * X ^ m) = C (m : 𝕜) * (C x * X ^ m) := by
    rw [derivative_C_mul, derivative_X_pow]
    rw [show (X : 𝕜[X]) * (C x * (C (m : 𝕜) * X ^ (m - 1))) =
      C (m : 𝕜) * (C x * (X ^ (m - 1) * X)) by ring, ← pow_succ,
      Nat.sub_add_cancel hm]
  rw [ram, pencil, derivative_add, mul_add, mul_add, hx]
  ring

end Basic

section Linear

variable {F : 𝕜[X]} {m : ℕ}

lemma tr_add (c₁ c₂ : 𝕜[X]) (x : 𝕜) :
    tr F m (c₁ + c₂) x = tr F m c₁ x + tr F m c₂ x := by
  simp [tr, Multiset.sum_map_add]

lemma tr_sub (c₁ c₂ : 𝕜[X]) (x : 𝕜) :
    tr F m (c₁ - c₂) x = tr F m c₁ x - tr F m c₂ x := by
  simp [tr, Multiset.sum_map_sub]

lemma tr_C_mul (γ : 𝕜) (c : 𝕜[X]) (x : 𝕜) : tr F m (C γ * c) x = γ * tr F m c x := by
  unfold tr
  simp only [eval_mul, eval_C]
  exact Multiset.sum_map_mul_left

lemma ltr_zero (c : 𝕜[X]) (x : 𝕜) : ltr F m c 0 x = tr F m c x := by
  simp [ltr, tr]

lemma tr_self (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (x : 𝕜) :
    tr F m F x = -x * tr F m (X ^ m) x := by
  unfold tr
  rw [← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun t ht => ?_)
  have h := eval_eq_zero_of_mem hm hF ht
  simp only [eval_pow, eval_X]
  linear_combination h

end Linear

theorem tr_sub_base {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    {c : 𝕜[X]} (hc : c.natDegree ≤ m) (x y : 𝕜) :
    tr F m c x - tr F m c y = -((m : 𝕜) * c.coeff m / F.leadingCoeff) * (x - y) := by
  set a := F.leadingCoeff with ha
  have ha0 : a ≠ 0 := lc_ne_zero hm hF

  have key : ∀ z : 𝕜, ∃ Q R : 𝕜[X],
      c * derivative (pencil F m z) = Q * pencil F m z + C a * R ∧
      R.natDegree ≤ 2 * m - 1 ∧ R.coeff (2 * m - 1) = tr F m c z ∧
      Q.natDegree ≤ m - 1 ∧ Q.coeff (m - 1) = 2 * (m : 𝕜) * c.coeff m := by
    intro z
    obtain ⟨Q, R, hQR, hRv, hRc⟩ := Fibre.residue c (fib F m z)
    rw [fib_card hm hF] at hRv hRc
    have hfac := fib_factor hm hF z
    have hder : derivative (pencil F m z) = C a * derivative (Fibre.prodX (fib F m z)) := by
      rw [← hfac, derivative_C_mul]
    have hE : c * derivative (pencil F m z) = Q * pencil F m z + C a * R := by
      rw [hder]; linear_combination (C a) * hQR + Q * hfac
    have hRd : R.natDegree ≤ 2 * m - 1 :=
      natDegree_le_iff_coeff_eq_zero.mpr fun N hN => hRv N (by omega)
    have hPd := pencil_natDegree hm hF z
    have hPne := pencil_ne_zero hm hF z

    have hQd : Q.natDegree ≤ m - 1 := by
      rcases eq_or_ne Q 0 with rfl | hQ
      · simp
      have h1 : (Q * pencil F m z).natDegree ≤ 3 * m - 1 := by
        have he : Q * pencil F m z = c * derivative (pencil F m z) - C a * R := by
          rw [hE]; ring
        rw [he]
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · refine natDegree_mul_le.trans ?_
          have := natDegree_derivative_le (pencil F m z)
          omega
        · exact (natDegree_C_mul_le _ _).trans (by omega)
      rw [natDegree_mul hQ hPne, hPd] at h1
      omega

    have hQc : Q.coeff (m - 1) = 2 * (m : 𝕜) * c.coeff m := by
      have hdd : (derivative (pencil F m z)).natDegree ≤ 2 * m - 1 := by
        have := natDegree_derivative_le (pencil F m z); omega
      have h3 : (c * derivative (pencil F m z)).coeff (m + (2 * m - 1))
          = c.coeff m * (derivative (pencil F m z)).coeff (2 * m - 1) :=
        coeff_mul_add_eq_of_natDegree_le hc hdd
      have h4 : (Q * pencil F m z).coeff ((m - 1) + 2 * m)
          = Q.coeff (m - 1) * (pencil F m z).coeff (2 * m) :=
        coeff_mul_add_eq_of_natDegree_le hQd (le_of_eq hPd)
      have h5 : (C a * R).coeff (m + (2 * m - 1)) = 0 := by
        rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      have hderc : (derivative (pencil F m z)).coeff (2 * m - 1)
          = 2 * (m : 𝕜) * (pencil F m z).coeff (2 * m) := by
        rw [coeff_derivative, show 2 * m - 1 + 1 = 2 * m by omega,
          show ((2 * m - 1 : ℕ) : 𝕜) = 2 * (m : 𝕜) - 1 by
            rw [Nat.cast_sub (by omega)]; push_cast; ring]
        ring
      have hcf : (pencil F m z).coeff (2 * m) = a := by
        rw [pencil_coeff_two hm, ha, leadingCoeff, hF]
      have hEc := congrArg (fun p : 𝕜[X] => p.coeff (m + (2 * m - 1))) hE
      simp only [coeff_add] at hEc
      rw [h3, h5, show m + (2 * m - 1) = (m - 1) + 2 * m by omega, h4, hderc, hcf] at hEc
      refine mul_right_cancel₀ ha0 ?_
      linear_combination -hEc
    exact ⟨Q, R, hE, hRd, by rw [hRc]; rfl, hQd, hQc⟩
  obtain ⟨Q₁, R₁, hE₁, hRd₁, hRc₁, hQd₁, hQc₁⟩ := key x
  obtain ⟨Q₂, R₂, hE₂, hRd₂, hRc₂, hQd₂, hQc₂⟩ := key y
  set D : 𝕜[X] := C ((x - y) * (m : 𝕜)) * X ^ (m - 1) with hD
  set S : 𝕜[X] := C (x - y) * X ^ m with hS
  have hDd : D.natDegree ≤ m - 1 := (natDegree_C_mul_le _ _).trans (by simp)
  have hSd : S.natDegree ≤ m := (natDegree_C_mul_le _ _).trans (by simp)
  have hp : pencil F m x = pencil F m y + S := by
    simp only [pencil, hS, C_sub]
    ring
  have hd : derivative (pencil F m x) = derivative (pencil F m y) + D := by
    simp only [pencil, hD, derivative_add, derivative_C_mul, derivative_X_pow, C_mul, C_sub]
    ring
  have hcomb : (Q₁ - Q₂) * pencil F m x = c * D - Q₂ * S - C a * (R₁ - R₂) := by
    linear_combination hE₂ - hE₁ - Q₂ * hp + c * hd

  have hQeq : Q₁ = Q₂ := by
    by_contra hne
    have hne' : Q₁ - Q₂ ≠ 0 := sub_ne_zero.mpr hne
    have h1 : ((Q₁ - Q₂) * pencil F m x).natDegree ≤ 2 * m - 1 := by
      rw [hcomb]
      refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
      · exact natDegree_mul_le.trans (by omega)
      · exact natDegree_mul_le.trans (by omega)
      · exact (natDegree_C_mul_le _ _).trans (by
          refine (natDegree_sub_le _ _).trans ?_
          omega)
    rw [natDegree_mul hne' (pencil_ne_zero hm hF x), pencil_natDegree hm hF] at h1
    omega
  subst hQeq

  have hfin : C a * (R₁ - R₂) = c * D - Q₁ * S := by
    rw [sub_self, zero_mul] at hcomb
    linear_combination hcomb
  have hc1 : (c * D).coeff (2 * m - 1) = c.coeff m * D.coeff (m - 1) := by
    rw [show 2 * m - 1 = m + (m - 1) by omega]
    exact coeff_mul_add_eq_of_natDegree_le hc hDd
  have hc2 : (Q₁ * S).coeff (2 * m - 1) = Q₁.coeff (m - 1) * S.coeff m := by
    rw [show 2 * m - 1 = (m - 1) + m by omega]
    exact coeff_mul_add_eq_of_natDegree_le hQd₁ hSd
  have hDc : D.coeff (m - 1) = (x - y) * (m : 𝕜) := by
    rw [hD, coeff_C_mul, coeff_X_pow_self, mul_one]
  have hSc : S.coeff m = x - y := by
    rw [hS, coeff_C_mul, coeff_X_pow_self, mul_one]
  have hco := congrArg (fun p : 𝕜[X] => p.coeff (2 * m - 1)) hfin
  simp only [coeff_C_mul, coeff_sub] at hco
  rw [hc1, hc2, hDc, hSc, hQc₁, hRc₁, hRc₂] at hco
  refine mul_left_cancel₀ ha0 ?_
  field_simp
  linear_combination hco

section Mirror

variable {F : 𝕜[X]} {m : ℕ}

private lemma reflect_prodX (s : Multiset 𝕜) (hs : (0 : 𝕜) ∉ s) :
    ∃ κ : 𝕜, κ ≠ 0 ∧
      reflect (Multiset.card s) (Fibre.prodX s) = C κ * Fibre.prodX (s.map (·⁻¹)) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp [Fibre.prodX]⟩
  | cons t s ih =>
    have ht : t ≠ 0 := fun h => hs (h ▸ Multiset.mem_cons_self t s)
    have hs' : (0 : 𝕜) ∉ s := fun h => hs (Multiset.mem_cons_of_mem h)
    obtain ⟨κ, hκ, hrec⟩ := ih hs'
    have hCt : reflect 1 (C t : 𝕜[X]) = C t * X := by
      simp
    have h1 : reflect 1 ((X : 𝕜[X]) - C t) = C (-t) * (X - C t⁻¹) := by
      have h2 : C (-t) * C t⁻¹ = (-1 : 𝕜[X]) := by
        rw [← C_mul, show -t * t⁻¹ = -1 by field_simp]
        simp
      rw [reflect_sub, reflect_one_X, hCt, mul_sub, h2, map_neg]
      ring
    have hcard : Multiset.card (t ::ₘ s) = 1 + Multiset.card s := by
      rw [Multiset.card_cons]; omega
    refine ⟨-t * κ, mul_ne_zero (neg_ne_zero.mpr ht) hκ, ?_⟩
    rw [Fibre.prodX_cons, hcard,
      reflect_mul _ _ (natDegree_X_sub_C_le t) (le_of_eq (Fibre.prodX_natDegree s)), hrec, h1,
      Multiset.map_cons, Fibre.prodX_cons, C_mul, map_neg]
    ring

theorem roots_reflect {p : 𝕜[X]} {N : ℕ} (hN : p.natDegree = N) (h0 : p.coeff 0 ≠ 0) :
    (reflect N p).roots = p.roots.map (·⁻¹) := by
  have hp : p ≠ 0 := fun h => h0 (by rw [h, coeff_zero])
  have hcard : Multiset.card p.roots = N := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hN]
  have hfac : C p.leadingCoeff * Fibre.prodX p.roots = p :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C (by rw [hcard, hN])
  have hmem : (0 : 𝕜) ∉ p.roots := by
    intro h
    exact h0 (by rw [coeff_zero_eq_eval_zero]; exact isRoot_of_mem_roots h)
  obtain ⟨κ, hκ, hrefl⟩ := reflect_prodX p.roots hmem
  rw [hcard] at hrefl
  have hR : reflect N p = C (p.leadingCoeff * κ) * Fibre.prodX (p.roots.map (·⁻¹)) := by
    conv_lhs => rw [← hfac]
    rw [reflect_C_mul, hrefl, C_mul, mul_assoc]
  rw [hR, roots_C_mul _ (mul_ne_zero (leadingCoeff_ne_zero.mpr hp) hκ)]
  simpa [Fibre.prodX] using roots_multiset_prod_X_sub_C (p.roots.map (·⁻¹))

lemma reflect_pencil (hm : 1 ≤ m) (x : 𝕜) :
    reflect (2 * m) (pencil F m x) = pencil (reflect (2 * m) F) m x := by
  have h : reflect (2 * m) (C x * X ^ m : 𝕜[X]) = C x * X ^ m := by
    rw [reflect_C_mul_X_pow, revAt_le (by omega), show 2 * m - m = m by omega]
  rw [pencil, pencil, reflect_add, h]

lemma coeff_reflect_le {i : ℕ} (hi : i ≤ 2 * m) :
    (reflect (2 * m) F).coeff i = F.coeff (2 * m - i) := by
  rw [coeff_reflect, revAt_le hi]

lemma reflect_natDegree (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0) :
    (reflect (2 * m) F).natDegree = 2 * m := by
  refine le_antisymm (natDegree_reflect_le.trans (by rw [hF]; simp)) (le_natDegree_of_ne_zero ?_)
  rw [coeff_reflect_le (le_refl _), Nat.sub_self, coeff_zero_eq_eval_zero]
  exact h0

lemma reflect_leadingCoeff (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0) :
    (reflect (2 * m) F).leadingCoeff = F.eval 0 := by
  rw [leadingCoeff, reflect_natDegree hm hF h0, coeff_reflect_le (le_refl _), Nat.sub_self,
    coeff_zero_eq_eval_zero]

lemma reflect_eval_zero (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) :
    (reflect (2 * m) F).eval 0 = F.leadingCoeff := by
  rw [← coeff_zero_eq_eval_zero, coeff_reflect_le (Nat.zero_le _), Nat.sub_zero, leadingCoeff, hF]

lemma reflect_eval_zero_ne (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) :
    (reflect (2 * m) F).eval 0 ≠ 0 := by
  rw [reflect_eval_zero hm hF]; exact lc_ne_zero hm hF

lemma fib_reflect (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0) (x : 𝕜) :
    fib (reflect (2 * m) F) m x = (fib F m x).map (·⁻¹) := by
  rw [fib, ← reflect_pencil hm, fib]
  exact roots_reflect (pencil_natDegree hm hF x)
    (by rw [pencil_coeff_zero hm, coeff_zero_eq_eval_zero]; exact h0)

lemma eval_reflect {c : 𝕜[X]} {j : ℕ} (hc : c.natDegree ≤ j) {t : 𝕜} (ht : t ≠ 0) :
    (reflect j c).eval t⁻¹ = c.eval t / t ^ j := by
  letI := invertibleOfNonzero ht
  have h := eval₂_reflect_mul_pow (RingHom.id 𝕜) t j c hc
  rw [invOf_eq_inv, eval₂_id, eval₂_id] at h
  rw [eq_div_iff (pow_ne_zero j ht), h]

theorem ltr_eq_tr_reflect (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0)
    {c : 𝕜[X]} {j : ℕ} (hc : c.natDegree ≤ j) (x : 𝕜) :
    ltr F m c j x = tr (reflect (2 * m) F) m (reflect j c) x := by
  rw [tr, fib_reflect hm hF h0, Multiset.map_map, ltr]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun t ht => ?_)
  simp only [Function.comp_apply]
  exact (eval_reflect hc (ne_zero_of_mem_fib hm hF h0 ht)).symm

end Mirror

section Recursion

variable {F : 𝕜[X]} {m : ℕ}

lemma tr_const_of_lt (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) {c : 𝕜[X]} (hc : c.natDegree < m)
    (x y : 𝕜) : tr F m c x = tr F m c y := by
  have h := tr_sub_base hm hF (le_of_lt hc) x y
  rw [coeff_eq_zero_of_natDegree_lt hc, mul_zero, zero_div, neg_zero, zero_mul] at h
  exact sub_eq_zero.mp h

lemma ltr_const_of_lt (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0) {c : 𝕜[X]}
    {j : ℕ} (hcj : c.natDegree ≤ j) (hj : j < m) (x y : 𝕜) :
    ltr F m c j x = ltr F m c j y := by
  rw [ltr_eq_tr_reflect hm hF h0 hcj, ltr_eq_tr_reflect hm hF h0 hcj]
  exact tr_const_of_lt hm (reflect_natDegree hm hF h0)
    (lt_of_le_of_lt (natDegree_reflect_le.trans (max_le (le_refl j) hcj)) hj) x y

theorem tr_affine_of_lt (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0)
    {c : 𝕜[X]} (hc : c.natDegree < 2 * m) :
    ∃ u v : 𝕜, ∀ x, tr F m c x = u + v * x := by
  have ha0 : F.leadingCoeff ≠ 0 := lc_ne_zero hm hF
  suffices H : ∀ n : ℕ, n < 2 * m → ∀ c : 𝕜[X], c.natDegree ≤ n →
      ∃ u v : 𝕜, ∀ x, tr F m c x = u + v * x from H c.natDegree hc c (le_refl _)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn c hcn
  rcases le_or_gt n m with hnm | hnm
  ·
    refine ⟨tr F m c 0, -((m : 𝕜) * c.coeff m / F.leadingCoeff), fun x => ?_⟩
    have h := tr_sub_base hm hF (hcn.trans hnm) x 0
    linear_combination h

  have hmono : (X ^ (2 * m - n) : 𝕜[X]).Monic := monic_X_pow _
  have hne1 : (X ^ (2 * m - n) : 𝕜[X]) ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_X_pow, natDegree_one] at this
    omega
  set s := 2 * m - n with hs
  set Flo := F %ₘ (X ^ s : 𝕜[X]) with hFlo
  set Fhi := F /ₘ (X ^ s : 𝕜[X]) with hFhi
  have hsplit : Flo + X ^ s * Fhi = F := modByMonic_add_div F (X ^ s)
  have hlod : Flo.natDegree < s := by
    have h := natDegree_modByMonic_lt F hmono hne1
    rwa [natDegree_X_pow] at h
  have hhid : Fhi.natDegree = n := by
    rw [hFhi, natDegree_divByMonic F hmono, natDegree_X_pow, hF]
    omega
  have hhic : Fhi.coeff n = F.leadingCoeff := by
    have h := congrArg (fun p : 𝕜[X] => p.coeff (2 * m)) hsplit
    simp only [coeff_add] at h
    rw [coeff_eq_zero_of_natDegree_lt (show Flo.natDegree < 2 * m by omega), zero_add,
      show 2 * m = n + s by omega, coeff_X_pow_mul] at h
    rw [h, leadingCoeff, hF, show 2 * m = n + s by omega]

  obtain ⟨u1, hu1⟩ : ∃ u, ∀ x : 𝕜, tr F m (X ^ (n - m)) x = u :=
    ⟨tr F m (X ^ (n - m)) 0,
      fun x => tr_const_of_lt hm hF (by rw [natDegree_X_pow]; omega) x 0⟩
  obtain ⟨u2, hu2⟩ : ∃ u, ∀ x : 𝕜, ltr F m Flo s x = u :=
    ⟨ltr F m Flo s 0, fun x => ltr_const_of_lt hm hF h0 (le_of_lt hlod) (by omega) x 0⟩

  have hkey : ∀ x : 𝕜, tr F m Fhi x = -x * u1 - u2 := by
    intro x
    have hpt : ∀ t ∈ fib F m x,
        Fhi.eval t = -x * (X ^ (n - m) : 𝕜[X]).eval t - Flo.eval t / t ^ s := by
      intro t ht
      have ht0 := ne_zero_of_mem_fib hm hF h0 ht
      have hev := eval_eq_zero_of_mem hm hF ht
      have hsp := congrArg (fun p => Polynomial.eval t p) hsplit
      simp only [eval_add, eval_mul, eval_pow, eval_X] at hsp
      have hts : t ^ s ≠ 0 := pow_ne_zero s ht0
      have hpow : t ^ (n - m) * t ^ s = t ^ m := by
        rw [← pow_add]; congr 1; omega
      simp only [eval_pow, eval_X]
      field_simp
      linear_combination hsp + hev + x * hpow
    calc tr F m Fhi x
        = ((fib F m x).map fun t =>
            -x * (X ^ (n - m) : 𝕜[X]).eval t - Flo.eval t / t ^ s).sum :=
          congrArg Multiset.sum (Multiset.map_congr rfl hpt)
      _ = -x * tr F m (X ^ (n - m)) x - ltr F m Flo s x := by
          rw [Multiset.sum_map_sub, Multiset.sum_map_mul_left]; rfl
      _ = -x * u1 - u2 := by rw [hu1, hu2]

  set γ := c.coeff n / F.leadingCoeff with hγ
  have hcd : (c - C γ * Fhi).natDegree ≤ n - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
    rcases eq_or_lt_of_le (show n ≤ N by omega) with rfl | hNn
    · rw [coeff_sub, coeff_C_mul, hhic, hγ, div_mul_cancel₀ _ ha0, sub_self]
    · refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hNn)
      exact (natDegree_sub_le _ _).trans
        (max_le hcn ((natDegree_C_mul_le _ _).trans (le_of_eq hhid)))
  obtain ⟨u3, v3, hu3⟩ := ih (n - 1) (by omega) (by omega) (c - C γ * Fhi) hcd
  refine ⟨-(γ * u2) + u3, -(γ * u1) + v3, fun x => ?_⟩
  have hdec : tr F m c x = γ * tr F m Fhi x + tr F m (c - C γ * Fhi) x := by
    rw [← tr_C_mul, ← tr_add]
    congr 1
    ring
  rw [hdec, hkey x, hu3 x]
  ring

theorem tr_quad (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0)
    {c : 𝕜[X]} (hc : c.natDegree ≤ 2 * m) :
    ∃ u v : 𝕜, ∀ x, tr F m c x
      = u + v * x + ((m : 𝕜) * c.coeff (2 * m) / F.leadingCoeff ^ 2) * x ^ 2 := by
  have ha0 : F.leadingCoeff ≠ 0 := lc_ne_zero hm hF
  have hFc : F.coeff (2 * m) = F.leadingCoeff := by rw [leadingCoeff, hF]
  set γ := c.coeff (2 * m) / F.leadingCoeff with hγ
  have hcd : (c - C γ * F).natDegree < 2 * m := by
    have hle : (c - C γ * F).natDegree ≤ 2 * m - 1 := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
      rcases eq_or_lt_of_le (show 2 * m ≤ N by omega) with rfl | hNn
      · rw [coeff_sub, coeff_C_mul, hFc, hγ, div_mul_cancel₀ _ ha0, sub_self]
      · refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hNn)
        exact (natDegree_sub_le _ _).trans
          (max_le hc ((natDegree_C_mul_le _ _).trans (le_of_eq hF)))
    omega
  obtain ⟨u3, v3, hu3⟩ := tr_affine_of_lt hm hF h0 hcd
  have hXm : ∀ x : 𝕜, tr F m (X ^ m) x = tr F m (X ^ m) 0 + -((m : 𝕜) / F.leadingCoeff) * x := by
    intro x
    have h := tr_sub_base hm hF (le_of_eq (natDegree_X_pow m)) x 0
    rw [coeff_X_pow_self] at h
    rw [mul_one] at h
    linear_combination h
  refine ⟨u3, v3 - γ * tr F m (X ^ m) 0, fun x => ?_⟩
  have hdec : tr F m c x = γ * tr F m F x + tr F m (c - C γ * F) x := by
    rw [← tr_C_mul, ← tr_add]
    congr 1
    ring
  rw [hdec, tr_self hm hF, hXm x, hu3 x, hγ]
  field_simp
  ring

end Recursion

section Main

variable {F : 𝕜[X]} {m : ℕ}

private lemma ltr_split (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0)
    (A : 𝕜[X]) {j : ℕ} (hj : 1 ≤ j) (x : 𝕜) :
    ltr F m A j x = tr F m (A /ₘ (X ^ j : 𝕜[X])) x + ltr F m (A %ₘ (X ^ j : 𝕜[X])) j x := by
  have hmono : (X ^ j : 𝕜[X]).Monic := monic_X_pow j
  have hne1 : (X ^ j : 𝕜[X]) ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_X_pow, natDegree_one] at this
    omega
  have hsplit : A %ₘ (X ^ j : 𝕜[X]) + X ^ j * (A /ₘ (X ^ j : 𝕜[X])) = A :=
    modByMonic_add_div A (X ^ j)
  have hpt : ∀ t ∈ fib F m x, A.eval t / t ^ j
      = (A /ₘ (X ^ j : 𝕜[X])).eval t + (A %ₘ (X ^ j : 𝕜[X])).eval t / t ^ j := by
    intro t ht
    have ht0 := ne_zero_of_mem_fib hm hF h0 ht
    have hts : t ^ j ≠ 0 := pow_ne_zero j ht0
    have hsp := congrArg (fun p => Polynomial.eval t p) hsplit
    simp only [eval_add, eval_mul, eval_pow, eval_X] at hsp
    field_simp
    linear_combination -hsp
  calc ltr F m A j x
      = ((fib F m x).map fun t =>
          (A /ₘ (X ^ j : 𝕜[X])).eval t + (A %ₘ (X ^ j : 𝕜[X])).eval t / t ^ j).sum :=
        congrArg Multiset.sum (Multiset.map_congr rfl hpt)
    _ = _ := by rw [Multiset.sum_map_add]; rfl

private lemma divByMonic_coeff_top (A : 𝕜[X]) (j d : ℕ) (hj : 1 ≤ j) (h : A.natDegree ≤ d + j) :
    (A /ₘ (X ^ j : 𝕜[X])).coeff d = A.coeff (d + j) := by
  have hmono : (X ^ j : 𝕜[X]).Monic := monic_X_pow j
  have hne1 : (X ^ j : 𝕜[X]) ≠ 1 := by
    intro hh
    have := congrArg natDegree hh
    rw [natDegree_X_pow, natDegree_one] at this
    omega
  have hsplit : A %ₘ (X ^ j : 𝕜[X]) + X ^ j * (A /ₘ (X ^ j : 𝕜[X])) = A :=
    modByMonic_add_div A (X ^ j)
  have hlo : (A %ₘ (X ^ j : 𝕜[X])).natDegree < j := by
    have h := natDegree_modByMonic_lt A hmono hne1
    rwa [natDegree_X_pow] at h
  have hc := congrArg (fun p : 𝕜[X] => p.coeff (d + j)) hsplit
  simp only [coeff_add] at hc
  rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlo (by omega)), zero_add,
    coeff_X_pow_mul] at hc
  exact hc

private lemma modByMonic_coeff_zero (A : 𝕜[X]) (j : ℕ) (hj : 1 ≤ j) :
    (A %ₘ (X ^ j : 𝕜[X])).coeff 0 = A.coeff 0 := by
  have hmono : (X ^ j : 𝕜[X]).Monic := monic_X_pow j
  have hsplit : A %ₘ (X ^ j : 𝕜[X]) + X ^ j * (A /ₘ (X ^ j : 𝕜[X])) = A :=
    modByMonic_add_div A (X ^ j)
  have hc := congrArg (fun p : 𝕜[X] => p.coeff 0) hsplit
  simp only [coeff_add] at hc
  rw [mul_coeff_zero, show (X ^ j : 𝕜[X]).coeff 0 = 0 from by
    simp [coeff_X_pow, show (0 : ℕ) ≠ j by omega], zero_mul, add_zero] at hc
  exact hc

private lemma reflect_coeff_top (A : 𝕜[X]) (j : ℕ) : (reflect j A).coeff j = A.coeff 0 := by
  rw [coeff_reflect, revAt_le (le_refl j), Nat.sub_self]

theorem ltr_affine (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0)
    {A : 𝕜[X]} (hA : A.natDegree ≤ 2 * m) :
    ∃ u : 𝕜, ∀ x, ltr F m A m x
      = u + -(m : 𝕜) * (A.coeff (2 * m) / F.leadingCoeff + A.coeff 0 / F.eval 0) * x := by
  have ha0 : F.leadingCoeff ≠ 0 := lc_ne_zero hm hF
  have hmono : (X ^ m : 𝕜[X]).Monic := monic_X_pow m
  have hne1 : (X ^ m : 𝕜[X]) ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_X_pow, natDegree_one] at this
    omega
  set Alo := A %ₘ (X ^ m : 𝕜[X]) with hAlo
  set Ahi := A /ₘ (X ^ m : 𝕜[X]) with hAhi
  have hlod : Alo.natDegree < m := by
    have h := natDegree_modByMonic_lt A hmono hne1
    rwa [natDegree_X_pow] at h
  have hhid : Ahi.natDegree ≤ m := by
    rw [hAhi, natDegree_divByMonic A hmono, natDegree_X_pow]
    omega
  have hhic : Ahi.coeff m = A.coeff (2 * m) := by
    rw [hAhi, divByMonic_coeff_top A m m hm (by omega), show m + m = 2 * m by omega]
  have hloc : (reflect m Alo).coeff m = A.coeff 0 := by
    rw [reflect_coeff_top, hAlo, modByMonic_coeff_zero A m hm]

  refine ⟨tr F m Ahi 0 + tr (reflect (2 * m) F) m (reflect m Alo) 0, fun x => ?_⟩
  have h1 := tr_sub_base hm hF hhid x 0
  have h2 := tr_sub_base hm (reflect_natDegree hm hF h0)
    (show (reflect m Alo).natDegree ≤ m from natDegree_reflect_le.trans
      (max_le (le_refl m) (le_of_lt hlod))) x 0
  rw [reflect_leadingCoeff hm hF h0] at h2
  rw [ltr_split hm hF h0 A hm x, ← hAlo, ← hAhi,
    ltr_eq_tr_reflect hm hF h0 (show Alo.natDegree ≤ m from le_of_lt hlod)]
  rw [hhic] at h1
  rw [hloc] at h2
  field_simp at h1 h2 ⊢
  linear_combination (F.eval 0) * h1 + F.leadingCoeff * h2

theorem ltr_quadratic (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0)
    {A : 𝕜[X]} (hA : A.natDegree ≤ 4 * m) :
    ∃ u v : 𝕜, ∀ x, ltr F m A (2 * m) x
      = u + v * x
        + (m : 𝕜) * (A.coeff (4 * m) / F.leadingCoeff ^ 2 + A.coeff 0 / F.eval 0 ^ 2) * x ^ 2 := by
  have ha0 : F.leadingCoeff ≠ 0 := lc_ne_zero hm hF
  have hb0 : F.eval 0 ≠ 0 := h0
  have hmono : (X ^ (2 * m) : 𝕜[X]).Monic := monic_X_pow _
  have hne1 : (X ^ (2 * m) : 𝕜[X]) ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_X_pow, natDegree_one] at this
    omega
  set Alo := A %ₘ (X ^ (2 * m) : 𝕜[X]) with hAlo
  set Ahi := A /ₘ (X ^ (2 * m) : 𝕜[X]) with hAhi
  have hlod : Alo.natDegree < 2 * m := by
    have h := natDegree_modByMonic_lt A hmono hne1
    rwa [natDegree_X_pow] at h
  have hhid : Ahi.natDegree ≤ 2 * m := by
    rw [hAhi, natDegree_divByMonic A hmono, natDegree_X_pow]
    omega
  have hhic : Ahi.coeff (2 * m) = A.coeff (4 * m) := by
    rw [hAhi, divByMonic_coeff_top A (2 * m) (2 * m) (by omega) (by omega),
      show 2 * m + 2 * m = 4 * m by omega]
  have hloc : (reflect (2 * m) Alo).coeff (2 * m) = A.coeff 0 := by
    rw [reflect_coeff_top, hAlo, modByMonic_coeff_zero A (2 * m) (by omega)]
  obtain ⟨u1, v1, hu1⟩ := tr_quad hm hF h0 hhid
  obtain ⟨u2, v2, hu2⟩ := tr_quad hm (reflect_natDegree hm hF h0) (reflect_eval_zero_ne hm hF)
    (show (reflect (2 * m) Alo).natDegree ≤ 2 * m from
      natDegree_reflect_le.trans (max_le (le_refl _) (le_of_lt hlod)))
  rw [reflect_leadingCoeff hm hF h0, hloc] at hu2
  rw [hhic] at hu1
  refine ⟨u1 + u2, v1 + v2, fun x => ?_⟩
  rw [ltr_split hm hF h0 A (by omega) x, ← hAlo, ← hAhi,
    ltr_eq_tr_reflect hm hF h0 (show Alo.natDegree ≤ 2 * m from le_of_lt hlod), hu1 x, hu2 x]
  field_simp
  ring

end Main

section Hsum

variable {F : 𝕜[X]} {m : ℕ}

lemma ram_natDegree_le (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) :
    (ram F m).natDegree ≤ 2 * m := by
  have hd : (derivative F).natDegree ≤ 2 * m - 1 := by
    have h := natDegree_derivative_le F
    rwa [hF] at h
  have h1 : (X * derivative F).natDegree ≤ 2 * m := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X]
    omega
  exact (natDegree_sub_le _ _).trans (max_le h1 ((natDegree_C_mul_le _ _).trans (le_of_eq hF)))

lemma ram_coeff_top (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) :
    (ram F m).coeff (2 * m) = (m : 𝕜) * F.leadingCoeff := by
  have h1 : (X * derivative F).coeff (2 * m) = 2 * (m : 𝕜) * F.leadingCoeff := by
    rw [show 2 * m = (2 * m - 1) + 1 by omega, coeff_X_mul, coeff_derivative,
      show 2 * m - 1 + 1 = 2 * m by omega,
      show ((2 * m - 1 : ℕ) : 𝕜) = 2 * (m : 𝕜) - 1 by
        rw [Nat.cast_sub (by omega)]; push_cast; ring,
      leadingCoeff, hF]
    ring
  rw [ram, coeff_sub, h1, coeff_C_mul, leadingCoeff, hF]
  ring

lemma ram_coeff_zero (hm : 1 ≤ m) : (ram F m).coeff 0 = -(m : 𝕜) * F.eval 0 := by
  rw [← coeff_zero_eq_eval_zero, ram, coeff_sub, mul_coeff_zero, mul_coeff_zero, coeff_X_zero,
    coeff_C_zero]
  ring

def hval (c : 𝕜) (F : 𝕜[X]) (m : ℕ) (t : 𝕜) : 𝕜 := c * (ram F m).eval t / t ^ m

def htr (c : 𝕜) (F : 𝕜[X]) (m h : ℕ) (x : 𝕜) : 𝕜 :=
  ((fib F m x).map fun t => hval c F m t ^ h).sum

theorem hsum_zero (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (c : 𝕜) (x : 𝕜) :
    htr c F m 0 x = 2 * (m : 𝕜) := by
  rw [htr]
  simp only [pow_zero]
  rw [Multiset.map_const', Multiset.sum_replicate, fib_card hm hF, nsmul_eq_mul, mul_one]
  push_cast
  ring

theorem hsum_one (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0) (c : 𝕜) :
    ∃ u : 𝕜, ∀ x, htr c F m 1 x = u := by
  have ha0 : F.leadingCoeff ≠ 0 := lc_ne_zero hm hF
  obtain ⟨u, hu⟩ := ltr_affine hm hF h0
    (A := C c * ram F m) ((natDegree_C_mul_le _ _).trans (ram_natDegree_le hm hF))
  refine ⟨u, fun x => ?_⟩
  have hA2 : (C c * ram F m).coeff (2 * m) = c * ((m : 𝕜) * F.leadingCoeff) := by
    rw [coeff_C_mul, ram_coeff_top hm hF]
  have hA0 : (C c * ram F m).coeff 0 = c * (-(m : 𝕜) * F.eval 0) := by
    rw [coeff_C_mul, ram_coeff_zero hm]
  have h := hu x
  rw [hA2, hA0] at h
  have hz : -(m : 𝕜) * (c * ((m : 𝕜) * F.leadingCoeff) / F.leadingCoeff
      + c * (-(m : 𝕜) * F.eval 0) / F.eval 0) = 0 := by
    field_simp
    ring
  rw [hz, zero_mul, add_zero] at h
  rw [← h, ltr, htr]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun t _ => by simp [hval])

theorem hsum_two (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0) (c : 𝕜) :
    ∃ u v : 𝕜, ∀ x, htr c F m 2 x = u + v * x + 2 * (m : 𝕜) ^ 3 * c ^ 2 * x ^ 2 := by
  have ha0 : F.leadingCoeff ≠ 0 := lc_ne_zero hm hF
  have hAd : ((C c * ram F m) ^ 2).natDegree ≤ 4 * m := by
    refine natDegree_pow_le.trans ?_
    have := (natDegree_C_mul_le c (ram F m)).trans (ram_natDegree_le hm hF)
    omega
  obtain ⟨u, v, hu⟩ := ltr_quadratic hm hF h0 hAd
  have hA2 : ((C c * ram F m) ^ 2).coeff (4 * m) = (c * ((m : 𝕜) * F.leadingCoeff)) ^ 2 := by
    rw [sq, show 4 * m = 2 * m + 2 * m by omega,
      coeff_mul_add_eq_of_natDegree_le
        ((natDegree_C_mul_le _ _).trans (ram_natDegree_le hm hF))
        ((natDegree_C_mul_le _ _).trans (ram_natDegree_le hm hF)),
      coeff_C_mul, ram_coeff_top hm hF, sq]
  have hA0 : ((C c * ram F m) ^ 2).coeff 0 = (c * (-(m : 𝕜) * F.eval 0)) ^ 2 := by
    rw [sq, mul_coeff_zero, coeff_C_mul, ram_coeff_zero hm, sq]
  refine ⟨u, v, fun x => ?_⟩
  have h := hu x
  rw [hA2, hA0] at h
  have hk : (m : 𝕜) * ((c * ((m : 𝕜) * F.leadingCoeff)) ^ 2 / F.leadingCoeff ^ 2
      + (c * (-(m : 𝕜) * F.eval 0)) ^ 2 / F.eval 0 ^ 2) = 2 * (m : 𝕜) ^ 3 * c ^ 2 := by
    field_simp
    ring
  rw [hk] at h
  rw [← h, ltr, htr]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun t _ => ?_)
  rw [hval, eval_pow, eval_mul, eval_C, div_pow, ← pow_mul, mul_comm m 2]

theorem psum_eq_ltr (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0) {e : ℤ}
    (he : -(2 * m : ℤ) ≤ e) (x : 𝕜) :
    psum F m e x = ltr F m (X ^ (2 * (m : ℤ) + e).toNat) (2 * m) x := by
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun t ht => ?_)
  have ht0 := ne_zero_of_mem_fib hm hF h0 ht
  rw [eval_pow, eval_X, eq_div_iff (pow_ne_zero _ ht0), ← zpow_natCast t (2 * (m : ℤ) + e).toNat,
    Int.toNat_of_nonneg (by omega), ← zpow_natCast t (2 * m), zpow_add₀ ht0]
  push_cast
  ring

end Hsum

end LTr

end JSP773.EqB
end
end

/- EqBAM2CoreMark -/
section
noncomputable section

namespace JSP773.EqBA2

open Polynomial Finset JSP773.EqB

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜] [DecidableEq 𝕜]

def tgrid (F : 𝕜[X]) (k m : ℕ) : 𝕜[X] := ∏ a ∈ range k, LTr.pencil F m ((a + 1 : ℕ) : 𝕜)

def tmarks (F : 𝕜[X]) (k m : ℕ) : Finset 𝕜 := (tgrid F k m).roots.toFinset

lemma tgrid_eq_prod_Icc (F : 𝕜[X]) (k m : ℕ) :
    tgrid F k m = ∏ i ∈ Finset.Icc 1 k, LTr.pencil F m ((i : ℕ) : 𝕜) := by
  have himg : Finset.Icc 1 k = (range k).image (fun a => a + 1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_image, mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨i - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega
  rw [tgrid, himg, Finset.prod_image (fun a _ b _ h => by omega)]

lemma tgrid_ne_zero {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (k : ℕ) :
    tgrid F k m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun a _ => LTr.pencil_ne_zero hm hF _

lemma eval_tgrid (F : 𝕜[X]) (k m : ℕ) (t : 𝕜) :
    (tgrid F k m).eval t = ∏ a ∈ range k, (F.eval t + ((a + 1 : ℕ) : 𝕜) * t ^ m) := by
  rw [tgrid, eval_prod]
  exact Finset.prod_congr rfl fun a _ => LTr.eval_pencil _ _

lemma tgrid_eval_zero_ne {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (h0 : F.eval 0 ≠ 0) (k : ℕ) :
    (tgrid F k m).eval 0 ≠ 0 := by
  rw [eval_tgrid]
  refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
  rw [zero_pow (by omega), mul_zero, add_zero]
  exact h0

lemma zero_notMem_tmarks {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (h0 : F.eval 0 ≠ 0) (k : ℕ) : (0 : 𝕜) ∉ tmarks F k m := by
  rw [tmarks, Multiset.mem_toFinset, mem_roots (tgrid_ne_zero hm hF k)]
  exact fun h => tgrid_eval_zero_ne hm h0 k h

lemma mem_tmarks {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) {k : ℕ} {t : 𝕜} :
    t ∈ tmarks F k m ↔ ∃ a < k, (LTr.pencil F m ((a + 1 : ℕ) : 𝕜)).eval t = 0 := by
  rw [tmarks, Multiset.mem_toFinset, mem_roots (tgrid_ne_zero hm hF k), IsRoot, tgrid, eval_prod,
    Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨a, ha, h⟩; exact ⟨a, mem_range.mp ha, h⟩
  · rintro ⟨a, ha, h⟩; exact ⟨a, mem_range.mpr ha, h⟩

lemma mult_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {p : ι → 𝕜[X]}
    (hp : ∀ i ∈ s, p i ≠ 0) (t : 𝕜) :
    rootMultiplicity t (∏ i ∈ s, p i) = ∑ i ∈ s, rootMultiplicity t (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hps : ∀ i ∈ s, p i ≠ 0 := fun i hi => hp i (Finset.mem_insert_of_mem hi)
    have hpa : p a ≠ 0 := hp a (Finset.mem_insert_self a s)
    have hprod : (∏ i ∈ s, p i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hps
    rw [Finset.prod_insert ha, Finset.sum_insert ha, rootMultiplicity_mul (mul_ne_zero hpa hprod),
      ih hps]

theorem mult_ram_pencil {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) {x t : 𝕜}
    (ht : t ≠ 0) (hroot : (LTr.pencil F m x).eval t = 0) :
    rootMultiplicity t (LTr.ram F m) + 1 = rootMultiplicity t (LTr.pencil F m x) := by
  set A : 𝕜[X] := LTr.pencil F m x with hA
  have hAne : A ≠ 0 := LTr.pencil_ne_zero hm hF x
  have hAroot : A.IsRoot t := hroot
  have hpos : 0 < rootMultiplicity t A := (rootMultiplicity_pos hAne).mpr hAroot
  obtain ⟨d, hd⟩ : ∃ d, rootMultiplicity t A = d + 1 := ⟨rootMultiplicity t A - 1, by omega⟩
  obtain ⟨u, hu, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd A hAne t
  rw [hd] at hu
  have hut : u.eval t ≠ 0 := fun h => hnd (dvd_iff_isRoot.mpr h)

  set V : 𝕜[X] := C ((d : 𝕜) + 1) * X * u + (X - C t) * (X * derivative u - C (m : 𝕜) * u) with hV
  have hfac : LTr.ram F m = (X - C t) ^ d * V := by
    rw [← LTr.ram_pencil (F := F) (m := m) hm x, ← hA, hu, hV]
    rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
      mul_one]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  have hVt : V.eval t ≠ 0 := by
    have hd1 : ((d : 𝕜) + 1) ≠ 0 := by
      have : ((d : 𝕜) + 1) = ((d + 1 : ℕ) : 𝕜) := by push_cast; ring
      rw [this]
      exact Nat.cast_ne_zero.mpr (by omega)
    rw [hV]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub, sub_self, zero_mul, add_zero]
    exact mul_ne_zero (mul_ne_zero hd1 ht) hut
  have hVne : V ≠ 0 := fun h => hVt (by rw [h]; simp)
  rw [hfac, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero t)) hVne),
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero (by simpa [IsRoot] using hVt), add_zero,
    hd]

theorem mult_tgrid {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (k : ℕ) {t : 𝕜}
    (ht : t ≠ 0) :
    rootMultiplicity t (tgrid F k m)
      = if t ∈ tmarks F k m then rootMultiplicity t (LTr.ram F m) + 1 else 0 := by
  classical
  rw [tgrid, mult_prod (fun a _ => LTr.pencil_ne_zero hm hF _)]
  have huniq : ∀ a b : ℕ, (LTr.pencil F m ((a + 1 : ℕ) : 𝕜)).eval t = 0 →
      (LTr.pencil F m ((b + 1 : ℕ) : 𝕜)).eval t = 0 → a = b := by
    intro a b hae hbe
    rw [LTr.eval_pencil] at hae hbe
    have htm : (t : 𝕜) ^ m ≠ 0 := pow_ne_zero _ ht
    have key : (((a + 1 : ℕ) : 𝕜) - ((b + 1 : ℕ) : 𝕜)) * t ^ m = 0 := by
      linear_combination hae - hbe
    rcases mul_eq_zero.mp key with h | h
    · have hc : ((a + 1 : ℕ) : 𝕜) = ((b + 1 : ℕ) : 𝕜) := sub_eq_zero.mp h
      have := Nat.cast_injective hc
      omega
    · exact absurd h htm
  split_ifs with hmem
  · obtain ⟨a₀, ha₀, he₀⟩ := (mem_tmarks hm hF).mp hmem
    rw [Finset.sum_eq_single a₀]
    · exact (mult_ram_pencil hm hF ht he₀).symm
    · intro b _ hb
      refine rootMultiplicity_eq_zero ?_
      intro hbe
      exact hb (huniq b a₀ hbe he₀)
    · intro h; exact absurd (mem_range.mpr ha₀) h
  · refine Finset.sum_eq_zero fun a ha => ?_
    refine rootMultiplicity_eq_zero ?_
    intro hae
    exact hmem ((mem_tmarks hm hF).mpr ⟨a, mem_range.mp ha, hae⟩)

theorem sum_rootMultiplicity_eq {p : 𝕜[X]} (hp : p ≠ 0) (T : Finset 𝕜)
    (hT : p.roots.toFinset ⊆ T) : ∑ t ∈ T, rootMultiplicity t p = p.natDegree := by
  classical
  have h1 : ∑ t ∈ T, rootMultiplicity t p = ∑ t ∈ T, p.roots.count t :=
    Finset.sum_congr rfl fun t _ => (count_roots _).symm
  have h2 : ∑ t ∈ p.roots.toFinset, p.roots.count t = Multiset.card p.roots :=
    Multiset.toFinset_sum_count_eq _
  have h3 : ∑ t ∈ T, p.roots.count t = ∑ t ∈ p.roots.toFinset, p.roots.count t := by
    refine (Finset.sum_subset hT fun t _ htn => ?_).symm
    rw [Multiset.count_eq_zero]
    exact fun h => htn (Multiset.mem_toFinset.mpr h)
  rw [h1, h3, h2, IsAlgClosed.card_roots_eq_natDegree]

theorem fib_nodup_of_ram_ne {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (h0 : F.eval 0 ≠ 0) {x : 𝕜} (hram : ∀ t ∈ LTr.fib F m x, (LTr.ram F m).eval t ≠ 0) :
    (LTr.fib F m x).Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro t
  rw [LTr.fib, count_roots]
  by_cases hmem : t ∈ LTr.fib F m x
  · have ht0 := LTr.ne_zero_of_mem_fib hm hF h0 hmem
    have hroot : (LTr.pencil F m x).eval t = 0 :=
      (mem_roots (LTr.pencil_ne_zero hm hF x)).mp hmem
    have h := mult_ram_pencil hm hF ht0 hroot
    have hz : rootMultiplicity t (LTr.ram F m) = 0 :=
      rootMultiplicity_eq_zero (by simpa [IsRoot] using hram t hmem)
    rw [hz] at h
    omega
  · have : rootMultiplicity t (LTr.pencil F m x) = 0 := by
      refine rootMultiplicity_eq_zero ?_
      intro hr
      exact hmem ((mem_roots (LTr.pencil_ne_zero hm hF x)).mpr hr)
    omega

theorem msum_eq_sum_filter {M : Type*} [AddCommMonoid M] {F : 𝕜[X]} {m : ℕ} {x : 𝕜}
    {E : Finset 𝕜} {P : 𝕜 → Prop} [DecidablePred P] (φ : 𝕜 → M)
    (hnd : (LTr.fib F m x).Nodup)
    (hmem : ∀ t : 𝕜, (t ∈ E ∧ P t) ↔ t ∈ LTr.fib F m x) :
    ∑ t ∈ E.filter P, φ t = ((LTr.fib F m x).map φ).sum := by
  classical
  have hset : E.filter P = (LTr.fib F m x).toFinset := by
    ext t
    rw [mem_filter, Multiset.mem_toFinset]
    exact hmem t
  rw [hset, Finset.sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]

theorem htr_eq_sum_filter {F : 𝕜[X]} {m : ℕ} {c x : 𝕜} {h : ℕ} {E : Finset 𝕜} {P : 𝕜 → Prop}
    [DecidablePred P] (hnd : (LTr.fib F m x).Nodup)
    (hmem : ∀ t : 𝕜, (t ∈ E ∧ P t) ↔ t ∈ LTr.fib F m x) :
    ∑ t ∈ E.filter P, LTr.hval c F m t ^ h = LTr.htr c F m h x :=
  msum_eq_sum_filter (fun t => LTr.hval c F m t ^ h) hnd hmem

theorem card_filter_eq {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) {x : 𝕜}
    {E : Finset 𝕜} {P : 𝕜 → Prop} [DecidablePred P] (hnd : (LTr.fib F m x).Nodup)
    (hmem : ∀ t : 𝕜, (t ∈ E ∧ P t) ↔ t ∈ LTr.fib F m x) :
    (E.filter P).card = 2 * m := by
  classical
  have h := msum_eq_sum_filter (M := ℕ) (F := F) (m := m) (x := x) (E := E) (P := P)
    (fun _ => 1) hnd hmem
  simpa [Multiset.map_const', Multiset.sum_replicate, LTr.fib_card hm hF] using h

theorem sum_mult_level_eq {G : 𝕜[X]} {n : ℕ} (hn : 1 ≤ n) (hG : G.natDegree = 2 * n) (y : 𝕜)
    {E : Finset 𝕜} {P : 𝕜 → Prop} [DecidablePred P]
    (hsub : (LTr.pencil G n y).roots.toFinset ⊆ E.filter P) :
    ∑ t ∈ E.filter P, rootMultiplicity t (LTr.pencil G n y) = 2 * n := by
  rw [sum_rootMultiplicity_eq (LTr.pencil_ne_zero hn hG y) _ hsub, LTr.pencil_natDegree hn hG]

end JSP773.EqBA2
end
end

/- EqBAM2CoreVal -/
section
noncomputable section

namespace JSP773.EqBA2

open Polynomial Finset JSP773.EqB

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜] [DecidableEq 𝕜]

structure TExtremal (F G : 𝕜[X]) (k ℓ m n : ℕ) : Prop where

  marks_eq : tmarks G ℓ n = tmarks F k m

  simple : ∀ t ∈ tmarks F k m, rootMultiplicity t (tgrid F k m) = 1

  crit : ∀ s : 𝕜, s ∉ tmarks G ℓ n → rootMultiplicity s (LTr.ram G n) = 0

lemma ram_ne_zero {G : 𝕜[X]} {n : ℕ} (hn : 1 ≤ n) (hG0 : G.eval 0 ≠ 0) : LTr.ram G n ≠ 0 := by
  intro h
  have := LTr.ram_coeff_zero (F := G) (m := n) hn
  rw [h, coeff_zero] at this
  have hn0 : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_ne_zero (neg_ne_zero.mpr hn0) hG0) this.symm

lemma ram_eval_zero_ne {G : 𝕜[X]} {n : ℕ} (hn : 1 ≤ n) (hG0 : G.eval 0 ≠ 0) :
    (LTr.ram G n).eval 0 ≠ 0 := by
  rw [← coeff_zero_eq_eval_zero, LTr.ram_coeff_zero hn]
  have hn0 : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero (neg_ne_zero.mpr hn0) hG0

theorem tgrid_identity {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n) (hF0 : F.eval 0 ≠ 0)
    (hG0 : G.eval 0 ≠ 0) (hE : TExtremal F G k ℓ m n) :
    ∃ c : 𝕜, c ≠ 0 ∧ tgrid G ℓ n = C c * (tgrid F k m * LTr.ram G n) := by
  classical
  have hL : tgrid G ℓ n ≠ 0 := tgrid_ne_zero hn hG ℓ
  have hFg : tgrid F k m ≠ 0 := tgrid_ne_zero hm hF k
  have hR : LTr.ram G n ≠ 0 := ram_ne_zero hn hG0
  have hq : tgrid F k m * LTr.ram G n ≠ 0 := mul_ne_zero hFg hR
  refine ⟨_, div_ne_zero (leadingCoeff_ne_zero.mpr hL) (leadingCoeff_ne_zero.mpr hq),
    Strict.eq_C_mul_of_mult hL hq fun t => ?_⟩
  rw [rootMultiplicity_mul hq]
  by_cases ht : t = 0
  · subst ht
    rw [rootMultiplicity_eq_zero (by simpa [IsRoot] using tgrid_eval_zero_ne hn hG0 ℓ),
      rootMultiplicity_eq_zero (by simpa [IsRoot] using tgrid_eval_zero_ne hm hF0 k),
      rootMultiplicity_eq_zero (by simpa [IsRoot] using ram_eval_zero_ne hn hG0)]
  · rw [mult_tgrid hn hG ℓ ht]
    by_cases hmem : t ∈ tmarks G ℓ n
    · have hmemF : t ∈ tmarks F k m := hE.marks_eq ▸ hmem
      rw [if_pos hmem, hE.simple t hmemF]
      omega
    · have hmemF : t ∉ tmarks F k m := fun h => hmem (hE.marks_eq ▸ h)
      rw [if_neg hmem, mult_tgrid hm hF k ht, if_neg hmemF, hE.crit t hmem]

lemma prod_erase_sub (N i : ℕ) (hi : i < N) :
    ∏ j ∈ (range N).erase i, ((j : 𝕜) - (i : 𝕜)) = (-1 : 𝕜) ^ (N - 1) * (Strict.dP N i : 𝕜) := by
  have hcard : ((range N).erase i).card = N - 1 := by
    rw [Finset.card_erase_of_mem (mem_range.mpr hi), Finset.card_range]
  rw [Strict.dP, ← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by ring

lemma eval_erase_prod {F : 𝕜[X]} {m k a : ℕ} (ha : a < k) {τ : 𝕜}
    (hfa : F.eval τ = -(((a + 1 : ℕ)) : 𝕜) * τ ^ m) :
    (∏ a' ∈ (range k).erase a, LTr.pencil F m ((a' + 1 : ℕ) : 𝕜)).eval τ
      = τ ^ (m * (k - 1)) * ((-1 : 𝕜) ^ (k - 1) * (Strict.dP k a : 𝕜)) := by
  have hcard : ((range k).erase a).card = k - 1 := by
    rw [Finset.card_erase_of_mem (mem_range.mpr ha), Finset.card_range]
  rw [eval_prod]
  have hstep : ∀ a' ∈ (range k).erase a,
      (LTr.pencil F m ((a' + 1 : ℕ) : 𝕜)).eval τ = τ ^ m * ((a' : 𝕜) - (a : 𝕜)) := by
    intro a' _
    rw [LTr.eval_pencil, hfa]
    push_cast
    ring
  rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, Finset.prod_const, hcard,
    prod_erase_sub (𝕜 := 𝕜) k a ha, ← pow_mul]

theorem local_value {F G : 𝕜[X]} {k ℓ m n : ℕ} {c : 𝕜} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hid : tgrid G ℓ n = C c * (tgrid F k m * LTr.ram G n))
    (hdeg : n * (ℓ - 1) = k * m)
    {τ : 𝕜} (hτ : τ ≠ 0) {a b q : ℕ} (ha : a < k) (hb : b < ℓ) (hq : 1 ≤ q)
    (hfa : F.eval τ = -(((a + 1 : ℕ)) : 𝕜) * τ ^ m)
    (hsimple : rootMultiplicity τ (LTr.pencil F m ((a + 1 : ℕ) : 𝕜)) = 1)
    (hgb : G.eval τ = -(((b + 1 : ℕ)) : 𝕜) * τ ^ n)
    (hqmult : rootMultiplicity τ (LTr.pencil G n ((b + 1 : ℕ) : 𝕜)) = q) :
    (Strict.dP ℓ b : 𝕜)
      = (-1 : 𝕜) ^ (k + ℓ) * c * (q : 𝕜) * ((LTr.ram F m).eval τ / τ ^ m) * (Strict.dP k a : 𝕜) := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
  set A : 𝕜[X] := LTr.pencil F m ((a + 1 : ℕ) : 𝕜) with hAdef
  set B : 𝕜[X] := LTr.pencil G n ((b + 1 : ℕ) : 𝕜) with hBdef
  have hAne : A ≠ 0 := LTr.pencil_ne_zero hm hF _
  have hBne : B ≠ 0 := LTr.pencil_ne_zero hn hG _

  obtain ⟨w, hw, hwnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd A hAne τ
  rw [hsimple, pow_one] at hw
  have hwt : w.eval τ ≠ 0 := fun h => hwnd (dvd_iff_isRoot.mpr h)

  obtain ⟨u, hu, hund⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd B hBne τ
  rw [hqmult] at hu
  have hut : u.eval τ ≠ 0 := fun h => hund (dvd_iff_isRoot.mpr h)

  have hramF : (LTr.ram F m).eval τ = τ * w.eval τ := by
    have h := congrArg (eval τ) (LTr.ram_pencil (F := F) (m := m) hm ((a + 1 : ℕ) : 𝕜))
    simp only [eval_sub, eval_mul, eval_X, eval_C] at h
    have hA0 : A.eval τ = 0 := by
      rw [hAdef, LTr.eval_pencil, hfa]; ring
    have hdA : (derivative A).eval τ = w.eval τ := by
      have := congrArg derivative hw
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul] at this
      have := congrArg (eval τ) this
      simpa using this
    rw [← hAdef] at h
    rw [← h, hdA, hA0, mul_zero, sub_zero]

  set V : 𝕜[X] := C ((d : 𝕜) + 1) * X * u + (X - C τ) * (X * derivative u - C (n : 𝕜) * u) with hVdef
  have hramG : LTr.ram G n = (X - C τ) ^ d * V := by
    rw [← LTr.ram_pencil (F := G) (m := n) hn ((b + 1 : ℕ) : 𝕜), ← hBdef, hu, hVdef,
      derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  have hVt : V.eval τ = ((d : 𝕜) + 1) * τ * u.eval τ := by
    rw [hVdef]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub, sub_self, zero_mul, add_zero]

  have hsplitG : tgrid G (ℓ' + 1) n = B * ∏ b' ∈ (range (ℓ' + 1)).erase b,
      LTr.pencil G n ((b' + 1 : ℕ) : 𝕜) := by
    rw [tgrid, hBdef]
    exact (Finset.mul_prod_erase _ _ (mem_range.mpr hb)).symm
  have hsplitF : tgrid F (k' + 1) m = A * ∏ a' ∈ (range (k' + 1)).erase a,
      LTr.pencil F m ((a' + 1 : ℕ) : 𝕜) := by
    rw [tgrid, hAdef]
    exact (Finset.mul_prod_erase _ _ (mem_range.mpr ha)).symm
  set Rb : 𝕜[X] := ∏ b' ∈ (range (ℓ' + 1)).erase b, LTr.pencil G n ((b' + 1 : ℕ) : 𝕜) with hRb
  set Sa : 𝕜[X] := ∏ a' ∈ (range (k' + 1)).erase a, LTr.pencil F m ((a' + 1 : ℕ) : 𝕜) with hSa

  have key : (X - C τ) ^ (d + 1) * (u * Rb) = (X - C τ) ^ (d + 1) * (C c * w * Sa * V) := by
    calc (X - C τ) ^ (d + 1) * (u * Rb) = B * Rb := by rw [hu]; ring
      _ = tgrid G (ℓ' + 1) n := hsplitG.symm
      _ = C c * (tgrid F (k' + 1) m * LTr.ram G n) := hid
      _ = C c * ((A * Sa) * ((X - C τ) ^ d * V)) := by rw [← hsplitF, hramG]
      _ = C c * (((X - C τ) * w * Sa) * ((X - C τ) ^ d * V)) := by rw [hw]
      _ = (X - C τ) ^ (d + 1) * (C c * w * Sa * V) := by ring
  have key2 := mul_left_cancel₀ (pow_ne_zero (d + 1) (X_sub_C_ne_zero τ)) key
  have key3 := congrArg (eval τ) key2
  simp only [eval_mul, eval_C] at key3
  rw [hVt] at key3

  have hRbv : Rb.eval τ = τ ^ (n * ℓ') * ((-1 : 𝕜) ^ ℓ' * (Strict.dP (ℓ' + 1) b : 𝕜)) := by
    have := eval_erase_prod (F := G) (m := n) (k := ℓ' + 1) (a := b) hb hgb
    rw [hRb]
    simpa using this
  have hSav : Sa.eval τ = τ ^ (m * k') * ((-1 : 𝕜) ^ k' * (Strict.dP (k' + 1) a : 𝕜)) := by
    have := eval_erase_prod (F := F) (m := m) (k := k' + 1) (a := a) ha hfa
    rw [hSa]
    simpa using this
  rw [hRbv, hSav] at key3

  have hdeg' : n * ℓ' = m * k' + m := by
    simp only [Nat.add_sub_cancel] at hdeg
    rw [hdeg]; ring
  rw [hdeg', pow_add] at key3

  have hτm : (τ : 𝕜) ^ m ≠ 0 := pow_ne_zero _ hτ
  have hτk : (τ : 𝕜) ^ (m * k') ≠ 0 := pow_ne_zero _ hτ
  have hsign : ((-1 : 𝕜) ^ ℓ') * ((-1 : 𝕜) ^ ℓ') = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hUP : u.eval τ * (τ : 𝕜) ^ (m * k') ≠ 0 := mul_ne_zero hut hτk
  have hstep : u.eval τ * (τ : 𝕜) ^ (m * k') *
        ((τ : 𝕜) ^ m * ((-1 : 𝕜) ^ ℓ' * (Strict.dP (ℓ' + 1) b : 𝕜)))
      = u.eval τ * (τ : 𝕜) ^ (m * k') *
        (c * w.eval τ * ((-1 : 𝕜) ^ k' * (Strict.dP (k' + 1) a : 𝕜)) * (((d : 𝕜) + 1) * τ)) := by
    linear_combination key3
  have hstep2 := mul_left_cancel₀ hUP hstep
  have hfinal : (τ : 𝕜) ^ m * (Strict.dP (ℓ' + 1) b : 𝕜)
      = (-1 : 𝕜) ^ k' * (-1 : 𝕜) ^ ℓ' * c * ((d : 𝕜) + 1) * (τ * w.eval τ)
        * (Strict.dP (k' + 1) a : 𝕜) := by
    linear_combination ((-1 : 𝕜) ^ ℓ') * hstep2
      - ((τ : 𝕜) ^ m * (Strict.dP (ℓ' + 1) b : 𝕜)) * hsign
  have hqc : (((d + 1 : ℕ)) : 𝕜) = (d : 𝕜) + 1 := by push_cast; ring
  have hpow : (-1 : 𝕜) ^ (k' + 1 + (ℓ' + 1)) = (-1 : 𝕜) ^ k' * (-1 : 𝕜) ^ ℓ' := by
    rw [show k' + 1 + (ℓ' + 1) = (k' + ℓ') + 2 by ring, pow_add, pow_add]
    norm_num
  rw [hramF, hqc, hpow]
  field_simp
  linear_combination hfinal

theorem hval_eq_rv {F G : 𝕜[X]} {k ℓ m n : ℕ} {c : 𝕜} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hid : tgrid G ℓ n = C c * (tgrid F k m * LTr.ram G n))
    (hdeg : n * (ℓ - 1) = k * m)
    {τ : 𝕜} (hτ : τ ≠ 0) {a b q : ℕ} (ha : a < k) (hb : b < ℓ) (hq : 1 ≤ q)
    (hfa : F.eval τ = -(((a + 1 : ℕ)) : 𝕜) * τ ^ m)
    (hsimple : rootMultiplicity τ (LTr.pencil F m ((a + 1 : ℕ) : 𝕜)) = 1)
    (hgb : G.eval τ = -(((b + 1 : ℕ)) : 𝕜) * τ ^ n)
    (hqmult : rootMultiplicity τ (LTr.pencil G n ((b + 1 : ℕ) : 𝕜)) = q) :
    LTr.hval ((-1 : 𝕜) ^ (k + ℓ) * c) F m τ
      = (Strict.dP ℓ b : 𝕜) / ((Strict.dP k a : 𝕜) * (q : 𝕜)) := by
  have hlv := local_value hm hn hF hG hid hdeg hτ ha hb hq hfa hsimple hgb hqmult
  have hdk : (Strict.dP k a : 𝕜) ≠ 0 := by
    have h := Strict.dP_ne_zero (n := k) (i := a) ha
    rw [← Strict.dP_cast]
    exact_mod_cast h
  have hqne : (q : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hτm : (τ : 𝕜) ^ m ≠ 0 := pow_ne_zero _ hτ
  rw [LTr.hval, eq_div_iff (mul_ne_zero hdk hqne), hlv]
  field_simp

end JSP773.EqBA2
end
end
