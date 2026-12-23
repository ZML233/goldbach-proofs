import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S06Translation

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Modular/Hecke/Expander.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Finset Real
open Matrix.SpecialLinearGroup (translation)
open scoped MatrixGroups Pointwise

namespace Modular

section Group

variable {G : Type*} [Group G] [Fintype G] {A : Set G} {D : ℕ} (hD : 0 < D)
include hD

theorem spectral_gap (hA : A ^ D = Set.univ) {x : G → ℝ} (hx : ∑ h, x h = 0) :
    ∃ γ ∈ A, ∑ h, (x h + x (γ⁻¹ * h)) ^ 2 / 4 ≤ exp (-1 / (2 * D) ^ 2) * ∑ h, x h ^ 2 := by

  classical
  let U (g : G) := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.mulLeft g)
  let v : EuclideanSpace ℝ G := .toLp 2 x
  have U_mul (g a) : U (g * a) v = U g (U a v) := by
    ext
    simp [U, -Equiv.mulLeft_mul, mul_assoc]
  obtain ⟨γ, hγ, largest⟩ := A.exists_max_image (fun γ ↦ dist v (U γ v)) A.toFinite <|
    A.nonempty_iff_ne_empty.2 fun empty ↦ by simp [empty, hD.ne', Set.empty_ne_univ] at hA
  have short (n : ℕ) : ∀ g ∈ A ^ n, dist v (U g v) ≤ n * dist v (U γ v) := by
    induction n with
    | zero => simp [U, PiLp.ext_iff]
    | succ n ih =>
      rintro _ ⟨g, hg, a, ha, rfl⟩
      grw [dist_triangle _ (U g v), U_mul, (U g).dist_map, ih g hg, largest a ha, Nat.cast_succ, add_one_mul]
  have sum_U : ∑ g, U g v = 0 := by
    ext h
    simpa [U, v, hx] using Equiv.sum_comp ((Equiv.inv _).trans (.mulRight h)) x
  have moved : ‖v‖ / D ≤ ‖v - U γ v‖ := by
    rw [div_le_iff₀' (by positivity)]
    simpa [sum_U, dist_eq_norm, RCLike.norm_nsmul ℝ, Fintype.card_pos] using
      dist_sum_sum_le_of_le univ fun g _ ↦ short D g (by simp [hA])
  refine ⟨γ, hγ, ?_⟩
  calc _ = ‖v + U γ v‖ ^ 2 / 4 := by simp [U, v, EuclideanSpace.real_norm_sq_eq, sum_div]
    _ = ‖v‖ ^ 2 - ‖v - U γ v‖ ^ 2 / 4 := by

        grind [parallelogram_law_with_norm ℝ v (U γ v), (U γ).norm_map v]
    _ ≤ _ := by
        grw [← moved, ← EuclideanSpace.real_norm_sq_eq v, ← add_one_le_exp]
        exact le_of_eq (by field)

theorem pow_mul_le_of_prod_le {Ω Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {ν : Ω → G → Γ} {w₀ g₀} (largest : ∀ w g, ν w g ≤ ν w₀ g₀) {ε B : Γ}
    (step : ∀ e : G → ℕ, 0 < ∑ h, e h → ∀ w,
      {γ | ∃ w', ε ^ (∑ h, e h) * ∏ h, ν w h ^ e h ≤
        min (∏ h, ν w' h ^ e h) (∏ h, ν w' (γ * h) ^ e h)} ^ D = Set.univ)
    {r : ℕ} (hr : 2 * (2 * D) ^ 2 * log (2 * Fintype.card G) ≤ r)
    (prod_le : ∀ w, ∏ g, ν w g ≤ B ^ Fintype.card G) (w g) : ε ^ (2 * r) * ν w g ≤ B := by

  classical
  set n := Fintype.card G

  suffices ∃ w, (ε ^ (2 * r) * ν w₀ g₀) ^ n ≤ ∏ g, ν w g by
    obtain ⟨w', le⟩ := this
    grw [largest w g]
    exact le_of_pow_le_pow_left₀ Fintype.card_ne_zero zero_le (le.trans (prod_le w'))
  clear prod_le w g
  wlog one : ν w₀ g₀ = 1 generalizing ν
  ·
    obtain zero | pos := eq_zero_or_pos (ν w₀ g₀)
    · exact ⟨w₀, by simp [zero, n]⟩
    have scaled : ν w₀ g₀ / ν w₀ g₀ = 1 →
        ∃ w, (ε ^ (2 * r) * (ν w₀ g₀ / ν w₀ g₀)) ^ n ≤ ∏ g, ν w g / ν w₀ g₀ :=
      this (ν := fun w g ↦ ν w g / ν w₀ g₀) (fun w g ↦ by grw [largest]) <| by
        simpa [div_pow, prod_pow_eq_pow_sum, mul_div_assoc', div_le_div_iff_of_pos_right, pos]
          using step
    simpa [pos.ne', le_div_iff₀, pos, mul_pow] using scaled

  obtain ⟨e, w, sum_eq, large, close⟩ : ∃ (e : G → ℕ) (w : Ω), ∑ h, e h = 2 ^ r ∧
      (ε ^ r) ^ 2 ^ r ≤ ∏ h, ν w h ^ e h ∧
      ∑ h, (e h / 2 ^ r - 1 / n : ℝ) ^ 2 ≤ exp (-1 / (2 * D) ^ 2) ^ r := by
    clear hr
    induction r with
    | zero =>
      refine ⟨Pi.single g₀ 1, w₀, by simp, by simp [Pi.single_apply, one], ?_⟩
      simp [sub_sq, sum_add_distrib, Pi.single_apply, n, field]
      linarith
    | succ r ih =>

      obtain ⟨e, w, sum_eq, large, close⟩ := ih
      let x (h) : ℝ := e h / 2 ^ r - 1 / n
      have sum_x : ∑ h, x h = 0 := by simp [x, ← sum_div, ← Nat.cast_sum, sum_eq, n]
      obtain ⟨γ, ⟨w', le⟩, gap⟩ := spectral_gap hD (step e (by simp [sum_eq]) w) sum_x
      have both : (ε ^ (r + 1)) ^ 2 ^ r ≤
          min (∏ h, ν w' h ^ e h) (∏ h, ν w' (γ * h) ^ e h) := by
        grw [pow_succ', mul_pow, large, ← sum_eq, le]
      refine ⟨fun h ↦ e h + e (γ⁻¹ * h), w', ?_, ?_, ?_⟩
      · rw [sum_add_distrib, (Group.mulLeft_bijective _).sum_comp, sum_eq, pow_succ, mul_two]
      · calc (ε ^ (r + 1)) ^ 2 ^ (r + 1)
          _ ≤ (∏ h, ν w' h ^ e h) * ∏ h, ν w' (γ * h) ^ e h := by
              grw [pow_succ 2, pow_mul, both, sq, mul_le_mul' (min_le_left _ _) (min_le_right _ _)]
          _ = ∏ h, ν w' h ^ (e h + e (γ⁻¹ * h)) := by
              simp [pow_add, prod_mul_distrib,
                ← Equiv.prod_comp (.mulLeft γ) fun h ↦ ν w' h ^ e (γ⁻¹ * h)]
      · calc _ = ∑ h, (x h + x (γ⁻¹ * h)) ^ 2 / 4 := sum_congr rfl fun h _ ↦ by simp [x]; ring
          _ ≤ exp (-1 / (2 * D) ^ 2) * ∑ h, x h ^ 2 := gap
          _ ≤ exp (-1 / (2 * D) ^ 2) ^ (r + 1) := by grw [close, ← pow_succ']

  have n_pos : (0 : ℝ) < n := by positivity
  have mixed : exp (-1 / (2 * D) ^ 2) ^ r ≤ (1 / n / 2 : ℝ) ^ 2 :=
    calc _ ≤ exp (-log (2 * n)) ^ 2 := by
          rw [← exp_nat_mul, ← exp_nat_mul, exp_le_exp, mul_div_assoc', div_le_iff₀ (by positivity)]
          push_cast
          linarith
      _ = _ := by rw [exp_neg, exp_log (by positivity), div_div, one_div, mul_comm]
  have spread (h) : 2 ^ r ≤ e h * (n * 2) := by
    have near : (e h / 2 ^ r - 1 / n : ℝ) ^ 2 ≤ (1 / n / 2) ^ 2 := by
      grw [← mixed, ← close, ← single_le_sum (fun _ _ ↦ sq_nonneg _) (mem_univ h)]
    have half_le : (1 / n / 2 : ℝ) ≤ e h / 2 ^ r := by
      linarith [(abs_le_of_sq_le_sq' near (by positivity)).1]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul] at half_le
    exact_mod_cast half_le

  refine ⟨w, le_of_pow_le_pow_left₀ (NeZero.ne (2 ^ r)) zero_le ?_⟩
  calc ((ε ^ (2 * r) * ν w₀ g₀) ^ n) ^ 2 ^ r = ((ε ^ r) ^ 2 ^ r) ^ (n * 2) := by
        simp only [one, mul_one, ← pow_mul]
        ring_nf
    _ ≤ (∏ h, ν w h ^ e h) ^ (n * 2) := by grw [large]
    _ = ∏ h, ν w h ^ (e h * (n * 2)) := by simp only [pow_mul, prod_pow]
    _ ≤ ∏ h, ν w h ^ 2 ^ r :=
        prod_le_prod fun h _ ↦
          pow_le_pow_right_of_le_one' ((largest w h).trans_eq one) (spread h)
    _ = (∏ h, ν w h) ^ 2 ^ r := prod_pow ..

end Group

variable {p : ℕ} [Fact p.Prime] {A : Set SL(2, ZMod p)}

theorem pow_six_eq_univ_of_translation_mem {d} (hd : d ∈ A) (lower : d 1 0 ≠ 0)
    (mem : ∀ t, translation t ∈ A) : A ^ 6 = Set.univ := by

  have det_eq (g : SL(2, ZMod p)) := (Matrix.det_fin_two g.1).symm.trans g.det_coe
  have generic (g : SL(2, ZMod p)) (hg : g 1 0 ≠ 0) : g ∈ A ^ 5 := by
    obtain ⟨h, h_mem, entry⟩ : ∃ h ∈ A * A * A, h 1 0 = g 1 0 := by
      let t := (g 1 0 / d 1 0 - d 0 0 - d 1 1) / d 1 0
      refine ⟨d * translation t * d, Set.mul_mem_mul (Set.mul_mem_mul hd (mem t)) hd, ?_⟩
      simp [Matrix.mul_apply, t]
      field
    have factor : g = translation ((g 0 0 - h 0 0) / g 1 0) * h *
        translation ((g 1 1 - h 1 1) / g 1 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct] <;>
        grind [det_eq g, det_eq h]
    rw [factor, pow_succ, pow_succ', pow_three']
    exact Set.mul_mem_mul (Set.mul_mem_mul (mem _) h_mem) (mem _)
  refine Set.eq_univ_of_forall fun g ↦ ?_
  by_cases hg : g 1 0 = 0
  · have turned : g * d⁻¹ ∈ A ^ 5 := generic _ <| by
      simpa [Matrix.mul_apply, Matrix.adjugate_fin_two, hg, lower] using by grind [det_eq g]
    exact ⟨_, turned, d, hd, inv_mul_cancel_right g d⟩
  · exact ⟨g, generic g hg, translation 0, mem 0, by simp⟩

theorem log_two_mul_card_le : log (2 * Fintype.card SL(2, ZMod p)) ≤ 5 * log p := by
  have p_pos := NeZero.pos p
  have card_le : Fintype.card SL(2, ZMod p) ≤ p ^ 4 := by
    simpa using (Nat.card_le_card_of_injective (fun g : SL(2, ZMod p) ↦ g.1)
      Subtype.val_injective).trans_eq Matrix.card_matrix
  grw [card_le, Nat.ofNat_le_cast.2 (Fact.out : p.Prime).two_le, Nat.cast_pow, ← pow_succ',
    log_pow]
  norm_num

def IsBadlyApproximable (κ : ℝ) (a : ZMod p) : Prop :=
  ∀ (s : ℕ) (u : ℤ), 0 < s → u ≠ 0 → u = s * a → κ * p ≤ s * |u|

variable {κ : ℝ} (nonneg : 0 ≤ κ)

open Classical in
include nonneg in

theorem card_not_isBadlyApproximable_le (le_one : κ ≤ 1) :
    #{a : ZMod p | ¬IsBadlyApproximable κ a} ≤ 2 * κ * p * (1 + log p) := by

  let m (s : ℕ) := ⌊κ * p / s⌋₊
  let pairs := (Icc 1 p).sigma fun s ↦ (Icc (-m s : ℤ) (m s)).erase 0
  have quotient (a : ZMod p) (ha : ¬IsBadlyApproximable κ a) : ∃ x ∈ pairs, x.2 / x.1 = a := by
    obtain ⟨s, s_pos, u, u_ne, eq, lt⟩ := by simpa [IsBadlyApproximable, -Int.cast_abs] using ha
    have u_le : |u| ≤ m s := by
      rw [Int.natCast_floor_eq_floor (by positivity), Int.le_floor]
      exact (le_div_iff₀' (by positivity)).2 lt.le
    have s_lt : s < p := by
      grw [le_one, one_mul, ← Int.one_le_abs u_ne] at lt
      simpa using lt
    exact ⟨⟨s, u⟩, by grind, by
      simp [eq, ZMod.natCast_eq_zero_iff, Nat.not_dvd_of_pos_of_lt s_pos s_lt]⟩
  calc _ ≤ (#(pairs) : ℝ) :=
        mod_cast card_le_card_of_surjOn _ fun a ha ↦ quotient a (mem_filter.1 ha).2
    _ = ∑ s ∈ Icc 1 p, 2 * (m s : ℝ) := by
        norm_cast
        grind [card_sigma, Int.card_Icc]
    _ ≤ ∑ s ∈ Icc 1 p, 2 * (κ * p / s) := by grw [Nat.floor_le (by positivity)]
    _ = 2 * κ * p * harmonic p := by simp [harmonic_eq_sum_Icc, mul_sum, div_eq_mul_inv, mul_assoc]
    _ ≤ _ := by grw [harmonic_le_one_add_log]

include nonneg in

theorem exists_isBadlyApproximable_mul_eq (small : 8 * (1 + log p) * κ ≤ 1) {x : ZMod p}
    (ne : x ≠ 0) : ∃ a b, IsBadlyApproximable κ a ∧ IsBadlyApproximable κ b ∧ a * b = x := by

  classical
  let B : Finset (ZMod p) := {a | ¬IsBadlyApproximable κ a}
  have few : #B * 4 ≤ p := by
    rify
    grw [card_not_isBadlyApproximable_le nonneg (by nlinarith [log_natCast_nonneg p])]
    linear_combination (p : ℝ) * small
  obtain ⟨a, -, ha⟩ :=
    exists_mem_notMem_of_card_lt_card (s := insert 0 (B ∪ B.image (x / ·))) (t := univ) <| by
    grw [card_insert_le, card_union_le, card_image_le, card_univ, ZMod.card]
    grind [(Fact.out : p.Prime).two_le]
  obtain ⟨a_ne, notMem, div_notMem⟩ : a ≠ 0 ∧ a ∉ B ∧ x / a ∉ B := by
    grind [div_div_cancel₀ (b := a) ne]
  exact ⟨a, x / a, by simpa [B] using notMem, by simpa [B] using div_notMem, mul_div_cancel₀ x a_ne⟩

variable (one_mem : 1 ∈ A) (upper : translation 1 ∈ A) (lower : (translation 1).transpose ∈ A)
include one_mem upper lower

include nonneg in

theorem exists_mem_pow_row_eq {a : ZMod p} (ha : IsBadlyApproximable κ a) {n s t u v : ℕ}
    (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) (det : s * u + t * v = p)
    (u_eq : u = t * a) (v_eq : v = s * -a) (small : u + v ≤ (1 + κ) ^ n) :
    ∃ h ∈ A ^ n, h 1 0 = v ∧ h 1 1 = u := by
  induction n generalizing s t u v with
  | zero => exact absurd (mod_cast small.trans_eq (pow_zero _)) (by omega : ¬u + v ≤ 1)
  | succ n ih =>

    have shrinks {r x y : ℕ} (pos : 0 < r) (large : κ * p ≤ r * x) (le : r * y ≤ p)
        (sum_le : x + y ≤ (1 + κ) ^ (n + 1)) : y ≤ (1 + κ) ^ n := by
      have ratio : r * (κ * y) ≤ r * x := by grw [← large, ← le, mul_left_comm, Nat.cast_mul]
      refine le_of_mul_le_mul_left (a := 1 + κ) ?_ (by positivity)
      grw [← pow_succ', ← sum_le, ← le_of_mul_le_mul_left ratio (by positivity), one_add_mul, add_comm]
    have u_large : κ * p ≤ t * u := by simpa using ha t u ht (by omega) (by simpa)
    have v_large : κ * p ≤ s * v := by simpa using ha s (-v) hs (by omega) (by simp [v_eq])
    have v_le : v ≤ (1 + κ) ^ n := shrinks ht u_large (by omega) small
    have u_le : u ≤ (1 + κ) ^ n := shrinks hs v_large (by omega) (by rwa [add_comm])

    obtain lt | rfl | lt := lt_trichotomy u v
    · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le lt.le
      have rest : (s + t) * u + t * w = p ∧ w = (s + t : ℕ) * -a := by grind
      obtain ⟨h, mem, row⟩ : ∃ h ∈ A ^ n, h 1 0 = w ∧ h 1 1 = u :=
        ih (by omega) ht hu (by omega) rest.1 u_eq rest.2 (mod_cast v_le)
      exact ⟨_, Set.mul_mem_mul mem lower, by simp [Matrix.mul_apply, row, add_comm]⟩
    ·
      have prime : ((s + t) * u).Prime := by simpa [add_mul, det] using Fact.out
      obtain rfl : u = 1 := (Nat.prime_mul_iff.1 prime).elim (·.2) (by omega)
      exact ⟨_, Set.subset_pow one_mem n.succ_ne_zero lower, by simp⟩
    · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' lt.le
      have rest : s * w + (s + t) * v = p ∧ w = (s + t : ℕ) * a := by grind
      obtain ⟨h, mem, row⟩ : ∃ h ∈ A ^ n, h 1 0 = v ∧ h 1 1 = w :=
        ih hs (by omega) (by omega) hv rest.1 rest.2 v_eq (mod_cast u_le)
      exact ⟨_, Set.mul_mem_mul mem upper, by simp [Matrix.mul_apply, row, add_comm]⟩

variable (inv_mem : A⁻¹ ⊆ A)
include inv_mem

theorem pow_eq_univ_of_triangular (triangular : ∀ x ≠ 0, ∃ b ∈ A, b 1 0 = 0 ∧ b 1 1 = x) :
    A ^ 36 = Set.univ := by

  have square (x : ZMod p) : translation (x ^ 2) ∈ A ^ 3 := by
    obtain rfl | ne := eq_or_ne x 0
    · simpa using Set.one_mem_pow one_mem
    obtain ⟨b, hb, zero, rfl⟩ := triangular x ne
    have conj : translation (b 1 1 ^ 2) = b⁻¹ * translation 1 * b := by
      rw [b.inv_mul_translation_mul zero, mul_one]
    rw [conj, pow_three']
    exact Set.mul_mem_mul (Set.mul_mem_mul (inv_mem (by simpa)) upper) hb
  have short (t : ZMod p) : translation t ∈ A ^ 6 := by
    obtain ⟨x, y, rfl⟩ := t.sq_add_sq
    rw [AddChar.map_add_eq_mul, pow_add A 3 3]
    exact Set.mul_mem_mul (square x) (square y)
  rw [pow_mul A 6 6]
  exact pow_six_eq_univ_of_translation_mem (Set.subset_pow one_mem (by simp) lower) (by simp) short

theorem pow_eq_univ_of_translation_mem {D : ℕ} (hD : 660 * (1 + log p) ^ 2 ≤ D) :
    A ^ D = Set.univ := by

  have log_nonneg := log_natCast_nonneg p
  let κ := (8 * (1 + log p))⁻¹
  let n := ⌊8 * (1 + log p) ^ 2⌋₊
  have enough : p ≤ (1 + κ) ^ n := by

    grw [← log_le_log_iff (mod_cast NeZero.pos p) (by positivity), log_pow,
      ← le_log_one_add_of_nonneg (by positivity), ← Nat.sub_one_lt_floor]
    simp only [κ, field]
    linarith

  have euclid {a} (ne : a ≠ 0) (ha : IsBadlyApproximable κ a) :
      ∃ b ∈ A ^ (n + 1), b 1 0 = 0 ∧ b 1 1 = a := by
    have sum_eq : a.val + (-a).val = p := by simp [ZMod.neg_val, ne, a.val_le]
    obtain ⟨h, mem, row⟩ : ∃ h ∈ A ^ n, h 1 0 = (-a).val ∧ h 1 1 = a.val :=
      exists_mem_pow_row_eq (by positivity) one_mem upper lower ha one_pos one_pos
        (hu := by simpa) (hv := by simpa) (det := by omega) (u_eq := by simp) (v_eq := by simp)
        (small := by rwa [← Nat.cast_add, sum_eq])
    exact ⟨_, Set.mul_mem_mul mem lower, by simp [Matrix.mul_apply, row]⟩
  have triangular (x) (ne : x ≠ 0) : ∃ b ∈ A ^ ((n + 1) * 2), b 1 0 = 0 ∧ b 1 1 = x := by
    obtain ⟨a, a', ha, ha', rfl⟩ :=
      exists_isBadlyApproximable_mul_eq (κ := κ) (by positivity) mul_inv_le_one ne
    obtain ⟨b, hb, row⟩ := euclid (left_ne_zero_of_mul ne) ha
    obtain ⟨b', hb', row'⟩ := euclid (right_ne_zero_of_mul ne) ha'
    rw [pow_mul, sq]
    exact ⟨_, Set.mul_mem_mul hb hb', by simp [Matrix.mul_apply, row, row']⟩
  have subset : A ⊆ A ^ ((n + 1) * 2) := Set.subset_pow one_mem (by omega)

  have le : (n + 1) * 2 * 36 ≤ D := by
    rify
    grw [Nat.floor_le (by positivity)]
    linarith [sq_nonneg (log p)]
  grw [← Set.univ_subset_iff, ← le, pow_mul, pow_eq_univ_of_triangular (subset one_mem)
    (subset upper) (subset lower) (by grw [← inv_pow, inv_mem]) triangular]

end Modular
