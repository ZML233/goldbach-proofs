import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S39Series
import Conjectures.PaperProblems.SerreTorsionUniform.S20LineUnit

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Serre/Abel/Pole.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Matrix Modular Finset Real
open scoped MatrixGroups

namespace Serre

theorem sum_mul_exp_neg_le {x : ℝ} (hx : 0 < x) (s : Finset ℕ) :
    ∑ d ∈ s, d * exp (-2 * x * d) ≤ 1 / (2 * x) ^ 2 :=
  calc _ ≤ exp (-2 * x) / (1 - exp (-2 * x)) ^ 2 := by
        simpa only [← exp_nat_mul, mul_comm] using sum_le_hasSum s (fun d _ ↦ by positivity)
          (hasSum_coe_mul_geometric_of_norm_lt_one (r := exp (-2 * x)) (by simpa))
    _ = 1 / (2 * sinh x) ^ 2 := by

        rw [← inv_div, one_div, inv_injective.eq_iff, sinh_eq, neg_mul, exp_neg, exp_neg, two_mul x,
          exp_add]
        field
    _ ≤ _ := by grw [← self_le_sinh_iff.2 hx.le]

theorem sum_sum_mul_decay_le {T : ℝ} (hT : 0 < T) {s : Finset ℕ} (pos : ∀ a ∈ s, 0 < a)
    (t : Finset ℕ) : ∑ a ∈ s, ∑ d ∈ t, d * decay T (a * d) ≤ T ^ 2 / 2 :=

  calc _ ≤ ∑ a ∈ s, 1 / (a : ℝ) ^ 2 * (T ^ 2 / (4 * π ^ 2)) := sum_le_sum fun a ha ↦ by
        convert sum_mul_exp_neg_le (x := π * a / T) (by positivity [pos a ha]) t using 2
        · push_cast [decay]
          ring_nf
        · field
    _ ≤ _ := by
        grw [← sum_mul, sum_le_hasSum _ (fun _ _ ↦ by positivity) hasSum_zeta_two]
        field_simp
        norm_num

noncomputable abbrev lambertSum {ι : Type*} (T : ℝ) (a d : ι → ℕ) (s : Finset ι) : ℝ :=
  ∑ i ∈ s, d i * decay T (a i * d i)

variable {p : ℕ} [Fact p.Prime] {ψ : MatMod p}

section Families

variable {T : ℝ} (hT : 0 < T) {ι : Type*} {s : Finset ι} {a d : ι → ℕ}
include hT

theorem lambertSum_le {κ : Type*} [Fintype κ] (label : ι → κ) (k l : ℕ) [NeZero k] [NeZero l]
    (le : ∀ i ∈ s, k ≤ a i ∧ l ≤ d i) (injOn : Set.InjOn (fun i ↦ (label i, a i / k, d i / l)) s) :
    lambertSum T a d s ≤ Fintype.card κ * (T ^ 2 / (k ^ 2 * l)) := by

  classical
  obtain ⟨hk, hl⟩ := And.intro (NeZero.pos k) (NeZero.pos l)
  have term_le (i) (hi : i ∈ s) : d i * decay T (a i * d i) ≤
      2 * l * ((d i / l : ℕ) * decay (T / (k * l)) (a i / k * (d i / l))) := by
    have upper : d i ≤ 2 * l * (d i / l) := by
      nlinarith [Nat.div_pos (le i hi).2 hl, Nat.lt_mul_div_succ (d i) hl]
    have lower : k * (a i / k) * (l * (d i / l)) ≤ a i * d i := by
      grw [Nat.mul_div_le, Nat.mul_div_le]
    grw [decay, neg_mul, neg_mul, neg_div, ← lower, upper]
    exact le_of_eq (by push_cast [decay, ← mul_div_assoc, div_div_eq_mul_div]; ring_nf)
  calc _ ≤ ∑ _ : κ, ∑ A ∈ s.image (a · / k), ∑ D ∈ s.image (d · / l),
          2 * l * (D * decay (T / (k * l)) (A * D)) := by
        simp only [← sum_product']
        exact sum_le_sum_of_injOn _ injOn (by grind) term_le fun _ _ _ ↦ by
          unfold decay
          positivity
    _ ≤ ∑ _ : κ, 2 * l * ((T / (k * l)) ^ 2 / 2) := by
        simp only [← mul_sum]
        grw [sum_sum_mul_decay_le (by positivity)
          (forall_mem_image.2 fun i hi ↦ Nat.div_pos (le i hi).1 hk)]
    _ = _ := by simp [field]

theorem lambertSum_le_of_lt {l : ℕ} [NeZero l] (mem : ∀ i ∈ s, a i ∈ Ioo 0 l)
    (injOn : Set.InjOn (fun i ↦ (a i, d i / l)) s) :
    lambertSum T a d s ≤ T ^ 2 / l + l ^ 2 := by
  have high : lambertSum T a d {i ∈ s | l ≤ d i} ≤ T ^ 2 / l := by
    simpa using lambertSum_le hT (fun _ ↦ ()) 1 l (s := {i ∈ s | l ≤ d i}) (by grind)
      (by grind [Set.InjOn])

  have few : #{i ∈ s | ¬l ≤ d i} ≤ #(range l) :=
    card_le_card_of_injOn a (fun i ↦ by grind) (by grind [Set.InjOn, Nat.div_eq_of_lt])
  have small (i) (hi : i ∈ {i ∈ s | ¬l ≤ d i}) : d i * decay T (a i * d i) ≤ l := by
    grw [decay, exp_le_one_iff.2 (by simp [neg_div]; positivity), mul_one,
      show d i ≤ l by grind]
  have low : lambertSum T a d {i ∈ s | ¬l ≤ d i} ≤ l ^ 2 := by
    grw [lambertSum, sum_le_card_nsmul _ _ _ small, nsmul_eq_mul, few, card_range, sq]
  grw [← high, ← low, sum_filter_add_sum_filter_not]

variable (ψ) in

def triangularExcess : ℕ := if ψ 1 0 ≠ 0 ∨ ψ 0 0 = 0 ∧ ψ 1 1 ≠ 0 then 1 else p

variable {b : ι → ZMod p} (pos : ∀ i ∈ s, 1 ≤ a i ∧ 1 ≤ d i)
  (distinct : Set.InjOn (fun i ↦ (b i, a i, d i)) s)
include pos distinct

theorem lambertSum_le_of_orthogonal
    (orthogonal : ∀ i ∈ s, detPairing ψ !![a i, b i; 0, d i] = 0) :
    lambertSum T a d s ≤ triangularExcess ψ * T ^ 2 := by
  have linear (i) (hi : i ∈ s) : a i * ψ 1 1 + d i * ψ 0 0 = b i * ψ 1 0 := by
    simpa [detPairing_fin_two, sub_eq_zero] using orthogonal i hi
  unfold triangularExcess
  split_ifs with transversal
  · by_cases lower : ψ 1 0 = 0
    ·
      have dvd (i) (hi : i ∈ s) : p ∣ a i := by grind [ZMod.natCast_eq_zero_iff]
      have injOn : Set.InjOn (fun i ↦ (b i, a i / p, d i / 1)) s := by
        grind [Set.InjOn, Nat.div_left_inj]
      calc _ ≤ p * (T ^ 2 / (p ^ 2 * 1)) := by
            simpa using lambertSum_le hT b p 1 (by grind [→ Nat.le_of_dvd]) injOn
        _ ≤ _ := by simp [field, Nat.cast_inv_le_one]
    ·
      simpa using lambertSum_le hT (fun _ ↦ ()) 1 1 pos (by grind [Set.InjOn])
  ·
    simpa using lambertSum_le hT b 1 1 pos (by simpa)

theorem lambertSum_le_of_mem_span
    (multiple : ∀ i ∈ s, !![(a i : ZMod p), b i; 0, d i] ∈ ZMod p ∙ ψ) :
    lambertSum T a d s ≤ triangularExcess ψ * (2 * T ^ 2 / p ^ 2 + p) := by
  obtain ⟨t, entries⟩ : ∃ t : ι → ZMod p, ∀ i ∈ s,
      (a i = t i * ψ 0 0 ∧ b i = t i * ψ 0 1) ∧ 0 = t i * ψ 1 0 ∧ d i = t i * ψ 1 1 := by
    choose! t ht using fun i hi ↦ Submodule.mem_span_singleton.1 (multiple i hi)
    exact ⟨t, by simpa [← Matrix.ext_iff, eq_comm] using ht⟩

  have determined : Set.InjOn (fun i ↦ (t i, a i / p, d i / p)) s := by
    have ext {v w : ℕ} (div : v / p = w / p) (mod : (v : ZMod p) = w) : v = w :=
      Nat.ext_div_modEq div ((ZMod.natCast_eq_natCast_iff ..).1 mod)
    exact fun i hi j hj eq ↦ distinct hi hj (by grind)
  have le_of_zero (i) (hi : i ∈ s) (zero : (a i : ZMod p) = 0) : p ≤ a i :=
    Nat.le_of_dvd (pos i hi).1 ((ZMod.natCast_eq_zero_iff ..).1 zero)
  unfold triangularExcess
  split_ifs with transversal
  ·
    have solved (i) (hi : i ∈ s) : (a i : ZMod p) = 0 ∧ t i = d i / ψ 1 1 := by
      obtain ⟨⟨ha, -⟩, zero, hd⟩ := entries i hi
      obtain lower | ⟨upper : ψ 0 0 = 0, corner : ψ 1 1 ≠ 0⟩ := transversal
      · have t_zero : t i = 0 := by simpa [lower] using zero
        simp [ha, hd, t_zero]
      · simp [ha, hd, upper, corner]
    have injOn : Set.InjOn (fun i ↦ ((), a i / p, d i / 1)) s :=
      fun i hi j hj eq ↦ determined hi hj (by grind)
    grw [← le_add_of_nonneg_right (by positivity), ← one_le_two (α := ℝ)]
    simpa using lambertSum_le hT _ p 1
      (fun i hi ↦ ⟨le_of_zero i hi (solved i hi).1, (pos i hi).2⟩) injOn

  have wide : lambertSum T a d {i ∈ s | p ≤ a i} ≤ p * (T ^ 2 / p ^ 2) := by
    simpa using lambertSum_le hT t p 1 (s := {i ∈ s | p ≤ a i}) (by grind)
      (by grind [Set.InjOn])

  set s' := {i ∈ s | ¬p ≤ a i}
  have t_eq (i) (hi : i ∈ s') : t i = a i / ψ 0 0 := by
    obtain ⟨hi, lt⟩ := mem_filter.1 hi
    have ne : (a i : ZMod p) ≠ 0 := mt (le_of_zero i hi) lt
    grind [entries i hi]
  have narrow : lambertSum T a d s' ≤ T ^ 2 / p + p ^ 2 :=
    lambertSum_le_of_lt hT (by grind) fun i hi j hj eq ↦
      determined (mem_of_mem_filter i hi) (mem_of_mem_filter j hj) (by grind)
  calc _ ≤ p * (T ^ 2 / p ^ 2) + (T ^ 2 / p + p ^ 2) := by
        grw [← wide, ← narrow, sum_filter_add_sum_filter_not]
    _ = _ := by field [NeZero.ne p]

omit hT in

theorem sum_mul_isogenyWeight_le {T : ℕ} (hT : 1 ≤ T) (hTp : T ^ 2 ≤ p) :
    ∑ i ∈ s, d i * isogenyWeight ψ T !![a i, b i; 0, d i] (a i * d i) ≤
      4 * p * triangularExcess ψ := by

  classical
  have p_pos := NeZero.pos p
  let X (i) : MatMod p := !![a i, b i; 0, d i]
  let S₀ := lambertSum T a d {i ∈ s | X i ∈ (detPairing ψ).ker}
  let S₁ := lambertSum (p ^ 2 / T) a d {i ∈ s | X i ∈ ZMod p ∙ ψ}
  set α := triangularExcess ψ
  have orthogonal : S₀ ≤ α * T ^ 2 :=
    lambertSum_le_of_orthogonal (by positivity) (by grind)
      (distinct.mono (filter_subset _ s)) fun i hi ↦ (mem_filter.1 hi).2
  have multiple : S₁ ≤ α * (2 * (p ^ 2 / T) ^ 2 / p ^ 2 + p) :=
    lambertSum_le_of_mem_span (by positivity) (by grind)
      (distinct.mono (filter_subset _ s)) fun i hi ↦ (mem_filter.1 hi).2
  calc _ = S₀ + T ^ 2 / p * S₁ := by
        simp only [isogenyWeight, mul_add, sum_add_distrib, mul_ite, mul_zero, ← sum_filter,
          mul_left_comm _ (T ^ 2 / p : ℝ), ← mul_sum, S₀, S₁, X]
    _ ≤ α * (T ^ 2 + (2 * p + T ^ 2)) := by
        grw [orthogonal, multiple]
        exact le_of_eq (by field)
    _ ≤ _ := by
        grw [← Nat.cast_pow T 2, hTp]
        exact le_of_eq (by ring)

end Families

theorem exists_triangularExcess_eq_one (hψ : ψ ≠ 0) :
    ∃ v ≠ 0, ∀ g : MatMod p, (g *ᵥ v) 1 ≠ 0 → triangularExcess (g * ψ) = 1 := by

  by_cases! first : ψ.col 0 ≠ 0
  · exact ⟨ψ.col 0, first, fun g lower ↦ ite_eq_left (.inl lower)⟩
  have second : ψ.col 1 ≠ 0 := fun second ↦ hψ (ext_col (Fin.forall_fin_two.2 ⟨first, second⟩))
  exact ⟨ψ.col 1, second, fun g lower ↦
    ite_eq_left (.inr ⟨show (g *ᵥ ψ.col 0) 0 = 0 by simp [first], lower⟩)⟩

theorem BorcherdsInput.cuspOrder_le {T : ℕ} (F : BorcherdsInput T ψ) (g : SL(2, ZMod p)) :
    2 * F.cuspOrder g ≤ F.poleOrderBound * (p * triangularExcess (g.1 * ψ)) := by

  set χ := g.1 * ψ
  set N := F.poleOrderBound
  have multiplicity_le (a d b) :
      F.graphMultiplicity g a d b ≤ N / 50 * isogenyWeight χ T !![a, b; 0, d] (a * d) := by
    grw [graphMultiplicity, F.c_le_poleOrderBound_div_mul, isogenyWeight_inv_mul]
  have weights_le : ∑ i ∈ F.m₀.underHyperbola ×ˢ univ,
      i.1.2 * isogenyWeight χ T !![i.1.1, i.2; 0, i.1.2] (i.1.1 * i.1.2) ≤
        4 * p * triangularExcess χ :=
    sum_mul_isogenyWeight_le (by grind [Nat.mem_underHyperbola]) Prod.swap_injective.injOn
      F.one_le F.le_p
  have order_le : (F.cuspOrder g : ℝ) ≤ N / 50 * (4 * p * triangularExcess χ) := by
    grw [← weights_le, cuspOrder, sum_product, Nat.cast_sum]
    simp only [Nat.cast_sum, Nat.cast_mul, mul_sum, mul_left_comm (N / 50 : ℝ)]
    gcongr
    apply multiplicity_le

  rify
  linarith [show (0 : ℝ) ≤ N * (p * triangularExcess χ) by positivity]

end Serre
