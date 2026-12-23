import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S32Isogeny

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Serre/Abel/Weight.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane Matrix Real Modular Finset

theorem Matrix.adjugate_fin_two_eq_trace_smul_sub {R : Type*} [CommRing R]
    (Y : Matrix (Fin 2) (Fin 2) R) : Y.adjugate = Y.trace • 1 - Y := by
  simp [← Matrix.ext_iff, adjugate_fin_two, trace_fin_two]

namespace Serre

variable {p : ℕ}

def detPairing : LinearMap.BilinForm (ZMod p) (MatMod p) where
  toFun ψ := traceLinearMap _ _ _ ∘ₗ .mulRight _ ψ.adjugate
  map_add' := by
    simp [LinearMap.ext_iff, adjugate_fin_two_eq_trace_smul_sub, add_smul, add_sub_add_comm,
      mul_add]
  map_smul' := by simp [LinearMap.ext_iff, adjugate_smul]

theorem detPairing_apply (ψ X : MatMod p) : detPairing ψ X = (X * ψ.adjugate).trace := rfl

theorem detPairing_fin_two (ψ X : MatMod p) :
    detPairing ψ X = X 0 0 * ψ 1 1 + X 1 1 * ψ 0 0 - X 0 1 * ψ 1 0 - X 1 0 * ψ 0 1 := by
  simp [detPairing_apply, trace_fin_two, Matrix.mul_apply, adjugate_fin_two]
  ring

noncomputable def decay (T : ℝ) (m : ℕ) : ℝ := exp (-2 * π * m / T)

theorem decay_pos (T : ℝ) (m : ℕ) : 0 < decay T m := exp_pos _

open Classical in

noncomputable def isogenyWeight (ψ : MatMod p) (T : ℕ) (X : MatMod p) (m : ℕ) : ℝ :=
  (if X ∈ (detPairing ψ).ker then decay T m else 0) +
    if X ∈ ZMod p ∙ ψ then T ^ 2 / p * decay (p ^ 2 / T) m else 0

variable {T : ℕ} {ψ A : MatMod p}

theorem isogenyWeight_inv_mul (g : SpecialLinearGroup (Fin 2) (ZMod p)) (X : MatMod p) (m : ℕ) :
    isogenyWeight ψ T (g⁻¹.1 * X) m = isogenyWeight (g.1 * ψ) T X m := by
  have pairing : detPairing ψ (g⁻¹.1 * X) = detPairing (g.1 * ψ) X := by
    simp only [detPairing_apply, adjugate_mul_distrib, ← mul_assoc, trace_mul_cycle X, g.coe_inv]
  have multiple (t : ZMod p) : t • ψ = g⁻¹.1 * X ↔ t • (g.1 * ψ) = X := by
    rw [← mul_smul_comm]
    exact Units.eq_inv_mul_iff_mul_eq g.toGL
  classical
  simp only [isogenyWeight, LinearMap.mem_ker, pairing, Submodule.mem_span_singleton, multiple]

theorem sum_gaussian_le {b : ℝ} (hb : 0 < b) (M : ℕ) :
    ∑ k ∈ Icc 1 M, exp (-(π / b ^ 2) * k ^ 2) ≤ b / 2 := by
  let f (x : ℝ) := exp (-(π / b ^ 2) * x ^ 2)
  have antitone : AntitoneOn f (Set.Icc 0 M) := fun x ⟨hx, _⟩ y _ le ↦ by
    simp only [f, neg_mul]
    gcongr
  calc _ = ∑ k ∈ range M, f (k + 1 : ℕ) := by
        rw [range_eq_Ico, sum_Ico_add' (fun k : ℕ ↦ f k), Ico_add_one_right_eq_Icc]
    _ ≤ ∫ x in Set.Ioi 0, f x := antitone.sum_range_le_integral
        (integrableOn_Ioi_exp_neg_mul_sq_iff.2 (by positivity)) fun _ _ ↦ exp_nonneg _
    _ = b / 2 := by rw [integral_gaussian_Ioi, div_div_cancel₀ pi_ne_zero, sqrt_sq hb.le]

variable [Fact p.Prime]

open Classical in

theorem sum_decay_multiples_le {V : Submodule (ZMod p) (MatMod p)} {T b : ℝ} {d : ℕ} (pos : 0 < T)
    (hT : T ≤ p ^ 2) (hb : 1 ≤ b) (hd : 1 ≤ d) (le : A ∈ V → T ≤ b ^ 2 * d) (M : ℕ) :
    ∑ k ∈ Icc 1 M with k • A ∈ V, decay T (k ^ 2 * d) ≤ b / 2 := by

  obtain ⟨e, e_pos, T_le, dvd⟩ : ∃ e : ℕ, 0 < e ∧ T ≤ e ^ 2 * (b ^ 2 * d) ∧
      ∀ k : ℕ, k • A ∈ V → e ∣ k := by
    by_cases mem : A ∈ V
    · exact ⟨1, one_pos, by simpa using le mem, by simp⟩
    refine ⟨p, NeZero.pos p, by grw [← hb, ← hd]; simpa, fun k hk ↦ ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    exact by_contra fun ne ↦ mem ((V.smul_mem_iff ne).1 (by rwa [Nat.cast_smul_eq_nsmul]))
  calc _ ≤ ∑ k ∈ Icc 1 M with e ∣ k, decay T (k ^ 2 * d) := by
        gcongr with k
        · exact fun _ _ _ ↦ (decay_pos ..).le
        · exact dvd k
    _ ≤ ∑ l ∈ Icc 1 M, exp (-(π / b ^ 2) * l ^ 2) := by

        grw [sum_Icc_filter_dvd_le (fun _ ↦ (decay_pos ..).le) e_pos]
        unfold decay
        gcongr with l
        grw [neg_mul, neg_mul, neg_div, T_le, ← one_le_two (α := ℝ)]
        exact le_of_eq (by push_cast; field)
    _ ≤ b / 2 := sum_gaussian_le (by positivity) M

theorem sum_isogenyWeight_multiples_le (hT : 1 ≤ T) (hTp : T ^ 2 ≤ p) {c d : ℕ} (hc : 1 ≤ c)
    (hd : 1 ≤ d) (orthogonal : detPairing ψ A = 0 → T ≤ c ^ 2 * d)
    (parallel : A ∈ ZMod p ∙ ψ → T ^ 3 ≤ c ^ 2 * d) (M : ℕ) :
    ∑ k ∈ Icc 1 M, isogenyWeight ψ T (k • A) (k ^ 2 * d) ≤ c := by

  classical
  have p_pos := NeZero.pos p
  let θ (V : Submodule (ZMod p) (MatMod p)) (R : ℝ) :=
    ∑ k ∈ Icc 1 M with k • A ∈ V, decay R (k ^ 2 * d)
  have hyperplane : θ (detPairing ψ).ker T ≤ c / 2 :=
    sum_decay_multiples_le (by positivity) (mod_cast (by nlinarith : T ≤ p ^ 2))
      (mod_cast hc) hd (mod_cast orthogonal) M
  have line : θ (ZMod p ∙ ψ) (p ^ 2 / T) ≤ c * p / T ^ 2 / 2 := by
    have one_le : (1 : ℝ) ≤ c * p / T ^ 2 :=
      (one_le_div (by positivity)).2 (mod_cast (by nlinarith : T ^ 2 ≤ c * p))
    refine sum_decay_multiples_le (by positivity) (by grw [← hT]; simp) one_le hd (fun mem ↦ ?_) M
    field_simp
    exact mod_cast parallel mem
  calc _ = θ (detPairing ψ).ker T + T ^ 2 / p * θ (ZMod p ∙ ψ) (p ^ 2 / T) := by
        simp only [θ, isogenyWeight, sum_add_distrib, ← sum_filter, mul_sum]
    _ ≤ c / 2 + T ^ 2 / p * (c * p / T ^ 2 / 2 : ℝ) := by grw [hyperplane, line]
    _ = c := by field

theorem isogenyWeight_le (hT : 1 ≤ T) (hTp : T ^ 2 ≤ p) {m : ℕ} (hm : 0 < m) :
    isogenyWeight ψ T A m ≤ 2 * (p ^ 2 / m) ^ 5 := by

  have p_pos := NeZero.pos p
  have decay_le {R : ℝ} (pos : 0 < R) (le : R ≤ p ^ 2) : decay R m ≤ (p ^ 2 / m) ^ 5 := by
    grw [decay, neg_mul, neg_mul, neg_div, exp_neg, ← pow_div_factorial_le_exp _ (by positivity) 5,
      le, ← two_le_pi]
    field_simp
    norm_num [Nat.factorial]
  have hyperplane : decay T m ≤ (p ^ 2 / m) ^ 5 :=
    decay_le (by positivity) (mod_cast (by nlinarith : T ≤ p ^ 2))
  have line : T ^ 2 / p * decay (p ^ 2 / T) m ≤ (p ^ 2 / m) ^ 5 := by
    grw [decay_le (by positivity) (by grw [← hT]; simp), ← Nat.cast_pow T, hTp]
    simp [p_pos.ne']
  unfold isogenyWeight
  split_ifs <;> linarith [show 0 ≤ (p ^ 2 / m : ℝ) ^ 5 by positivity]

end Serre
