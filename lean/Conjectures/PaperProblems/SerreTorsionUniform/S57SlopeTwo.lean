import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S36SecondCoeff
import Conjectures.PaperProblems.SerreTorsionUniform.S58WittVanishingOnLine

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Vojta/Abc/SlopeTwo.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

noncomputable section

namespace Abc

namespace SlopeTwo

section Roots

open Valuation WittVector Real

variable {p : ℕ} [Fact p.Prime] {K S : Type} [Field K] [CommRing S] [Algebra K S]
  {v : Valuation S NNReal} [v.IsTrivialOn K] [CharP S p] {i : ℕ} {s : ℝ}

variable (not_dvd : ¬ p ∣ i + 1) (hs : 0 ≤ s) {d : ℝ} {u : (WittVector p S)ˣ}
  (eq : log (v (u.val.coeff 0)) = s - d) (hu : v.WittSizeLE K 2 s (u.val ^ (i + 1)))
include not_dvd hs eq hu

theorem isIsobaricWithPole_of_pow_mul {b : WittVector p S}
    (hub : v.WittSizeLE K 2 s (u.val ^ i * b))
    (hb : v.WittSizeLE K 2 s (b ^ (i + 1))) {τ : ℝ} (le_τ : i * d ≤ τ) :
    b.IsIsobaricWithPole (v.ball K) 2 s τ := by
  refine isIsobaricWithPole_two.2 ⟨mem_ball.2 (le_exp_of_log_le (hb.log_le_of_pow hs)), ?_⟩

  obtain ⟨t, ht, htb, u_le, b_le⟩ : ∃ t : WittVector p S,
      v.WittSizeLE K 2 s (t ^ (i + 1)) ∧ v.WittSizeLE K 2 s (t ^ i * b) ∧
      v (u.val.coeff 0) ≤ v (t.coeff 0) ∧ v (b.coeff 0) ≤ v (t.coeff 0) := by
    obtain le | le := le_total (v (b.coeff 0)) (v (u.val.coeff 0))
    · exact ⟨u, hu, hub, le_rfl, le⟩
    · exact ⟨b, hb, by rwa [← pow_succ], le, le_rfl⟩
  set σ := log (v (t.coeff 0))
  have u_pos : 0 < v (u.val.coeff 0) := (apply_coeff_zero_ne_zero_of_mul_eq_one u.mul_inv).pos
  have ne : v (t.coeff 0) ≠ 0 := (u_pos.trans_le u_le).ne'
  have le_σ : s - d ≤ σ := eq ▸ log_le_log u_pos u_le

  have power : v.WittSizeLE K 2 (s - σ) (t ^ i) :=
    (ht.pow_of_pow not_dvd ne i).mono (by push_cast; linarith)
  have b_mem : b.coeff 0 ∈ v.ball K σ := (NNReal.coe_le_coe.2 b_le).trans (le_exp_log _)

  have leibniz : (t.coeff 0 ^ i) ^ p * b.coeff 1 =
      (t ^ i * b).coeff 1 - b.coeff 0 ^ p * (t ^ i).coeff 1 := by
    rw [mul_coeff_one, pow_coeff_zero]
    ring
  have product : (t.coeff 0 ^ i) ^ p * b.coeff 1 ∈ v.ball K (p * s) := by
    rw [leibniz]
    refine sub_mem (by simpa using htb 1 one_lt_two) ?_
    simpa [← mul_add] using mul_mem_ball (pow_mem_ball b_mem p) (power 1 one_lt_two)
  have quotient : b.coeff 1 ∈ v.ball K (p * (s - i * σ)) := by
    simpa [mul_mem_ball_iff, ne, σ, mul_sub] using product
  refine ball_mono ?_ quotient
  grw [nsmul_eq_mul, ← le_σ]
  gcongr
  linarith [show 0 ≤ i * s by positivity]

theorem isIsobaricWithPole_zpow_mul (hd : 0 ≤ d) {a w : WittVector p S} (ha : v.WittSizeLE K 2 s a)
    (hub : v.WittSizeLE K 2 s (u.val ^ i * (w - a))) (hb : v.WittSizeLE K 2 s ((w - a) ^ (i + 1)))
    (k : ℤ) : ((u ^ k).val * w).IsIsobaricWithPole (v.ball K) 2 (k * (s - d) + s)
      (i * d + (min |k| 1 : ℤ) * d) := by

  set τ := i * d + (min |k| 1 : ℤ) * d
  have hτ : 0 ≤ τ := by positivity
  have pole_b : (w - a).IsIsobaricWithPole (v.ball K) 2 s τ :=
    isIsobaricWithPole_of_pow_mul not_dvd hs eq hu hub hb (le_add_of_nonneg_right (by positivity))
  have pole_w : w.IsIsobaricWithPole (v.ball K) 2 s τ := by

    simpa using (ha.withPole ball_mono hτ).add ball_mono hτ pole_b
  obtain rfl | ne := eq_or_ne k 0
  · simpa using pole_w

  have excess_le : s - (i + 1) * (s - d) ≤ τ := by
    simp only [τ, min_eq_right (Int.one_le_abs ne), Int.cast_one]
    linarith [show 0 ≤ i * s by positivity]
  have root : v.WittSizeLE K 2 (k * (s - d) + τ) (u ^ k).val :=
    (hu.zpow_of_pow not_dvd k).mono (by simpa [eq] using excess_le)

  have pole_u : (u ^ k).val.IsIsobaricWithPole (v.ball K) 2 (k * (s - d)) τ := by
    refine isIsobaricWithPole_two.2 ⟨?_, by simpa using root 1 one_lt_two⟩
    exact mem_ball.2 (le_exp_of_log_le (by rw [log_coeff_zero_zpow, eq]))
  exact pole_u.mul ball_mono hτ pole_w

end Roots

section Form

open MvPolynomial WittJet

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

open Finset in

theorem encard_monomialWeight_lt (n : ℕ) :
    {α : WittIndex Unit 2 →₀ ℕ |
      α.weight (levelWeight p 2) ≤ 2 * p ∧ monomialWeight p α < n}.encard =
      (∑ j ∈ range 3, (n - j * p) : ℕ) := by

  let pairs := (range 3).sigma fun j ↦ range (n - j * p)
  let exponent (a : Σ _ : ℕ, ℕ) : WittIndex Unit 2 →₀ ℕ :=
    .single ⟨(), 0⟩ a.2 + .single ⟨(), 1⟩ a.1
  have bijective : exponent.Bijective := Function.bijective_iff_has_inverse.2
    ⟨fun α ↦ ⟨α ⟨(), 1⟩, α ⟨(), 0⟩⟩, fun _ ↦ by simp [exponent],
      fun _ ↦ by simp [exponent, Finsupp.ext_iff, Sigma.forall]⟩
  calc _ = (pairs : Set (Σ _ : ℕ, ℕ)).encard := by
        rw [← Set.encard_preimage_of_bijective bijective]
        congr 1
        ext
        simp [pairs, exponent, Finsupp.weight_single, coordWeight, levelWeight, NeZero.pos,
          Nat.lt_sub_iff_add_lt, Nat.lt_succ_iff]
    _ = _ := by simp only [Set.encard_coe_eq_coe_finsetCard, pairs, card_sigma, card_range]

theorem exists_cubic [CharP K p] : ∃ P : JetRing K Unit 2, P ≠ 0 ∧
    P ∈ totalWeightLE p K _ (3 * p) ∧ ∀ c : Fin 2,
      ∀ α ∈ (WittJet.translate 2 (fun _ ↦ (c : WittVector p K)) P).support,
        monomialWeight p α ∈ Set.Icc (2 * p) (3 * p) ∧ α.weight (levelWeight p 2) ≤ 2 * p := by

  let below (n : ℕ) :=
    {α : WittIndex Unit 2 →₀ ℕ | α.weight (levelWeight p 2) ≤ 2 * p ∧ monomialWeight p α < n}
  have fewer : 2 * (below (2 * p)).encard < (below (3 * p + 1)).encard := by
    simp only [below, encard_monomialWeight_lt, Finset.sum_range_succ, Finset.sum_range_zero]
    exact mod_cast by omega
  let shift (c : Fin 2) := WittJet.translate (K := K) 2 fun _ : Unit ↦ (c : WittVector p K)
  let condition (c : Fin 2 × below (2 * p)) := lcoeff K c.2.1 ∘ₗ (shift c.1).toLinearMap
  obtain ⟨P, mem, ne_zero, solves⟩ := exists_ne_zero_forall_eq_zero_of_card_lt condition
    (S := below (3 * p + 1)) (by simpa using fewer)
  have degree : P ∈ totalWeightLE p K _ (3 * p) := fun α hα ↦ Nat.le_of_lt_succ (mem hα).2
  refine ⟨P, ne_zero, degree, fun c α hα ↦ ?_⟩

  have level : α.weight (levelWeight p 2) ≤ 2 * p :=
    pullback_mem_weightLE_levelWeight _ (fun _ hβ ↦ (mem hβ).1) hα
  have lower : ¬ monomialWeight p α < 2 * p :=
    fun lt ↦ mem_support_iff.1 hα (solves (c, ⟨α, level, lt⟩))
  exact ⟨⟨not_lt.1 lower, translate_mem_weightLE bot_le _ degree hα⟩, level⟩

end Form

open Module Real NumberField WittVanishing OrderWithModulus WittJet

variable {r : ℕ} (hr : 2 ^ 9 ≤ r)
include hr

abbrev formBounds : FormBounds where
  m := 1
  D := 2
  j := 1
  r := r
  e := r
  e_pos := by omega
  e_le := le_rfl

open MvPolynomial Valuation FormBounds in

theorem exists_imitatesDifferential (p : ℕ) [Fact p.Prime] (hp : r < p) :
    ∃ P : JetRing (AlgebraicClosure (ZMod p)) Unit 2, (formBounds hr).ImitatesDifferential P := by
  let K := (AlgebraicClosure (ZMod p))
  obtain ⟨P, ne_zero, degree, terms⟩ := exists_cubic (p := p) (K := K)
  refine ⟨P, ne_zero, by simpa using degree, fun f S _ _ _ v U a w s hs size ↦ ?_⟩

  obtain ⟨d, log_eq⟩ : ∃ d, log (v (U.val.coeff 0)) = s - d := ⟨_, (sub_sub_cancel ..).symm⟩
  have hd : 0 ≤ d := by linarith [(size 1).log_le_of_pow hs]
  have not_dvd : ¬ p ∣ f.i + 1 := Nat.not_dvd_of_pos_of_lt f.i.val.succ_pos (hp.trans_le' f.i.2)
  set k := f.k.val
  let τ := f.i * d + (min |k| 1 : ℤ) * d
  let σ := k * (s - d) + s
  have product : ((U ^ k).val * w).IsIsobaricWithPole (v.ball K) 2 σ τ :=
    isIsobaricWithPole_zpow_mul not_dvd hs log_eq (hu := size 1) hd (ha := size 0) (hub := size 2)
      (hb := size 3) k

  let ν := f.poleExponent 2 1
  let X : ℝ := (formBounds hr).bound
  suffices value : WittJet.eval K 2 (fun _ ↦ (U ^ k).val * w) (WittJet.translate 2
      (fun _ ↦ (f.c : WittVector p K)) P) ∈ v.ball K (X ^ 2 * s * p - ν * (s - d) * p) by
    simpa [ghostComponent_zpow_mul_mem_ball_iff, log_eq, eval_translate] using value

  refine eval_mem_of_isIsobaricWithPole ball_mono (fun _ ↦ product) fun α hα ↦ ?_
  set D := monomialWeight p α
  set L := α.weight (levelWeight p 2)
  obtain ⟨⟨lower, upper⟩, level⟩ : (2 * p ≤ D ∧ D ≤ 3 * p) ∧ L ≤ 2 * p := terms f.c α hα

  let o := min (2 * k) (3 * k)
  have le_order : p * o ≤ D * k := by
    obtain neg | pos := le_total k 0
    · nlinarith [min_le_right (2 * k) (3 * k)]
    · nlinarith [min_le_left (2 * k) (3 * k)]

  have degree_le : (D * (k + 1) + p * ν : ℝ) ≤ p * X ^ 2 := by
    grw [show k ≤ r from f.k.2.2, upper, ← (formBounds hr).poleExponent_add_le f]
    exact le_of_eq (by push_cast; ring)

  have τ_eq : 2 * τ = (ν + o) * d := by
    simp [τ, ν, o, k, Chart.poleExponent, poleOrder]
    ring
  rify at le_order

  calc D • σ + L • τ ≤ D * σ + p * (2 * τ) := by
        grw [nsmul_eq_mul, nsmul_eq_mul, level, Nat.cast_mul, Nat.cast_ofNat, mul_comm 2, mul_assoc]
    _ = (D * (k + 1) + p * ν) * s + (p * o - D * k) * d - ν * (s - d) * p := by
        rw [τ_eq]
        ring
    _ ≤ X ^ 2 * s * p - ν * (s - d) * p := by linear_combination s * degree_le + d * le_order

variable {F : Type} [Field F] [NumberField F]

theorem threshold_le :
    (formBounds hr).threshold F ≤ 2 ^ r ^ 9 * (1 + log (finrank ℚ F)) ^ 2 ^ 22 := by
  have bound_le : (formBounds hr).bound ≤ 2 ^ (r * 2) :=
    calc 64 * (r + 1 * r + 3) ≤ r ^ 2 := by nlinarith only [hr]
      _ ≤ _ := by grw [pow_mul, ← r.lt_two_pow_self]
  have exponent_le : 2 ^ 48 * (r * 2) * (r * r) * (1 + 4) ^ 2 ≤ r ^ 9 :=
    calc _ ≤ (2 ^ 9) ^ 6 * r ^ 3 := by linarith [(r ^ 3).zero_le]
      _ ≤ r ^ 9 := by grw [hr, ← pow_add]
  exact (formBounds hr).threshold_le F bound_le exponent_le (by norm_num)

end SlopeTwo

open Module Real NumberField WittVanishing OrderWithModulus

theorem abc_inequality_slope_two (t : ℕ) {F : Type} [Field F] [NumberField F] {x : F}
    (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    absLogHeight₁ x ≤ (2 + 1 / ((t : ℝ) + 1)) * (logRadical x + log (rootDiscr F)) +
      2 ^ (4096 * (t + 1)) ^ 9 * (1 + log (finrank ℚ F)) ^ 2 ^ 22 := by
  obtain ⟨r, hr⟩ : ∃ r, r = 4096 * (t + 1) := ⟨_, rfl⟩
  have le_r : 2 ^ 9 ≤ r := by omega
  rw [← hr]
  set h := absLogHeight₁ x
  set δ_F := log (rootDiscr F)
  set R := logRadical x + δ_F
  have R_nonneg : 0 ≤ R := add_nonneg (logRadical_nonneg x) (log_rootDiscr_nonneg F)

  have share : (192 * (2 * (t + 1) + 1) : ℝ) ≤ r := mod_cast by omega
  refine le_of_mul_sub_le t two_pos R_nonneg (by positivity) (by positivity) share
    fun large (R_le : 2 * R ≤ h) ↦ (?_ : r * (h - 2 * R) ≤ 192 * h)

  set size := (criticalValues F 2).modulusSize
  have size_le : placeAverage size ≤ 2 ^ 2 * δ_F := placeAverage_modulusSize_criticalValues_le F 2
  have discr_le : (δ_F + placeAverage size) / r ≤ 3 * (h / r) := by
    rw [mul_div_assoc']
    gcongr
    linarith [logRadical_nonneg x]
  have lt : (2 - 1) * h <
      2 * (logRadical x + placeAverage (differentialOrder size) + 96 * (h / r)) :=
    (SlopeTwo.formBounds le_r).mul_absLogHeight₁_lt_mul_logRadical_add
      (SlopeTwo.exists_imitatesDifferential le_r) one_lt_two
      (smallInterpolantsAbove_criticalValues F 2) hx₀ hx₁ ((SlopeTwo.threshold_le le_r).trans large)
      discr_le

  have order_le : placeAverage (differentialOrder size) ≤ δ_F :=
    (placeAverage_mono differentialOrder_modulusSize_criticalValues_two_le
      (hasFiniteSupport_differentialOrder (criticalValues F 2).hasFiniteSupport_modulusSize)
      (Place.hasFiniteSupport_divisorSize
        (IsDedekindDomain.HeightOneSpectrum.hasFiniteSupport_differentExponent ℚ F))).trans_eq
      placeAverage_differentSize
  calc r * (h - 2 * R) ≤ r * (192 * (h / r)) := by
        gcongr
        linarith [lt, order_le]
    _ = 192 * h := by field

end Abc
