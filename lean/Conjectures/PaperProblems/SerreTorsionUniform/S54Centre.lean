import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Vojta/Abc/Centre.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Function Real NumberField IsDedekindDomain

noncomputable section

namespace Abc

variable {F : Type*} [Field F] [NumberField F] (x : F)

def orderAtCentre (v : Place F) : ℝ := max (-log (v.abs x)) (-log (v.abs (x - 1)))

theorem exists_orderAtCentre_eq (v : Place F) :
    ∃ c : Fin 2, orderAtCentre x v = -log (v.abs (x - (c : ℕ))) := by
  simpa [Fin.exists_fin_two, orderAtCentre] using le_total _ _

@[simp]
theorem orderAtCentre_mem_valueGroup (v : Place F) : orderAtCentre x v ∈ v.valueGroup :=
  max_rec' (· ∈ v.valueGroup) (by simp) (by simp)

theorem hasFiniteSupport_orderAtCentre : HasFiniteSupport (orderAtCentre x) := by
  unfold orderAtCentre
  exact ((Place.hasFiniteSupport_log_abs x).neg).max (Place.hasFiniteSupport_log_abs (x - 1)).neg

theorem neg_orderAtCentre_le (v : Place F) : -orderAtCentre x v ≤ log⁺ (v.abs x) := by
  grw [orderAtCentre, ← le_max_left, neg_neg]
  exact le_max_right ..

def differentialOrder (f : Place F → ℝ) (v : Place F) : ℝ := f v - min |f v| v.valueGroupStep

theorem differentialOrder_le (f : Place F → ℝ) (v : Place F) : differentialOrder f v ≤ f v :=
  sub_le_self _ (le_min (abs_nonneg _) v.valueGroupStep_nonneg)

theorem differentialOrder_nonneg {f : Place F → ℝ} {v : Place F} (nonneg : 0 ≤ f v) :
    0 ≤ differentialOrder f v :=
  sub_nonneg.2 ((min_le_left ..).trans_eq (abs_of_nonneg nonneg))

theorem hasFiniteSupport_differentialOrder {f : Place F → ℝ} (hf : HasFiniteSupport f) :
    HasFiniteSupport (differentialOrder f) :=
  hf.subset fun v ↦ mt (by simp +contextual [differentialOrder, v.valueGroupStep_nonneg])

variable {x} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1)
include hx₀ hx₁

theorem placeAverage_orderAtCentre : placeAverage (orderAtCentre x) = absLogHeight₁ (1 - x⁻¹) := by

  have local_eq (v : Place F) :
      orderAtCentre x v = log⁺ (v.abs ((x - 1) / x)) - log (v.abs (x - 1)) := by
    rw [map_div₀, posLog_apply, log_div (by simpa [sub_eq_zero]) (by simpa), ← max_sub_sub_right]
    simp [orderAtCentre, max_comm]
  rw [funext local_eq, placeAverage_sub (Place.hasFiniteSupport_log_abs ((x-1)/x)).posLog
    (Place.hasFiniteSupport_log_abs (x-1)), placeAverage_log_abs, sub_zero,
    ← absLogHeight₁_eq_placeAverage, inv_eq_one_div, one_sub_div hx₀]

theorem placeAverage_abs_orderAtCentre_le :
    placeAverage (|orderAtCentre x ·|) ≤ 3 * absLogHeight₁ x + 1 := by
  have le (v : Place F) : |orderAtCentre x v| ≤ orderAtCentre x v + 2 * log⁺ (v.abs x) :=
    abs_le.2 ⟨by linarith [neg_orderAtCentre_le x v], by linarith [@posLog_nonneg (v.abs x)]⟩
  have hf := hasFiniteSupport_orderAtCentre x
  have hg : HasFiniteSupport (fun w : Place F => 2 * log⁺ (w.abs x)) := (Place.hasFiniteSupport_log_abs x).posLog.mul_right (fun _ => (2 : ℝ))
  grw [placeAverage_mono le hf.abs (hf.add hg), placeAverage_add hf hg, placeAverage_const_mul,
    placeAverage_orderAtCentre hx₀ hx₁, ← absLogHeight₁_eq_placeAverage, absLogHeight₁_sub_le,
    absLogHeight₁_one, absLogHeight₁_inv]
  linarith [log_two_lt_d9]

theorem le_placeAverage_differentialOrder :
    absLogHeight₁ x - logRadical x - 1 ≤ placeAverage (differentialOrder (orderAtCentre x)) := by

  let S := {v : Place F | v.abs x ≠ 1 ∨ v.abs (x - 1) ≠ 1}
  let step := S.indicator Place.valueGroupStep
  have few {y : F} (hy : y ≠ 0) : {v : Place F | v.abs y ≠ 1}.Finite :=
    (Place.hasFiniteSupport_log_abs y).subset fun v ↦ log_ne_zero_of_pos_of_ne_one (v.abs.pos hy)
  have finite : HasFiniteSupport step :=
    ((few hx₀).union (few (sub_ne_zero.2 hx₁))).subset Set.support_indicator_subset
  have mean_eq : placeAverage step = logRadical x := by
    simp [step, S, placeAverage_indicator_valueGroupStep, logRadical, Place.abs_finite_eq_one_iff]

  have drop_le (v) : min |orderAtCentre x v| v.valueGroupStep ≤ step v :=
    Set.le_indicator_apply (fun _ ↦ min_le_right ..) (by simp +contextual [S, orderAtCentre])
  have le_order (v) : orderAtCentre x v - step v ≤ differentialOrder (orderAtCentre x) v :=
    sub_le_sub_left (drop_le v) _

  have height_le : absLogHeight₁ x ≤ absLogHeight₁ (1 - x⁻¹) + log 2 := by
    simpa using absLogHeight₁_sub_le 1 (1 - x⁻¹)
  have hf := hasFiniteSupport_orderAtCentre x
  grw [← placeAverage_mono le_order (hf.sub finite) (hasFiniteSupport_differentialOrder hf),
    placeAverage_sub hf finite, placeAverage_orderAtCentre hx₀ hx₁, mean_eq]
  linarith [log_two_lt_d9]

omit hx₀ hx₁ in

theorem le_of_mul_sub_le (t : ℕ) {s h R E r C : ℝ} (hs : 0 < s) (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hC : 0 < C) (le_r : C * (s * (t + 1) + 1) ≤ r)
    (excess_le : E ≤ h → s * R ≤ h → r * (h - s * R) ≤ C * h) :
    h ≤ (s + 1 / (t + 1)) * R + E := by
  have nonneg : 0 ≤ R / (t + 1) := by positivity
  rw [add_mul, one_div_mul_eq_div]
  by_contra! lt
  have le : s * R ≤ h := by linarith

  have sub_le : h - s * R ≤ R / (t + 1) := by
    rw [le_div_iff₀' (by positivity)]
    refine le_of_mul_le_mul_left (a := C * s) ?_ (by positivity)
    linear_combination mul_le_mul_of_nonneg_right le_r (sub_nonneg.2 le) +
      excess_le (by linarith [mul_nonneg hs.le hR]) le
  linarith

end Abc
