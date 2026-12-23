import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S54Centre

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Vojta/Abc/OrderApproximation.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Real NumberField IsDedekindDomain

namespace WittVanishing.OrderWithModulus

variable {F : Type} [Field F] [NumberField F]

theorem differentialOrder_modulusSize_criticalValues_two_le (v : Place F) :
    Abc.differentialOrder (criticalValues F 2).modulusSize v ≤ v.differentSize := by

  rw [Abc.differentialOrder, abs_of_nonneg (modulusSize_nonneg ..), ← max_sub_sub_left, sub_self]
  refine max_le (Place.divisorSize_nonneg (by simp) v) ?_
  obtain _ | v := v
  · simp

  have exponent_le : criticalValueExponent 2 v ≤ v.differentExponent ℚ + 1 := by
    rw [criticalValueExponent]
    split_ifs <;> simp

  set σ := (Place.finite v).valueGroupStep
  have σ_nonneg : 0 ≤ σ := Place.valueGroupStep_nonneg _
  change criticalValueExponent 2 v * σ - σ ≤ v.differentExponent ℚ * σ
  grw [exponent_le, Nat.cast_succ, add_one_mul, add_sub_cancel_right]

theorem exists_mem_logHouseBall_abs_sub_lt_one (R : OrderWithModulus F) {w : Place F → F}
    (integral : ∀ v : Place F, v.abs (w v) ≤ 1) :
    ∃ y ∈ R.logHouseBall R.minkowskiThreshold,
      ∀ v, R.modulusSize v ≠ 0 → v.abs (w v - y) < 1 := by

  have exists_near (v : HeightOneSpectrum (𝓞 F)) :
      ∃ β : 𝓞 F, v.valuation F (β - w (.finite v)) < 1 :=
    v.exists_valuation_sub_lt_of_integer ((Place.abs_finite_le_one_iff v).1 (integral _)) 1
  choose β β_near using exists_near
  obtain ⟨y₀, mem, congruent⟩ := R.exists_sub_mem β

  obtain ⟨A, close⟩ := R.strong_approximation (Place.hasFiniteSupport_arch.mul_left (fun _ ↦ R.minkowskiThreshold)) (by simp)
    (placeAverage_arch_mul R.minkowskiThreshold).ge (.range .finite) y₀
  have near (v) : (Place.finite v).abs (A - y₀) ≤ exp (-R.modulusSize (.finite v)) := by
    simpa using close (.finite v)
  obtain ⟨y, small, rfl⟩ : ∃ y ∈ R.logHouseBall R.minkowskiThreshold, y = A :=
    exists_mem_logHouseBall_of_forall_isNear fun
      | .infinite w => by simpa using! close (.infinite w)
      | .finite v => ⟨y₀, mem, near v⟩
  refine ⟨y, small, ?_⟩

  rintro (_ | v) ne
  · exact absurd rfl ne
  have pos : R.exponent v ≠ 0 := Nat.cast_ne_zero.1 (left_ne_zero_of_mul ne)
  have reduced : y - y₀ ∈ v.asIdeal := Ideal.pow_le_self pos (abs_le_iff_mem.1 (near v))
  have y_near : v.valuation F (y - β v : 𝓞 F) < 1 := (v.valuation_lt_one_iff_mem _).2 <| by
    simpa using add_mem reduced (congruent v pos)
  rw [Place.abs_finite_lt_one_iff, Valuation.map_sub_swap]
  simpa using Valuation.map_add_lt _ y_near (β_near v)

end WittVanishing.OrderWithModulus
