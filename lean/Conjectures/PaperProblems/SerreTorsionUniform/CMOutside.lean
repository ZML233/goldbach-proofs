import Mathlib
import Conjectures.PaperProblems.SerreTorsionUniform.CMExpansion
import Conjectures.PaperProblems.SerreTorsionUniform.CMDescent

/-
SPDX-License-Identifier: Apache-2.0
This proof uses the Serre uniformity library adapted from lsernau/abc-lean
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Copyright 2026 Anthropic, PBC. Proof by Alpöge et al. with Claude,
rewritten by Luke Sernau with Claude. Additional arguments for the rational
complex multiplication case and the task statement are supplied here.
Licensed under the Apache License, Version 2.0. See the root file
for the full license, notices and Mathlib credits.
-/

open UpperHalfPlane Modular Filter
open scoped MatrixGroups
noncomputable section
namespace CMJ

theorem prime_valuation {p : ℕ} [Fact p.Prime] :
    ∃ O : ValuationSubring ℂ, O.valuation p < 1 := by
  let P := RingHom.ker (Int.castRingHom (ZMod p))
  have : P.IsPrime := RingHom.ker_isPrime (Int.castRingHom (ZMod p))
  have hk : RingHom.ker (Int.castRingHom ℂ) ≤ P := by
    intro n hn
    have e : n = 0 := by simpa [RingHom.mem_ker] using hn
    rw [e]
    exact zero_mem _
  obtain ⟨O,h⟩ := P.exists_valuationSubring_lt_one_iff (Int.castRingHom ℂ) hk
  refine ⟨O,?_⟩
  simpa using (h (p : ℤ)).2.mpr (by simp [P,RingHom.mem_ker])

theorem eventually_integral {x : ℂ} (hx : IsAlgebraic ℚ x) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ O : ValuationSubring ℂ, O.valuation p < 1 → x ∈ O := by
  obtain ⟨n,hn,hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr hx).exists_integral_multiple
  filter_upwards [eventually_gt_atTop n.natAbs] with p hnp hp O ho
  have h₁ := (O.valuation.map_natCast_eq_one_iff hp ho).mpr
    (show ¬ p ∣ n.natAbs from fun h => (not_le.mpr hnp) (Nat.le_of_dvd (by omega) h))
  have h₂ : O.valuation (n : ℂ) = 1 := by
    rw [← Int.cast_natCast, Int.natCast_natAbs] at h₁
    rcases le_total 0 n with h|h
    · simpa [abs_of_nonneg h] using h₁
    · simpa [abs_of_nonpos h] using h₁
  have hm := isIntegral_iff_forall_mem_valuationSubring.mp hi O (fun n => intCast_mem O n)
  rw [← O.valuation_le_one_iff, zsmul_eq_mul, map_mul,h₂,one_mul] at hm
  exact (O.valuation_le_one_iff _).mp hm

theorem rat_algebraic (q : ℚ) : IsAlgebraic ℚ (q : ℂ) := by
  simpa using (IsAlgebraic.of_finite ℚ q).algebraMap (A := ℂ)

theorem algebraic_of_neighbor {z w : ℍ} {X : MatInt} {q : ℚ}
    (hX : IsIsogeny X z w) (ej : jInvariant z = ↑q) :
    IsAlgebraic ℚ (jInvariant w) := by
  apply IsIntegral.isAlgebraic
  apply isIntegral_iff_forall_mem_valuationSubring.mpr
  intro V hV
  apply hX.jInvariant_mem
  rw [ej]
  simpa using hV q

theorem frob_sub {p : ℕ} [Fact p.Prime] {O : ValuationSubring ℂ}
    (ho : O.valuation p < 1) {x y : ℂ} (hx : x ∈ O) (hy : y ∈ O)
    (h : O.valuation (x^p - y^p) < 1) : O.valuation (x-y) < 1 := by
  lift x to O using hx
  lift y to O using hy
  have := charP_quotient ho
  let π := Ideal.Quotient.mk (Ideal.span {(p : O)})
  have he : π ((x-y)^p) = π (x^p-y^p) := by simp [sub_pow_char]
  have ht : O.valuation (((x : ℂ)-y)^p - ((x : ℂ)^p-(y : ℂ)^p)) < 1 := by
    simpa using lt_of_le_of_lt (valuation_sub_le_of_mk_eq he) (by simpa using ho)
  apply lt_of_pow_lt_pow_left' p
  rw [one_pow, ← map_pow]
  simpa using O.valuation.map_add_lt ht h

end CMJ
