import Mathlib
import Conjectures.PaperProblems.SerreTorsionUniform.CMOutside
import Conjectures.PaperProblems.SerreTorsionUniform.CMFrobenius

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

variable {p : ℕ} {z w : ℍ} {X : MatInt} {q : ℚ} {O : ValuationSubring ℂ}

theorem close_neighbor [Fact p.Prime] (ho : O.valuation p < 1)
    (hX : IsIsogeny X z w) (det : X.det = p)
    (ej : jInvariant z = ↑q) (hq : (q : ℂ) ∈ O) :
    O.valuation (jInvariant w - (q : ℂ)) < 1 := by
  have hz : jInvariant z ∈ O := ej.symm ▸ hq
  have hw := hX.jInvariant_mem hz
  have hf : O.valuation ((q : ℂ) - (q : ℂ)^p) < 1 := by
    refine lt_of_le_of_lt ?_ ho
    simpa using valuation_sum_sub_sum_pow_le ho (a := fun _ : Unit => (q : ℂ))
      (fun _ => hq) (t := q) (by simp)
  have h := lt_of_le_of_lt (modular_relation ho hX det hz) ho
  rw [ej, map_mul] at h
  by_cases hl : O.valuation (jInvariant w - (q : ℂ)^p) < 1
  · simpa using O.valuation.map_sub_lt hl hf
  · have hr : O.valuation (jInvariant w ^ p - (q : ℂ)) < 1 :=
      lt_of_not_ge fun he => h.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.mp hl) he)
    apply frob_sub ho hw hq
    simpa using O.valuation.map_add_lt hr hf

theorem preserves (d : ℕ) (q : ℚ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) ∧ Preserves d q s := by
  have hj : ∀ᶠ p : ℕ in atTop, ∀ y ∈ orbit d, IsAlgebraic ℚ y → p.Prime →
      ∀ O : ValuationSubring ℂ, O.valuation p < 1 → (y - (q : ℂ))⁻¹ ∈ O := by
    apply (finite_orbit d).eventually_all.mpr
    intro y _
    by_cases hy : IsAlgebraic ℚ y
    · exact (eventually_integral (hy.sub (rat_algebraic q)).inv).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hy h).elim
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hj.and (eventually_integral (rat_algebraic q)))
  refine ⟨(Finset.range N).filter Nat.Prime,fun p hp => (Finset.mem_filter.mp hp).2,?_⟩
  intro p hp hgood z w X _ hw iso det ej
  have : Fact p.Prime := ⟨hp⟩
  have hlarge : N ≤ p := le_of_not_gt fun h => hgood (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr h,hp⟩)
  obtain ⟨O,ho⟩ := prime_valuation (p := p)
  have hm := (hN p hlarge).1 _ hw (algebraic_of_neighbor iso ej) hp O ho
  have hl := close_neighbor ho iso det ej ((hN p hlarge).2 hp O ho)
  by_contra hne
  have hmul := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hm)
    (a := O.valuation (jInvariant w - (q : ℂ)))
  rw [← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hne), map_one] at hmul
  exact hl.not_ge hmul

theorem rational_principal (ej : jInvariant z = ↑q) (hn : ¬NonCM z) :
    ∃ d ∈ discriminants, jInvariant (principal d) = ↑q :=
  classification_of_preserves preserves ej hn

end CMJ
