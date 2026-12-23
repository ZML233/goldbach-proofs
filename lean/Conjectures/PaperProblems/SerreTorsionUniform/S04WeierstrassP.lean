import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Elliptic/WeierstrassP.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Filter Topology Bornology

namespace PeriodPair

variable (L : PeriodPair) {z w : ℂ}

theorem analyticAt_weierstrassP (hz : z ∉ L.lattice) : AnalyticAt ℂ ℘[L] z :=
  L.analyticOnNhd_weierstrassP z hz

theorem analyticAt_derivWeierstrassP (hz : z ∉ L.lattice) : AnalyticAt ℂ ℘'[L] z :=
  L.analyticOnNhd_derivWeierstrassP z hz

theorem weierstrassP_eq_of_sub_mem (h : z - w ∈ L.lattice) : ℘[L] z = ℘[L] w := by
  simpa using L.weierstrassP_add_coe w ⟨z - w, h⟩

theorem tendsto_weierstrassP (hz : z ∈ L.lattice) : Tendsto ℘[L] (𝓝[≠] z) (cobounded ℂ) :=
  tendsto_cobounded_of_meromorphicOrderAt_neg ((L.order_weierstrassP z hz).trans_lt (by decide))

theorem isConnected_notMem_lattice (L' : PeriodPair) (z w : ℂ) :
    IsConnected {t | z + t ∉ L.lattice ∧ w + t ∉ L'.lattice} := by
  have countable (L : PeriodPair) (z : ℂ) : {t | z + t ∈ L.lattice}.Countable :=
    L.latticeEquivProd.injective.countable.to_set.preimage (add_right_injective z)
  simpa using! ((countable L z).union (countable L' w)).isConnected_compl_of_one_lt_rank (by simp)

open Classical in

theorem exists_weierstrassP_eq (x : ℂ) : ∃ z ∉ L.lattice, ℘[L] z = x := by

  by_contra! hx
  let f (z : ℂ) := if z ∈ L.lattice then 0 else (℘[L] z - x)⁻¹
  have entire : Differentiable ℂ f := fun z ↦ by

    have agrees : (fun u ↦ (℘[L] u - x)⁻¹) =ᶠ[𝓝[≠] z] f := by
      filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds z),
        self_mem_nhdsWithin] with u isolated ne using (ite_eq_right fun hu ↦ isolated ⟨hu, ne⟩).symm
    have limit : Tendsto (fun u ↦ (℘[L] u - x)⁻¹) (𝓝[≠] z) (𝓝 (f z)) := by
      unfold f
      split_ifs with hz
      · exact tendsto_inv₀_cobounded.comp
          ((tendsto_sub_const_cobounded x).comp (L.tendsto_weierstrassP hz))
      · exact (((L.analyticAt_weierstrassP hz).continuousAt.tendsto.sub_const x).inv₀
          (sub_ne_zero.2 (hx z hz))).mono_left nhdsWithin_le_nhds
    exact ((MeromorphicAt.congr (by fun_prop) agrees).analyticAt
      (continuousAt_iff_punctured_nhds.2 (limit.congr' agrees))).differentiableAt
  have compact := IsZLattice.isCompact_range_of_periodic L.lattice f entire.continuous
    fun z l hl ↦ by simp [f, L.lattice.add_mem_iff_left hl, L.weierstrassP_add_coe z ⟨l, hl⟩]
  have half := L.ω₁_div_two_notMem_lattice
  simpa [f, half, sub_eq_zero, hx _ half] using
    entire.apply_eq_apply_of_bounded compact.isBounded (L.ω₁ / 2) 0

theorem hasDerivAt_weierstrassP (hz : z ∉ L.lattice) : HasDerivAt ℘[L] (℘'[L] z) z :=
  L.deriv_weierstrassP ▸ (L.analyticAt_weierstrassP hz).differentiableAt.hasDerivAt

theorem hasDerivAt_derivWeierstrassP (hz : z ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] z ^ 2 - L.g₂ / 2) z := by

  have product (u) (hu : u ∉ L.lattice) : ℘'[L] u *
      (deriv ℘'[L] u - (6 * ℘[L] u ^ 2 - L.g₂ / 2)) = 0 := by
    have cubic : (℘'[L] · ^ 2) =ᶠ[𝓝 u] fun v ↦ 4 * ℘[L] v ^ 3 - L.g₂ * ℘[L] v - L.g₃ :=
      mem_of_superset (L.isClosed_lattice.isOpen_compl.mem_nhds hu) L.derivWeierstrassP_sq
    have dh := (L.analyticAt_weierstrassP hu).differentiableAt
    have dh' := (L.analyticAt_derivWeierstrassP hu).differentiableAt
    have derivative := cubic.deriv_eq
    simp (disch := fun_prop (disch := assumption)) at derivative
    linear_combination derivative / 2

  obtain zero | zero := L.analyticOnNhd_derivWeierstrassP.eq_zero_or_eq_zero_of_mul_eq_zero
    (fun u hu ↦ by
      have hp := L.analyticAt_weierstrassP (z := u) hu
      have hq := L.analyticAt_derivWeierstrassP (z := u) hu
      fun_prop (disch := assumption)) product
    (by simpa using! (L.isConnected_notMem_lattice L 0 0).2)
  · have root (x) : 4 * x ^ 3 - L.g₂ * x - L.g₃ = 0 := by
      obtain ⟨u, hu, rfl⟩ := L.exists_weierstrassP_eq x
      simp [← L.derivWeierstrassP_sq u hu, zero u hu]
    grind [root 0, root 1, root 2]
  · exact (L.analyticAt_derivWeierstrassP hz).differentiableAt.hasDerivAt.congr_deriv
      (sub_eq_zero.1 (zero z hz))

variable {c : ℂ} (hc : c ≠ 0)
include hc

theorem exists_mul_mem_iff : ∃ L' : PeriodPair, ∀ z, c * z ∈ L'.lattice ↔ z ∈ L.lattice := by
  refine ⟨⟨c * L.ω₁, c * L.ω₂, LinearIndependent.pair_iff.2 fun s t h => ?_⟩, fun z => ?_⟩
  · exact LinearIndependent.pair_iff.1 L.indep s t <|
      mul_left_cancel₀ hc (by simpa [mul_add, mul_left_comm] using h)
  · simp only [mem_lattice, mul_left_comm _ c, ← mul_add, mul_right_inj' hc]

variable {L} {L' : PeriodPair} (h : ∀ z, c * z ∈ L'.lattice ↔ z ∈ L.lattice)
include h

theorem tsum_lattice_eq_of_mul_mem_iff (f : ℂ → ℂ) :
    ∑' l : L'.lattice, f l = ∑' l : L.lattice, f (c * l) :=
  let e : L.lattice ≃ L'.lattice := (Equiv.mulLeft₀ c hc).subtypeEquiv fun z => (h z).symm
  (e.tsum_eq fun l => f l).symm

theorem G_eq_div_of_mul_mem_iff (n : ℕ) : L'.G n = L.G n / c ^ n := by
  rw [G, G, tsum_lattice_eq_of_mul_mem_iff hc h fun l => (l ^ n)⁻¹, ← tsum_div_const]
  exact tsum_congr fun l => by ring

theorem weierstrassP_mul (z : ℂ) : ℘[L'] (c * z) = ℘[L] z / c ^ 2 := by
  rw [weierstrassP, weierstrassP, ← tsum_div_const,
    tsum_lattice_eq_of_mul_mem_iff hc h fun l => 1 / (c * z - l) ^ 2 - 1 / l ^ 2]
  exact tsum_congr fun l => by field_simp

end PeriodPair
