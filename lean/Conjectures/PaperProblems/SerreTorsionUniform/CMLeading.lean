import Mathlib
import Conjectures.PaperProblems.SerreTorsionUniform.CMExpansion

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

open UpperHalfPlane Modular LaurentSeries
open scoped MatrixGroups
noncomputable section
namespace CMJ

variable {p : ℕ} [hp : Fact p.Prime]

theorem sub_more {x y : ℂ⸨X⸩} {i k : ℤ} {c d : ℂ} (hx : StartsWith x i c)
    (hy : StartsWith y k d) (hlt : i < k) : StartsWith (x-y) i c :=
  ⟨le_orderTop_iff.mpr fun n hn => by simp [hx.eq_zero n hn,hy.eq_zero n (hn.trans hlt)],
    by simp [hx.coeff_eq,hy.eq_zero i hlt]⟩

theorem sub_less {x y : ℂ⸨X⸩} {i k : ℤ} {c d : ℂ} (hx : StartsWith x i c)
    (hy : StartsWith y k d) (hlt : k < i) : StartsWith (x-y) k (-d) :=
  ⟨le_orderTop_iff.mpr fun n hn => by simp [hx.eq_zero n (hn.trans hlt),hy.eq_zero n hn],
    by simp [hy.coeff_eq,hx.eq_zero k hlt]⟩

theorem Branch.leading {x : ℂ⸨X⸩} (hx : Branch p x) :
    ∃ (m : ℕ) (c : ℂ), 0 < m ∧ c ^ 2 = 1 ∧
      StartsWith (x - (jFunction p).series) (m * (-p : ℤ)) c := by
  have hj := startsWith_jFunction p
  have hp' : (1 : ℤ) < p := by exact_mod_cast hp.out.one_lt
  rcases hx with rfl | ⟨ξ,_,rfl⟩
  · refine ⟨p,1,hp.out.pos,by simp,sub_more (hj.substXPow p) hj ?_⟩
    nlinarith
  · refine ⟨1,-1,one_pos,by simp,?_⟩
    simpa using sub_less ((startsWith_jFunction 1).rescale_unit ξ) hj (by omega)

theorem leading_product {ι : Type} [Fintype ι] [Nonempty ι]
    {f : ι → QSeriesFunction p} (hf : ∀ i, Branch p (f i).series) :
    ∃ (m : ℕ) (c : ℂ), 0 < m ∧ c^2 = 1 ∧
      StartsWith (∏ i, (f i - jFunction p)).series (m * (-p : ℤ)) c := by
  choose m c hpos hc hs using fun i => (hf i).leading
  refine ⟨∑ i, m i, ∏ i, c i, Finset.sum_pos (fun i _ => hpos i)
    Finset.univ_nonempty,?_,?_⟩
  · simp [← Finset.prod_pow,hc]
  · simpa [Finset.sum_mul] using StartsWith.prod (s := Finset.univ) fun i _ => hs i

end CMJ
