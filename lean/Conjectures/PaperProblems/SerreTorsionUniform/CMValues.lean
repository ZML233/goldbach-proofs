import Mathlib
import Conjectures.PaperProblems.SerreTorsionUniform.CMPoint
import Conjectures.PaperProblems.SerreTorsionUniform.CMTable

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

open UpperHalfPlane Modular
namespace CMJ

theorem classify {τ : ℍ} {q : ℚ} (ej : jInvariant τ = ↑q) (hn : ¬NonCM τ) :
    q ∈ values := by
  obtain ⟨d,hd,n,eq,he⟩ := candidates ej hn
  obtain ⟨r,j,hv,hj⟩ := listed hd
  rw [eq,identify hv (table d hd).1 he]
  exact hj

end CMJ
