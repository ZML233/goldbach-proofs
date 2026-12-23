import Mathlib
import Conjectures.PaperProblems.SerreTorsionUniform.CMCert
import Conjectures.PaperProblems.SerreTorsionUniform.CMCandidates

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

open UpperHalfPlane Modular ModularForm
open Function.Periodic (qParam)
noncomputable section
namespace CMJ

theorem principal_parameter {d : ℕ} (hd : 0 < d) :
    qParam 1 (principal d) = (((parity d : ℝ) * radius d : ℝ) : ℂ) := by
  have ht : (radius d : ℂ) = Complex.exp (-(↑Real.pi * ↑(Real.sqrt d))) := by
    simp [radius,Complex.ofReal_exp]
  have he : 2 * (Real.pi : ℂ) * Complex.I * (principal d : ℂ) / (↑(1:ℝ) : ℂ) =
      -(↑(d % 2) * ((Real.pi : ℂ) * Complex.I)) + -(↑Real.pi * ↑(Real.sqrt d)) := by
    rw [principal_val hd,delta,Complex.ofReal_one,div_one]
    linear_combination (Real.pi : ℂ) * ↑(Real.sqrt d) * Complex.I_sq
  rw [qParam,he,Complex.exp_add,Complex.ofReal_mul,ht]
  have h : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases h with h|h <;> simp [h,parity,Complex.exp_neg,Complex.exp_pi_mul_I]

theorem identify {d r : ℕ} {j n : ℤ} (hv : Box.Valid d r j) (hd : 0 < d)
    (hj : jInvariant (principal d) = ↑n) : n = j := by
  have eq := principal_parameter hd
  obtain ⟨e,he,he'⟩ := estimate_E (Box.small hv) eq
  obtain ⟨u,hu,hu'⟩ := estimate_U (Box.small hv)
  refine Box.isolate hv he' hu' ?_
  rw [jInvariant, div_eq_iff (discriminant_ne_zero _),discriminant_eq_mul_eulerFunction,
    eq,hu,he] at hj
  apply Complex.ofReal_injective
  push_cast at hj ⊢
  rw [hj]
  ring

end CMJ
